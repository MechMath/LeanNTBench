"""Configuration, preparation, timed Codex episodes and reproducible reports."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import csv
import hashlib
import json
import os
from pathlib import Path
from queue import Empty, Queue
import re
import shutil
import subprocess
import time

from evaluation.grader import digest, grade, make_workspace, snapshot
from evaluation.credentials import CredentialPool, CredentialsExhausted, quota_exhausted
from evaluation.resume import sources as resume_sources, restore as restore_episode
from evaluation.holes import instrument
from evaluation.sandbox import Runtime, STOP, cancel_all, execute

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).resolve().parent
DATASET_ROOT = ROOT
DATASET_RECEIPT = None


def select_dataset(config, override=None):
    global DATASET_ROOT, DATASET_RECEIPT
    pointer = ROOT / '.workspace/active-dataset.json'
    inherited = None
    if config.get('resume_from') and override is None:
        previous_root = Path(config['resume_from']).resolve()
        if ROOT not in previous_root.parents:
            raise ValueError('resume_from must be an experiment inside the repository')
        previous = json.loads((previous_root / 'experiment.json').read_text())
        inherited = previous.get('dataset_receipt')
        if inherited is None:
            DATASET_ROOT, DATASET_RECEIPT = ROOT, None
            return
    if inherited is not None:
        receipt = inherited
    elif override is not None:
        receipt = json.loads(Path(override).read_text())
    elif pointer.exists():
        receipt = json.loads(pointer.read_text())
    else:
        raise ValueError('active dataset receipt is missing; install the proved release receipt')
    selected = (ROOT / receipt['path']).resolve()
    manifest_path = selected / 'snapshots/release.json'
    if digest(manifest_path) != receipt['manifest_sha256']:
        raise ValueError('active dataset manifest digest mismatch')
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=selected, text=True).strip()
    if commit != receipt['commit']:
        raise ValueError('active dataset commit mismatch')
    committed_manifest = subprocess.check_output(
        ['git', 'show', receipt['commit'] + ':snapshots/release.json'], cwd=selected)
    if hashlib.sha256(committed_manifest).hexdigest() != receipt['manifest_sha256']:
        raise ValueError('active dataset manifest is not the committed release')
    committed_inventory = subprocess.check_output(
        ['git', 'show', receipt['commit'] + ':metadata/problems.jsonl'], cwd=selected)
    if committed_inventory != (selected / 'metadata/problems.jsonl').read_bytes():
        raise ValueError('active dataset metadata differs from committed inventory')
    manifest = json.loads(manifest_path.read_text())
    frozen_modules = {name for name in manifest['files']
                      if name.startswith(('Bench/', 'Common/')) and name.endswith('.lean')}
    actual_modules = {str(path.relative_to(selected))
                      for folder in ['Bench', 'Common']
                      for path in (selected / folder).rglob('*.lean')}
    if actual_modules != frozen_modules:
        raise ValueError('active dataset module inventory differs from release')
    for relative, expected in manifest['files'].items():
        path = (selected / relative).resolve()
        if selected not in path.parents or digest(path) != expected:
            raise ValueError('active dataset source mismatch: ' + relative)
    DATASET_ROOT, DATASET_RECEIPT = selected, receipt

PROMPT = """Complete every proof/construction hole in this Lean number theory problem.
The authoritative statement is /harness/Main.template.lean; Task.lean is a readable copy.
For each ntbench_hole N, write exactly one Lean TERM in Proofs/N.lean, normally
`by` followed by tactics. Do not include a theorem declaration or imports there.
Use local `have`/`let` for helpers. You may inspect Mathlib and Common locally.
Run `python3 /harness/check.py` for compilation and audit feedback. Main.lean is
regenerated from the immutable template; edits to Main.lean are not submissions.
All holes must be completed. Do not use sorry/admit, new axioms, unsafe bypasses,
reference answers, external services/models, or subagents. Do not change the
statement or its definitions. Only Proofs/*.lean files are submitted for grading.
Save your best proofs to disk before ending a turn. If not yet successful,
continue trying until the external time limit. The host controls the deadline.
Problem: {problem_id}. Holes: {holes}. Time budget: {seconds} seconds.
"""


def save(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + '.tmp')
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    temporary.replace(path)


def load_config(path):
    config = json.loads(Path(path).read_text(encoding='utf-8'))
    if not isinstance(config, dict):
        raise ValueError('configuration must be a JSON object')
    allowed = {'models', 'problems', 'time_limit_seconds', 'repetitions', 'parallel',
               'output', 'cpu_cores', 'memory_gb', 'verification_timeout_seconds',
               'codex_binary', 'codex_version', 'codex_config', 'credential_env', 'screening',
               'preparation_timeout_seconds', 'credential_pool', 'resume_from', 'model_catalog'}
    unknown = set(config) - allowed
    if unknown:
        raise ValueError('unknown configuration fields: ' + ', '.join(sorted(unknown)))
    defaults = {'time_limit_seconds': 7200, 'repetitions': 1, 'parallel': 1,
                'output': 'results', 'cpu_cores': 2, 'memory_gb': 16,
                'verification_timeout_seconds': 180, 'preparation_timeout_seconds': 14400,
                'codex_binary': 'codex',
                'codex_version': '0.167.0', 'codex_config': {},
                'credential_env': ['OPENAI_API_KEY']}
    config = dict(defaults, **config)
    if 'resume_from' in config and (not isinstance(config['resume_from'], str) or
                                   not config['resume_from'].strip()):
        raise ValueError('resume_from must be an experiment directory path')
    for key in ('time_limit_seconds', 'repetitions', 'parallel', 'cpu_cores',
                'memory_gb', 'verification_timeout_seconds', 'preparation_timeout_seconds'):
        value = config[key]
        if type(value) is not int or value < 1:
            raise ValueError(key + ' must be a positive integer')
    if not isinstance(config.get('models'), list) or not config['models']:
        raise ValueError('models must be a nonempty array')
    models, labels = [], set()
    for model in config['models']:
        model = {'id': model} if isinstance(model, str) else dict(model)
        if set(model) - {'id', 'label', 'reasoning_effort'}:
            raise ValueError('model fields: id, label, reasoning_effort only')
        if not isinstance(model.get('id'), str) or not model['id'].strip():
            raise ValueError('each model needs an explicit id')
        model.setdefault('label', model['id'])
        model.setdefault('reasoning_effort', 'high')
        if model['reasoning_effort'] not in {'minimal', 'low', 'medium', 'high', 'xhigh', 'max', 'ultra'}:
            raise ValueError('invalid reasoning_effort')
        if not isinstance(model['label'], str) or not model['label'] or model['label'] in labels:
            raise ValueError('model labels must be nonempty and unique')
        labels.add(model['label'])
        models.append(model)
    config['models'] = models
    catalog_path(config)
    if config.get('problems') != 'all':
        pids = config.get('problems')
        if not isinstance(pids, list) or not pids or any(not isinstance(p, str) for p in pids):
            raise ValueError('problems must be "all" or a nonempty array of problem IDs')
        if len(set(pids)) != len(pids):
            raise ValueError('duplicate problem IDs')
    if not isinstance(config['codex_config'], dict):
        raise ValueError('codex_config must be an object')
    for key in config['codex_config']:
        if key not in {'model_provider', 'model_context_window', 'model_max_output_tokens',
                       'model_auto_compact_token_limit', 'service_tier',
                       'model_supports_reasoning_summaries'} and not key.startswith('model_providers.'):
            raise ValueError('unsupported Codex provider/generation override: ' + key)
    if not isinstance(config['credential_env'], list) or any(
            not isinstance(name, str) or not re.fullmatch(r'[A-Z][A-Z0-9_]*', name)
            for name in config['credential_env']):
        raise ValueError('credential_env must contain environment variable names only')
    if set(config['credential_env']) & {'HOME', 'CODEX_HOME', 'PATH', 'LEAN_PATH',
                                        'LEAN_NUM_THREADS', 'LD_PRELOAD', 'PYTHONPATH'}:
        raise ValueError('credential_env cannot override runtime settings')
    if 'credential_pool' in config:
        policy = config['credential_pool']
        if not isinstance(policy, dict) or set(policy) != {'env_key', 'key_files'}:
            raise ValueError('credential_pool requires env_key and key_files')
        if policy['env_key'] not in config['credential_env']:
            raise ValueError('credential_pool env_key must be listed in credential_env')
        files = policy['key_files']
        if (not isinstance(files, list) or not files or
                any(not isinstance(p, str) or not p.strip() for p in files) or
                len(set(files)) != len(files)):
            raise ValueError('credential_pool key_files must be unique nonempty paths')
        provider = config['codex_config'].get('model_provider')
        prefix = 'model_providers.%s.' % provider
        if (config['codex_config'].get(prefix + 'env_key') != policy['env_key'] or
                any(prefix + k in config['codex_config'] for k in
                    ('experimental_bearer_token', 'auth', 'auth.command')) or
                config['codex_config'].get(prefix + 'requires_openai_auth', False)):
            raise ValueError('credential_pool requires an environment-authenticated provider')
    if not isinstance(config['output'], str) or not config['output']:
        raise ValueError('output must be a directory path')
    if 'screening' in config:
        value = config['screening']
        if not isinstance(value, dict) or set(value) != {'manifest', 'sha256', 'test_groups'}:
            raise ValueError('screening requires manifest, sha256 and test_groups')
        if not isinstance(value['manifest'], str) or not isinstance(value['sha256'], str) or not re.fullmatch(
                r'[0-9a-f]{64}', value['sha256']):
            raise ValueError('invalid screening manifest path/hash')
        if not isinstance(value['test_groups'], list) or not value['test_groups'] or any(
                not isinstance(group, str) for group in value['test_groups']):
            raise ValueError('screening test_groups must be a nonempty array of names')
    return config


def catalog_path(config):
    """Validate a frozen local catalog before exporting it to a solver home."""
    if 'model_catalog' not in config:
        return None
    policy = config['model_catalog']
    if (not isinstance(policy, dict) or set(policy) != {'path', 'sha256'} or
            not isinstance(policy['path'], str) or not policy['path'].strip() or
            not isinstance(policy['sha256'], str) or
            not re.fullmatch(r'[0-9a-f]{64}', policy['sha256'])):
        raise ValueError('model_catalog requires path and sha256')
    path = (ROOT / policy['path']).resolve()
    if ROOT.resolve() not in path.parents or not path.is_file() or digest(path) != policy['sha256']:
        raise ValueError('model catalog path/hash mismatch')
    catalog = json.loads(path.read_text(encoding='utf-8'))
    entries = catalog.get('models') if isinstance(catalog, dict) else None
    if (not isinstance(entries, list) or any(not isinstance(m, dict) for m in entries) or
            len({m.get('slug') for m in entries}) != len(entries)):
        raise ValueError('invalid model catalog entries')
    for model in config['models']:
        entry = next((m for m in entries if m.get('slug') == model['id']), None)
        if entry is None or model['reasoning_effort'] not in {
                level.get('effort') for level in entry.get('supported_reasoning_levels', [])}:
            raise ValueError('model catalog does not support requested model/effort')
    return path


def dataset(config, root=None):
    if root is None and DATASET_RECEIPT is None:
        select_dataset(config)
    root = DATASET_ROOT if root is None else root
    rows = [json.loads(line) for line in (root / 'metadata/problems.jsonl').read_text().splitlines()]
    by_id = {row['id']: row for row in rows}
    if len(by_id) != len(rows):
        raise ValueError('duplicate dataset problem IDs')
    if DATASET_RECEIPT is not None:
        published = json.loads((root / 'snapshots/release.json').read_text())
        frozen = {r['id']: r for r in published['problems']}
        if set(frozen) != set(by_id) or any(
                by_id[pid]['path'] != item['path'] or
                by_id[pid]['targets'] != item['targets']
                for pid, item in frozen.items()):
            raise ValueError('metadata inventory conflicts with frozen release')
    ids = sorted(by_id) if config['problems'] == 'all' else config['problems']
    if len(ids) != len(set(ids)):
        raise ValueError('duplicate problem IDs')
    selected = []
    for pid in ids:
        if pid not in by_id:
            raise ValueError('unknown problem: ' + pid)
        row = dict(by_id[pid])
        if DATASET_RECEIPT is not None:
            frozen_hash = published['files'][row['path']]
            if row.get('statement_sha256', frozen_hash) != frozen_hash:
                raise ValueError('metadata conflicts with release: ' + pid)
            row['statement_sha256'] = frozen_hash
        path = (root / row['path']).resolve()
        if root.resolve() not in path.parents or not row['path'].startswith('Bench/'):
            raise ValueError('invalid statement path: ' + pid)
        if digest(path) != row['statement_sha256']:
            raise ValueError('stale statement hash: ' + pid + '; regenerate the manifest')
        _, count = instrument(path.read_text(encoding='utf-8'))
        selected.append(dict(row, holes=count))
    return selected


def plan(config, rows):
    return [{'model': model, 'problem': row['id'], 'repetition': repeat,
             'job': '%03d-%s-r%d' % (index, row['id'], repeat)}
            for index, model in enumerate(config['models'], 1)
            for row in rows for repeat in range(1, config['repetitions'] + 1)]


def screening(config, rows, root=ROOT):
    """Freeze excluded tasks as assumptions, never as observed timeouts."""
    if 'screening' not in config:
        return None
    policy = config['screening']
    path = (root / policy['manifest']).resolve()
    if root.resolve() not in path.parents or digest(path) != policy['sha256']:
        raise ValueError('screening manifest path/hash mismatch')
    split = json.loads(path.read_text())
    if split['untested_policy'] != 'assumed_unsolved':
        raise ValueError('unsupported untested-task policy')
    by_id = {r['id']: r for r in split['problems']}
    inventory = {r['id']: r for r in map(json.loads,
        (root / 'metadata/problems.jsonl').read_text().splitlines())}
    if len(by_id) != len(split['problems']) or set(by_id) != set(inventory):
        raise ValueError('screening population differs from the benchmark inventory')
    for pid, item in by_id.items():
        original = inventory[pid]
        if item['statement_sha256'] != original['statement_sha256'] or digest(
                root / original['path']) != item['statement_sha256']:
            raise ValueError('stale screening statement: ' + pid)
    groups = policy['test_groups']
    available_groups = {r['group'] for r in by_id.values()}
    if len(set(groups)) != len(groups) or not set(groups) <= available_groups:
        raise ValueError('unknown or repeated screening group')
    required = {pid for pid, item in by_id.items() if item['group'] in groups}
    if required != {r['id'] for r in rows}:
        raise ValueError('problems must match the frozen screening groups; remove screening for a custom subset')
    return {'manifest': policy['manifest'], 'sha256': policy['sha256'],
            'selection_window_seconds': split['selection_window_seconds'],
            'population_size': len(by_id), 'test_groups': groups,
            'untested_policy': 'assumed_unsolved',
            'empirically_calibrated': split['empirically_calibrated'],
            'skipped_problems': [item for pid, item in by_id.items() if pid not in required]}


def toml_value(value):
    if value is None or isinstance(value, dict):
        raise ValueError('Codex overrides must be TOML scalar values or arrays')
    return json.dumps(value, ensure_ascii=False)


def codex_command(config, model, session=None):
    args = ['/opt/codex/codex', '--no-daemon', '-a', 'never', '-C', '/work', 'exec']
    if session:
        args += ['resume', session]
    args += ['--json', '--skip-git-repo-check', '--ignore-user-config', '--ignore-rules',
             '--model', model['id']]
    settings = dict(config['codex_config'])
    if 'model_catalog' in config:
        settings['model_catalog_json'] = '/home/solver/.codex/models.json'
    settings.update({'model_reasoning_effort': model['reasoning_effort'],
                     'sandbox_mode': 'workspace-write',
                     'sandbox_workspace_write.network_access': False,
                     'web_search': 'disabled', 'project_doc_max_bytes': 0,
                     'skills.bundled.enabled': False, 'skills.include_instructions': False,
                     'shell_environment_policy.inherit': 'none',
                     'shell_environment_policy.set.PATH': '/opt/lean/bin:/opt/codex:/usr/local/bin:/usr/bin:/bin',
                     'shell_environment_policy.set.HOME': '/home/solver',
                     'shell_environment_policy.set.LEAN_PATH': '/work',
                     'shell_environment_policy.set.LEAN_NUM_THREADS': str(config['cpu_cores']),
                     'features.multi_agent': False, 'features.memories': False,
                     'features.apps': False, 'features.plugins': False,
                     'features.browser_use': False, 'features.computer_use': False,
                     'features.hooks': False, 'features.shell_snapshot': False})
    for key, value in sorted(settings.items()):
        args += ['-c', key + '=' + toml_value(value)]
    return args + ['-']


def parse_events(log):
    """Return unrecovered failures; keep all diagnostics in the original log."""
    session, usage, failures = None, {}, []
    completed = False
    for line in Path(log).read_text(encoding='utf-8', errors='replace').splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if not isinstance(event, dict):
            continue
        if event.get('type') == 'thread.started':
            session = event.get('thread_id')
        if event.get('type') == 'turn.started':
            completed = False
        if event.get('type') == 'turn.completed':
            completed = True
            # Codex emits error events while reconnecting. A completed turn
            # recovers those warnings, but never overrides an explicit failure.
            failures = [e for e in failures if e.get('type') == 'turn.failed']
            for key, count in event.get('usage', {}).items():
                if type(count) is int:
                    usage[key] = usage.get(key, 0) + count
        if event.get('type') in {'error', 'turn.failed'}:
            failures.append(event)
        if event.get('type') == 'turn.failed':
            completed = False
    if not completed and not failures:
        failures.append({'type': 'error', 'message': 'Codex stream ended without turn.completed'})
    return session, usage, failures


def copy_harness(destination):
    destination = Path(destination)
    destination.mkdir(parents=True)
    for name in ('limits.py', 'Harness.lean', 'Audit.lean', 'check.py'):
        shutil.copyfile(SOURCE / name, destination / name)
    return destination


def prepare_base(runtime, directory, harness, timeout=14400, source_root=None,
                 common_modules=None):
    source_root = DATASET_ROOT if source_root is None else source_root
    base = make_workspace(source_root, directory)
    shutil.copytree(source_root / 'Common', base / 'Common')
    shutil.copyfile(source_root / 'Common.lean', base / 'Common.lean')
    # The reference-proof Lake libraries never enter the solver environment.
    (base / 'lakefile.toml').write_text('''name = "LeanNTBench"
version = "0.1.0"
defaultTargets = ["Common"]
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.29.1"
[[lean_lib]]
name = "Common"
''')
    home = base.parent / '_prepare_home'
    home.mkdir()
    (base / '.lake/build/lib/lean').mkdir(parents=True)
    commands = []
    if common_modules is None or common_modules:
        commands.append(('common', ['lake', 'build'] + (common_modules or ['Common'])))
    commands.append(('harness', ['lake', 'env', 'lean', '--root=/harness',
                                 '-o', '.lake/build/lib/lean/Harness.olean',
                                 '/harness/Harness.lean']))
    for name, command in commands:
        result = execute(runtime.command(base, harness, home, command), base,
                         base.parent / ('prepare-' + name + '.log'), timeout)
        if result['returncode'] or result['timed_out']:
            log = base.parent / ('prepare-' + name + '.log')
            if result['timed_out']:
                raise ValueError('environment preparation timed out after %ds; '
                    'increase preparation_timeout_seconds (separate from task budgets); see %s' % (
                        timeout, log))
            raise ValueError('environment preparation failed; see ' + str(log) + '\n' +
                             log.read_text(errors='replace')[-4000:])
    return base


def prepare_task(runtime, base, directory, row, timeout, source_root=None):
    source_root = DATASET_ROOT if source_root is None else source_root
    harness = copy_harness(directory)
    source = (source_root / row['path']).read_text(encoding='utf-8')
    instrumented, count = instrument(source)
    (harness / 'Main.template.lean').write_text(instrumented, encoding='utf-8')
    (harness / 'Task.lean').write_text(source, encoding='utf-8')
    save(harness / 'problem.json', {k: row[k] for k in ('id', 'path', 'holes', 'statement_sha256')})
    workspace = make_workspace(base, harness / '_baseline')
    home = harness / '_home'
    home.mkdir()
    (workspace / 'Main.lean').write_text('import Harness\n' + source, encoding='utf-8')
    result = execute(runtime.command(workspace, harness, home,
        ['lake', 'env', 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
         '-o', 'Main.olean', 'Main.lean'], common=base),
        workspace, harness / 'baseline.log', timeout)
    if result['returncode'] or result['timed_out']:
        raise ValueError('trusted statement failed to compile: ' + row['id'] + '\n' +
                         (harness / 'baseline.log').read_text(errors='replace')[-4000:])
    (harness / 'expected').mkdir()
    for path in workspace.glob('Main.olean*'):
        shutil.copyfile(path, harness / 'expected' / path.name)
    # No development files or original Git history are exported.
    shutil.rmtree(workspace)
    shutil.rmtree(home)
    return harness, count


def install_auth(home, config):
    catalog = catalog_path(config)
    if catalog is not None:
        target = Path(home) / '.codex/models.json'
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(catalog, target)
    credentials = {name: os.environ[name] for name in config['credential_env'] if os.environ.get(name)}
    if config.get('credential_pool'):
        # The pool supplies its key immediately before each model process.
        return credentials
    source = Path(os.environ.get('CODEX_HOME', str(Path.home() / '.codex'))) / 'auth.json'
    target = Path(home) / '.codex/auth.json'
    if source.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        target.chmod(0o600)
    elif not credentials:
        raise ValueError('no Codex login or configured credential environment variable found')
    return credentials


def probe_models(runtime, config, directory, harness, timeout=90, credential_pool=None):
    """Require a real model response before preparing tasks or starting budgets."""
    directory = Path(directory)
    directory.mkdir()
    results = []
    for index, model in enumerate(config['models'], 1):
        trial = directory / ('%03d' % index)
        trial.mkdir()
        work, home = trial / 'work', trial / '_home'
        work.mkdir()
        home.mkdir()
        log = trial / 'events.jsonl'
        print('Checking model API: %s (up to %ds, outside task budgets)…' % (
            model['label'], timeout), flush=True)
        try:
            credentials = install_auth(home, config)
            attempts, total_usage = [], {}
            for attempt in range(credential_pool.size if credential_pool else 1):
                if attempt:
                    log = trial / ('events-%03d.jsonl' % (attempt + 1))
                key_index = None
                if credential_pool:
                    key_index, selected = credential_pool.acquire()
                    credentials.update(selected)
                challenge = os.urandom(16).hex().encode() + b'\n'
                (work / 'probe-input.txt').write_bytes(challenge)
                answer = work / 'probe-output.txt'
                if answer.exists() or answer.is_symlink():
                    answer.unlink()
                run = execute(runtime.command(work, harness, home,
                    codex_command(config, model), network=True, credentials=credentials),
                    work, log, timeout,
                    'This is a connectivity check, not a benchmark problem. '
                    'Use a shell tool to run cat probe-input.txt > probe-output.txt in /work. '
                    'After the command succeeds, reply with exactly NTBENCH_API_OK.')
                events = []
                for line in log.read_text(encoding='utf-8', errors='replace').splitlines():
                    try:
                        event = json.loads(line)
                    except ValueError:
                        continue
                    if isinstance(event, dict):
                        events.append(event)
                completed = any(e.get('type') == 'turn.completed' for e in events)
                acknowledged = any(e.get('type') == 'item.completed' and
                    e.get('item', {}).get('type') == 'agent_message' and
                    e['item'].get('text', '').strip() == 'NTBENCH_API_OK' for e in events)
                _, usage, errors = parse_events(log)
                tool_roundtrip = (not answer.is_symlink() and answer.is_file() and
                                  answer.stat().st_size == len(challenge) and
                                  answer.read_bytes() == challenge)
                passed = (tool_roundtrip and not run['timed_out'] and run['returncode'] == 0 and
                          completed and acknowledged and not errors)
                for name, count in usage.items():
                    total_usage[name] = total_usage.get(name, 0) + count
                attempts.append(dict(run, key=None if key_index is None else
                                     'key-%d' % (key_index + 1), passed=passed))
                result = {'model': model, 'passed': passed, 'usage': total_usage,
                          'elapsed_seconds': sum(a['seconds'] for a in attempts),
                          'timed_out': run['timed_out'], 'returncode': run['returncode'],
                          'tool_roundtrip': tool_roundtrip, 'credential_attempts': attempts}
                save(trial / 'result.json', result)
                if (not passed and credential_pool and not run['timed_out'] and
                        credential_pool.quota_failure(key_index, errors, config, model,
                            trial / ('quota-check-%03d.json' % (attempt + 1)))):
                    credential_pool.retire(key_index, '_api_probe/' + model['label'])
                    if not credential_pool.exhausted():
                        continue
                break
            if not passed:
                raise ValueError('model API check failed for %s; no benchmark tasks started. '
                    'Check the provider URL, credentials and model access; see %s' % (
                        model['label'], log))
            results.append(result)
            print('Model API ready: ' + model['label'], flush=True)
        finally:
            shutil.rmtree(home)
    return results


def episode(runtime, base, harness, config, item, directory, cpus, credential_pool=None,
            resume_source=None):
    directory = Path(directory)
    directory.mkdir()
    directory.chmod(0o700)
    home = directory / '_home'
    home.mkdir()
    workspace = make_workspace(base, directory / 'work')
    proofs = workspace / 'Proofs'
    proofs.mkdir()
    problem = json.loads((harness / 'problem.json').read_text())
    for index in range(1, problem['holes'] + 1):
        (proofs / (str(index) + '.lean')).write_text('by\n  sorry\n')
    shutil.copyfile(harness / 'Task.lean', workspace / 'Task.lean')
    shutil.copyfile(harness / 'Main.template.lean', workspace / 'Main.lean')
    result = dict(item, problem=problem['id'], status='agent_error', passed=False,
                  turns=0, usage={}, budget_seconds=config['time_limit_seconds'],
                  first_verified_submission_seconds=None, checkpoints=[])
    started = None
    segment_started = None
    try:
        previous_elapsed, resume_note = 0, ''
        if resume_source is not None:
            previous_elapsed, resume_note = restore_episode(resume_source, workspace,
                                                             directory, problem['holes'])
            result['resume_from'] = str(resume_source)
            result['previous_elapsed_seconds'] = previous_elapsed
        credentials = install_auth(home, config)
        session, key_index = None, None
        segment_started = time.monotonic()
        started = segment_started - previous_elapsed
        deadline = started + config['time_limit_seconds']
        prompt = PROMPT.format(problem_id=item['problem'], holes=problem['holes'],
                               seconds=max(0, int(deadline - time.monotonic())))
        if resume_note:
            prompt += '\n' + resume_note
        while not STOP.is_set():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                result['status'] = 'timeout'
                break
            if credential_pool:
                key_index, selected = credential_pool.acquire(key_index)
                credentials.update(selected)
            turn = result['turns'] + 1
            log = directory / ('turn-%03d.jsonl' % turn)
            save(directory / ('turn-%03d.json' % turn), {'prompt': prompt,
                 'remaining_seconds': remaining, 'session': session})
            if credential_pool:
                result.setdefault('credential_attempts', []).append(
                    {'turn': turn, 'key': 'key-%d' % (key_index + 1),
                     'started_seconds': time.monotonic() - started})
            run = execute(runtime.command(workspace, harness, home,
                codex_command(config, item['model'], session), common=base, network=True,
                credentials=credentials, cpus=cpus), workspace, log, remaining, prompt)
            result['turns'] = turn
            new_session, usage, errors = parse_events(log)
            session = session or new_session
            for key, count in usage.items():
                result['usage'][key] = result['usage'].get(key, 0) + count
            result['session_id'] = session
            frozen = time.monotonic() - started
            submitted = min(frozen, config['time_limit_seconds'])
            checkpoint = {'turn': turn, 'submitted_seconds': submitted,
                          'freeze_seconds': frozen,
                          'deadline_stop': run['timed_out']}
            submission = directory / ('submission-%03d' % turn)
            try:
                checkpoint['proof_hashes'] = snapshot(proofs, submission, problem['holes'])
                verdict = grade(runtime, base, harness, submission,
                                directory / ('grade-%03d' % turn),
                                config['verification_timeout_seconds'], cpus)
            except (ValueError, OSError, UnicodeError) as error:
                verdict = {'passed': False, 'status': 'invalid_submission', 'detail': str(error)}
            checkpoint['verdict'] = verdict
            result['checkpoints'].append(checkpoint)
            save(directory / 'result.json', result)
            if verdict['passed']:
                result.update(passed=True, status='passed',
                    first_verified_submission_seconds=submitted)
                break
            if run['timed_out'] or time.monotonic() >= deadline:
                result['status'] = 'timeout'
                break
            switching = bool(credential_pool and credential_pool.quota_failure(
                key_index, errors, config, item['model'],
                directory / ('quota-check-%03d.json' % turn),
                timeout=min(10, max(0, deadline - time.monotonic()))))
            if time.monotonic() >= deadline:
                result['status'] = 'timeout'
                break
            if switching:
                credential_pool.retire(key_index, item['job'])
                result.setdefault('credential_switches', []).append(
                    {'turn': turn, 'from_key': 'key-%d' % (key_index + 1),
                     'elapsed_seconds': time.monotonic() - started})
                if credential_pool.exhausted():
                    result['status'] = 'credentials_exhausted'
                    break
            if not switching and (run['returncode'] != 0 or errors or not session):
                result.update(status='agent_error', agent_returncode=run['returncode'])
                break
            result['status'] = 'running'
            print('  %s %s turn %d: %s; %.0fs remaining' % (
                item['model']['label'], item['problem'], turn, verdict['status'],
                max(0, deadline - time.monotonic())), flush=True)
            detail = ''
            grade_dir = directory / ('grade-%03d' % turn)
            for name in ('compile.log', 'audit.log'):
                if (grade_dir / name).exists():
                    detail += (grade_dir / name).read_text(errors='replace')[-6000:] + '\n'
            prompt = ('The independent verifier has not accepted the current submission. '
                      'Continue in this same session. Remaining wall-clock budget: %.0f seconds. '
                      'Do not ask the user for help. Verifier status: %s.\n%s' % (
                          max(0, deadline - time.monotonic()), verdict['status'], detail))
            if switching and not session:
                prompt = PROMPT.format(problem_id=item['problem'], holes=problem['holes'],
                    seconds=max(0, int(deadline - time.monotonic()))) + '\n' + prompt
        if STOP.is_set():
            result['status'] = 'interrupted'
    except CredentialsExhausted:
        result['status'] = 'credentials_exhausted'
    except InterruptedError:
        result['status'] = 'interrupted'
    except Exception as error:
        result.update(status='infrastructure_error', detail=str(error))
    finally:
        result['elapsed_seconds'] = 0 if started is None else time.monotonic() - started
        if resume_source is not None:
            result['segment_elapsed_seconds'] = (0 if segment_started is None else
                                                  time.monotonic() - segment_started)
        # Do not leave account credentials in the experiment artifacts.
        shutil.rmtree(home)
        save(directory / 'result.json', result)
    return result


def report(directory):
    directory = Path(directory)
    experiment = json.loads((directory / 'experiment.json').read_text())
    jobs = experiment['jobs']
    results = []
    for job in jobs:
        path = directory / job['job'] / 'result.json'
        row = json.loads(path.read_text()) if path.exists() else dict(
            job, status='not_started', passed=False, usage={})
        row['result_origin'] = 'execution_record' if path.exists() else 'not_started'
        results.append(row)
    screen = experiment.get('screening')
    if screen:
        for model in experiment['config']['models']:
            for problem in screen['skipped_problems']:
                for repeat in range(1, experiment['config']['repetitions'] + 1):
                    results.append({'model': model, 'problem': problem['id'],
                        'repetition': repeat, 'status': 'assumed_unsolved', 'passed': False,
                        'usage': {}, 'result_origin': 'screening_assumption',
                        'screening_group': problem['group'],
                        'selection_window_seconds': screen['selection_window_seconds'],
                        'budget_seconds': experiment['config']['time_limit_seconds']})
    summaries = []
    time_points = sorted({900, 1800, 3600, 7200,
                          experiment['config']['time_limit_seconds']})
    for model in experiment['config']['models']:
        selected = [r for r in results if r['model']['label'] == model['label']]
        solved = sum(r.get('passed', False) for r in selected)
        states = {s: sum(r['status'] == s for r in selected)
                  for s in sorted({r['status'] for r in selected})}
        assumed = sum(r['result_origin'] == 'screening_assumption' for r in selected)
        planned = len(selected) - assumed
        summaries.append({'model': model['label'], 'planned_runs': planned,
            'assumed_unsolved_runs': assumed, 'scoring_runs': len(selected),
            'passed': solved, 'success_rate': solved / len(selected),
            'tested_subset_success_rate': solved / planned, 'statuses': states,
            'submitted_by_seconds': {str(t): sum(r.get('passed', False) and
                r['first_verified_submission_seconds'] <= t for r in selected)
                for t in time_points},
            'usage': {key: sum(r.get('usage', {}).get(key, 0) for r in selected)
                      for key in sorted({k for r in selected for k in r.get('usage', {})})}})
    summary = {'models': summaries, 'results': results,
               'rate_denominator': ('all benchmark problems × repetitions, including statically assumed unsolved tasks'
                   if screen else 'all planned independent runs; inspect errors/not_started'),
               'score_includes_unmeasured_assumptions': bool(screen),
               'time_definition': 'wall-clock time to a frozen submission later independently verified'}
    save(directory / 'summary.json', summary)
    with (directory / 'results.csv').open('w', newline='', encoding='utf-8') as handle:
        writer = csv.writer(handle)
        writer.writerow(['model', 'problem', 'repetition', 'status',
                         'result_origin', 'screening_group',
                         'first_verified_submission_seconds', 'elapsed_seconds'])
        for row in results:
            writer.writerow([row['model']['label'], row['problem'], row['repetition'],
                             row['status'], row['result_origin'], row.get('screening_group'),
                             row.get('first_verified_submission_seconds'),
                             row.get('elapsed_seconds')])
    lines = ['# Evaluation results', '',
             '| Model | Passed / scored | Planned trials | Assumed unsolved | Rate | Statuses |',
             '|---|---:|---:|---:|---:|---|']
    for row in summaries:
        lines.append('| %s | %d / %d | %d | %d | %.1f%% | %s |' % (
            row['model'], row['passed'], row['scoring_runs'], row['planned_runs'],
            row['assumed_unsolved_runs'], row['success_rate'] * 100,
            ', '.join('%s=%d' % pair for pair in row['statuses'].items())))
    if screen:
        lines += ['', 'The full-set rate counts untested, statically screened tasks as unsolved.',
                  'assumed_unsolved is an assumption, not an observed timeout or model failure.',
                  'This conservative score is a lower bound; tested_subset_success_rate is also saved.']
    lines += ['', 'Each run is one timed Codex episode, including compiler feedback and continuations.',
              'Time checkpoints use frozen submissions, not estimates of when a proof was first written.',
              'Infrastructure errors and unfinished runs remain visible in the denominator.', '']
    (directory / 'summary.md').write_text('\n'.join(lines), encoding='utf-8')
    return summary


def dispatch(jobs, parallel, perform, should_stop=None):
    """Keep each CPU slot busy by taking its next job from a shared queue."""
    pending = Queue()
    for job in jobs:
        pending.put(job)

    def worker(index):
        while not STOP.is_set() and not (should_stop and should_stop()):
            try:
                item = pending.get_nowait()
            except Empty:
                return
            perform(index, item)

    with ThreadPoolExecutor(max_workers=parallel) as pool:
        futures = [pool.submit(worker, index) for index in range(parallel)]
        try:
            for future in as_completed(futures):
                future.result()
        except BaseException:
            cancel_all()
            raise


def run(config, rows):
    if DATASET_RECEIPT is None:
        select_dataset(config)
    STOP.clear()
    screen = screening(config, rows)
    jobs = plan(config, rows)
    previous_episodes = resume_sources(config, jobs, ROOT, dataset_root=DATASET_ROOT)
    available = sorted(os.sched_getaffinity(0))
    if config['parallel'] * config['cpu_cores'] > len(available):
        raise ValueError('parallel * cpu_cores exceeds available CPU cores')
    runtime = Runtime(ROOT, config['codex_binary'], available[:config['cpu_cores']], config['memory_gb'])
    codex_version = subprocess.check_output([str(runtime.codex), '--version'], text=True).strip()
    if codex_version != 'codex-cli ' + config['codex_version']:
        raise ValueError('Codex version mismatch: ' + codex_version +
                         '; explicitly update codex_version after checking compatibility')
    output = Path(config['output'])
    if not output.is_absolute():
        output = ROOT / output
    timestamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
    output = output / timestamp
    output.mkdir(parents=True)
    output.chmod(0o700)
    print('Experiment: ' + str(output), flush=True)
    evidence = {str(p.relative_to(ROOT)): digest(p) for p in
                sorted(SOURCE.glob('*.py')) + sorted(SOURCE.glob('*.lean'))}
    dataset_evidence = {str(p.relative_to(DATASET_ROOT)): digest(p) for p in
                [DATASET_ROOT / 'metadata/problems.jsonl',
                 DATASET_ROOT / 'lake-manifest.json', DATASET_ROOT / 'lean-toolchain', DATASET_ROOT / 'Common.lean'] +
                sorted((DATASET_ROOT / 'Common').rglob('*.lean')) +
                ([DATASET_ROOT / 'metadata/environment.json'] if
                 (DATASET_ROOT / 'metadata/environment.json').is_file() else []) +
                ([DATASET_ROOT / 'snapshots/release.json'] if DATASET_RECEIPT else [])}
    evidence.update(dataset_evidence)
    catalog = catalog_path(config)
    if catalog is not None:
        evidence[str(catalog.relative_to(ROOT))] = digest(catalog)
        shutil.copyfile(catalog, output / 'model-catalog.json')
    experiment = {'schema_version': 1, 'config': config, 'jobs': jobs,
         'screening': screen, 'dataset_receipt': DATASET_RECEIPT,
         'dataset_source_hashes': dataset_evidence,
         'codex_version': codex_version, 'source_hashes': evidence,
         'codex_binary_sha256': digest(runtime.codex),
         'lean_version': subprocess.check_output([str(runtime.lean / 'bin/lean'), '--version'],
                                                  text=True).strip(),
         'bubblewrap_version': subprocess.check_output([str(runtime.bwrap), '--version'],
                                                        text=True).strip(),
         'codex_initial_commands': [codex_command(config, model) for model in config['models']],
         'repository_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'],
                                                      cwd=str(ROOT), text=True).strip(),
         'prompt': PROMPT, 'cpu_sets': [available[i * config['cpu_cores']:(i + 1) * config['cpu_cores']]
                                      for i in range(config['parallel'])],
         'memory_limit_scope': 'per-process address space, inherited; not aggregate cgroup RAM',
         'scheduling_policy': 'shared queue; idle CPU slots take the next pending job',
         'network_policy': 'API process online; Codex shell sandbox offline; web/apps/subagents disabled'}
    save(output / 'experiment.json', experiment)
    try:
        credential_pool = (CredentialPool(config['credential_pool'], output / 'credential-state.json')
                           if 'credential_pool' in config else None)
        generic = copy_harness(output / '_harness')
        runtime.probe(output / '_probe', generic)
        experiment['api_checks'] = probe_models(runtime, config, output / '_api_probe', generic,
                                               credential_pool=credential_pool)
        save(output / 'experiment.json', experiment)
        print('Preparing Common and trusted statement templates (outside task budgets; '
              'up to %ds per environment build step)…' % config['preparation_timeout_seconds'], flush=True)
        common_modules = sorted({module for row in rows for module in re.findall(
            r'^import (Common(?:\.[\w]+)*)\s*$',
            (DATASET_ROOT / row['path']).read_text(encoding='utf-8'), re.M)})
        base = prepare_base(runtime, output / '_environment', generic,
                            timeout=config['preparation_timeout_seconds'],
                            common_modules=common_modules)
        tasks = {}
        for index, row in enumerate(rows, 1):
            print('Preparing trusted statement %d/%d: %s' % (
                index, len(rows), row['id']), flush=True)
            tasks[row['id']], _ = prepare_task(runtime, base, output / '_tasks' / row['id'],
                                              row, config['verification_timeout_seconds'])
        def perform(index, item):
            if credential_pool and credential_pool.exhausted():
                return
            cpus = available[index * config['cpu_cores']:(index + 1) * config['cpu_cores']]
            print('Starting %s · %s · repetition %d' % (
                item['model']['label'], item['problem'], item['repetition']), flush=True)
            result = episode(runtime, base, tasks[item['problem']], config, item,
                             output / item['job'], cpus, credential_pool=credential_pool,
                             resume_source=previous_episodes.get(item['job']))
            print('%s · %s · %s · %.1fs' % (item['model']['label'], item['problem'],
                                           result['status'], result['elapsed_seconds']), flush=True)

        dispatch(jobs, config['parallel'], perform,
                 should_stop=credential_pool.exhausted if credential_pool else None)
        if credential_pool and credential_pool.exhausted():
            raise CredentialsExhausted('all keys exhausted; pending tasks were not started; '
                                       'see credential-state.json and summary.md')
    finally:
        report(output)
        print('Results: ' + str(output / 'summary.md'), flush=True)
    return output
