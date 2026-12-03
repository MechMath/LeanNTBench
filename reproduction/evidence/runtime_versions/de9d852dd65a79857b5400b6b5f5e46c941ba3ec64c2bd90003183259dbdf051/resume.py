"""Restore an interrupted episode's files and charge its already-used budget."""
import json
import math
from pathlib import Path
import shutil
import stat

from evaluation.grader import digest


def sources(config, jobs, root):
    if not config.get('resume_from'):
        return {}
    validated = {}

    def validate(source):
        if source in validated:
            return validated[source]
        if root.resolve() not in source.parents:
            raise ValueError('resume_from must be an experiment inside the repository')
        experiment = json.loads((source / 'experiment.json').read_text())
        previous = experiment['config']
        for name in ['models', 'time_limit_seconds', 'cpu_cores', 'memory_gb',
                     'verification_timeout_seconds', 'codex_version', 'codex_config', 'model_catalog']:
            if previous.get(name) != config.get(name):
                raise ValueError('resume configuration mismatch: ' + name)
        for name, sha in experiment.get('source_hashes', {}).items():
            if name.startswith('Common/') or name in ['Common.lean', 'metadata/problems.jsonl',
                    'metadata/environment.json', 'lake-manifest.json', 'lean-toolchain']:
                if digest(root / name) != sha:
                    raise ValueError('resume environment or statement inventory changed: ' + name)
        validated[source] = (previous, {j['job']: j for j in experiment['jobs']})
        return validated[source]

    result = {}
    for item in jobs:
        source = Path(config['resume_from']).resolve()
        visited = set()
        while True:
            if source in visited:
                raise ValueError('cycle in resume_from experiment history')
            visited.add(source)
            previous, prior_jobs = validate(source)
            if prior_jobs.get(item['job']) != item:
                raise ValueError('resume job/model mismatch: ' + item['job'])
            directory = source / item['job']
            if (directory / 'result.json').is_file():
                break
            if not previous.get('resume_from'):
                raise ValueError('no saved episode in resume history: ' + item['job'])
            source = Path(previous['resume_from']).resolve()
        record = json.loads((directory / 'result.json').read_text())
        elapsed = record.get('elapsed_seconds')
        if (record.get('status') not in ['agent_error', 'credentials_exhausted', 'interrupted'] or
                not isinstance(elapsed, (int, float)) or not math.isfinite(elapsed) or elapsed < 0):
            raise ValueError('resume requires a finished interrupted/error episode: ' + item['job'])
        result[item['job']] = directory
    return result


def restore(source, workspace, directory, holes):
    source, workspace, directory = Path(source), Path(workspace), Path(directory)
    record = json.loads((source / 'result.json').read_text())
    manifest = {'source_result': str(source / 'result.json'),
                'source_result_sha256': digest(source / 'result.json'),
                'previous_elapsed_seconds': record['elapsed_seconds'],
                'conversation_restored': False, 'copied_files': {},
                'context': 'Fresh conversation; preserved proof/scratch files and verifier feedback.'}
    # Restore only ordinary solver files. Never import old config, compiled
    # artifacts, tools, dependencies, symlinks, or modified authoritative files.
    suffixes = {'.lean', '.md', '.txt', '.py', '.sh', '.json', '.csv', '.toml', '.log'}
    protected = {'Common', 'Main.lean', 'Task.lean', 'lakefile.toml',
                 'lake-manifest.json', 'lean-toolchain', 'Common.lean'}
    total = 0
    old = source / 'work'

    def copy_files(folder, relative=Path()):
        nonlocal total
        for path in sorted(folder.iterdir()):
            rel = relative / path.name
            if (path.name.startswith('.') or (not relative.parts and path.name in protected) or
                    path.is_symlink()):
                continue
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                copy_files(path, rel)
            elif stat.S_ISREG(mode) and path.suffix in suffixes:
                if path.stat().st_size > 2 * 1024 ** 2:
                    continue
                total += path.stat().st_size
                if total > 64 * 1024 ** 2:
                    raise ValueError('resume scratch files exceed 64 MiB')
                target = workspace / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
                manifest['copied_files'][str(rel)] = digest(target)

    copy_files(old)
    for index in range(1, holes + 1):
        if 'Proofs/%d.lean' % index not in manifest['copied_files']:
            raise ValueError('missing regular saved proof while resuming')
    detail = ''
    checkpoints = record.get('checkpoints', [])
    if checkpoints:
        last = checkpoints[-1]
        detail += 'Last independent verifier status: ' + json.dumps(last.get('verdict', {})) + '\n'
        folder = source / ('grade-%03d' % last['turn'])
        for name in ['compile.log', 'audit.log']:
            if (folder / name).is_file():
                detail += (folder / name).read_text(errors='replace')[-6000:] + '\n'
    note = ('This task was interrupted by an API failure. Existing Proofs/*.lean and '
            'scratch files have been restored; inspect and continue them. Do not restart '
            'already completed work. The old conversation is unavailable. '
            'Previously used wall-clock budget: %.1f seconds.\n%s' % (
                record['elapsed_seconds'], detail))
    (directory / 'resume.json').write_text(json.dumps(manifest, indent=2) + '\n')
    return record['elapsed_seconds'], note
