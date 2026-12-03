#!/usr/bin/env python3
"""Grade proof terms in a pinned, offline Docker image built from the release."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import time
import uuid
import leanparse
import release

ALLOWED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


def proof_term(value):
    if not isinstance(value, str) or not value.strip():
        raise ValueError('each proof must be a nonempty Lean term (typically by ...)')
    if any(token in value for token in ('--', '/-', '-/')):
        raise ValueError('comments are not supported in submitted proof terms')
    clean = leanparse.strip_comments_and_strings(value)
    if leanparse.SORRY_RE.search(clean) or leanparse.has_forbidden_decls(clean):
        raise ValueError('proof contains a hole or forbidden declaration/tactic')
    # Proof submission deliberately excludes user elaborator programs. The
    # compiler/tactic implementation remains part of the trusted image.
    if re.search(r"\b(?:run_tac|run_elab|elab|macro|initialize|unsafe|axiom|opaque|attribute|Lean|IO|System)\b", clean):
        raise ValueError('user metaprograms and environment mutation are not supported')
    stack = []
    for char in clean:
        if char in '([{':
            stack.append(char)
        elif char in ')]}':
            if not stack or stack.pop() != {')': '(', ']': '[', '}': '{'}[char]:
                raise ValueError('unbalanced proof delimiters')
    if stack:
        raise ValueError('unbalanced proof delimiters')
    return '(' + value + '\n)'


def assemble(source, proofs):
    clean = leanparse.strip_comments_and_strings(source)
    holes = list(leanparse.SORRY_RE.finditer(clean))
    if not isinstance(proofs, list) or len(proofs) != len(holes):
        raise ValueError(f'expected exactly {len(holes)} proof terms')
    result = source
    for hole, proof in reversed(list(zip(holes, proofs))):
        start = hole.start()
        # Turn `:= by sorry` into `:= (by ...)`; term-position holes need no prefix removal.
        by = re.search(r'\bby\s*$', clean[:start])
        if by:
            start = by.start()
        result = result[:start] + proof_term(proof) + result[hole.end():]
    return result


def instrument(source):
    decls = [d for d in leanparse.declarations(source) if d['sorry']]
    for decl in reversed(decls):
        source = source[:decl['start']] + '@[leanNTBenchTarget]\n' + source[decl['start']:]
    imports = list(re.finditer(r'^import\s+.*$', source, re.M))
    cut = imports[-1].end()
    registration = '\nimport BenchmarkTarget\n'
    return source[:cut] + registration + source[cut:], len(decls)


def audit(namespace, expected_targets=None):
    # Check every declaration in the problem namespace, including anonymous
    # instances and generated auxiliaries, rather than guessing their Lean names.
    target_check = '' if expected_targets is None else f'''
  let mut targets := 0
  for (name, _) in (← Lean.getEnv).constants.toList do
    if leanNTBenchTarget.hasTag (← Lean.getEnv) name then
      targets := targets + 1
      unless problemPrefix.isPrefixOf name do
        throwError "target outside the frozen namespace"
  if targets != {expected_targets} then
    throwError "missing benchmark targets"
'''
    return f'''
run_cmd do
  let problemPrefix := Lean.Name.mkSimple "{namespace}"
  let mut checked := 0
  for (name, _) in (← Lean.getEnv).constants.toList do
    if problemPrefix.isPrefixOf name then
      checked := checked + 1
      for ax in (← Lean.collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "disallowed axiom in {{name}}: {{ax}}"
  if checked == 0 then
    throwError "no problem declarations checked"
{target_check}'''


def docker_command(image, directory, name, seconds, memory, cpus):
    if not re.fullmatch(r'(?:[^\s]+@)?sha256:[0-9a-f]{64}', image):
        raise ValueError('image must be pinned by sha256 digest')
    return ['docker', 'run', '--rm', '--pull=never', '--name', name,
            '--network=none', '--read-only', '--cap-drop=ALL',
            '--security-opt=no-new-privileges', '--user=65534:65534',
            '--pids-limit=128', f'--memory={memory}m', f'--memory-swap={memory}m',
            f'--cpus={cpus}', '--tmpfs=/tmp:rw,nosuid,nodev,size=64m',
            '--mount', f'type=bind,src={directory},dst=/submission,readonly',
            '--workdir=/benchmark', '--entrypoint=lake', image,
            'env', 'lean', '/submission/Candidate.lean']


def limit_log_size():
    # Limit writes by the Docker client to the host-side compiler log.
    resource.setrlimit(resource.RLIMIT_FSIZE, (8 * 1024 * 1024, 8 * 1024 * 1024))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('submission', type=Path, help='JSON: problem_id and proofs in source-hole order')
    ap.add_argument('--image', required=True, help='prebuilt release image@sha256:digest')
    ap.add_argument('--seconds', type=int, default=300)
    ap.add_argument('--memory-mb', type=int, default=4096)
    ap.add_argument('--cpus', type=int, default=2)
    ap.add_argument('--heartbeats', type=int, default=2000000)
    args = ap.parse_args()
    if min(args.seconds, args.memory_mb, args.cpus, args.heartbeats) <= 0:
        ap.error('budgets must be positive')
    started = time.monotonic()
    result = dict(schema_version=1, passed=False, status='invalid_submission',
                  budget=dict(wall_seconds=args.seconds, memory_mb=args.memory_mb,
                              cpus=args.cpus, heartbeats=args.heartbeats), image=args.image)
    try:
        manifest = release.check()
        submission = json.loads(args.submission.read_text())
        if set(submission) != {'problem_id', 'proofs'}:
            raise ValueError('submission keys must be exactly problem_id and proofs')
        matches = [p for p in manifest['problems'] if p['id'] == submission['problem_id']]
        if len(matches) != 1:
            raise ValueError('unknown problem_id')
        problem = matches[0]
        result.update(problem_id=problem['id'], targets=problem['targets'],
                      release_sha256=hashlib.sha256(release.MANIFEST.read_bytes()).hexdigest())
        source = (release.ROOT / problem['path']).read_text()
        instrumented, target_count = instrument(source)
        candidate = assemble(instrumented, submission['proofs'])
        name = 'leanntbench-' + uuid.uuid4().hex
        directory = release.ROOT / '.workspace/evaluation' / name
        directory.mkdir(parents=True)
        directory.chmod(0o755)
        candidate_path = directory / 'Candidate.lean'
        # Imports must remain at the start. Insert options after the last import.
        imports = list(re.finditer(r'^import\s+.*$', candidate, re.M))
        cut = imports[-1].end()
        candidate = candidate[:cut] + f'\nset_option maxHeartbeats {args.heartbeats}\n' + candidate[cut:]
        candidate_path.write_text(candidate + audit(Path(problem['path']).stem, target_count))
        candidate_path.chmod(0o644)
        command = docker_command(args.image, directory, name, args.seconds, args.memory_mb, args.cpus)
        inspected = subprocess.run(['docker', 'image', 'inspect', args.image, '--format',
                                    '{{index .Config.Labels "org.leanntbench.release-sha256"}}'],
                                   capture_output=True, text=True, timeout=15)
        if inspected.returncode or inspected.stdout.strip() != result['release_sha256']:
            raise ValueError('image release label does not match frozen source baseline')
        try:
            with (directory / 'compiler.log').open('w') as log:
                proc = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, timeout=args.seconds, preexec_fn=limit_log_size)
            result.update(passed=proc.returncode == 0,
                          status='passed' if proc.returncode == 0 else 'compiler_or_environment_error',
                          returncode=proc.returncode, log=str((directory / 'compiler.log').relative_to(release.ROOT)))
        except subprocess.TimeoutExpired:
            result['status'] = 'timeout'
        finally:
            subprocess.run(['docker', 'rm', '-f', name], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15)
    except (ValueError, OSError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        result['error'] = str(exc)
    result['elapsed_seconds'] = round(time.monotonic() - started, 3)
    print(json.dumps(result, sort_keys=True))
    return 0 if result['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
