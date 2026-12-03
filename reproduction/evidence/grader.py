"""Rebuild only proof-slot submissions; audit serialized declarations separately."""
import hashlib
import json
from pathlib import Path
import shutil
import stat

from evaluation.sandbox import execute

MAX_PROOF_BYTES = 2 * 1024 * 1024


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def snapshot(proofs, destination, count):
    """Never follow a solver-created symlink or copy arbitrary working files."""
    proofs, destination = Path(proofs), Path(destination)
    if proofs.is_symlink() or not proofs.is_dir():
        raise ValueError('Proofs must be a real directory')
    destination.mkdir(parents=True, exist_ok=False)
    hashes = {}
    for index in range(1, count + 1):
        source = proofs / (str(index) + '.lean')
        mode = source.lstat().st_mode
        if not stat.S_ISREG(mode) or source.stat().st_size > MAX_PROOF_BYTES:
            raise ValueError('proof must be a regular file of at most 2 MiB: ' + source.name)
        data = source.read_bytes()
        if not data.strip():
            raise ValueError('empty proof: ' + source.name)
        data.decode('utf-8')
        target = destination / source.name
        target.write_bytes(data)
        hashes[source.name] = hashlib.sha256(data).hexdigest()
    return hashes


def make_workspace(base, work):
    work = Path(work)
    work.mkdir(parents=True)
    (work / '.lake').mkdir()
    (work / '.lake/packages').symlink_to('/deps')
    for name in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
        shutil.copyfile(Path(base) / name, work / name)
    return work


def grade(runtime, base, harness, submission, directory, seconds=180, cpus=None):
    """Source compilation has no access to the later auditor's writable output."""
    directory = Path(directory)
    work = make_workspace(base, directory / 'compile')
    home = directory / 'home'
    home.mkdir()
    shutil.copytree(submission, work / 'Proofs')
    shutil.copyfile(Path(harness) / 'Main.template.lean', work / 'Main.lean')
    result = execute(runtime.command(work, harness, home,
        ['lake', 'env', 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
         '-o', 'Main.olean', 'Main.lean'], common=base, cpus=cpus),
        work, directory / 'compile.log', seconds)
    if result['timed_out']:
        return {'passed': False, 'status': 'verification_timeout', 'phase': 'elaboration'}
    if result['returncode'] != 0:
        return {'passed': False, 'status': 'invalid_proof', 'phase': 'elaboration'}
    # A fresh process sees only the serialized candidate and trusted files.
    # loadExts=false in Audit.lean prevents evaluation of submitted metaprograms.
    audit_work = make_workspace(base, directory / 'audit')
    for source in work.glob('Main.olean*'):
        if source.is_symlink() or not stat.S_ISREG(source.lstat().st_mode):
            return {'passed': False, 'status': 'invalid_proof', 'phase': 'artifact'}
        shutil.copyfile(source, audit_work / source.name)
    if not (audit_work / 'Main.olean').is_file():
        return {'passed': False, 'status': 'invalid_proof', 'phase': 'artifact'}
    result = execute(runtime.command(audit_work, harness, home,
        ['lake', 'env', 'lean', '--root=/harness', '--run', '/harness/Audit.lean'],
        common=base, cpus=cpus),
        audit_work, directory / 'audit.log', seconds)
    if result['timed_out']:
        return {'passed': False, 'status': 'verification_timeout', 'phase': 'kernel_audit'}
    if result['returncode'] != 0:
        return {'passed': False, 'status': 'invalid_proof', 'phase': 'kernel_audit'}
    for line in (directory / 'audit.log').read_text(errors='replace').splitlines():
        if line.startswith('NTBENCH_AUDIT '):
            audit = json.loads(line[len('NTBENCH_AUDIT '):])
            if audit.get('passed') is True and audit.get('kernel_replay') is True:
                return dict(audit, status='passed')
    return {'passed': False, 'status': 'grader_error', 'phase': 'missing_audit_result'}
