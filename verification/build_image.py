"""Build the statement-only image offline using the locked package revisions.

Provide an extracted release, a Lean installation, a Lake packages directory
with its dependency build caches, and a locally installed Debian runtime image
with Git, GNU coreutils and the libraries needed by the Linux Lean distribution.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def build_modules(export, container):
    files = [p for folder in ('Common', 'Bench') for p in (export / folder).rglob('*.lean')]
    files.append(export / 'Common.lean')
    modules = {'.'.join(p.relative_to(export).with_suffix('').parts): p for p in files}
    edges = {name: set(re.findall(r'^import\s+(\S+)', p.read_text(), re.M)) & modules.keys()
             for name, p in modules.items()}
    done = set()
    while len(done) != len(modules):
        ready = sorted(name for name, deps in edges.items() if name not in done and deps <= done)
        if not ready:
            raise ValueError('cycle in local imports')
        for index in range(0, len(ready), 18):
            run('docker', 'exec', container, 'lake', 'build', *['+' + n for n in ready[index:index+18]])
        done.update(ready)
    run('docker', 'exec', container, 'lake', 'build', 'Bench', 'Common', 'BenchmarkTarget')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('export', 'lean-prefix', 'packages'):
        parser.add_argument('--' + name, required=True, type=Path)
    parser.add_argument('--base', required=True, help='immutable local Docker image ID')
    parser.add_argument('--tag', required=True)
    args = parser.parse_args()
    if not re.fullmatch(r'sha256:[a-f0-9]{64}', args.base):
        parser.error('--base must be a local immutable image ID')
    src = args.export.resolve()
    run(sys.executable, 'scripts/release.py', 'check', cwd=src)
    # Allowlist the receipt members. Ignore any grading logs or local files left
    # in the caller's export after extraction.
    receipt = json.loads((src / 'EXPORT-MANIFEST.json').read_text())
    release_hash = hashlib.sha256((src / 'SOURCE-MANIFEST.json').read_bytes()).hexdigest()
    packages = json.loads((src / 'lake-manifest.json').read_text())['packages']
    container = 'leanntbench-build-' + uuid.uuid4().hex
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for pkg in packages:
            name, rev = pkg['name'], pkg['rev']
            upstream = (args.packages / name).resolve()
            target = stage / name
            run('git', 'init', '--quiet', str(target))
            run('git', '-C', str(target), 'fetch', '--quiet', '--depth=1', str(upstream), rev)
            run('git', '-C', str(target), 'checkout', '--quiet', '--detach', rev)
            run('git', '-C', str(target), 'remote', 'add', 'origin', pkg['url'])
            (target / '.git' / 'FETCH_HEAD').unlink(missing_ok=True)
            run('rm', '-rf', str(target / '.git' / 'logs'))
            cache = upstream / '.lake' / 'build'
            if cache.is_dir():
                (target / '.lake').mkdir(exist_ok=True)
                run('cp', '-a', str(cache), str(target / '.lake' / 'build'))
        run('docker', 'create', '--name', container, '--network=none', '--cpus=28', '--memory=180g',
            '--workdir=/benchmark', '--env=PATH=/opt/lean/bin:/usr/bin:/bin', '--env=LEAN_NUM_THREADS=2',
            '--label', 'org.leanntbench.release-sha256=' + release_hash, args.base, 'sleep', 'infinity')
        try:
            run('docker', 'start', container)
            run('docker', 'exec', container, 'mkdir', '-p', '/opt/lean', '/benchmark/.lake/packages')
            run('docker', 'cp', str(args.lean_prefix.resolve()) + '/.', container + ':/opt/lean')
            clean_export = stage / 'export'
            for name in list(receipt['files']) + ['EXPORT-MANIFEST.json']:
                dest = clean_export / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                run('cp', '-p', str(src / name), str(dest))
            run('docker', 'cp', str(clean_export) + '/.', container + ':/benchmark')
            for pkg in packages:
                run('docker', 'cp', str(stage / pkg['name']), container + ':/benchmark/.lake/packages/')
            run('docker', 'exec', container, 'git', 'config', '--system', '--add', 'safe.directory', '*')
            version = run('docker', 'exec', container, 'lean', '--version', capture_output=True, text=True).stdout
            expected = (src / 'lean-toolchain').read_text().strip().split(':v')[-1]
            if 'version ' + expected + ',' not in version:
                raise ValueError('toolchain mismatch: ' + version)
            run('docker', 'exec', container, 'lake', 'build', 'BenchmarkTarget')
            build_modules(src, container)
            run('docker', 'commit', '--change', 'USER 65534:65534', '--change', 'ENV HOME=/tmp',
                container, args.tag)
        finally:
            run('docker', 'rm', '-f', container)


if __name__ == '__main__':
    main()
