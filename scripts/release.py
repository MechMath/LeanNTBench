#!/usr/bin/env python3
"""Freeze published source bytes and export an answer-free source distribution."""
from __future__ import annotations
import argparse
import hashlib
import io
import json
from pathlib import Path
import tarfile
import frontmatter
import leanparse

ROOT = Path(__file__).resolve().parent.parent
def baseline(root):
    maintenance = root / 'snapshots/release.json'
    if maintenance.exists() or not (root / 'SOURCE-MANIFEST.json').exists():
        return maintenance
    return root / 'SOURCE-MANIFEST.json'


MANIFEST = baseline(ROOT)
# The exported Lake configuration deliberately registers only statement libraries.
EXPORT_LAKE = '''name = "LeanNTBench"
version = "0.1.0"
defaultTargets = ["Bench"]
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.29.1"
[[lean_lib]]
name = "Bench"
[[lean_lib]]
name = "Common"
[[lean_lib]]
name = "BenchmarkTarget"
srcDir = "evaluation"
'''


def sources(root=ROOT):
    paths = [*root.glob('Bench/*/*.lean'), *root.glob('Common/**/*.lean')]
    paths += [root / p for p in ('Bench.lean', 'Common.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                                  'scripts/release.py', 'scripts/frontmatter.py', 'scripts/leanparse.py',
                                  'scripts/grade.py', 'scripts/score.py', 'scripts/gen_index.py',
                                  'evaluation/BenchmarkTarget.lean',
                                  'evaluation/Dockerfile')]
    return sorted(paths)


def inventory(root=ROOT):
    files = {}
    problems = []
    for path in sources(root):
        if path.is_symlink():
            raise ValueError(f'symlink forbidden: {path}')
        files[path.relative_to(root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    for path in sorted(root.glob('Bench/*/*.lean')):
        meta = frontmatter.load(path)
        body = frontmatter.strip(path.read_text())
        if set(meta['targets']) != set(leanparse.targets(body)):
            raise ValueError(f'target accounting mismatch: {path}')
        problems.append(dict(id=meta['id'], path=path.relative_to(root).as_posix(),
                             targets=meta['targets']))
    return dict(schema_version=1, scope='Source identity only; no proof or fidelity certification',
                files=files, problems=problems)


def check(root=ROOT):
    path = baseline(root)
    expected = json.loads(path.read_bytes())
    actual = inventory(root)
    if path.name == 'SOURCE-MANIFEST.json':
        files = dict(expected['files'], **{'lakefile.toml': hashlib.sha256(EXPORT_LAKE.encode()).hexdigest()})
        receipt = json.loads((root / 'EXPORT-MANIFEST.json').read_bytes())
        if receipt != dict(schema_version=1, files=dict(files, **{'SOURCE-MANIFEST.json': hashlib.sha256(path.read_bytes()).hexdigest()})):
            raise ValueError('invalid export receipt')
        expected = dict(expected, files=files)
    if expected != actual:
        old, new = expected['files'], actual['files']
        changed = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
        raise ValueError('release differs: ' + ', '.join(changed) +
                         ('; problem/target inventory differs' if expected['problems'] != actual['problems'] else ''))
    return actual


def export(output: Path):
    manifest = check()
    output = output.resolve()
    # Keep generated task artifacts inside the repository workspace.
    if ROOT / '.workspace' not in output.parents:
        raise ValueError('export output must be under .workspace/')
    payload = {name: (ROOT / name).read_bytes() for name in manifest['files']}
    payload['lakefile.toml'] = EXPORT_LAKE.encode()
    payload['SOURCE-MANIFEST.json'] = MANIFEST.read_bytes()
    receipt = dict(schema_version=1, files={name: hashlib.sha256(data).hexdigest()
                                          for name, data in sorted(payload.items())})
    payload['EXPORT-MANIFEST.json'] = (json.dumps(receipt, indent=2, sort_keys=True) + '\n').encode()
    output.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(output, 'w') as archive:
        for name, data in sorted(payload.items()):
            info = tarfile.TarInfo(name)
            info.size, info.mode, info.mtime = len(data), 0o644, 0
            archive.addfile(info, io.BytesIO(data))
    print(f'exported {len(payload)} files to {output.relative_to(ROOT)}')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('command', choices=['freeze', 'check', 'export'])
    ap.add_argument('--output', type=Path, default=ROOT / '.workspace/releases/benchmark.tar')
    args = ap.parse_args()
    try:
        if args.command != 'check' and MANIFEST.name == 'SOURCE-MANIFEST.json':
            raise ValueError('freeze/export requires the maintenance checkout')
        if args.command == 'freeze':
            MANIFEST.write_text(json.dumps(inventory(), indent=2, sort_keys=True) + '\n')
            print('source baseline written; this does not approve statements')
        elif args.command == 'check':
            m = check()
            print(f"release: {len(m['problems'])} problems, {sum(len(p['targets']) for p in m['problems'])} targets; hashes match")
        else:
            export(args.output)
    except (ValueError, OSError) as exc:
        print(f'FAIL: {exc}')
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
