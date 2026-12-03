#!/usr/bin/env python3
"""Solver-side feedback; the host independently rebuilds and audits submissions."""
import pathlib
import subprocess
import sys


def main():
    template = pathlib.Path('/harness/Main.template.lean')
    pathlib.Path('Main.lean').write_bytes(template.read_bytes())
    result = subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false',
                             '-DrelaxedAutoImplicit=false', '-o', 'Main.olean', 'Main.lean'])
    if result.returncode:
        return result.returncode
    return subprocess.call(['lake', 'env', 'lean', '--root=/harness', '--run', '/harness/Audit.lean'])


if __name__ == '__main__':
    sys.exit(main())
