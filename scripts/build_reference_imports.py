"""Build the local Lean modules imported by reference solutions in small batches."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
imports = set()
for path in (root / 'solutions').glob('*.lean'):
    # NT-0116's private modules are built by rebuild.py in its source archive.
    if path.name == 'BrinonConrad_Thm_2_2_7.lean':
        continue
    for module in re.findall(r'^import\s+(\S+)', path.read_text(), re.M):
        if module.split('.')[0] not in {'Lean','Std','Mathlib','Aesop','Batteries'}:
            imports.add(module)
modules = sorted(imports)
for start in range(0, len(modules), 8):
    subprocess.run(['lake','build',*['+' + m for m in modules[start:start + 8]]],
                   cwd=root,check=True)
