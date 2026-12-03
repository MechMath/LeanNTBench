"""Compare current statements with the immutable four-round experiment inventory."""
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path

from check_evidence import HISTORICAL_COMMIT, historical_file


ROOT = Path(__file__).resolve().parent.parent

def compare():
    old_release = json.loads(historical_file('snapshots/release.json'))
    current_release = json.loads((ROOT / 'snapshots/release.json').read_text())
    shared = {'Common.lean', 'lean-toolchain', 'lake-manifest.json', 'lakefile.toml'}
    for release in (old_release, current_release):
        shared.update(path for path in release['files'] if path.startswith('Common/'))
    for path in sorted(shared):
        old_digest = old_release['files'].get(path)
        if old_digest != current_release['files'].get(path) or old_digest != hashlib.sha256((ROOT / path).read_bytes()).hexdigest():
            raise ValueError(f'Shared Lean input changed: {path}. Reassess dependent problems before carrying over results.')
    historical = [json.loads(line) for line in
                  (ROOT / 'reproduction/evidence/experimental_inventory.jsonl').read_text().splitlines()]
    if {r['id']: r['path'] for r in historical} != {r['id']: r['path'] for r in current_release['problems']}:
        raise ValueError('Problem identities or file paths differ between releases')
    changed = []
    for item in historical:
        digest = hashlib.sha256((ROOT / item['path']).read_bytes()).hexdigest()
        if digest != item['statement_sha256']:
            changed.append(item['id'])
    with (ROOT / 'reproduction/solver_outcomes.csv').open(newline='') as stream:
        outcomes = list(csv.DictReader(stream))
    retained = Counter(row['model'] for row in outcomes
                       if row['outcome'] == 'passed' and row['problem'] not in changed)
    affected = {model: [row['problem'] for row in outcomes
                       if row['model'] == model and row['outcome'] == 'passed'
                       and row['problem'] in changed]
                for model in ('Sol', 'Luna', 'Kimi', 'DeepSeek')}
    return dict(historical_commit=HISTORICAL_COMMIT,
                shared_lean_inputs_identical=True, changed_input_ids=sorted(changed), byte_identical_input_count=len(historical)-len(changed),
                historical_successes_on_identical_inputs=dict(retained),
                historical_successes_requiring_recheck=affected)

if __name__ == '__main__':
    print(json.dumps(compare(), indent=2))
