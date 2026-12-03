"""Check the released extracts; optionally compare them with the original local run archive."""
import hashlib
import json
import zipfile
from pathlib import Path

BASE = Path(__file__).resolve().parent / 'evidence'
HISTORICAL_COMMIT = '18aa5ccb8129c795e653f5b2d5aeb33e7e097d04'


def historical_file(path):
    with zipfile.ZipFile(BASE.parent / 'inputs' / 'historical.zip') as archive:
        return archive.read(path)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def records(name):
    return [json.loads(line) for line in (BASE / name).read_text().splitlines()]

def verify(outcomes, archive=None):
    root = BASE.parent.parent
    inventory = BASE / 'experimental_inventory.jsonl'
    assert sha(inventory) == '04b5926c32ec8b8c7778a31aa159ec3ffaea19a9aa4a016f0af3579133e0d3a7'
    problems = records(inventory.name)
    assert len(problems) == len({r['id'] for r in problems}) == 474
    assert sum(bool(r['reference_path']) for r in problems) == 472
    current_audit = root / 'verification/references.jsonl'
    current = {r['id']: r for r in map(json.loads, current_audit.read_text().splitlines())}
    for problem in problems:
        historical = historical_file(problem['path'])
        assert hashlib.sha256(historical).hexdigest() == problem['statement_sha256']
        if archive:
            assert sha(archive / problem['path']) == problem['statement_sha256']
        path = problem['reference_path']
        if path:
            digest = sha(root / path)
            if digest != problem['reference_sha256']:
                revised = current[problem['id']]
                assert revised['file'] == path
                assert revised['sha256'] == digest
            if archive:
                assert sha(archive / path) == problem['reference_sha256']
    if archive:
        assert sha(archive / 'metadata/problems.jsonl') == sha(inventory)
    runs = records('runs.jsonl')
    batches = {r['batch']: r for r in runs}
    assert len(runs) == len(batches) == 24
    for r in runs:
        assert (r['cpu_cores'], r['memory_gb'], r['time_limit_seconds']) == (2, 16, 7200)
        for name in ('Audit.lean', 'grader.py', 'limits.py', 'Harness.lean', 'holes.py'):
            assert r['source_hashes']['evaluation/' + name] == sha(BASE / name)
        for name, digest in r['source_hashes'].items():
            if not name.startswith('evaluation/'):
                continue
            filename = Path(name).name
            if filename == 'runner.py':
                source = BASE / 'runner_versions' / (digest + '.py')
            else:
                source = BASE / filename
                if not source.is_file():
                    source = BASE / 'runtime_versions' / digest / filename
            assert sha(source) == digest, source
        if archive:
            f = archive / 'results' / r['batch'] / 'experiment.json'
            assert sha(f) == r['manifest_sha256'], f
            raw = json.loads(f.read_bytes())
            assert raw['repository_commit'] == r['repository_commit']
            assert all(raw['source_hashes'][k] == v for k, v in r['source_hashes'].items())
            assert all(raw['config'][k] == r[k] for k in ('cpu_cores', 'memory_gb', 'time_limit_seconds'))

    expected = {(r['model'], r['problem']): r for r in outcomes if r['outcome'] == 'passed'}
    seen = set()
    proof_rows = records('accepted_proofs.jsonl')
    proof_records = {(r['model'], r['problem']): r['proofs'] for r in proof_rows}
    assert len(proof_records) == len(proof_rows)
    assert set(proof_records) == set(expected)
    late = []
    for c in records('accepted_checkpoints.jsonl'):
        key = c['model'], c['problem']
        assert key in expected and key not in seen, key
        seen.add(key)
        assert {n:hashlib.sha256(v.encode()).hexdigest() for n,v in proof_records[key].items()} == c['proof_hashes']
        assert batches[c['batch']]['model'] == c['model']
        assert c['batch'] == expected[key]['evidence_batch']
        assert c['submitted_seconds'] == float(expected[key]['verified_seconds'])
        assert c['submitted_seconds'] == min(7200, c['freeze_seconds'])
        if c['freeze_seconds'] > 7200:
            assert c['deadline_stop']
            late.append(key)
        audit = c['audit']
        assert audit['passed'] is True and audit['kernel_replay'] is True
        assert audit['checked_declarations'] and set(audit['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
        if archive:
            job = archive / 'results' / c['batch'] / c['job']
            submission = job / ('submission-%03d' % c['turn'])
            assert {p.name: sha(p) for p in submission.glob('*.lean')} == c['proof_hashes'], submission
            result = job / 'result.json'
            log = job / ('grade-%03d' % c['turn']) / 'audit.log'
            assert sha(log) == c['audit_log_sha256'] and sha(result) == c['result_sha256'], job
            raw = json.loads(result.read_bytes())
            cp = next(x for x in raw['checkpoints'] if x['turn'] == c['turn'])
            assert raw['passed'] and raw['problem'] == c['problem']
            assert raw['first_verified_submission_seconds'] == c['submitted_seconds']
            assert all(cp[k] == c[k] for k in ('submitted_seconds','freeze_seconds','deadline_stop','proof_hashes'))
            assert all(cp['verdict'][k] == v for k, v in audit.items())
            assert [json.loads(s.split(' ', 1)[1]) for s in log.read_text().splitlines()
                    if s.startswith('NTBENCH_AUDIT ')] == [audit]
    assert seen == set(expected) and len(seen) == 1328
    assert late == [('Sol','NT-0377')]
    print('24 manifest extracts and 1328 accepted checkpoint records checked.')
