"""Reconstruct the paper tables and check archived proof evidence with Python 3."""
import argparse
import csv
import hashlib
import io
import json
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPRO = HERE.parent
ROOT = REPRO.parent
MODELS = ('Sol', 'Luna', 'Kimi', 'DeepSeek')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def csv_rows(path):
    with path.open(encoding='utf-8', newline='') as stream:
        return list(csv.DictReader(stream))


def jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def by_pair(records):
    index = {(r['problem'], r['model']): r for r in records}
    assert len(index) == len(records), 'Duplicate model/problem pair'
    return index


def digest(data):
    return hashlib.sha256(data).hexdigest()


def catalog():
    domains = {r['id']: r for r in csv_rows(REPRO / 'problem_domains.csv')}
    history = by_pair(csv_rows(REPRO / 'solver_outcomes.csv'))
    changes = set(json.loads((ROOT / 'verification/experimental-input-comparison.json').read_text())['changed_input_ids'])
    revised = by_pair(jsonl(HERE / 'revised_results.jsonl'))
    assert len(changes) == 25 and len(domains) == 474
    assert set(revised) == {(p, m) for p in changes for m in MODELS}
    assert set(history) == {(p, m) for p in domains for m in MODELS}
    outcomes = []
    for p in sorted(domains):
        for m in MODELS:
            row = history[p, m]
            state, batch, time = row['outcome'], row['evidence_batch'], row['verified_seconds']
            origin = 'identical_input'
            if p in changes:
                row = revised[p, m]
                state, batch, time = row['status'], row['batch'], row['verified_seconds']
                assert state in ('passed', 'timeout') and row['budget_seconds'] == 7200
                if state == 'timeout':
                    assert row['elapsed_seconds'] >= 7200 and time is None
                origin = 'revised_input'
            outcomes.append(dict(problem=p, model=m, family=domains[p]['family'],
                                 topic=domains[p]['topic'], difficulty=domains[p]['difficulty'],
                                 outcome=state, evidence_batch=batch, verified_seconds=time,
                                 input_source=origin))
    checkpoints = []
    proof_records = []
    for filename, extra, dest in [('accepted_checkpoints', 'revised_checkpoints', checkpoints),
                                  ('accepted_proofs', 'revised_proofs', proof_records)]:
        dest.extend(r for r in jsonl(REPRO / 'evidence' / (filename + '.jsonl')) if r['problem'] not in changes)
        added = jsonl(HERE / (extra + '.jsonl'))
        assert len(dest) == 1317 and len(added) == 40
        dest.extend(added)
    checks, proofs = by_pair(checkpoints), by_pair(proof_records)
    successes = by_pair([r for r in outcomes if r['outcome'] == 'passed'])
    assert set(checks) == set(proofs) == set(successes)
    runs = {r['batch']: r for r in jsonl(HERE / 'protocol/runs.jsonl')}
    prompt = json.loads((HERE / 'protocol/prompts.json').read_text())['initial']
    for run in runs.values():
        assert run['prompt_sha256'] == digest(prompt.encode())
        assert run['codex_version'] == 'codex-cli 0.167.0'
        name = run['runner_sha256'] + '.py'
        candidates = [HERE / 'protocol/runner_versions' / name, REPRO / 'evidence/runner_versions' / name]
        assert any(p.is_file() and digest(p.read_bytes()) == run['runner_sha256'] for p in candidates)
    assert all(r['evidence_batch'] in runs for r in outcomes)
    for key, c in checks.items():
        audit = c['audit']
        assert audit['passed'] and audit['kernel_replay'] and audit['checked_declarations'], key
        assert set(audit['axioms']) <= AXIOMS, key
        assert c['batch'] == successes[key]['evidence_batch'], key
        assert c['submitted_seconds'] == float(successes[key]['verified_seconds']) <= 7200, key
        assert c['proof_hashes'] == {name: digest(term.encode()) for name, term in proofs[key]['proofs'].items()}, key
        if key in revised:
            assert c['result_sha256'] == revised[key]['result_sha256'], key
    return outcomes


def breakdown(outcomes):
    solved = {}
    for r in outcomes:
        solved.setdefault(r['problem'], set())
        if r['outcome'] == 'passed':
            solved[r['problem']].add(r['model'])
    groups = {('overall', 'all'): set(solved)}
    for r in outcomes:
        for dimension in ('family', 'topic', 'difficulty'):
            groups.setdefault((dimension, r[dimension]), set()).add(r['problem'])
    rows = []
    for (dimension, name), ids in groups.items():
        counts = [len(solved[p]) for p in ids]
        stats = {m: sum(m in solved[p] for p in ids) for m in MODELS}
        rows.append(dict(dimension=dimension, group=name, problems=len(ids), **stats,
                         all_four=counts.count(4), one_to_three=sum(0 < c < 4 for c in counts),
                         none=counts.count(0)))
    return rows


def reference_summary():
    base = ROOT / 'verification'
    inventory = {r['id']: r for r in jsonl(ROOT / 'metadata/problems.jsonl')}
    bindings = json.loads((base / 'reference-inputs.json').read_text())
    path = base / 'references.jsonl'
    assert digest(path.read_bytes()) == bindings['reference_records_sha256']
    records = {r['id']: r for r in jsonl(path)}
    assert set(records) == set(inventory)
    assert {k for k, r in records.items() if r['status'] == 'no_reference'} == {'NT-0116', 'NT-0195'}
    refs = HERE / 'references'
    for problem, name in [('NT-0116', 'audit-fresh.json'), ('NT-0195', 'audit.json')]:
        records[problem] = json.loads((refs / problem / name).read_text())
    b = ROOT / 'solutions/NT-0116/NT0116-complete-proof.tar.gz'
    assert digest(b.read_bytes()) == '0446ab2fc0d582f5769ddc4d111a6e4df16d345f4e10797df883e84598fd0add'
    with tarfile.open(b, 'r:gz') as archive:
        proof = archive.extractfile('reference-complete/' + records['NT-0116']['file']).read()
        assert digest(proof) == records['NT-0116']['sha256']
        assert json.load(archive.extractfile('reference-complete/audit.json')) == records['NT-0116']
    for p, r in records.items():
        row = inventory[p]
        assert r['id'] == p and r['status'] == 'passed' and not r['differences'], p
        assert r['statement_sha256'] == bindings['files'][row['path']], p
        assert r['targets'] == row['targets'] and set(r['checked']) == set(r['targets']), p
        assert all(len(match) == 1 for match in r['checked'].values()), p
        assert set(r['expected']) == {n for match in r['checked'].values() for n in match}, p
        assert set(r['axioms']) <= AXIOMS, p
        assert r['file'] == 'solutions/' + Path(row['path']).name, p
        assert digest((ROOT / r['file']).read_bytes()) == r['sha256'], p
    return dict(frozen_statement_commit='28817a5c4a8261598e22a006de8d8bfd3ded6b23',
                verified_problems=len(records), matched_targets=sum(len(r['checked']) for r in records.values()),
                inherited_references=len(records)-2, supplemental_references=['NT-0116', 'NT-0195'])


def check_file(name, content, write):
    path = HERE / name
    if write:
        path.write_text(content)
    if path.read_text() != content:
        raise ValueError('Mismatch in ' + str(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate CSV tables and reference summary')
    args = parser.parse_args()
    outcomes = catalog()
    groups = breakdown(outcomes)
    for name, data in [('canonical_solver_outcomes.csv', outcomes), ('coverage.csv', groups)]:
        buffer = io.StringIO()
        writer = csv.DictWriter(buffer, fieldnames=list(data[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(data)
        check_file(name, buffer.getvalue(), args.write)
    refs = reference_summary()
    check_file('references/summary.json', json.dumps(refs, indent=2) + '\n', args.write)
    print(json.dumps(dict(coverage=groups[0], references=refs), indent=2))


if __name__ == '__main__':
    main()
