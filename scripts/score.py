#!/usr/bin/env python3
"""Aggregate one controlled attempt per problem; missing results count as failures."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import gen_index
import release


def source_work(book):
    if book.startswith('Neukirch_'):
        return 'Neukirch_ANT'
    if book.startswith('GTM106_'):
        return 'Silverman_ArithmeticOfEllipticCurves'
    return book


def summarize(results, rows, release_sha):
    # Book-derived reporting proxies, not expert per-problem subject labels.
    rows = [dict(r, source_work=source_work(r['book']),
                 subject_track='commutative_algebra_support' if r['book'] == 'AtiyahMacdonald' else 'number_theory_sources')
            for r in rows]
    expected = {r['id']: r for r in rows}
    seen = {}
    contract = None
    for result in results:
        pid = result.get('problem_id')
        if pid not in expected or pid in seen:
            raise ValueError(f'unknown or duplicate problem result: {pid}')
        if result.get('release_sha256') != release_sha:
            raise ValueError('mixed or unknown release')
        if not isinstance(result.get('passed'), bool):
            raise ValueError('passed must be boolean')
        if result['passed'] != (result.get('status') == 'passed'):
            raise ValueError('passed/status mismatch')
        if result.get('targets') != expected[pid]['targets']:
            raise ValueError('target inventory mismatch')
        current = dict(image=result.get('image'), budget=result.get('budget'))
        if not current['image'] or not current['budget']:
            raise ValueError('missing evaluation contract')
        if contract is not None and current != contract:
            raise ValueError('mixed image or budgets; report runs separately')
        contract = current
        seen[pid] = result
    def stats(subset):
        passed = sum(bool(seen.get(r['id'], {}).get('passed')) for r in subset)
        return dict(problems=len(subset), submitted=sum(r['id'] in seen for r in subset),
                    passed=passed, problem_all_targets_pass_at_1=passed / len(subset) if subset else None)
    groups = {}
    for field in ('book', 'source_work', 'subject_track', 'difficulty', 'interface'):
        groups[field] = {value: stats([r for r in rows if r[field] == value])
                         for value in sorted({r[field] for r in rows})}
    book_macro = sum(g['problem_all_targets_pass_at_1'] for g in groups['source_work'].values()) / len(groups['source_work']) if rows else None
    return dict(schema_version=1, release_sha256=release_sha, contract=contract,
                source_work_macro_pass_at_1=book_macro,
                overall=stats(rows), by=groups,
                statuses=dict(Counter(seen.get(r['id'], {}).get('status', 'missing') for r in rows)))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('results', type=Path, help='JSONL output from grade.py')
    args = ap.parse_args()
    try:
        release.check()
        results = [json.loads(line) for line in args.results.read_text().splitlines() if line.strip()]
        sha = hashlib.sha256(release.MANIFEST.read_bytes()).hexdigest()
        print(json.dumps(summarize(results, gen_index.collect(), sha), indent=2, sort_keys=True))
    except (ValueError, OSError, KeyError, TypeError) as exc:
        print(f'FAIL: {exc}')
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
