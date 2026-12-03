"""Print the paper's distributions, or regenerate their LaTeX rows with --write."""
import argparse
import csv
import io
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
from check_evidence import verify

MODELS = ('Sol', 'Luna', 'Kimi', 'DeepSeek')

def read(filename):
    with (ROOT / 'reproduction' / filename).open(encoding='utf-8-sig', newline='') as stream:
        return list(csv.DictReader(stream))

def tex(text):
    return text.replace('p-adic', '$p$-adic').replace('L-functions', '$L$-functions')

def render(table):
    return '\n'.join(' & '.join(str(x) for x in row) + r' \\' for row in table) + '\n'

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--archive', type=Path, help='original experiment checkout containing results/')
    options = parser.parse_args()
    problems = read('problem_domains.csv')
    ids = {p['id'] for p in problems}
    assert len(ids) == len(problems) == 474
    assert sum(int(p['targets']) for p in problems) == 711
    outcomes = read('solver_outcomes.csv')
    verify(outcomes, options.archive)
    assert len(outcomes) == 4 * len(ids)
    assert {(r['problem'], r['model']) for r in outcomes} == {(i, m) for i in ids for m in MODELS}
    passed = {m: set() for m in MODELS}
    for r in outcomes:
        if r['outcome'] == 'passed':
            assert 0 <= float(r['verified_seconds']) <= 7200
            passed[r['model']].add(r['problem'])

    def counts(subset):
        solved = [len(subset & passed[m]) for m in MODELS]
        all_four = len(subset & set.intersection(*passed.values()))
        none = len(subset - set.union(*passed.values()))
        return [len(subset), *solved, all_four, none]

    totals = counts(ids)
    assert totals == [474, 424, 258, 341, 305, 254, 50]
    families = defaultdict(set)
    tiers = defaultdict(set)
    topics = defaultdict(set)
    labels = {}
    for p in problems:
        i = int(p['topic_id'])
        label = p['family'], p['topic'], p['scope']
        assert labels.setdefault(i, label) == label
        topics[i].add(p['id'])
        families[p['family']].add(p['id'])
        tiers[p['difficulty']].add(p['id'])
    assert len(families) == 5 and set(topics) == set(range(1, 21))
    area_rows = []
    topic_rows = []
    previous_family = None
    for i in sorted(topics):
        family, topic, _ = labels[i]
        if family != previous_family:
            count, *_, all_four, none = counts(families[family])
            area_rows.append([family, count, all_four, count - all_four - none, none])
            topic_rows.append(r'\multicolumn{8}{@{}l}{\textit{' + family + r'}} \\')
            previous_family = family
        topic_rows.append(render([[tex(topic), *counts(topics[i])]]).rstrip())
    total, *_, all_four, none = totals
    area_rows.append(['Total', total, all_four, total - all_four - none, none])
    topic_rows.append(r'\midrule')
    topic_rows.append(render([['Total', *totals]]).rstrip())
    tier_rows = [[tier.title(), *counts(tiers[tier])] for tier in ('easy', 'medium', 'hard')]
    table = ''
    for macro, rows in [('AreaRows', render(area_rows)), ('TopicRows', '\n'.join(topic_rows) + '\n'),
                        ('TierRows', render(tier_rows))]:
        table += '\\newcommand{\\' + macro + '}{%\n' + rows + '}\n'
    path = ROOT / 'reproduction' / 'historical_tables' / 'table_difficulty.tex'
    if options.write:
        path.write_text(table)
    else:
        assert path.read_text() == table, f'{path.name} differs from the problem-level data'
    summary = io.StringIO(newline='')
    writer = csv.writer(summary, lineterminator='\n')
    headings = [f'{m}_{status}' for m in MODELS for status in ('solved', 'no_verified_solution')]
    writer.writerow(['topic_id', 'family', 'topic', 'total', *headings, 'all_four', 'one_to_three', 'none'])
    for i in sorted(topics):
        total, *rest = counts(topics[i])
        all_four, none = rest[-2:]
        columns = [n for solved in rest[:4] for n in (solved, total - solved)]
        writer.writerow([i, *labels[i][:2], total, *columns, all_four, total - all_four - none, none])
    summary_path = ROOT / 'reproduction' / 'topic_outcomes.csv'
    if options.write:
        summary_path.write_text(summary.getvalue())
    else:
        assert summary_path.read_text() == summary.getvalue(), summary_path
    for name, subset in families.items():
        print(name, counts(subset))
    print(render(tier_rows))
    print('Single vs multiple targets')
    for grouped in (False, True):
        subset = {p['id'] for p in problems if (int(p['targets']) > 1) == grouped}
        print(counts(subset))

if __name__ == '__main__':
    main()
