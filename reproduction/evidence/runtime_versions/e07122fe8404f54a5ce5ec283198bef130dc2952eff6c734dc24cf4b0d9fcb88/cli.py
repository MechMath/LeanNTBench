#!/usr/bin/env python3
"""One entry point for planning, running and reporting LeanNTBench experiments."""
import argparse
import json
from pathlib import Path
import sys
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from evaluation import runner
from evaluation.sandbox import cancel_all


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    execute = commands.add_parser('run', help='run the configured experiment')
    execute.add_argument('-c', '--config', default=str(runner.SOURCE / 'config/codex.json'))
    execute.add_argument('--dry-run', action='store_true', help='validate and print the plan; no model calls')
    execute.add_argument('--problem', action='append', help='override problem selection (repeatable)')
    execute.add_argument('--model', action='append', help='override model IDs (repeatable)')
    execute.add_argument('--time-limit', type=int, help='override seconds per independent run')
    report = commands.add_parser('report', help='regenerate summaries without model calls')
    report.add_argument('directory', type=Path)
    args = parser.parse_args()
    try:
        if args.command == 'report':
            runner.report(args.directory)
            print(args.directory / 'summary.md')
            return 0
        config = runner.load_config(args.config)
        if args.problem:
            config['problems'] = args.problem
        if args.model:
            config['models'] = [{'id': m, 'label': m, 'reasoning_effort': 'high'} for m in args.model]
            if len(set(args.model)) != len(args.model):
                raise ValueError('duplicate model IDs')
        if args.time_limit is not None:
            if args.time_limit < 1:
                raise ValueError('--time-limit must be positive')
            config['time_limit_seconds'] = args.time_limit
        rows = runner.dataset(config)
        jobs = runner.plan(config, rows)
        runner.resume_sources(config, jobs, runner.ROOT)
        screening = runner.screening(config, rows)
        print('%d problems × %d models × %d repetitions = %d runs; at most %.1f task-hours' % (
            len(rows), len(config['models']), config['repetitions'], len(jobs),
            len(jobs) * config['time_limit_seconds'] / 3600), flush=True)
        if screening:
            print('Screening window: %ds; actual trial budget: %ds; '
                  '%d untested problems counted as assumed_unsolved; population: %d' % (
                      screening['selection_window_seconds'], config['time_limit_seconds'],
                      len(screening['skipped_problems']), screening['population_size']), flush=True)
        if args.dry_run:
            print(json.dumps({'config': config, 'jobs': jobs, 'screening': screening},
                             ensure_ascii=False, indent=2))
        else:
            runner.run(config, rows)
        return 0
    except KeyboardInterrupt:
        cancel_all()
        print('Interrupted; completed results were preserved.', file=sys.stderr)
        return 130
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        print('Error: ' + str(error), file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
