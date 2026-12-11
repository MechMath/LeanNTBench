# LeanNTBench

[LeanNTBench paper on arXiv](https://arxiv.org/abs/2612.16713)

LeanNTBench contains 474 number theory problems from 12 textbooks and monographs, with 707 public proof obligations in Lean 4.29.1. Each problem has a stable ID, a formal statement, an English reference proof and a Lean reference solution.

| Material | Where to find it |
|---|---|
| Lookup by problem ID, source book or declaration | [English proof directory](informal-proofs/README.md) and [474-row index](informal-proofs/index.csv) |
| Exact statements used for the four-model evaluation | [Bench](Bench/) and [source manifest](snapshots/release.json) |
| Statements with the completed natural-language annotations | [Answer-free annotated export](reproduction/inputs/annotated-statements.tar.gz) |
| Lean reference proofs | [474 files](solutions/) and [verification summary](reproduction/paper-1202/references/summary.json) |
| Source attribution, review status and shared definitions | [Problem metadata](metadata/problems.jsonl) and [Common](Common/) |
| Model results and reproducibility | [Experiment supplement](reproduction/paper-1202/README.md), [per-problem results](reproduction/paper-1202/canonical_solver_outcomes.csv), [breakdown by domain and difficulty](reproduction/paper-1202/coverage.csv) |

## Evaluation

| Measure (problems) | Sol | Luna | Kimi | DeepSeek | All four | At least one |
|---|---:|---:|---:|---:|---:|---:|
| Solved out of 474 | 438 | 260 | 349 | 310 | 256 | 438 |

The [experiment supplement](reproduction/paper-1202/README.md) gives the model settings, prompts, checkpoint proofs and kernel replay instructions. The combined reference audits match all 707 targets. The independent statement-fidelity review records 43 accepted headers and 431 in review.

Run the following commands from the repository root with Python 3.8 or later.

```sh
python3 scripts/gen_index.py --check
python3 scripts/release.py check
python3 scripts/gate.py all
python3 reproduction/paper-1202/check.py
```

To package the answer-free evaluation inputs with the accompanying license and check the extracted export, follow the [evaluation guide](evaluation/README.md). See [input versions](reproduction/inputs/README.md) for the frozen and annotated source identities. Source files retain their original attribution and review identifiers. Some bibliographic links in the English proofs refer to source collections with restricted access.

## License

LeanNTBench contributors license their original code, formalizations, and written materials under the [Apache License 2.0](LICENSE). Third-party materials retain their respective licenses and attribution notices.
