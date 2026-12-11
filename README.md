# LeanNTBench

[LeanNTBench paper on arXiv](https://arxiv.org/abs/2612.16713)

**[Browse the 474 problems and their proofs](informal-proofs/README.md)** · **[Download the benchmark](https://github.com/MechMath/LeanNTBench/releases/tag/paper-v1.0)** · **[View the evaluation results](reproduction/paper-1202/coverage.csv)**

LeanNTBench pairs 474 problems from 12 number theory textbooks and monographs with English proofs and Lean 4 reference solutions. A problem can ask for several results or constructions. The benchmark has 707 such obligations, and a solver receives credit for a problem when all of its obligations pass.

For example, [NT-0001](informal-proofs/proofs/NT-0001.md) asks for two identities involving sums of integer parts. The problem page puts the English argument alongside links to the [Lean statement](Bench/easy/Apostol_Ch3_Ex25.lean) and its [verified proof](solutions/Apostol_Ch3_Ex25.lean). The [index by problem ID](informal-proofs/index.csv) gives the same links for every problem.

## Evaluation

| Problems solved within two hours | GPT-6.1-Sol | GPT-6-Luna | Kimi K3.1 Pro | DeepSeek V4.1 Flash |
|---|---:|---:|---:|---:|
| Out of 474 | 438 | 260 | 349 | 310 |

All four systems solved 256 problems. Another 36 remained unsolved by all four. The [per-problem results](reproduction/paper-1202/canonical_solver_outcomes.csv) and [breakdown by topic and difficulty](reproduction/paper-1202/coverage.csv) show where their coverage differs.

<details>
<summary>Source files, verification and reproduction</summary>

- [Frozen Lean statements](Bench/) and [reference solutions](solutions/). The [combined verification records](reproduction/paper-1202/references/summary.json) cover all 707 targets.
- [Input versions](reproduction/inputs/README.md). The evaluation used the frozen statements. A separate export includes natural-language annotations completed afterwards.
- [Experiment supplement](reproduction/paper-1202/README.md). It contains the prompts, model settings, proof terms and replay instructions. Run `python3 reproduction/paper-1202/check.py` from the repository root to reproduce the paper counts.
- [Evaluation guide](evaluation/README.md) and [source manifest](snapshots/release.json). Run `python3 scripts/release.py check` to check the frozen source files.
- [Problem metadata](metadata/problems.jsonl). The independent review of source fidelity records 43 accepted headers and 431 in review. Some bibliographic links in the English proofs refer to source collections with restricted access.

</details>

## License

LeanNTBench contributors license their original code, formalizations, and written materials under the [Apache License 2.0](LICENSE). Third-party materials retain their respective licenses and attribution notices.
