# LeanNTBench

[LeanNTBench paper on arXiv](https://arxiv.org/abs/2612.16713)

LeanNTBench contains 474 problems drawn from 12 number theory textbooks and monographs, paired with English proofs and verified Lean 4 solutions. The problems contain 707 formal proof obligations.

**[Browse the problems by book or ID](informal-proofs/README.md)** · **[Download the benchmark](https://github.com/MechMath/LeanNTBench/releases/download/paper-v1.0/leanntbench-annotated-statements.tar.gz)**

For new experiments, the download provides answer-free Lean statements with natural-language descriptions.

| Directory | Contents |
|---|---|
| [Bench](Bench/) | The 474 Lean statements used in the evaluation, grouped by difficulty. |
| [informal-proofs](informal-proofs/) | English proofs, with links to each problem’s Lean statement and solution. |
| [solutions](solutions/) | The 474 Lean reference solutions. Each main file has the same name as its statement. |
| [results](results/) | Four-model results for every problem and coverage by topic and difficulty. |

For an example, NT-0001 asks for two identities involving sums of integer parts. Read the [statement](Bench/easy/Apostol_Ch3_Ex25.lean), [English proof](informal-proofs/proofs/NT-0001.md), or [Lean proof](solutions/Apostol_Ch3_Ex25.lean).

To build the Lean project or reproduce the tables, check out the [complete paper release](https://github.com/MechMath/LeanNTBench/tree/paper-v1.0) with `git switch --detach paper-v1.0` and follow the [reproduction instructions](https://github.com/MechMath/LeanNTBench/blob/paper-v1.0/reproduction/paper-1202/README.md).

## License

LeanNTBench contributors license their original code, formalizations, and written materials under the [Apache License 2.0](LICENSE). Third-party materials retain their respective licenses and attribution notices.
