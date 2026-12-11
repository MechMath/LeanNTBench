# NT-0423 and the October installation

The October installation receipt is reproduced here with machine-specific paths removed. It identifies the exact reference source and its compiled Lean module. The current reference has the same source hash. The module was compiled under the file name `FinalSolution-v2` and exports `SilvermanTate_Extra2.statement_a`, `statement_b`, and `statement_c`.

The restored statement was compiled with all three targets tagged. Each target type was compared with the corresponding declaration of the original module using Lean kernel definitional equality. The transitive axiom check covered the module's safe, total declarations. Lean's standalone `leanchecker` also replayed the declarations of the compiled module into its imported environment and exited successfully. The [replay log](kernel-replay.log) records the result. The canonical results are in the NT-0423 entry of `../references.jsonl` and its log in `../reference-logs.tar.gz`.

To rebuild the proof from source, run the normal per-problem verifier from the repository root in the configured Lean environment.

```sh
ulimit -s 524288
python3 scripts/verify_references.py --ids NT-0423 --stack-kb 262144 --output .workspace/NT-0423.jsonl
```

The optional [compiled reference module](https://github.com/MechMath/LeanNTBench/releases/download/paper-v1.0/nt0423-reference.olean.gz) lets Lean replay the original declarations without rebuilding the proof from source. This file contains the reference answer. For a new solver experiment, use the [answer-free benchmark](https://github.com/MechMath/LeanNTBench/releases/download/paper-v1.0/leanntbench-annotated-statements.tar.gz).

From the root of the paper release, use the toolchain in `lean-toolchain` (Lean 4.29.1). On a fresh checkout, run `lake exe cache get` to install the pinned Mathlib dependencies. The following commands download the module, check its SHA-256 against the installation receipt, and replay it with those dependencies:

```sh
set -e
mkdir -p .workspace/nt0423-replay
gh release download paper-v1.0 -R MechMath/LeanNTBench -p nt0423-reference.olean.gz -D .workspace/nt0423-replay --clobber
gzip -dc .workspace/nt0423-replay/nt0423-reference.olean.gz > .workspace/nt0423-replay/FinalSolution-v2.olean
(cd .workspace/nt0423-replay && echo 'fd7d9a866558f2ed80223374092eecf59551bc6a328e14b19c3387bc01f2e597  FinalSolution-v2.olean' | sha256sum -c)
ulimit -s 524288
LEAN_PATH="$PWD/.workspace/nt0423-replay:$(lake env printenv LEAN_PATH)" leanchecker -v '«FinalSolution-v2»'
```
