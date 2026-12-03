# NT-0423 and the October installation

The October installation receipt is reproduced here with machine-specific paths removed. It identifies the exact reference source and its compiled Lean module. The current reference has the same source hash. The module was compiled under the file name `FinalSolution-v2` and exports `SilvermanTate_Extra2.statement_a`, `statement_b`, and `statement_c`.

The restored statement was compiled with all three targets tagged. Each target type was compared with the corresponding declaration of the original module using Lean kernel definitional equality. The transitive axiom check covered the module's safe, total declarations. Lean's standalone `leanchecker` also replayed the declarations of the compiled module into its imported environment and exited successfully. The [replay log](kernel-replay.log) records the result. The canonical results are in the NT-0423 entry of `../references.jsonl` and its log in `../reference-logs.tar.gz`.

To rebuild the proof from source, run the normal per-problem verifier from the repository root in the configured Lean environment.

```sh
ulimit -s 524288
python3 scripts/verify_references.py --ids NT-0423 --stack-kb 262144 --output .workspace/NT-0423.jsonl
```

To replay the original compiled declarations against the pinned imports, use the separately supplied **reference** asset of this release. The statement-only archive excludes this asset.

```sh
mkdir -p .workspace/nt0423-replay
gh release download bench-proved-472-v1 -R EonMath/LeanNTBench -p nt0423-reference.olean.gz -D .workspace/nt0423-replay
gzip -dc .workspace/nt0423-replay/nt0423-reference.olean.gz > .workspace/nt0423-replay/FinalSolution-v2.olean
(cd .workspace/nt0423-replay && echo 'fd7d9a866558f2ed80223374092eecf59551bc6a328e14b19c3387bc01f2e597  FinalSolution-v2.olean' | sha256sum -c)
ulimit -s 524288
LEAN_PATH="$PWD/.workspace/nt0423-replay:$(lake env printenv LEAN_PATH)" leanchecker -v '«FinalSolution-v2»'
```
