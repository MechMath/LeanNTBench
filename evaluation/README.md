# Export and grade the evaluation tasks

From the repository root, create and check the answer-free source distribution.

```sh
python3 scripts/release.py check
python3 scripts/release.py export
tar -rf .workspace/releases/benchmark.tar Common/LocalClassField/UPSTREAM_LICENSE
mkdir -p .workspace/eval-export
tar -xf .workspace/releases/benchmark.tar -C .workspace/eval-export
(cd .workspace/eval-export && python3 scripts/release.py check)
```

The archive contains the frozen statements, shared definitions, pinned dependencies and grading code. `SOURCE-MANIFEST.json` identifies the source release, and `EXPORT-MANIFEST.json` contains the exported file hashes. For statements with the later annotations, use the separate [annotated export](../reproduction/inputs/annotated-statements.tar.gz).

The [Docker and replay guide](../verification/proved-release/README.md) describes the Lean environment and a smoke test. Use only the extracted answer-free files as the model's benchmark input.
