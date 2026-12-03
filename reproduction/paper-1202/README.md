# LeanNTBench paper data, 2 December 2026

The four systems were evaluated on the 474 problems and 707 public proof obligations of [bench-proved-472-v1](../../Bench/). The [annotated task release](../inputs/annotated-statements.tar.gz) adds natural-language descriptions. Their respective SHA-256 digests for snapshots/release.json are 028370b66137d55b51764cba191118516b34ca079f585550d36a5e098a151c86 and 8fe0ae5275fd25aa51040dc050d79bb925e92cc850b780f4fd3d9b737645e7b2.

## Reproduce the paper tables

From the repository root, run the following using Python 3.8 or later.

    python3 reproduction/paper-1202/check.py

The checker reconstructs all 1,896 rows in [canonical_solver_outcomes.csv](canonical_solver_outcomes.csv) and the counts by topic, area and tier in [coverage.csv](coverage.csv). It validates the model checkpoints, proof hashes and reference receipts. Add --write to regenerate the two tables and the reference summary.

| Sol | Luna | Kimi | DeepSeek | All four | One to three | None |
|---:|---:|---:|---:|---:|---:|---:|
| 438 | 260 | 349 | 310 | 256 | 182 | 36 |

The [input comparison](../../verification/experimental-input-comparison.json) identifies 449 problems on which statement bytes and shared Lean inputs agree with the historical experiment. The checker retains the historical results for those IDs, including 1,317 accepted checkpoints and proof terms in [the historical evidence](../evidence). For the other 25 problems, it replaces all four model outcomes using [100 final job records](revised_results.jsonl), including [40 accepted checkpoints](revised_checkpoints.jsonl) and [their Lean proof terms](revised_proofs.jsonl). This yields 1,357 recorded model/problem successes.

## Model and agent protocol

All recorded launches used Codex CLI 0.167.0. Sol (gpt-6.1-sol) and Luna (gpt-6-luna) used high reasoning effort. Kimi (k3.1-pro) and DeepSeek (deepseek-flash) used max. The [prompt templates](protocol/prompts.json) contain the initial instruction and the continuation message following verifier feedback. The runner fills in the problem ID, hole count and remaining time. The continuation includes the verifier status and available compile/audit diagnostics. On resuming a previous episode the runner may append the restoration note.

The [launch manifest extracts](protocol/runs.jsonl) cover 24 historical and nine revised-input launches, including launches without a retained terminal result. Each provides the binary and runner digests, model settings and original manifest hash. The runner implementations are archived [with the historical evidence](../evidence/runner_versions) and [here for revised inputs](protocol/runner_versions). The manifests configure two cores, a 16 GiB per-process address-space limit and a 7,200-second solving window. Coverage counts accepted submissions under the runner's capped time rule. Sol and Luna had fresh attempts; Kimi continuations carried forward previously charged time, and some prioritized problems already solved by Sol. For Kimi, 21 final agent errors and two exhausted-credential outcomes count as unsolved.

For an independent kernel replay of any counted proof, use the matching offline [707-target image](../../verification/proved-release/README.md) and the following command, substituting its immutable local image ID for IMAGE_ID. The historical replay command without this flag retains its original inputs and image.

    python3 reproduction/replay.py Sol NT-0284 --paper-1202 --image IMAGE_ID

## Reference solutions

The [combined reference summary](references/summary.json) reports complete references for **474/474 problems and 707/707 targets** on the frozen evaluation statements. It combines the 472 [previously verified references](../../verification/references.jsonl) with the two supplementary proofs below. The checker validates their exact target lists, hashes and permitted transitive axioms. The frozen benchmark snapshot, its original 472-file installation and its answer-free solver inputs remain separately identifiable.

All [474 Lean proof files](../../solutions/) have the same filenames as their corresponding benchmark statements.

* **NT-0116.** The [Lean proof](../../solutions/BrinonConrad_Thm_2_2_7.lean) uses 309 additional Lean modules. The [source package](../../solutions/NT-0116/NT0116-complete-proof.tar.gz) includes those modules, the frozen statement, a copy of the proof, provenance, a SHA-256 manifest, and rebuild scripts. The [clean rebuild log](references/NT-0116/rebuild.log) covers the modules and final proof. The [audit](references/NT-0116/audit-fresh.json) matches both original declarations.
* **NT-0195.** The [Lean proof](../../solutions/GTM106_Ch3_Prop_8_1.lean), [proof notes](references/NT-0195/README.md) and [audit](references/NT-0195/audit.json) cover all three original declarations.

To check the two files in this checkout, prepare the pinned Lake dependencies (Lean 4.29.1). The source package checks the release files against the frozen SHA-256 manifests. Its Lean sources and audit are byte-identical to the original proof package. From the repository root run

```bash
release_dir="$PWD"
lake exe cache get
lake build Common
python3 scripts/build_reference_imports.py
mkdir -p .workspace/nt0116
tar -xzf solutions/NT-0116/NT0116-complete-proof.tar.gz -C .workspace/nt0116
(cd .workspace/nt0116/reference-complete && python3 rebuild.py "$release_dir" --jobs 8)
LEAN_PATH="$PWD/.workspace/nt0116/reference-complete/build${LEAN_PATH:+:$LEAN_PATH}" \
  python3 scripts/verify_references.py --ids NT-0116 NT-0195 --stack-kb 131072 --output .workspace/two-references.jsonl
```

To check NT-0195 alone, run the final Python command with `--ids NT-0195`. Only NT-0116 needs the dependency archive.

These reference counts concern formal proofs for the frozen Lean statements. The separate source-fidelity review statuses in the release metadata are unchanged.

Publications use portable paths in the NT-0116 source manifest and the archived reference logs. The Lean source bytes and proof audit results are unchanged.
