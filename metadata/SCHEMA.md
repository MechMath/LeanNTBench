# Problem metadata

`Bench/<tier>/*.lean` is the published corpus. `scripts/gen_index.py` validates
all headers and generates `problems.jsonl` and `STATUS.md`; `--check` reports
staleness without writing. Staging helpers are excluded. Explicit file arguments
to `gate.py` can still validate staging problems.

Review status and reference-proof completion are independent. Generating the
index neither grants approval nor certifies a proof.

`interface` accepts `none`, `conditional`, or `concrete`.
`statement_dependencies` records construction modules, not assumptions or an
assessment that the interface is mathematically faithful.
`defects` contains registered current blocking defect codes.
`source_correction` records historical repair claims, which remain subject to
source review. These claims do not count as reviewer approval.

For compatibility, the parser recognizes the six existing historical repair
headers (NT-0299, NT-0302, NT-0305, NT-0319, NT-0339, NT-0358), preserving their
text in `source_correction`. The three existing module-valued interface spellings
normalize to `concrete`, retaining `legacy_interface` and
`statement_dependencies`. Other unknown defect codes/interface values still fail
validation. Indented continuation lines are supported for repair explanations.
No Lean statement bodies are changed by this migration.

The legacy signature guard is still independent of schema validation. At the
schema migration, it reports a pre-existing NT-9039 snapshot discrepancy; this
has not been silently accepted or overwritten. Complete release freezing is a
separate task.
