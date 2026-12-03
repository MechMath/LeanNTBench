# NT-0187 source scope

Silverman, The Arithmetic of Elliptic Curves, second edition, Chapter VII
opening conventions (printed p.185), and Theorem 7.1 (printed p.201).
The original book PDF used for review is .workspace/tmp/recovered/silverman-aec-nt0195.pdf,
PDF page indices 203 and 219.

The chapter assumes completeness for a discrete valuation and perfectness
of both the base field and residue field. It does not impose local
compactness or a finite residue field. The previous
IsNonarchimedeanLocalField input therefore restricted the source.
Common.LocalField.CompleteDiscrete now expresses precisely a complete
valuation topology with discrete valuation ring of integers, without
assuming finite residue. The two perfectness assumptions occur explicitly
in the theorem binder, so Lean does not silently drop section variables.

The theorem now lists both the existential and universal Tate-prime
conditions, matching the source's “some (all)” formulation. Infinitely
many positive prime-to-residue-characteristic torsion levels are expressed
by unboundedness in the natural numbers. Good reduction is that of the
actual minimal Weierstrass equation. Torsion and Tate modules are actual
points killed by multiplication and compatible sequences, respectively,
and the inertia action comes from the chosen valuation extension to the
algebraic closure. No unramifiedness or equivalence is assumed.

Validation: independent Lean 4.29.1 elaboration with autoImplicit=false
passes, with only the intended theorem proof-hole warning. The new Common
module compiles without proof holes. This repairs the statement, not its
reference proof. External review and acceptance remain separate.


## Verified standalone proof installed (2026-10-28)

`solutions/GTM106Arith_Ch7_P201.lean` now proves the exact reviewed statement.
Installed SHA-256: `2263070e5c12085d110c1902721e021aef9946ec1489dbb7b94379cf04a7325d`.
Official installed compile, hole scan, target axiom audit, and statement guard
all exited 0. The target uses exactly `propext`, `Classical.choice`, and
`Quot.sound`; an independent complete-header comparison binds the installed
file to the authority and protected snapshot. Proof logic and attribution are
preserved. Full evidence is under
`.workspace/remaining-20261027/scratch/integrator/NT0187-master-install-v1/`
(`report.md`, `installed-*.stdout`, `installed-*.stderr`, `installed-*.json`,
and `installed-exact-header.json`). The earlier proof-hole validation above
describes the historical statement-repair stage, not the completed solution.
The statement is reclassified unchanged into `Bench/hard/`.
