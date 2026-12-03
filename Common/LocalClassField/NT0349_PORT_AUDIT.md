# NT-0349 local reciprocity dependency audit

The NT-0349 symbol imports `Common.LocalField.WittNormResidueSymbol`, which
constructs the finite local Artin hom from the concrete ASW root field and its
canonical inclusion into `SeparableClosure K`. The transitive import closure
contains 197 `Common` modules. Relative to the PR head `f9018a1`, 190 Common
modules were new or changed. The branch carries exactly those modules, plus
the NT-0349 Bench target and this source documentation. The imported Common
modules contain no `sorry` or new axioms. The Bench exercise proof still has
its existing `sorry`.

The class-formation modules are adapted from upstream revision
`7713795234690681b4406ae198b07aa95e82716a` of
`n-yamaguchi-0729/lean-class-field-theory`. See `SOURCE.md` for file origins and
adaptation notes and `UPSTREAM_LICENSE` for the retained Apache-2.0 license.
The concrete local-field and finite Artin modules build the valuation,
cohomology, and reciprocity data required by the canonical symbol; they do
not assume any conclusion of NT-0349.

Verification: `lake build Bench.hard.Neukirch_ANT_V_3_Ex5` succeeds. An
independent `#print axioms` audit of the concrete local Artin hom, its ASW
root-field embedding, and the Witt symbol reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.
