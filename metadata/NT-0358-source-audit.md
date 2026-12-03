# NT-0358 (Neukirch VI.1 Ex6) — statement repair audit (2026-10-22)

## Defect (machine-verified)

The pre-repair statement took as DATA an arbitrary carrier `I`, hom
`absNorm : I →* ℝ`, subgroup `P`, and homomorphism-like `f`, asserting
norm-one image + the principal-iff-lattice criterion. Two independent
gate-verified counterexamples (archived in `metadata/NT-0358-counterexample.lean`
from `.workspace/tmp/NT0358FinalSolution.lean`; per-file gate exit 0, std-3
axioms, SHA-256 64924d32…) show the abstract hypotheses determine neither the
norm nor the principal subgroup (trivial models satisfy the hypotheses and
refute the conclusion; plus the finite-coordinate witness
`counterexample_to_profinite_principal_clause`).

## Source checked

Neukirch, ANT, Ch. VI §1, Exercises 3–7, printed page 367 (PDF page 376 of
`.workspace/references/source-cache/neukirch.pdf`; visual reference
`.workspace/tmp/NT0358Source-printed367.png`). Exercise 6 fixes a basis of the
totally positive units and an enumeration of the complex places, then asserts
(i) the parameterized idèles form a group, all of absolute norm 1;
(ii) such an idèle is principal iff every (Ẑ,ℝ) unit-exponent coordinate and
every complex-phase coordinate is (the diagonal image of) one integer.

## Repair (2026-10-22, coordinator; draft reviewed from nt0358draft worker)

`Bench/hard_unproved/Neukirch_ANT_VI_1_Ex6.lean` now uses ONLY concrete
constructions (all already in `Common/NumberField/`): `IdeleGroup
(NumberField.RingOfIntegers K) K` (units of Mathlib's actual adele ring),
`principalIdeles`, `ideleAbsNorm`, `PositiveUnitBasis` (retained as data, no
existence asserted), `ZHatGroup`/`intToZHat` (universal profinite completion
model of Ẑ, multiplicative notation), and `parameterizedIdele K B C p` (the
explicit εᵢ^{λᵢ}·φ_𝔭ⱼ(yⱼ) product: canonical profinite powers at finite
places, exp(r·log σ(ε)) at real places, principal-log exp at complex places,
phase exp(2πiy)). Conclusions: (i) the parameterized idèles are EXACTLY the
elements of a subgroup H, all of norm 1; (ii) principal iff every coordinate
is integral (the SAME integer controls both entries of each (Ẑ,ℝ) pair).
No arbitrary I/absNorm/P/f parameters remain; both archived counterexample
models cannot instantiate the repaired signature. Repaired statement compiles
(gate exit 0, 2026-10-22); `lake build Bench` green.
