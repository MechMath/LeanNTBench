# NT-0319 (Neukirch IV.6 Ex20) — statement repair audit (2026-10-22)

## Defect (machine-verified)

The pre-repair statement took as a HYPOTHESIS an abstract `Pmod : GModulation G`
merely identified pointwise with stabilizer abelianizations
(`hP : IsPiAbModulation G Pmod ιP`). That package does not pin the πᵃᵇ maps to
the actual transfer/inclusion, and the statement was FALSE:

- `metadata/NT-0319-counterexample.lean` (archived from
  `.workspace/tmp/NT0319Counterexample.lean`, gate exit 0, std-3 axioms):
  `NT0319R3StatementAudit.exact_statement_false` negates the EXACT pre-repair
  Bench theorem type on the concrete group A5 × Ẑ (all premises constructed).
- `metadata/NT-0319-kernel-obstruction.lean` (archived from
  `.workspace/tmp/NT0319R4KernelObstruction.lean`, gate exit 0, std-3 axioms):
  `NT0319R4KernelObstruction.no_kernel_map` — no map with the required
  universal-norm kernel exists against the abstractly-hypothesized Pmod.

## Repair (2026-10-22, coordinator)

`Bench/hard_unproved/Neukirch_ANT_IV_6_Ex20.lean`: the abstract
`(Pmod, ιP, hP)` hypothesis package is replaced by the CONCRETE canonical
πᵃᵇ-modulation `piAbModulation G` of `Common.ClassField.PiAbModulation`
(Exercise 12's construction: objectwise topological abelianization of point
stabilizers; pull = transfer (Verlagerung), push = inclusion-induced — the
book p.308: "f* is given by the inclusion G_L ⊆ G_K, and f_* by the transfer
Ver"). The Â-side hypothesis (`IsUniversalNormCompletion`) is UNCHANGED, as
directed. The repaired statement compiles (gate exit 0, 2026-10-22).

## Source checked

Neukirch, ANT, Ch. IV §6: Exercise 12 (book p. 308, scan
`.workspace/references/source-cache/p318.png`), Exercise 20 (book p. 310, scan
`p320.png`): "Under the hypotheses of exercise 18 and 19 one obtains a
canonical homomorphism of G-modulations A → πᵃᵇ whose kernel is the
G-modulation NA of universal norms (see exercise 13). It induces an
isomorphism Â ≅ πᵃᵇ of the completion Â of A (see exercise 14)."

## SECOND ROUND (2026-10-22): the repaired statement is ALSO refuted

`metadata/NT-0319-counterexample-v2.lean` (archived from
`.workspace/tmp/NT0319R5CurrentAuthorityBlocker.lean`, SHA-256 4c484c2a…):
`NT0319R5CurrentAuthority.exact_repaired_statement_false` negates the CURRENT
(post-repair, eb250f9cd4) Bench statement with the concrete `piAbModulation G`.
Coordinator-independent gate: exit 0 (164.8 s), axioms [propext, Classical.choice,
Quot.sound], no sorry/admit.

The model: G = A5 × Ẑ, with an extra Mackey-functor summand invisible to the
CYCLIC deck groups that Common's `Hyp19` tests (norm-index 1 on cyclic maps),
but failing at the A5-regular cover (index 2 ≠ 60), leaving 2-torsion in Â(pt)
while piAb(pt) = (A5×Ẑ)^ab = Ẑ is torsion-free — no injective Ψ exists.
Common's GModulation/Hyp18/Hyp19 are faithful to Neukirch's printed
definitions (checked against scans p317/p319/p320.png) — so the printed
Exercise 20 fails as stated, unless Hyp19 is read at ALL Galois maps.

Proposed second-round repair (worker analysis, .workspace/tmp/NT0319LStatus-20261022.md):
strengthen Hyp19 to `Hyp19All` (norm-index = degree AND ker push =
⨆_σ range(σ*−1) at all Galois maps; `Hyp19All → Hyp19` verified in
.workspace/tmp/NT0319LRepairSpec.lean, gate exit 0). Draft repaired statement
+ model-dies verification in progress (.workspace/tmp/NT0319LRepairedV2Statement.lean).
HELD pending user decision.

## THIRD ROUND (2026-10-23, user-approved): Hyp19 → Hyp19All applied

`Common/ClassField/Modulation.lean` gained `IV_6_ex19.Hyp19All` (all Galois
maps: norm index = `#(deck)^ab` — the book's own formula — and push kernel =
⨆_σ range(σ*−1)); the Bench statement's `h19` now uses it. `Hyp19All → Hyp19`
verified in `.workspace/tmp/NT0319LRepairSpec.lean`; the A5-model dies under
Hyp19All (`.workspace/tmp/NT0319LModelDeath.lean`, `augmented_not_hyp19All`,
gate exit 0, std-3). Repaired statement compiles (gate exit 0); `lake build
Bench` green. Proof groundwork already verified:
`.workspace/tmp/NT0319LLevelIso.lean` (level-isomorphism core). Proof
dispatched.
