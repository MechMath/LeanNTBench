/- @problem
id:          NT-0358
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 1.Ex6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VI_1_Ex6.lean
status:      in-review
targets:     exercise_1_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/367
upstream:
reviewed_by:
defects:      2026-10-22 statement repair: the abstract (I, absNorm, P, f)
              parameterization made the statement false (two independent
              gate-verified counterexamples archived in
              metadata/NT-0358-counterexample.lean). Repaired to the book's
              concrete idèle data (actual idèle group, absolute norm,
              principal idèles, explicit εᵢ^λᵢ·φ_𝔭(yⱼ) parameterization).
              See metadata/NT-0358-source-audit.md.
-/
import Mathlib
import Common.NumberField.FiniteUnitPower
import Common.NumberField.IdeleAbsNorm
import Common.NumberField.ProfinitePower

namespace Neukirch_ANT_VI_1_Ex6


open scoped Classical
open NumberField
open LeanNTBench.NumberField

namespace Neukirch.Chapter6.Exercises

/-- §1 Exercise 6 (REPAIRED 2026-10-22): Let `𝔭₁,…,𝔭ₛ` be the complex primes
of `K`.  For `y ∈ ℝ`, let `φ_𝔭ⱼ(y)` be the idèle with component `e^{2πiy}` at
`𝔭ⱼ` and `1` elsewhere.  Let `ε₁,…,εₜ` be a `ℤ`-basis of the group of totally
positive units.  `(i)` the idèles `α = ε₁^{λ₁}⋯εₜ^{λₜ} φ_𝔭₁(y₁)⋯φ_𝔭ₛ(yₛ)` with
`λᵢ ∈ Ẑ × ℝ` and `yⱼ ∈ ℝ` form a group, all of absolute norm `‖α‖ = 1`;
`(ii)` `α` is a principal idèle iff `λᵢ ∈ ℤ ⊆ Ẑ × ℝ` and `yⱼ ∈ ℤ ⊆ ℝ`.

Repaired encoding: ALL objects are the concrete constructions of
`Common/NumberField` — the idèle group is the unit group of Mathlib's actual
adele ring (`IdeleGroup (NumberField.RingOfIntegers K) K`), the principal
idèles are the range of the diagonal (`principalIdeles`), the absolute norm is
`ideleAbsNorm`, the totally positive unit basis is `PositiveUnitBasis`
(retained as DATA, without asserting existence), the profinite exponent group
is `ZHatGroup` with its canonical integer completion map `intToZHat`, and
`parameterizedIdele K B C p` is the explicit finite product of the extended
unit powers and the supported complex phases (weight 1 at real places, weight
2 at complex places for the norm; finite factor `Norm(𝔭)^(-ord_𝔭 α)`).

There are no arbitrary carrier, norm, principal-subgroup, or parametrizing-map
hypotheses: the pre-repair abstract version was refuted by two independent
gate-verified counterexamples (metadata/NT-0358-counterexample.lean); the
present statement fixes Exercise 6's content with the book's concrete data.
-/
theorem exercise_1_6 (K : Type) [Field K] [NumberField K] (s t : ℕ)
    (B : PositiveUnitBasis K t)
    (C : Fin s ≃ {v : NumberField.InfinitePlace K //
      NumberField.InfinitePlace.IsComplex v}) :
    (∃ H : Subgroup (IdeleGroup (NumberField.RingOfIntegers K) K),
      (∀ a, a ∈ H ↔ ∃ p : (Fin t → ZHatGroup × ℝ) × (Fin s → ℝ),
        a = parameterizedIdele K B C p) ∧
      (∀ a ∈ H, ideleAbsNorm K a = 1)) ∧
    (∀ p : (Fin t → ZHatGroup × ℝ) × (Fin s → ℝ),
      parameterizedIdele K B C p ∈
        principalIdeles (NumberField.RingOfIntegers K) K ↔
      (∀ i, p.1 i ∈ Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
      (∀ j, p.2 j ∈ Set.range (fun n : ℤ => (n : ℝ)))) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex6
