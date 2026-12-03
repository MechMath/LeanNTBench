/- @problem
id:          NT-0173
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P138b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch5_P138b.lean
status:      in-review
targets:     lem_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/183
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch5_P138b


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ### The degree quadratic form and Lemma 1.2 -/

/-- A function `d : A → ℤ` on an abelian group is a **positive definite quadratic
form** when it is even (`d(-ψ) = d(ψ)`), nonnegative, vanishes only at `0`, and its
associated symmetric form `L(ψ,φ) = d(ψ-φ) - d(φ) - d(ψ)` is `ℤ`-bilinear.  This is
the hypothesis of Lemma (V.1.2) and the property (III.6.3) of the degree map. -/
structure IsPosDefQuadForm {A : Type*} [AddCommGroup A] (d : A → ℤ) : Prop where
  /-- `d` is nonnegative. -/
  nonneg : ∀ ψ, 0 ≤ d ψ
  /-- `d ψ = 0 ↔ ψ = 0`. -/
  eq_zero : ∀ ψ, d ψ = 0 ↔ ψ = 0
  /-- `d` is even: `d(-ψ) = d(ψ)`. -/
  even : ∀ ψ, d (-ψ) = d ψ
  /-- The associated form `L(ψ,φ) = d(ψ-φ)-d(φ)-d(ψ)` is additive in the first slot. -/
  bilin_left : ∀ ψ₁ ψ₂ φ,
    (d (ψ₁ + ψ₂ - φ) - d φ - d (ψ₁ + ψ₂)) =
      (d (ψ₁ - φ) - d φ - d ψ₁) + (d (ψ₂ - φ) - d φ - d ψ₂)

/-- **(V.1.2) Lemma.** Let `A` be an abelian group and `d : A → ℤ` a positive
definite quadratic form. Then for all `ψ, φ ∈ A`,
`|d(ψ-φ) - d(φ) - d(ψ)| ≤ 2√(d(φ)·d(ψ))`. -/
theorem lem_1_2 {A : Type*} [AddCommGroup A] (d : A → ℤ)
    (hd : IsPosDefQuadForm d) (ψ φ : A) :
    |((d (ψ - φ) - d φ - d ψ : ℤ) : ℝ)| ≤ 2 * Real.sqrt ((d φ : ℝ) * (d ψ : ℝ)) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch5

end GTM106Arith_Ch5_P138b
