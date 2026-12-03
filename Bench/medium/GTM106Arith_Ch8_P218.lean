/- @problem
id:          NT-0176
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P218
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch8_P218.lean
status:      in-review
targets:     thm_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/186
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch8_P218


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## §VIII.3 The Descent Procedure -/

/-- (P218, Theorem 3.1, **Descent Theorem**).  *Let `A` be an abelian group with a
(height) function `h : A → ℝ` such that:*
(i)  *for each `Q ∈ A` there is a constant `C₁` (depending on `A` and `Q`) with
     `h(P+Q) ≤ 2 h(P) + C₁` for all `P ∈ A`;*
(ii) *there are an integer `m ≥ 2` and a constant `C₂` (depending on `A`) with
     `h(mP) ≥ m² h(P) − C₂` for all `P ∈ A`;*
(iii)*for every constant `C₃` the set `{P ∈ A : h(P) ≤ C₃}` is finite.*
*Suppose further that for the integer `m` in (ii) the quotient group `A/mA` is
finite.  Then `A` is finitely generated.* -/
theorem thm_3_1
    {A : Type*} [AddCommGroup A] (h : A → ℝ) {m : ℤ} (hm : 2 ≤ m)
    (h_i : ∀ Q : A, ∃ C₁ : ℝ, ∀ P : A, h (P + Q) ≤ 2 * h P + C₁)
    (h_ii : ∃ C₂ : ℝ, ∀ P : A, h (m • P) ≥ (m : ℝ) ^ 2 * h P - C₂)
    (h_iii : ∀ C₃ : ℝ, {P : A | h P ≤ C₃}.Finite)
    (hAmA : Finite (A ⧸ (zsmulAddGroupHom (α := A) m).range)) :
    AddGroup.FG A := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P218
