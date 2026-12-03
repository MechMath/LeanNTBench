/- @problem
id:          NT-0138
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.4.3.5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Thm_4_3_5.lean
status:      in-review
targets:     thm_4_3_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/148
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_4_3_5


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-- The tilt / inverse-perfection `R(A) = lim_{x ↦ xᵖ} A` of an `F_p`-algebra `A`:
sequences `(x₀, x₁, …)` with `x_{i+1}^p = x_i`. This is a perfect `F_p`-algebra,
final among perfect `F_p`-algebras mapping to `A`. (4.2.1 in the source.)

This is exactly Mathlib's `Perfection A p` (`Mathlib.RingTheory.Perfection`,
`{ f : ℕ → A // ∀ n, f (n + 1) ^ p = f n }` with its canonical `CommRing` structure);
we keep the book name `Tilt` as a (reducible) alias. -/
abbrev Tilt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] : Type _ :=
  Perfection A p

/-! For §4.3 onward we fix the abstract data of a `p`-adic field `K`: its absolute
Galois group `G`, the tilt `R = R(O_{C_K}/p)` as a perfect valuation ring of an
algebraically closed field of characteristic `p`, with `G`-action, valuation `v_R`,
residue field `k̄`. -/

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_3_5

/-- [thm:4.3.5] The field `Frac(R)` of characteristic `p` is algebraically closed.
Here `R` is *pinned as the tilt* `R = R(𝒪/p𝒪)` of the ring of integers `𝒪` of an
algebraically closed complete nonarchimedean field `C` of residue characteristic `p`
(the intended instance is `𝒪 = 𝒪_{C_K}`): `𝒪` is a `p`-adically complete valuation
ring (a domain) with `p ≠ 0` not a unit and `Frac(𝒪)` algebraically closed. The
earlier formalization left `R` completely arbitrary, which is false. -/
theorem thm_4_3_5
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (hp0 : (p : 𝒪) ≠ 0) (hpu : ¬ IsUnit (p : 𝒪))
    (C : Type*) [Field C] [Algebra 𝒪 C] [IsFractionRing 𝒪 C] [IsAlgClosed C]
    [CharP (𝒪 ⧸ Ideal.span {(p : 𝒪)}) p]
    [IsDomain (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)}))]
    (FR : Type*) [Field FR] [Algebra (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) FR]
    [IsFractionRing (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) FR] :
    IsAlgClosed FR := by
  sorry

end BrinonConrad_4_3_5

end PAdicHodge.Section04

end BrinonConrad_Thm_4_3_5
