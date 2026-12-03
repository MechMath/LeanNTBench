/- @problem
id:          NT-0125
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.1.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_8_1_8.lean
status:      staging
targets:     lem_8_1_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/135
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-! ### Isocrystals and the Newton number -/

/-- An **isocrystal** over `K₀ = W(k)[1/p]` (object of `Mod^φ_{K₀}`): a finite-dimensional
`K₀`-vector space `D` with a *bijective* `σ`-semilinear Frobenius `φ`. By Exercise 7.4.10
injectivity already forces bijectivity, but we record the bijectivity hypothesis. -/
structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  /-- the `σ`-semilinear Frobenius -/
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  /-- `φ` is bijective -/
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

/-- [def:8.1.5] Abstract **slope data** for an isocrystal `D` over `K₀`: the Dieudonné–Manin
isoclinic decomposition `D̂ = ⊕_α D̂(α)` over `K̂₀^un` is encoded by a finitely-supported
multiplicity function `mult : ℚ → ℕ` (`mult α = dim_{K̂₀^un} D̂(α)`), with total
`Σ mult α = dim_{K₀} D`. The *slopes* of `D` are the `α` with `mult α ≠ 0`; `mult α` is the
*multiplicity* of the slope `α`. -/
structure SlopeData {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} (D : Isocrystal K0 σ) where
  /-- multiplicity of each rational slope -/
  mult : ℚ → ℕ
  /-- only finitely many nonzero slopes -/
  finiteSupport : (Function.support mult).Finite
  /-- the multiplicities sum to `dim_{K₀} D` -/
  total : ∑ᶠ α : ℚ, mult α = Module.finrank K0 D.carrier

/-- The set of slopes of `D` relative to chosen slope data. -/
def SlopeData.slopes {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : Set ℚ := Function.support s.mult

/-- [def:8.1.5] `D` is **isoclinic** with slope `α₀` if `D ≠ 0` and its only slope is `α₀`
(i.e. `mult` is supported on `{α₀}` and `mult α₀ ≥ 1`). -/
def SlopeData.IsIsoclinic {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) (α0 : ℚ) : Prop :=
  1 ≤ s.mult α0 ∧ ∀ α : ℚ, α ≠ α0 → s.mult α = 0

section BrinonConrad_8_1_8
/-- [lem:8.1.8] If `D₁, D₂` are isoclinic isocrystals with respective slopes `α₁, α₂`, then
`D₁ ⊗ D₂` is isoclinic with slope `α₁ + α₂`. The tensor isocrystal `Dtp` is pinned to be
`D₁ ⊗ D₂` at the slope-data level by the *convolution* of slope multiplicities (the same
pinning used for the tensor clause of Proposition 8.1.9, a consequence of the
Dieudonné–Manin decomposition of a tensor product); the conclusion is that `stp` is
isoclinic of slope `α₁ + α₂`. (Repaired: the previous version pinned `stp` only by total
dimension, which left its multiplicities free and made the statement false.) -/
theorem lem_8_1_8 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0)
    {D1 D2 Dtp : Isocrystal K0 σ}
    (s1 : SlopeData D1) (s2 : SlopeData D2) (stp : SlopeData Dtp)
    (α1 α2 : ℚ) (h1 : s1.IsIsoclinic α1) (h2 : s2.IsIsoclinic α2)
    -- `Dtp = D₁ ⊗ D₂`: slope multiplicities convolve those of `D₁` and `D₂`:
    (hconv : ∀ γ : ℚ, stp.mult γ
        = ∑ᶠ q : ℚ × ℚ, if q.1 + q.2 = γ then s1.mult q.1 * s2.mult q.2 else 0) :
    stp.IsIsoclinic (α1 + α2) := by
  change 1 ≤ stp.mult (α1 + α2) ∧
    ∀ γ : ℚ, γ ≠ α1 + α2 → stp.mult γ = 0
  constructor
  · rw [hconv]
    have hsum :
        (∑ᶠ q : ℚ × ℚ,
          if q.1 + q.2 = α1 + α2 then s1.mult q.1 * s2.mult q.2 else 0) =
          s1.mult α1 * s2.mult α2 := by
      rw [finsum_eq_single _ (α1, α2)]
      · simp
      · intro q hq
        by_cases hq1 : q.1 = α1
        · have hq2 : q.2 ≠ α2 := by
            intro hq2
            apply hq
            ext <;> assumption
          simp [hq1, h2.2 q.2 hq2]
        · simp [h1.2 q.1 hq1]
    rw [hsum]
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ s1.mult α1 * s2.mult α2 := Nat.mul_le_mul h1.1 h2.1
  · intro γ hγ
    rw [hconv]
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    by_cases heq : q.1 + q.2 = γ
    · have hq : q ≠ (α1, α2) := by
        intro h
        subst q
        exact hγ heq.symm
      have hzero : s1.mult q.1 * s2.mult q.2 = 0 := by
        by_cases hq1 : q.1 = α1
        · have hq2 : q.2 ≠ α2 := by
            intro hq2
            apply hq
            ext <;> assumption
          rw [h2.2 q.2 hq2, Nat.mul_zero]
        · rw [h1.2 q.1 hq1, Nat.zero_mul]
      simp [heq, hzero]
    · simp [heq]

end BrinonConrad_8_1_8

end PAdicHodge.Section08
