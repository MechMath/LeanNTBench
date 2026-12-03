/- @problem
id:          NT-0136
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.1.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_8_1_9.lean
status:      in-review
targets:     prop_8_1_9
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/146
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_8_1_9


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

/-- [def:8.1.7] The **Newton number** of a nonzero isocrystal `D` (with slope data `s`):
`t_N(D) = Σ_α α · mult(α)`, the `y`-coordinate of the right endpoint of the Newton polygon
`P_N(D)`. All corners of `P_N(D)` lie in `ℤ²` since `α · mult(α) ∈ ℤ`; we record `t_N` as a
rational and assert integrality separately when needed. -/
noncomputable def t_N {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : ℚ :=
  ∑ᶠ α : ℚ, α * (s.mult α : ℚ)

section BrinonConrad_8_1_9

/-- [prop:8.1.9] Behaviour of the Newton number under determinant, duality, tensor, and
short exact sequences (the Newton analogue of 8.1.2). The objects `Ddet` (`= det D`), `Dv`
(`= D^∨`), `Dtp` (`= D ⊗ D'`) and a SES `0 → Dse' → Dse → Dse'' → 0` are pinned by genuine
structural data (NOT by the conclusion itself): `Ddet` is the top exterior power, pinned to
be `1`-dimensional with its single slope equal to the *sum of all slopes of `D`* (the
defining property of `det`); `Dv` is pinned by the duality of multiplicities
`sv.mult α = s.mult (-α)`; `Dtp` is pinned by the tensor dimension product; the SES is
pinned by exactness together with additivity of dimensions. From these the four `t_N`
identities are DERIVED. -/
theorem prop_8_1_9 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0)
    {D D' : Isocrystal K0 σ} (s : SlopeData D) (s' : SlopeData D')
    {Ddet Dv Dtp : Isocrystal K0 σ}
    (sdet : SlopeData Ddet) (sv : SlopeData Dv) (stp : SlopeData Dtp)
    {Dse Dse' Dse'' : Isocrystal K0 σ}
    (sse : SlopeData Dse) (sse' : SlopeData Dse') (sse'' : SlopeData Dse'')
    -- a SES of isocrystals over `K₀`:
    (i : Dse'.carrier →ₗ[K0] Dse.carrier) (q : Dse.carrier →ₗ[K0] Dse''.carrier)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    -- `Ddet = det D`: `1`-dimensional with single slope = `Σ_α α·mult(α) = t_N s`:
    (hdetdim : Module.finrank K0 Ddet.carrier = 1)
    (hdetslope : sdet.mult (t_N s) = 1)
    -- `Dv = D^∨`: multiplicities are reflected, `mult_{D^∨}(α) = mult_D(-α)`:
    (hdualmult : ∀ α : ℚ, sv.mult α = s.mult (-α))
    -- `Dtp = D ⊗ D'`: dimension is the product (pins the tensor product numerically):
    (htpdim : Module.finrank K0 Dtp.carrier
                = Module.finrank K0 D.carrier * Module.finrank K0 D'.carrier)
    -- `Dtp`'s slope multiplicities convolve those of `D` and `D'` (slope-additivity 8.1.8):
    (htpmult : ∀ γ : ℚ, stp.mult γ = ∑ᶠ p : ℚ × ℚ, if p.1 + p.2 = γ then s.mult p.1 * s'.mult p.2 else 0)
    -- SES additivity of slope multiplicities (consequence of exactness + DM semisimplicity):
    (haddmult : ∀ α : ℚ, sse.mult α = sse'.mult α + sse''.mult α) :
    t_N sdet = t_N s ∧ t_N sv = - t_N s ∧
    t_N stp = (Module.finrank K0 D.carrier : ℚ) * t_N s'
                + (Module.finrank K0 D'.carrier : ℚ) * t_N s ∧
    t_N sse = t_N sse' + t_N sse'' := by
  sorry

end BrinonConrad_8_1_9

end PAdicHodge.Section08

end BrinonConrad_Prop_8_1_9
