/- @problem
id:          NT-0127
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.3.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_8_3_3.lean
status:      in-review
targets:     lem_8_3_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/137
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_8_3_3


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-! ## §8.1 Newton and Hodge polygons -/

/-! ### Filtered vector spaces `Fil_F` and the Hodge number -/

/-- A `Fil_F`-object: a finite-dimensional `F`-vector space `D` with a decreasing,
exhaustive, separated `ℤ`-indexed filtration by `F`-subspaces. (`Fil^i ⊇ Fil^{i+1}`;
`Fil^i = ⊤` for `i ≪ 0`; `Fil^i = ⊥` for `i ≫ 0`.) -/
structure FilVS (F : Type*) [Field F] where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : Module.Finite F carrier]
  /-- the filtration `Fil^i` -/
  Fil : ℤ → Submodule F carrier
  /-- decreasing -/
  antitone : Antitone Fil
  /-- exhaustive: `Fil^i = ⊤` for small `i` -/
  exhaustive : ∃ a : ℤ, Fil a = ⊤
  /-- separated: `Fil^i = ⊥` for large `i` -/
  separated : ∃ b : ℤ, Fil b = ⊥

attribute [instance] FilVS.addCommGroup FilVS.module FilVS.finite

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D) / Fil^{i+1}(D)`. -/
abbrev FilVS.gr {F : Type*} [Field F] (D : FilVS F) (i : ℤ) : Type _ :=
  (D.Fil i) ⧸ (Submodule.comap (D.Fil i).subtype (D.Fil (i + 1)))

/-- [def:8.1.1] The **Hodge number** of a `Fil_F`-object `D`:
`t_H(D) = Σ_{i ∈ ℤ} i · dim_F gr^i(D)`. (The Hodge polygon `P_H(D)` has leftmost
endpoint `(0,0)`, `dim gr^i` segments of slope `i`; its right endpoint is
`(dim D, t_H(D))`. `t_H` is exactly the `y`-coordinate of that right endpoint.) The sum
is finite since only finitely many `gr^i` are nonzero. -/
noncomputable def t_H {F : Type*} [Field F] (D : FilVS F) : ℤ :=
  ∑ᶠ i : ℤ, i * (Module.finrank F (D.gr i) : ℤ)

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

/-- [def:8.2.5] A **`(φ, N)`-module** over `K₀`: an isocrystal `D` over `K₀` together with a
`K₀`-*linear* endomorphism `N : D → D` (the monodromy operator) satisfying the literal
commutation `N ∘ φ = p · (φ ∘ N)`, i.e. `N (φ d) = p • φ (N d)` for all `d`. (Here `p` is
the residue characteristic, supplied as a scalar `p : K₀`.) Nilpotence of `N` is *not*
assumed; it is deduced in Lemma 8.2.8. -/
structure PhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0) where
  /-- underlying isocrystal -/
  iso : Isocrystal.{u, _} K0 σ
  /-- the `K₀`-linear monodromy operator -/
  N : iso.carrier →ₗ[K0] iso.carrier
  /-- the commutation `N φ = p φ N` -/
  comm : ∀ d : iso.carrier, N (iso.φ d) = p • iso.φ (N d)

/-- [def:8.2.5] A **filtered `(φ, N)`-module** over `K`: a `(φ, N)`-module `D` over `K₀`
whose scalar extension `D_K` carries a `Fil_K`-structure. -/
structure FilPhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (K : Type*) [Field K] [Algebra K0 K] where
  /-- underlying `(φ, N)`-module -/
  phiN : PhiNModule.{u, _} K0 σ p
  /-- `Fil_K` structure on `D_K` -/
  filt : FilVS.{u, _} K
  /-- the filtered carrier *is* `D_K = K ⊗_{K₀} D` -/
  scalarExt : filt.carrier ≃ₗ[K] (K ⊗[K0] phiN.iso.carrier)

/-- [def:8.2.9] An object `D ∈ MF^{φ,N}_K` is **weakly admissible** if for all subobjects
`D' ⊆ D` in `MF^{φ,N}_K` (so `D'` is `N`-stable) we have `t_N(D') ≥ t_H(D')`, with equality
for `D' = D`. Subobjects are an abstract family `sub : ι → FilPhiNModule …` (the `N`-stability
is implicit in their being objects of `MF^{φ,N}_K`); `sD` is slope data for `D`. -/
def IsWeaklyAdmissibleN {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {p : K0}
    {K : Type*} [Field K] [Algebra K0 K] (D : FilPhiNModule K0 σ p K)
    {ι : Type*} (sub : ι → FilPhiNModule K0 σ p K)
    (subS : ∀ i, SlopeData (sub i).phiN.iso) (sD : SlopeData D.phiN.iso) : Prop :=
  (∀ i : ι, (t_H (sub i).filt : ℚ) ≤ t_N (subS i)) ∧ (t_N sD = (t_H D.filt : ℚ))

/-! ## §8.3 Twisting and low-dimensional examples -/

section OneDimChar

variable {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
variable {K : Type*} [Field K] [Algebra K0 K]
variable {G : Type*} [Group G]

section BrinonConrad_8_3_3

/-- [lem:8.3.3] The correspondence `η ↦ D_η` from continuous unramified characters of
`G_K` to isomorphism classes of 1-dimensional weakly admissible filtered `(φ,N)`-modules
over `K` with `t_H = 0`. Both sides are modeled at the parameter level given by (8.3.2)
and Example 8.3.2: an unramified character corresponds to an integral unit `lam ∈ W(k)ˣ`
(`ordp lam = 0`) modulo the `℘`-equivalence `lam ∼ σ(c)·lam·c⁻¹`; a 1-dimensional module
`D_lam` is pinned by a basis vector `e` with `φ e = lam • e`, `N = 0`, and filtration
jumping only in degree `0`. The conclusions are genuine content: `D_lam` is weakly
admissible (over its pinned subobject family — in dimension 1 every subobject is `0` or
everything), `t_H(D_lam) = 0` is derived from the filtration shape, and two such modules
are isomorphic as `φ`-modules iff their eigenvalue parameters are `℘`-equivalent — the
injectivity/well-definedness of `η ↦ D_η`. (Repaired: the previous version's conclusions
restated its own pinning hypotheses; the Galois side is now carried via its (8.3.2) unit
parameter instead of an unconstrained `lambdaOf` function. Deviation: the character group
itself is not modeled; (8.3.2) is taken as the parameterization.) -/
theorem lem_8_3_3
    (ordp : K0 → ℤ)                    -- the `p`-adic valuation on `K₀`, pinned:
    (hord_mul : ∀ x y : K0, x ≠ 0 → y ≠ 0 → ordp (x * y) = ordp x + ordp y)
    (hord_p : ordp p = 1) (hp : p ≠ 0)
    (hord_σ : ∀ x : K0, x ≠ 0 → ordp (σ x) = ordp x)
    -- unit parameters of the two unramified characters (via (8.3.2)):
    (lam lam' : K0) (hlam : lam ≠ 0) (hlam' : lam' ≠ 0)
    (hordlam : ordp lam = 0) (hordlam' : ordp lam' = 0)
    -- the modules `D_lam`, `D_lam'`, pinned by their parameters:
    (Dlam Dlam' : FilPhiNModule K0 σ p K)
    (hdim : Module.finrank K0 Dlam.phiN.iso.carrier = 1)
    (hdim' : Module.finrank K0 Dlam'.phiN.iso.carrier = 1)
    (e : Dlam.phiN.iso.carrier) (he : e ≠ 0)
    (e' : Dlam'.phiN.iso.carrier) (he' : e' ≠ 0)
    (hφe : Dlam.phiN.iso.φ e = lam • e) (hφe' : Dlam'.phiN.iso.φ e' = lam' • e')
    (hN : Dlam.phiN.N = 0)
    (hFil0 : Dlam.filt.Fil 0 = ⊤) (hFil1 : Dlam.filt.Fil 1 = ⊥)
    -- slope datum, pinned by the 1-dimensional slope formula of Example 8.3.2:
    (sD : SlopeData Dlam.phiN.iso)
    (hslope : t_N sD = (ordp lam : ℚ))
    -- subobject family: in dimension 1 every subobject is `0` or all of `D_lam`:
    {ι : Type*} (sub : ι → FilPhiNModule K0 σ p K)
    (subS : ∀ i, SlopeData (sub i).phiN.iso)
    (hsubtriv : ∀ i : ι,
      (t_H (sub i).filt = 0 ∧ t_N (subS i) = 0) ∨
      (t_H (sub i).filt = t_H Dlam.filt ∧ t_N (subS i) = t_N sD)) :
    -- conclusions: weak admissibility, `t_H = 0`, and the isomorphism criterion:
    IsWeaklyAdmissibleN Dlam sub subS sD ∧
    t_H Dlam.filt = 0 ∧
    ((∃ f : Dlam.phiN.iso.carrier ≃ₗ[K0] Dlam'.phiN.iso.carrier,
        ∀ x, f (Dlam.phiN.iso.φ x) = Dlam'.phiN.iso.φ (f x)) ↔
      (∃ c : K0, c ≠ 0 ∧ lam' = σ c * lam * c⁻¹)) := by
  sorry

end BrinonConrad_8_3_3

end OneDimChar

end PAdicHodge.Section08

end BrinonConrad_Lem_8_3_3
