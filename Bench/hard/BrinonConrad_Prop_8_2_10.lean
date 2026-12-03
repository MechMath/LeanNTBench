/- @problem
id:          NT-0151
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.2.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_8_2_10.lean
status:      in-review
targets:     prop_8_2_10
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/161
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_8_2_10


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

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

section BrinonConrad_8_2_10

/-- [prop:8.2.10] If `0 → D' → D → D'' → 0` is a short exact sequence in `MF^{φ,N}_K` and
any two of the three terms are weakly admissible then so is the third. Beyond `t_H`/`t_N`
additivity, the three subobject families are linked exactly as in the book's proof: every
subobject of `D'` *is* a subobject of `D` (`hup'`), every subobject of `D''` pulls back
along `q` to a subobject of `D` with strictly additive invariants (`hdown''`, using
strictness of `q`), and every subobject `D₁ ⊆ D` splits against the sequence via
`D₁' = D₁ ∩ D'`, `D₁'' = D₁/D₁'` with `t_H` sub-additive (the bijective-morphism
inequality) and `t_N` additive (`hsplit`). (Repaired: previously the three families were
unrelated, making the 2-out-of-3 statement false.) -/
theorem prop_8_2_10 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    (D D' D'' : FilPhiNModule K0 σ p K)
    {ι ι' ι'' : Type*}
    (sub : ι → FilPhiNModule K0 σ p K) (subS : ∀ i, SlopeData (sub i).phiN.iso)
    (sub' : ι' → FilPhiNModule K0 σ p K) (subS' : ∀ i, SlopeData (sub' i).phiN.iso)
    (sub'' : ι'' → FilPhiNModule K0 σ p K) (subS'' : ∀ i, SlopeData (sub'' i).phiN.iso)
    (sD : SlopeData D.phiN.iso) (sD' : SlopeData D'.phiN.iso) (sD'' : SlopeData D''.phiN.iso)
    -- SES on underlying `(φ,N)`-modules:
    (i : D'.phiN.iso.carrier →ₗ[K0] D.phiN.iso.carrier)
    (q : D.phiN.iso.carrier →ₗ[K0] D''.phiN.iso.carrier)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    -- additivity of `t_H`, `t_N` along the SES (pins the SES structure):
    (hHadd : (t_H D.filt : ℚ) = (t_H D'.filt : ℚ) + (t_H D''.filt : ℚ))
    (hNadd : t_N sD = t_N sD' + t_N sD'')
    -- subobjects of `D'` are subobjects of `D` (same invariants):
    (hup' : ∀ i' : ι', ∃ i : ι,
      t_H (sub i).filt = t_H (sub' i').filt ∧ t_N (subS i) = t_N (subS' i'))
    -- subobjects of `D''` pull back along the strict quotient `q`:
    -- `0 → D' → q⁻¹(D₁'') → D₁'' → 0` with additive invariants:
    (hdown'' : ∀ i'' : ι'', ∃ i : ι,
      t_H (sub i).filt = t_H D'.filt + t_H (sub'' i'').filt ∧
      t_N (subS i) = t_N sD' + t_N (subS'' i''))
    -- every subobject `D₁ ⊆ D` splits as `D₁' = D₁ ∩ D'` and `D₁'' = D₁/D₁' ⊆ D''`,
    -- with `t_H` sub-additive and `t_N` additive:
    (hsplit : ∀ i : ι, ∃ (i' : ι') (i'' : ι''),
      (t_H (sub i).filt ≤ t_H (sub' i').filt + t_H (sub'' i'').filt) ∧
      t_N (subS i) = t_N (subS' i') + t_N (subS'' i'')) :
    (IsWeaklyAdmissibleN D sub subS sD ∧ IsWeaklyAdmissibleN D'' sub'' subS'' sD''
        → IsWeaklyAdmissibleN D' sub' subS' sD') ∧
    (IsWeaklyAdmissibleN D sub subS sD ∧ IsWeaklyAdmissibleN D' sub' subS' sD'
        → IsWeaklyAdmissibleN D'' sub'' subS'' sD'') ∧
    (IsWeaklyAdmissibleN D' sub' subS' sD' ∧ IsWeaklyAdmissibleN D'' sub'' subS'' sD''
        → IsWeaklyAdmissibleN D sub subS sD) := by
  sorry

end BrinonConrad_8_2_10

end PAdicHodge.Section08

end BrinonConrad_Prop_8_2_10
