/- @problem
id:          NT-0115
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.2.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Prop_8_2_2.lean
status:      staging
targets:     prop_8_2_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/124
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

/-- [def:8.1.7] The **Newton number** of a nonzero isocrystal `D` (with slope data `s`):
`t_N(D) = Σ_α α · mult(α)`, the `y`-coordinate of the right endpoint of the Newton polygon
`P_N(D)`. All corners of `P_N(D)` lie in `ℤ²` since `α · mult(α) ∈ ℤ`; we record `t_N` as a
rational and assert integrality separately when needed. -/
noncomputable def t_N {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : ℚ :=
  ∑ᶠ α : ℚ, α * (s.mult α : ℚ)

/-- A **filtered `φ`-module** `D` over `K` (object of `MF^φ_K`): an isocrystal `D` over
`K₀` together with a `Fil_K`-structure on the scalar extension `D_K = K ⊗_{K₀} D`. We carry
`K` as a `K₀`-algebra (`[Algebra K0 K]`), the isocrystal `iso`, and the filtered object
`filt` whose carrier is required to be `D_K = K ⊗_{K₀} iso.carrier`. -/
structure FilPhiModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0)
    (K : Type*) [Field K] [Algebra K0 K] where
  /-- underlying isocrystal over `K₀` -/
  iso : Isocrystal.{u, _} K0 σ
  /-- the `Fil_K` structure, on `D_K = K ⊗_{K₀} D` -/
  filt : FilVS.{u, _} K
  /-- the filtered carrier *is* `D_K = K ⊗_{K₀} D` -/
  scalarExt : filt.carrier ≃ₗ[K] (K ⊗[K0] iso.carrier)

/-- The Hodge number of a filtered `φ`-module is the Hodge number of its filtered scalar
extension `D_K`. -/
noncomputable def FilPhiModule.tH {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    {K : Type*} [Field K] [Algebra K0 K] (D : FilPhiModule K0 σ K) : ℤ :=
  t_H D.filt

/-- The Newton number of a filtered `φ`-module (relative to slope data on its isocrystal). -/
noncomputable def FilPhiModule.tN {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    {K : Type*} [Field K] [Algebra K0 K] (D : FilPhiModule K0 σ K)
    (s : SlopeData D.iso) : ℚ := t_N s

/-- [def:8.2.1] A filtered `φ`-module `D` over `K` is **weakly admissible** if
`t_N(D') ≥ t_H(D')` for all subobjects `D' ⊆ D` in `MF^φ_K`, with equality when `D' = D`.
Subobjects are modelled as an abstract family `sub : ι → FilPhiModule K0 σ K` of
sub-`φ`-modules with slope data, distinguishing the index `top` corresponding to `D' = D`.
The condition `D' = D` for `i = top` is recorded by `htop`. -/
def IsWeaklyAdmissible {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    {K : Type*} [Field K] [Algebra K0 K] (D : FilPhiModule K0 σ K)
    {ι : Type*} (sub : ι → FilPhiModule K0 σ K) (ssub : ∀ i, SlopeData (sub i).iso)
    (sD : SlopeData D.iso) : Prop :=
  (∀ i : ι, ((sub i).tH : ℚ) ≤ (sub i).tN (ssub i)) ∧ (D.tN sD = (D.tH : ℚ))

section BrinonConrad_8_2_2

/-- [prop:8.2.2] `D ∈ MF^φ_K` is weakly admissible iff its dual `D^∨` is weakly admissible.
Besides the duality identities `t_H(D^∨) = -t_H(D)`, `t_N(D^∨) = -t_N(D)`, the dual `Dv` is
pinned by the subobject↔quotient correspondence of the book's proof: subobjects of `D^∨`
correspond bijectively (via `e : ι ≃ ιv`) to quotients of `D`, i.e. to subobjects `D₁ ⊆ D`,
with `t_H((D/D₁)^∨) = t_H(D₁) - t_H(D)` and `t_N((D/D₁)^∨) = t_N(D₁) - t_N(D)` (additivity
along `0 → D₁ → D → D/D₁ → 0` composed with negation under duality). The `↔` is then
derived. (Repaired: the previous version carried unrelated subobject families, making the
equivalence false.) -/
theorem prop_8_2_2 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0)
    {K : Type*} [Field K] [Algebra K0 K] (D Dv : FilPhiModule K0 σ K)
    {ι : Type*} (sub : ι → FilPhiModule K0 σ K) (ssub : ∀ i, SlopeData (sub i).iso)
    (sD : SlopeData D.iso)
    {ιv : Type*} (subv : ιv → FilPhiModule K0 σ K) (ssubv : ∀ i, SlopeData (subv i).iso)
    (sDv : SlopeData Dv.iso)
    -- duality pinning `Dv = D^∨`:
    (hHdual : (Dv.tH : ℚ) = - (D.tH : ℚ)) (hNdual : Dv.tN sDv = - D.tN sD)
    -- the subobject↔quotient duality correspondence: `subv (e i) = (D / sub i)^∨`:
    (e : ι ≃ ιv)
    (hHcorr : ∀ i : ι, (subv (e i)).tH = (sub i).tH - D.tH)
    (hNcorr : ∀ i : ι, (subv (e i)).tN (ssubv (e i)) = (sub i).tN (ssub i) - D.tN sD) :
    IsWeaklyAdmissible D sub ssub sD ↔ IsWeaklyAdmissible Dv subv ssubv sDv := by
  constructor
  · intro hD
    constructor
    · intro j
      let i := e.symm j
      have hji : e i = j := e.apply_symm_apply j
      have hsub := hD.1 i
      have hH : ((subv (e i)).tH : ℚ) =
          (sub i).tH - (D.tH : ℚ) := by
        exact_mod_cast hHcorr i
      calc
        ((subv j).tH : ℚ) = ((subv (e i)).tH : ℚ) := by rw [hji]
        _ = (sub i).tH - (D.tH : ℚ) := hH
        _ ≤ (sub i).tN (ssub i) - D.tN sD := by
          rw [hD.2]
          exact sub_le_sub_right hsub (D.tH : ℚ)
        _ = (subv (e i)).tN (ssubv (e i)) := (hNcorr i).symm
        _ = (subv j).tN (ssubv j) := by rw [hji]
    · calc
        Dv.tN sDv = -D.tN sD := hNdual
        _ = -(D.tH : ℚ) := by rw [hD.2]
        _ = (Dv.tH : ℚ) := hHdual.symm
  · intro hDv
    constructor
    · intro i
      have hsub := hDv.1 (e i)
      have hH : ((subv (e i)).tH : ℚ) =
          (sub i).tH - (D.tH : ℚ) := by
        exact_mod_cast hHcorr i
      have hN := hNcorr i
      have htotal : D.tN sD = (D.tH : ℚ) := by
        linarith [hDv.2, hHdual, hNdual]
      linarith
    · have htotal : D.tN sD = (D.tH : ℚ) := by
        linarith [hDv.2, hHdual, hNdual]
      linarith [hHdual, hNdual, htotal]

end BrinonConrad_8_2_2

end PAdicHodge.Section08
