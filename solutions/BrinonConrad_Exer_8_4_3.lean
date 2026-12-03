/- @problem
id:          NT-0143
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.8.4.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_8_4_3.lean
status:      in-review
targets:     exer_8_4_3_1, exer_8_4_3_2, exer_8_4_3_3, exer_8_4_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/153
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_8_4_3


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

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

/-! ## §8.4 Exercises -/

/-- Realizing data pinning a slope datum `s` to the Frobenius of an isocrystal `Δ`: an
internal decomposition `Dec` (Lemma 8.1.11) into independent spanning φ-stable pieces of
the prescribed multiplicities, where the slope-`α` piece (`α = num/den` in lowest terms)
contains a spanning finitely generated `R`-lattice `latt α` carried by `φ^[den]` onto the
same `R`-span as `p^{num} · latt α` — the Dieudonné–Manin "`φ^{den} ∼ p^{num}`"
characterization of slope `α` (`R` = ring of integers of `K₀`, supplied as a DVR with
fraction field `K₀` at use sites). This is the data that ties an abstract `SlopeData` to
`φ`. -/
structure SlopeRealization {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    (Δ : Isocrystal K0 σ) (s : SlopeData Δ)
    (R : Type*) [CommRing R] [Algebra R K0] [Module R Δ.carrier]
    [IsScalarTower R K0 Δ.carrier] (p : K0) where
  /-- the isoclinic pieces -/
  Dec : ℚ → Submodule K0 Δ.carrier
  /-- piece dimensions realize the multiplicities -/
  rank_eq : ∀ α : ℚ, Module.finrank K0 (Dec α) = s.mult α
  /-- the pieces span -/
  spanning : (⨆ α : ℚ, Dec α) = ⊤
  /-- the pieces are independent -/
  indep : iSupIndep Dec
  /-- each piece is φ-stable -/
  phi_stable : ∀ (α : ℚ) (x : Δ.carrier), x ∈ Dec α → Δ.φ x ∈ Dec α
  /-- a lattice in each piece -/
  latt : ℚ → Submodule R Δ.carrier
  latt_fg : ∀ α : ℚ, (latt α).FG
  latt_le : ∀ α : ℚ, (latt α : Set Δ.carrier) ⊆ (Dec α : Set Δ.carrier)
  latt_span : ∀ α : ℚ, Submodule.span K0 (latt α : Set Δ.carrier) = Dec α
  /-- `φ^{den}` carries the lattice exactly onto `p^{num} · latt α` -/
  phi_pow_eq : ∀ α : ℚ,
    Submodule.span R ((⇑Δ.φ)^[α.den] '' (latt α : Set Δ.carrier))
      = Submodule.span R ((p ^ α.num • ·) '' (latt α : Set Δ.carrier))

open scoped Classical

section BrinonConrad_8_4_3

/-- [exer:8.4.3(1)] **Coefficients in `F`.** For `F/ℚ_p` finite and linearly disjoint
from `K`, the objects `D ∈ ^{w.a.}MF^{φ,N}_K` corresponding to semistable characters
`ρ : G_K → F^×` satisfy: `N_D = 0` (so `D` is crystalline), `t_H(D) = r·[F:ℚ_p]` for the
unique filtration jump `r`, and `D` is isoclinic of slope
`[F₀:ℚ_p]·ord_{FK₀}(λ)/[F:ℚ_p]` where `φ(e) = λe` for an `FK₀`-basis vector `e`. The
`FK₀ = F ⊗ K₀`-line structure, Frobenius semilinearity over `FK₀`, the Frobenius
eigenvalue `lam`, the valuation `ordFK0`
(multiplicative, `ord(p) = e(F)`, and tied to a genuine DVR of integers `RFK` with
uniformizer `πFK`: nonnegativity = integrality and adic determination, ruling out exotic
multiplicative homs), nilpotence of `N` (Lemma 8.2.8), and a
`SlopeRealization` pinning `sD` to `φ` are all carried.  The source DVR maps into
`RFK`, the two embeddings into `FK₀` commute, and Frobenius preserves the extended valuation.
Finite generation of the realized source lattices then identifies their homothety exponents
with the extended valuation and hence with the book's normalized eigenvalue
formula. (Repaired: previously the source and coefficient DVRs could define unrelated
valuations, so the stated slope need not be a realized slope.) -/
theorem exer_8_4_3_1 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]   -- `F/ℚ_p` finite (ℚ stand-in)
    (D : FilPhiNModule K0 σ p K)
    -- `FK₀ = F ⊗_{ℚ_p} K₀` modelled as a field (linear disjointness), `D` a line over it:
    (FK0 : Type*) [Field FK0] [Algebra K0 FK0] [Algebra F FK0]
    [Module FK0 D.phiN.iso.carrier]
    [Module.Finite FK0 D.phiN.iso.carrier]
    [IsScalarTower K0 FK0 D.phiN.iso.carrier]
    (hFK0dim : Module.finrank FK0 D.phiN.iso.carrier = 1)
    -- The coefficient-field Frobenius extends `σ` and acts semilinearly on `D`.
    (σFK0 : FK0 ≃+* FK0)
    (hσFK0 : ∀ c : K0,
        σFK0 (algebraMap K0 FK0 c) = algebraMap K0 FK0 (σ c))
    (hσF : ∀ c : F, σFK0 (algebraMap F FK0 c) = algebraMap F FK0 c)
    (hφsemilin : ∀ (a : FK0) (x : D.phiN.iso.carrier),
        D.phiN.iso.φ (a • x) = σFK0 a • D.phiN.iso.φ x)
    (degF eF f0deg : ℕ) (hdegF : 0 < degF) (heF : 0 < eF) (hf0 : 0 < f0deg)
    (hdegfac : degF = eF * f0deg)                       -- `[F:ℚ_p] = e(F)·[F₀:ℚ_p]`
    (hFK0deg : Module.finrank K0 FK0 = degF)            -- `[FK₀ : K₀] = [F:ℚ_p]`
    (r : ℤ) (slope : ℚ) (sD : SlopeData D.phiN.iso)
    -- `F`-linear functoriality: `N` is `FK₀`-linear:
    (hNlin : ∀ (a : FK0) (x : D.phiN.iso.carrier), D.phiN.N (a • x) = a • D.phiN.N x)
    -- `N` is nilpotent (Lemma 8.2.8):
    (hNnilp : IsNilpotent D.phiN.N)
    -- the unique nonzero graded piece sits in degree `r`, of `K`-dimension `[F:ℚ_p]`:
    (hgrUniq : ∀ j : ℤ, j ≠ r → Module.finrank K (D.filt.gr j) = 0)
    (hgrAt : Module.finrank K (D.filt.gr r) = degF)
    -- Frobenius eigenvalue over `FK₀` (the 1-dimensional `FK₀`-structure):
    (lam : FK0) (hlam : lam ≠ 0)
    (e : D.phiN.iso.carrier) (he : e ≠ 0)
    (hφe : D.phiN.iso.φ e = lam • e)
    -- pinned valuation on `FK₀`, normalized with `ord(p) = e(F)`:
    (ordFK0 : FK0 → ℤ)
    (hord_mul : ∀ x y : FK0, x ≠ 0 → y ≠ 0 → ordFK0 (x * y) = ordFK0 x + ordFK0 y)
    (hord_add : ∀ x y : FK0, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (ordFK0 x) (ordFK0 y) ≤ ordFK0 (x + y))
    (hord_p : ordFK0 (algebraMap K0 FK0 p) = eF)
    -- `ordFK0` is pinned to a genuine discrete valuation: `RFK` is the ring of integers
    -- of `FK₀` (a DVR with fraction field `FK₀`), nonnegativity = integrality, and
    -- `ordFK0` is determined adically by a uniformizer `πFK`:
    (RFK : Type*) [CommRing RFK] [IsDomain RFK] [IsDiscreteValuationRing RFK]
    [Algebra RFK FK0] [IsFractionRing RFK FK0]
    (hordFK_int : ∀ x : FK0, x ≠ 0 → (0 ≤ ordFK0 x ↔ ∃ y : RFK, algebraMap RFK FK0 y = x))
    (πFK : RFK) (hπFK : Irreducible πFK)
    (hordFK_unif : ∀ x : FK0, x ≠ 0 → ∃ (n : ℤ) (u : RFK), IsUnit u ∧
        x = (algebraMap RFK FK0 πFK) ^ n * algebraMap RFK FK0 u ∧
        ordFK0 x = n * ordFK0 (algebraMap RFK FK0 πFK))
    -- the slope value, pinned by `[F₀:ℚ_p]·ord_{FK₀}(λ)/[F:ℚ_p]`:
    (hslopeval : slope = (f0deg : ℚ) * (ordFK0 lam : ℚ) / (degF : ℚ))
    -- slope data pinned to `φ` by a realizing decomposition over the integers of `K₀`:
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R D.phiN.iso.carrier] [IsScalarTower R K0 D.phiN.iso.carrier]
    -- The coefficient valuation extends the source valuation ring.  The commuting
    -- square identifies the two embeddings of `R` in `FK₀`.
    (sourceToCoeff : R →+* RFK)
    (hsource_comm : ∀ x : R,
      algebraMap RFK FK0 (sourceToCoeff x) =
        algebraMap K0 FK0 (algebraMap R K0 x))
    (hpR : ∃ π : R, Irreducible π ∧ algebraMap R K0 π = p)
    (real : SlopeRealization D.phiN.iso sD R p)
    -- Frobenius preserves the extended valuation, as it does on the unramified
    -- source field in the book.
    (hord_sigma : ∀ x : FK0, x ≠ 0 → ordFK0 (σFK0 x) = ordFK0 x) :
    -- conclusions: `N = 0`, the `t_H` formula, and isoclinicity of the pinned slope:
    D.phiN.N = 0 ∧ t_H D.filt = r * degF ∧ sD.IsIsoclinic slope := by
  have hNzero : D.phiN.N = 0 := by
    let NFK : D.phiN.iso.carrier →ₗ[FK0] D.phiN.iso.carrier :=
      { toFun := D.phiN.N
        map_add' := D.phiN.N.map_add
        map_smul' := hNlin }
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hFK0dim NFK
    obtain ⟨n, hn⟩ := hNnilp
    have hpow : ∀ m : ℕ, (D.phiN.N ^ m) e = (c ^ m) • e := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih]
          change NFK (c ^ m • e) = _
          rw [hc]
          simp [pow_succ, smul_smul, mul_comm]
    have hcpow : c ^ n = 0 := by
      have hz : (D.phiN.N ^ n) e = 0 := by rw [hn]; rfl
      rw [hpow] at hz
      exact (smul_eq_zero.mp hz).resolve_right he
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero hcpow
    apply LinearMap.ext
    intro x
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hFK0dim he x
    rw [← ha, hNlin]
    change a • NFK e = _
    rw [hc, hc0]
    simp
  refine ⟨hNzero, ?_, ?_⟩
  · unfold t_H
    rw [finsum_eq_single _ r]
    · simp [hgrAt]
    · intro j hj
      rw [hgrUniq j hj]
      simp
  · let eMap : FK0 →ₗ[FK0] D.phiN.iso.carrier :=
      LinearMap.toSpanSingleton FK0 D.phiN.iso.carrier e
    have eMap_bij : Function.Bijective eMap := by
      constructor
      · exact LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton FK0 he)
      · intro x
        obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hFK0dim he x
        exact ⟨a, ha⟩
    let eEquiv : FK0 ≃ₗ[FK0] D.phiN.iso.carrier :=
      LinearEquiv.ofBijective eMap eMap_bij
    have eEquiv_one : eEquiv 1 = e := by
      exact LinearMap.toSpanSingleton_apply_one FK0 D.phiN.iso.carrier e
    have coord_smul (a : FK0) (x : D.phiN.iso.carrier) :
        eEquiv.symm (a • x) = a * eEquiv.symm x := by
      rw [map_smul]
      rfl
    have source_ord_nonneg (a : R) (ha : a ≠ 0) :
        0 ≤ ordFK0 (algebraMap K0 FK0 (algebraMap R K0 a)) := by
      apply (hordFK_int _ ?_).2
      · exact ⟨sourceToCoeff a, hsource_comm a⟩
      · simpa using (RingHom.injective (algebraMap K0 FK0)).ne
          ((IsLocalization.injective K0 (by exact fun x hx => hx)).ne ha)
    have latticeBound (L : Submodule R D.phiN.iso.carrier) (hL : L.FG)
        (hL0 : L ≠ ⊥) :
        ∃ B : ℤ, (∃ y ∈ L, y ≠ 0 ∧ ordFK0 (eEquiv.symm y) = B) ∧
          ∀ x ∈ L, x ≠ 0 → B ≤ ordFK0 (eEquiv.symm x) := by
      obtain ⟨S0, hS0fin, hS0span⟩ := Submodule.fg_def.mp hL
      let S : Set D.phiN.iso.carrier := {x ∈ S0 | x ≠ 0}
      have hSfin : S.Finite := hS0fin.subset (fun _ hx => hx.1)
      have hSspan : Submodule.span R S = L := by
        rw [← hS0span]
        apply le_antisymm
        · exact Submodule.span_mono (fun _ hx => hx.1)
        · rw [Submodule.span_le]
          intro x hx
          by_cases hx0 : x = 0
          · subst x; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨hx, hx0⟩
      have hSne : S.Nonempty := by
        by_contra h
        have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
        rw [hSempty, Submodule.span_empty] at hSspan
        exact hL0 hSspan.symm
      let val : D.phiN.iso.carrier → ℤ := fun x => ordFK0 (eEquiv.symm x)
      have hvalne : (hSfin.image val).toFinset.Nonempty :=
        (Set.Finite.toFinset_nonempty (hSfin.image val)).mpr (Set.image_nonempty.mpr hSne)
      let B : ℤ := (hSfin.image val).toFinset.inf' hvalne id
      obtain ⟨v, hv, hvB⟩ := Finset.exists_mem_eq_inf' hvalne id
      have hvimg : v ∈ val '' S := (Set.Finite.mem_toFinset (hSfin.image val)).mp hv
      obtain ⟨y, hyS, hyval⟩ := hvimg
      refine ⟨B, ⟨y, hSspan ▸ Submodule.subset_span hyS, hyS.2, ?_⟩, ?_⟩
      · change val y = B
        exact hyval.trans hvB.symm
      · intro x hx hx0
        rw [← hSspan] at hx
        refine Submodule.span_induction
          (p := fun y _ => y = 0 ∨ B ≤ ordFK0 (eEquiv.symm y))
          ?_ ?_ ?_ ?_ hx |>.resolve_left hx0
        · intro y hy
          right
          have hmem : val y ∈ val '' S := ⟨y, hy, rfl⟩
          have hle := Finset.inf'_le (s := (hSfin.image val).toFinset) id
            ((Set.Finite.mem_toFinset (hSfin.image val)).mpr hmem)
          exact hle
        · exact Or.inl rfl
        · intro x y hxmem hymem ihx ihy
          by_cases hxzero : x = 0
          · rw [hxzero]; simpa using ihy
          by_cases hyzero : y = 0
          · rw [hyzero]; exact Or.inr (by simpa using ihx.resolve_left hxzero)
          by_cases hxy : x + y = 0
          · exact Or.inl hxy
          right
          rw [map_add]
          exact le_trans (le_min (ihx.resolve_left hxzero) (ihy.resolve_left hyzero))
            (hord_add _ _
              (by intro h; exact hxzero (eEquiv.symm.injective (by simpa using h)))
              (by intro h; exact hyzero (eEquiv.symm.injective (by simpa using h)))
              (by
                intro h
                apply hxy
                apply eEquiv.symm.injective
                simpa only [map_add, map_zero] using h))
        · intro a x hxmem ih
          by_cases hxzero : x = 0
          · exact Or.inl (by simp [hxzero])
          by_cases ha : a = 0
          · simp [ha]
          right
          have hscalar : eEquiv.symm (a • x) =
              algebraMap K0 FK0 (algebraMap R K0 a) * eEquiv.symm x := by
            rw [show a • x = algebraMap K0 FK0 (algebraMap R K0 a) • x by
              rw [← IsScalarTower.algebraMap_smul K0 a x,
                ← IsScalarTower.algebraMap_smul FK0 (algebraMap R K0 a) x]]
            exact coord_smul _ _
          rw [hscalar, hord_mul]
          · exact le_trans (ih.resolve_left hxzero)
              (le_add_of_nonneg_left (source_ord_nonneg a ha))
          · simpa using (RingHom.injective (algebraMap K0 FK0)).ne
              ((IsLocalization.injective K0 (by exact fun x hx => hx)).ne ha)
          · intro h
            exact hxzero (eEquiv.symm.injective (by simpa using h))
    have hdimK0 : Module.finrank K0 D.phiN.iso.carrier = degF := by
      calc
        Module.finrank K0 D.phiN.iso.carrier =
            Module.finrank K0 FK0 * Module.finrank FK0 D.phiN.iso.carrier :=
          (Module.finrank_mul_finrank K0 FK0 D.phiN.iso.carrier).symm
        _ = degF := by rw [hFK0deg, hFK0dim, mul_one]
    have hslope_simpl : slope = (ordFK0 lam : ℚ) / (eF : ℚ) := by
      rw [hslopeval, hdegfac]
      norm_num
      field_simp
    have hsupport : ∀ α : ℚ, sD.mult α ≠ 0 → α = slope := by
      intro α hα
      have hspan : Submodule.span K0 (real.latt α : Set D.phiN.iso.carrier) ≠ ⊥ := by
        rw [real.latt_span α]
        intro hbot
        have hrank0 : Module.finrank K0 (real.Dec α) = 0 := by rw [hbot, finrank_bot]
        rw [real.rank_eq α] at hrank0
        exact hα hrank0
      have hord_one : ordFK0 1 = 0 := by
        have h := hord_mul 1 1 one_ne_zero one_ne_zero
        have : ordFK0 1 = ordFK0 1 + ordFK0 1 := by simpa only [mul_one] using h
        omega
      have hiter : ∀ n : ℕ, ∃ c : FK0, c ≠ 0 ∧
          (⇑D.phiN.iso.φ)^[n] e = c • e ∧
          ordFK0 c = (n : ℤ) * ordFK0 lam := by
        intro n
        induction n with
        | zero => exact ⟨1, one_ne_zero, by simp, by simpa using hord_one⟩
        | succ n ih =>
          obtain ⟨c, hc0, hc, hordc⟩ := ih
          refine ⟨σFK0 c * lam, mul_ne_zero ((map_ne_zero σFK0).2 hc0) hlam, ?_, ?_⟩
          · rw [Function.iterate_succ_apply', hc, hφsemilin, hφe, smul_smul]
          · rw [hord_mul _ _ ((map_ne_zero σFK0).2 hc0) hlam,
              hord_sigma c hc0, hordc]
            push_cast
            ring
      obtain ⟨c, hc0, hc, hordc⟩ := hiter α.den
      have hv : ordFK0 c = α.num * (eF : ℤ) := by
        obtain ⟨π, hπ, hπp⟩ := hpR
        have hp0 : p ≠ 0 := by
          rw [← hπp]
          simpa using (IsLocalization.injective K0 (by exact fun x hx => hx)).ne hπ.ne_zero
        have hL0 : real.latt α ≠ ⊥ := by
          intro hbot
          apply hspan
          rw [hbot]
          simp
        obtain ⟨B, ⟨y0, hy0mem, hy0, hy0B⟩, hB⟩ :=
          latticeBound (real.latt α) (real.latt_fg α) hL0
        have hord_inv (x : FK0) (hx : x ≠ 0) : ordFK0 x⁻¹ = -ordFK0 x := by
          have h := hord_mul x x⁻¹ hx (inv_ne_zero hx)
          rw [mul_inv_cancel₀ hx, hord_one] at h
          omega
        have hord_pow (x : FK0) (hx : x ≠ 0) : ∀ n : ℕ,
            ordFK0 (x ^ n) = (n : ℤ) * ordFK0 x := by
          intro n
          induction n with
          | zero => simpa using hord_one
          | succ n ih =>
            rw [pow_succ, hord_mul _ _ (pow_ne_zero n hx) hx, ih]
            push_cast
            ring
        have hord_zpow (x : FK0) (hx : x ≠ 0) (z : ℤ) :
            ordFK0 (x ^ z) = z * ordFK0 x := by
          cases z with
          | ofNat n => simpa using hord_pow x hx n
          | negSucc n =>
            rw [zpow_negSucc, hord_inv _ (pow_ne_zero (n + 1) hx), hord_pow x hx (n + 1)]
            have hn : (Int.negSucc n : ℤ) = -(n + 1 : ℤ) := by omega
            rw [hn]
            push_cast
            ring
        have scaledSpanMin (q : FK0) (hq : q ≠ 0) :
            let Q := Submodule.span R ((q • ·) '' (real.latt α : Set D.phiN.iso.carrier))
            (∃ y ∈ Q, y ≠ 0 ∧ ordFK0 (eEquiv.symm y) = ordFK0 q + B) ∧
            ∀ y ∈ Q, y ≠ 0 → ordFK0 q + B ≤ ordFK0 (eEquiv.symm y) := by
          dsimp
          constructor
          · refine ⟨q • y0, Submodule.subset_span ⟨y0, hy0mem, rfl⟩,
              (smul_ne_zero hq hy0), ?_⟩
            rw [coord_smul, hord_mul q _ hq]
            · rw [hy0B]
            · intro hz
              exact hy0 (eEquiv.symm.injective (by simpa using hz))
          · intro y hy hyne
            refine (Submodule.span_induction
              (p := fun z _ => z = 0 ∨ ordFK0 q + B ≤ ordFK0 (eEquiv.symm z))
              ?_ (Or.inl rfl) ?_ ?_ hy).resolve_left hyne
            · intro z hz
              obtain ⟨x, hx, rfl⟩ := hz
              by_cases hx0 : x = 0
              · left
                exact congrArg (fun t => q • t) hx0 |>.trans (smul_zero q)
              right
              rw [coord_smul, hord_mul q _ hq]
              · simpa [add_comm] using add_le_add_left (hB x hx hx0) (ordFK0 q)
              · intro h
                exact hx0 (eEquiv.symm.injective (by simpa using h))
            · intro x y hxmem hymem ihx ihy
              by_cases hx0 : x = 0
              · rw [hx0]; simpa using ihy
              by_cases hy0' : y = 0
              · rw [hy0']; exact Or.inr (by simpa using ihx.resolve_left hx0)
              by_cases hxy : x + y = 0
              · exact Or.inl hxy
              right
              rw [map_add]
              exact le_trans (le_min (ihx.resolve_left hx0) (ihy.resolve_left hy0'))
                (hord_add _ _
                  (by intro h; exact hx0 (eEquiv.symm.injective (by simpa using h)))
                  (by intro h; exact hy0' (eEquiv.symm.injective (by simpa using h)))
                  (by intro h; exact hxy (eEquiv.symm.injective (by simpa [map_add] using h))))
            · intro a x hxmem ih
              by_cases hx0 : x = 0
              · exact Or.inl (by simp [hx0])
              by_cases ha : a = 0
              · simp [ha]
              right
              have hs : eEquiv.symm (a • x) =
                  algebraMap K0 FK0 (algebraMap R K0 a) * eEquiv.symm x := by
                rw [show a • x = algebraMap K0 FK0 (algebraMap R K0 a) • x by
                  rw [← IsScalarTower.algebraMap_smul K0 a x,
                    ← IsScalarTower.algebraMap_smul FK0 (algebraMap R K0 a) x]]
                exact coord_smul _ _
              rw [hs, hord_mul]
              · exact le_trans (ih.resolve_left hx0)
                  (le_add_of_nonneg_left (source_ord_nonneg a ha))
              · simpa using (RingHom.injective (algebraMap K0 FK0)).ne
                  ((IsLocalization.injective K0 (by exact fun x hx => hx)).ne ha)
              · intro h; exact hx0 (eEquiv.symm.injective (by simpa using h))
        have hphi_val : ∀ x : D.phiN.iso.carrier, x ≠ 0 →
            ordFK0 (eEquiv.symm ((⇑D.phiN.iso.φ)^[α.den] x)) =
              ordFK0 c + ordFK0 (eEquiv.symm x) := by
          intro x hx
          obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hFK0dim he x
          have ha0 : a ≠ 0 := by intro h; subst a; simp at ha; exact hx ha.symm
          rw [← ha]
          have hiter_smul : ∀ n : ℕ, (⇑D.phiN.iso.φ)^[n] (a • e) =
              (σFK0^[n] a) • (⇑D.phiN.iso.φ)^[n] e := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih, hφsemilin,
                Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hecoord : eEquiv.symm e = 1 := by
            apply eEquiv.injective
            simpa [eEquiv_one]
          rw [hiter_smul, hc, smul_smul, coord_smul, coord_smul, hecoord, mul_one]
          have hsigma0 : (σFK0^[α.den]) a ≠ 0 := by
            simpa using Function.Injective.ne (Function.Injective.iterate σFK0.injective α.den) ha0
          have hsigma_iter_aux : ∀ n : ℕ,
              ordFK0 ((σFK0^[n]) a) = ordFK0 a := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              have hn0 : (σFK0^[n]) a ≠ 0 := by
                intro h
                apply ha0
                exact (Function.Injective.iterate σFK0.injective n) (by simpa using h)
              exact (hord_sigma _ hn0).trans ih
          have hsigma_iter := hsigma_iter_aux α.den
          simp only [mul_one]
          have hm : ordFK0 ((σFK0^[α.den]) a * c) =
              ordFK0 ((σFK0^[α.den]) a) + ordFK0 c := hord_mul _ _ hsigma0 hc0
          rw [hm, hsigma_iter]
          omega
        have imageSpanMin (f : D.phiN.iso.carrier → D.phiN.iso.carrier) (q : FK0)
            (hq : q ≠ 0) (hfzero : f 0 = 0) (hf0 : ∀ x, x ≠ 0 → f x ≠ 0)
            (hfval : ∀ x, x ≠ 0 →
              ordFK0 (eEquiv.symm (f x)) = ordFK0 q + ordFK0 (eEquiv.symm x)) :
            let Q := Submodule.span R (f '' (real.latt α : Set D.phiN.iso.carrier))
            (∃ y ∈ Q, y ≠ 0 ∧ ordFK0 (eEquiv.symm y) = ordFK0 q + B) ∧
            ∀ y ∈ Q, y ≠ 0 → ordFK0 q + B ≤ ordFK0 (eEquiv.symm y) := by
          dsimp
          constructor
          · refine ⟨f y0, Submodule.subset_span ⟨y0, hy0mem, rfl⟩, hf0 y0 hy0, ?_⟩
            rw [hfval y0 hy0, hy0B]
          · intro y hy hyne
            refine (Submodule.span_induction
              (p := fun z _ => z = 0 ∨ ordFK0 q + B ≤ ordFK0 (eEquiv.symm z))
              ?_ (Or.inl rfl) ?_ ?_ hy).resolve_left hyne
            · intro z hz
              obtain ⟨x, hx, rfl⟩ := hz
              by_cases hx0 : x = 0
              · left; rw [hx0, hfzero]
              right
              rw [hfval x hx0]
              simpa [add_comm] using add_le_add_left (hB x hx hx0) (ordFK0 q)
            · intro x y hxmem hymem ihx ihy
              by_cases hx0 : x = 0
              · rw [hx0]; simpa using ihy
              by_cases hy0' : y = 0
              · rw [hy0']; exact Or.inr (by simpa using ihx.resolve_left hx0)
              by_cases hxy : x + y = 0
              · exact Or.inl hxy
              right
              rw [map_add]
              exact le_trans (le_min (ihx.resolve_left hx0) (ihy.resolve_left hy0'))
                (hord_add _ _
                  (by intro h; exact hx0 (eEquiv.symm.injective (by simpa using h)))
                  (by intro h; exact hy0' (eEquiv.symm.injective (by simpa using h)))
                  (by intro h; exact hxy (eEquiv.symm.injective (by simpa [map_add] using h))))
            · intro a x hxmem ih
              by_cases hx0 : x = 0
              · exact Or.inl (by simp [hx0])
              by_cases ha : a = 0
              · simp [ha]
              right
              have hs : eEquiv.symm (a • x) =
                  algebraMap K0 FK0 (algebraMap R K0 a) * eEquiv.symm x := by
                rw [show a • x = algebraMap K0 FK0 (algebraMap R K0 a) • x by
                  rw [← IsScalarTower.algebraMap_smul K0 a x,
                    ← IsScalarTower.algebraMap_smul FK0 (algebraMap R K0 a) x]]
                exact coord_smul _ _
              rw [hs, hord_mul]
              · exact le_trans (ih.resolve_left hx0)
                  (le_add_of_nonneg_left (source_ord_nonneg a ha))
              · simpa using (RingHom.injective (algebraMap K0 FK0)).ne
                  ((IsLocalization.injective K0 (by exact fun x hx => hx)).ne ha)
              · intro h; exact hx0 (eEquiv.symm.injective (by simpa using h))
        have hcmin := imageSpanMin ((⇑D.phiN.iso.φ)^[α.den]) c hc0
          (by simp) (fun x hx h => hx ((Function.Injective.iterate D.phiN.iso.bij.1 α.den)
            (by simpa using h))) hphi_val
        have hpmin := scaledSpanMin (algebraMap K0 FK0 (p ^ α.num))
          (by simpa using (RingHom.injective (algebraMap K0 FK0)).ne (zpow_ne_zero α.num hp0))
        rw [real.phi_pow_eq α] at hcmin
        have hsmulP (x : D.phiN.iso.carrier) :
            (p ^ α.num) • x = (algebraMap K0 FK0 (p ^ α.num)) • x := by
          rw [IsScalarTower.algebraMap_smul FK0 (p ^ α.num) x]
        have hspanP :
            Submodule.span R ((p ^ α.num • ·) ''
              (real.latt α : Set D.phiN.iso.carrier)) =
            Submodule.span R (((algebraMap K0 FK0 (p ^ α.num)) • ·) ''
              (real.latt α : Set D.phiN.iso.carrier)) := by
          congr 1
          ext z
          constructor <;> rintro ⟨x, hx, rfl⟩
          · exact ⟨x, hx, (hsmulP x).symm⟩
          · exact ⟨x, hx, hsmulP x⟩
        rw [hspanP] at hcmin
        obtain ⟨⟨yc, hycmem, hyc0, hycval⟩, hcLower⟩ := hcmin
        obtain ⟨⟨yp, hypmem, hyp0, hypval⟩, hpLower⟩ := hpmin
        have hminEq : ordFK0 c + B =
            ordFK0 (algebraMap K0 FK0 (p ^ α.num)) + B := by
          apply le_antisymm
          · calc
              ordFK0 c + B ≤ ordFK0 (eEquiv.symm yp) := hcLower yp hypmem hyp0
              _ = _ := hypval
          · calc
              ordFK0 (algebraMap K0 FK0 (p ^ α.num)) + B ≤
                  ordFK0 (eEquiv.symm yc) := hpLower yc hycmem hyc0
              _ = _ := hycval
        have hpord : ordFK0 (algebraMap K0 FK0 (p ^ α.num)) =
            α.num * (eF : ℤ) := by
          rw [map_zpow₀]
          exact (hord_zpow _ (by simpa using (RingHom.injective (algebraMap K0 FK0)).ne hp0) α.num).trans
            (by rw [hord_p])
        rw [hpord] at hminEq
        omega
      have hden : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_nz
      have heFq : (eF : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt heF)
      rw [hslope_simpl, ← α.num_div_den]
      field_simp
      have hv' : (α.den : ℤ) * ordFK0 lam = α.num * (eF : ℤ) := hordc.symm.trans hv
      exact_mod_cast hv'.symm
    have hmult_slope_pos : 1 ≤ sD.mult slope := by
      by_contra hnot
      have hz : sD.mult slope = 0 := by omega
      have hall : ∀ α : ℚ, sD.mult α = 0 := by
        intro α
        by_contra hα
        have hα' : sD.mult α ≠ 0 := by omega
        have : α = slope := hsupport α hα'
        subst α
        exact hα' hz
      have htotal0 : ∑ᶠ α : ℚ, sD.mult α = 0 := by simp [hall]
      rw [sD.total, hdimK0] at htotal0
      omega
    exact ⟨hmult_slope_pos, fun α hne ↦ by
      by_contra hα
      exact hne (hsupport α hα)⟩

/-- [exer:8.4.3(2)] If `V ∈ Rep_F(G_K)` is semistable then the multiplicity of each
Hodge–Tate weight is a multiple of `[F:ℚ_p]`: if `D ∈ MF^{φ,N}_K` carries an `F`-action
then every `gr^r(D_K)` has `K`-dimension a multiple of `[F:ℚ_p]`. The `F`-structure on
`D_K` is pinned: `degF` is `[F:ℚ_p]` (`hdegF'`), and `F` acts on `D_K` through the
compositum field `FK = F ⊗_{ℚ_p} K` (a field by the book's linear-disjointness
hypothesis) acting `K`-linearly with `[FK:K] = [F:ℚ_p]`, preserving the filtration.
(Repaired: previously `degF` was an arbitrary positive integer unlinked to `F`, and the
`F`-action neither acted on the filtration steps nor interacted with `K`, making the
divisibility false. Deviation: linear disjointness is modeled by carrying the compositum
`FK` as a field through which the `F`-action factors.) -/
theorem exer_8_4_3_2 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    (degF : ℕ) (hdegF : 0 < degF)
    (hdegF' : degF = Module.finrank ℚ F)                 -- `degF = [F:ℚ_p]` (ℚ stand-in)
    -- the compositum `FK = F ⊗_{ℚ_p} K`, a field acting `K`-linearly on `D_K`:
    (FK : Type*) [Field FK] [Algebra K FK] [Algebra F FK]
    [Module FK D.filt.carrier] [IsScalarTower K FK D.filt.carrier]
    (hFKdeg : Module.finrank K FK = degF)                -- `[FK : K] = [F:ℚ_p]`
    -- the filtration steps are `FK`-stable (in particular `F`-stable):
    (hFilStable : ∀ (i : ℤ) (c : FK), ∀ x ∈ D.filt.Fil i, c • x ∈ D.filt.Fil i) :
    ∀ r : ℤ, (degF : ℤ) ∣ (Module.finrank K (D.filt.gr r) : ℤ) := by
  intro r
  let U : Submodule FK D.filt.carrier :=
    { carrier := D.filt.Fil r
      zero_mem' := (D.filt.Fil r).zero_mem
      add_mem' := fun hx hy ↦ (D.filt.Fil r).add_mem hx hy
      smul_mem' := fun c x hx ↦ hFilStable r c x hx }
  let V : Submodule FK D.filt.carrier :=
    { carrier := D.filt.Fil (r + 1)
      zero_mem' := (D.filt.Fil (r + 1)).zero_mem
      add_mem' := fun hx hy ↦ (D.filt.Fil (r + 1)).add_mem hx hy
      smul_mem' := fun c x hx ↦ hFilStable (r + 1) c x hx }
  have hU : Module.finrank K (D.filt.Fil r) =
      degF * Module.finrank FK U := by
    change Module.finrank K U = _
    rw [← hFKdeg, Module.finrank_mul_finrank K FK U]
  have hV : Module.finrank K
      (Submodule.comap (D.filt.Fil r).subtype (D.filt.Fil (r + 1))) =
      degF * Module.finrank FK V := by
    have hle : D.filt.Fil (r + 1) ≤ D.filt.Fil r := D.filt.antitone (by omega)
    let e : V ≃ₗ[K] Submodule.comap (D.filt.Fil r).subtype (D.filt.Fil (r + 1)) :=
      { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun x ↦ rfl
        right_inv := fun x ↦ rfl
        map_add' := fun x y ↦ rfl
        map_smul' := fun c x ↦ rfl }
    rw [← e.finrank_eq]
    change Module.finrank K V = _
    rw [← hFKdeg, Module.finrank_mul_finrank K FK V]
  have hquot := (Submodule.comap (D.filt.Fil r).subtype
    (D.filt.Fil (r + 1))).finrank_quotient_add_finrank
  rw [hV, hU] at hquot
  have hVU : Module.finrank FK V ≤ Module.finrank FK U := by
    apply Nat.le_of_mul_le_mul_left _ hdegF
    omega
  have heq : Module.finrank K (D.filt.gr r) =
      degF * (Module.finrank FK U - Module.finrank FK V) := by
    change Module.finrank K ((D.filt.Fil r) ⧸
      Submodule.comap (D.filt.Fil r).subtype (D.filt.Fil (r + 1))) = _
    rw [Nat.mul_sub_left_distrib]
    omega
  refine ⟨(Module.finrank FK U - Module.finrank FK V : ℕ), ?_⟩
  exact_mod_cast heq

/-- [exer:8.4.3(3)] **`t_H`/`t_N` formulas for `F`-linear `2`-dim objects over `ℚ_p`.** For
`K = ℚ_p` and `V ∈ Rep_F(G_{ℚ_p})` `2`-dimensional semistable with Hodge–Tate weights
`{0, r}` (`r > 0`), the object `D = D_st(V)` over `F` has `F`-linear `φ` with characteristic
polynomial `f(X) = X² + aX + b ∈ F[X]` (`b ≠ 0`), and one has `t_H(D) = r·[F:ℚ_p]`,
`t_N(D) = [F₀:ℚ_p]·ord_F(b)`, whence `r = ord_F(b)/e(F)` and **`b ∈ p^r 𝒪_F^×`**
(`ord_F(b) = e(F)·r`). We carry the valuation `ordF`, ramification `eF`, residue degree
`f0deg`, the coefficients `a, b`, slope data `sD`, the genuine pinning `t_H(D)=r[F:ℚ_p]` and
`t_N(sD)=[F₀:ℚ_p]·ord_F(b)`, and conclude `r = ord_F b / e(F)` and the integrality
`ord_F b = e(F)·r` (i.e. `b ∈ p^r 𝒪_F^×`). -/
theorem exer_8_4_3_3 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    (hdim2 : Module.finrank K0 D.phiN.iso.carrier = 2)
    (degF eF f0deg : ℕ) (hdegF : 0 < degF) (heF : 0 < eF)
    (hdegfac : degF = eF * f0deg)                       -- `[F:ℚ_p] = e(F)·[F₀:ℚ_p]`
    (ordF : F → ℤ) (a b : F) (hb : b ≠ 0)
    (r : ℤ) (hr : 0 < r) (sD : SlopeData D.phiN.iso)
    -- genuine pinning of the two invariants (NOT the conclusion):
    (hH : t_H D.filt = r * degF)
    (hN : t_N sD = (f0deg : ℚ) * (ordF b : ℚ))
    -- weak admissibility forces `t_H = t_N` (right endpoints agree):
    (hwa : (t_H D.filt : ℚ) = t_N sD) :
    -- conclusions: the slope formula and `b ∈ p^r 𝒪_F^×`:
    (ordF b = (eF : ℤ) * r) := by
  rw [hH, hN] at hwa
  norm_num [hdegfac] at hwa
  have hf0 : 0 < f0deg := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hdegfac
    omega
  have hf0q : (f0deg : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf0)
  have hq : (ordF b : ℚ) = (eF : ℚ) * (r : ℚ) := by
    apply (mul_left_cancel₀ hf0q)
    calc
      (f0deg : ℚ) * (ordF b : ℚ) = (r : ℚ) * ((eF : ℚ) * (f0deg : ℚ)) := hwa.symm
      _ = (f0deg : ℚ) * ((eF : ℚ) * (r : ℚ)) := by ring
  exact_mod_cast hq

/-- [exer:8.4.3(4)] **`F`-linear analogue of Theorem 8.3.6.** For `K = ℚ_p` and `F/ℚ_p`
finite, the 2-dimensional `F`-linear crystalline representations of `G_{ℚ_p}` with
Hodge–Tate weights `{0, r}` (`r > 0`), not a direct sum of two `F^×`-valued characters,
are parameterized by `f(X) = X² + aX + b ∈ F[X]` with `ord_F(b) = e(F)·r`; reducibility
over `F` is equivalent to `f` having a unit root in `𝒪_F^×`. Mirroring the repaired
Theorem 8.3.6: `(a, b)` is pinned to the `F`-linear `φ` by Cayley–Hamilton; `ordF` is
pinned by multiplicativity and `ordF(p_F) = e(F)` where `p_F ∈ F` realizes the action of
`p`; the filtration jumps exactly at `{0, r}` and the filtration step is pinned to be
the `K`-span of an `F`-line `F·v` (NOT a `K`-line: for `[F:ℚ_p] > 1` the latter is
impossible and would make the hypotheses vacuous); weak admissibility over φ-stable
`F`-lines is carried; non-splitness `hnotsplit` (the filtration step is not the span of
a φ-stable `F`-line, mirroring Theorem 8.3.6) excludes direct sums of two characters;
and `N = 0` (crystalline) is a hypothesis. Conclusions: `φ` is non-scalar,
and reducibility (a weakly admissible φ-stable `F`-line, i.e. a unit-eigenvalue
eigenline) ⇔ `f` has a unit root. (Repaired round 3: the filtration-step conditions now
quantify over `F`-lines and `hnotsplit` was added — previously `hwa_fil` was vacuous for
`[F:ℚ_p] > 1` and scalar `φ` gave a countermodel. Deviation: `N = 0` is hypothesized rather than
concluded — from nilpotence alone the conclusion `N = 0` would be falsified by the
2-dimensional semistable non-crystalline objects of Proposition 8.3.8, which satisfy all
the other pinning hypotheses; the exercise classifies *crystalline* objects, where
`N = 0` is part of the setting. The 2-dimensionality is over `F`, correcting the
original's `dim_{K₀} = 2`.) -/
theorem exer_8_4_3_4 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (D : FilPhiNModule K0 σ p K)
    [Module F D.phiN.iso.carrier]
    (hdimF : Module.finrank F D.phiN.iso.carrier = 2)
    (hQp : Function.Bijective (algebraMap K0 K))            -- `K = K₀ = ℚ_p`
    (hσid : ∀ x : K0, σ x = x)
    -- `φ` is `F`-linear:
    (hφFlin : ∀ (c : F) (x : D.phiN.iso.carrier),
        D.phiN.iso.φ (c • x) = c • D.phiN.iso.φ x)
    (eF : ℕ) (heF : 0 < eF)
    -- pinned valuation on `F`:
    (ordF : F → ℤ)
    (hord_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → ordF (x * y) = ordF x + ordF y)
    -- `p` acts on `D` through `p_F ∈ F` with `ord_F(p_F) = e(F)`:
    (pF : F) (hpF : pF ≠ 0) (hordpF : ordF pF = (eF : ℤ))
    (hpact : ∀ x : D.phiN.iso.carrier, p • x = pF • x)
    (a b : F) (hb : b ≠ 0)
    (r : ℤ) (hr : 0 < r) (hordb : ordF b = (eF : ℤ) * r)
    (ha : a ≠ 0 → 0 ≤ ordF a)
    -- Cayley–Hamilton pinning of `(a, b)` to the `F`-linear `φ`:
    (hcp : ∀ x : D.phiN.iso.carrier,
        D.phiN.iso.φ (D.phiN.iso.φ x) + a • D.phiN.iso.φ x + b • x = 0)
    -- crystalline:
    (hN : D.phiN.N = 0)
    -- filtration pinned: jumps exactly `{0, r}` with `Fil¹` a proper nonzero line:
    (hFil0 : D.filt.Fil 0 = ⊤) (hFilr : D.filt.Fil (r + 1) = ⊥)
    (hFilLine : ∀ j : ℤ, 1 ≤ j → j ≤ r → D.filt.Fil j = D.filt.Fil 1)
    (hFilbot : D.filt.Fil 1 ≠ ⊥) (hFiltop : D.filt.Fil 1 ≠ ⊤)
    -- the filtration step is the `K`-span of an `F`-line `F·v` (the genuine shape for an
    -- `F`-linear object with Hodge–Tate weights `{0, r}` of `F`-multiplicity one):
    (hFilFline : ∃ v : D.phiN.iso.carrier, v ≠ 0 ∧
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))})
    -- weak admissibility over φ-stable `F`-lines (the genuine subobject family):
    (hwa_int : ∀ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        0 ≤ ordF μ)
    (hwa_fil : ∀ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))} →
        (eF : ℤ) * r ≤ ordF μ)
    -- not a direct sum of two `F^×`-valued characters: the filtration step is not the
    -- `K`-span of a φ-stable `F`-line (mirroring `hnotsplit` of Theorem 8.3.6):
    (hnotsplit : ¬ ∃ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 ∧
        D.phiN.iso.φ v = μ • v ∧
        D.filt.Fil 1 = Submodule.span K
          {x : D.filt.carrier | ∃ c : F, x = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (c • v))}) :
    -- conclusions: `φ` non-scalar; reducible over `F` ⇔ unit root:
    (¬ ∃ c : F, ∀ x : D.phiN.iso.carrier, D.phiN.iso.φ x = c • x) ∧
    ((∃ (μ : F) (v : D.phiN.iso.carrier), v ≠ 0 ∧ D.phiN.iso.φ v = μ • v ∧ ordF μ = 0)
      ↔ (∃ μ : F, μ * μ + a * μ + b = 0 ∧ ordF μ = 0)) := by
  let V := D.phiN.iso.carrier
  let φ := D.phiN.iso.φ
  obtain ⟨v, hv0, hFil⟩ := hFilFline
  have hli : LinearIndependent F ![v, φ v] := by
    rw [LinearIndependent.pair_iff' hv0]
    intro c hc
    apply hnotsplit
    exact ⟨c, v, hv0, hc.symm, hFil⟩
  have hφ_smul (c : F) (x : V) : φ (c • x) = c • φ x := hφFlin c x
  have hcomp : φ (φ v) = (-b) • v + (-a) • φ v := by
    have hc := hcp v
    change φ (φ v) + a • φ v + b • v = 0 at hc
    have hc' : φ (φ v) + (a • φ v + b • v) = 0 := by
      simpa [add_assoc] using hc
    calc
      φ (φ v) = -(a • φ v + b • v) := eq_neg_of_add_eq_zero_left hc'
      _ = (-b) • v + (-a) • φ v := by module
  have hnotScalar : ¬ ∃ c : F, ∀ x : V, φ x = c • x := by
    rintro ⟨c, hc⟩
    exact hnotsplit ⟨c, v, hv0, hc v, hFil⟩
  refine ⟨hnotScalar, ?_⟩
  constructor
  · rintro ⟨μ, w, hw0, hφw, hord⟩
    refine ⟨μ, ?_, hord⟩
    have hc := hcp w
    rw [hφw, hφ_smul, hφw] at hc
    have : (μ * μ + a * μ + b) • w = 0 := by
      simpa [add_smul, smul_smul, add_assoc] using hc
    exact (smul_eq_zero.mp this).resolve_right hw0
  · rintro ⟨μ, hμ, hord⟩
    let w : V := φ v + (a + μ) • v
    have hw0 : w ≠ 0 := by
      intro h
      have hc := hli.eq_zero_of_pair (s := a + μ) (t := 1) (by
        simpa [w, add_comm] using h)
      simp at hc
    have hφw : φ w = μ • w := by
      dsimp [w]
      rw [map_add, hφ_smul, hcomp]
      have hbμ : -b = μ * a + μ * μ := by linear_combination -hμ
      rw [hbμ]
      module
    exact ⟨μ, w, hw0, hφw, hord⟩

end BrinonConrad_8_4_3

end PAdicHodge.Section08

end BrinonConrad_Exer_8_4_3
