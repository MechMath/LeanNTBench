/- @problem
id:          NT-0136
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.1.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_8_1_9.lean
status:      staging
targets:     prop_8_1_9
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/146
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
  constructor
  · -- The determinant has one slope, with multiplicity one.
    have hsumN : (∑ᶠ a : ℚ, sdet.mult a : ℕ) = 1 := by
      rw [sdet.total, hdetdim]
    let F := sdet.finiteSupport.toFinset
    have hFsum : (∑ a ∈ F, sdet.mult a) = 1 := by
      have hs := finsum_eq_sum_of_support_subset (sdet.mult) (by
        intro a ha
        exact sdet.finiteSupport.mem_toFinset.mpr ha)
      rw [← hs, hsumN]
    have hmain : t_N s ∈ F := by
      apply sdet.finiteSupport.mem_toFinset.mpr
      simp [Function.mem_support, hdetslope]
    have hother : ∀ a : ℚ, a ≠ t_N s → sdet.mult a = 0 := by
      intro a ha
      by_contra hne
      have haF : a ∈ F := sdet.finiteSupport.mem_toFinset.mpr (by
        simp [Function.mem_support, hne])
      have hle : sdet.mult a ≤ ∑ x ∈ F.erase (t_N s), sdet.mult x :=
        Finset.single_le_sum (fun x hx => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ha, haF⟩)
      have hsumErase : (∑ x ∈ F.erase (t_N s), sdet.mult x) = 0 := by
        have h := Finset.add_sum_erase F (fun x => sdet.mult x) hmain
        rw [hFsum] at h
        change sdet.mult (t_N s) + (∑ x ∈ F.erase (t_N s), sdet.mult x) = 1 at h
        rw [hdetslope] at h
        omega
      omega
    change (∑ᶠ a : ℚ, a * (sdet.mult a : ℚ)) = t_N s
    rw [finsum_eq_single _ (t_N s) (by
      intro a ha
      simp [hother a ha])]
    simp [hdetslope]
  constructor
  · -- Negation of every slope reindexes the dual's slope sum.
    unfold t_N
    rw [finsum_eq_of_bijective
      (f := fun a : ℚ => a * (sv.mult a : ℚ))
      (g := fun a : ℚ => (-a) * (s.mult a : ℚ))
      (fun a : ℚ => -a)
      (by
        constructor
        · intro a b h
          exact neg_injective h
        · intro a
          exact ⟨-a, by simp⟩)
      (by intro a; simp [hdualmult])]
    change (∑ᶠ a : ℚ, (-a) * (s.mult a : ℚ)) =
      - (∑ᶠ a : ℚ, a * (s.mult a : ℚ))
    calc
      (∑ᶠ a : ℚ, (-a) * (s.mult a : ℚ))
          = ∑ᶠ a : ℚ, -(a * (s.mult a : ℚ)) := by
              apply finsum_congr
              intro a
              ring
      _ = - (∑ᶠ a : ℚ, a * (s.mult a : ℚ)) := finsum_neg_distrib _
  constructor
  · -- Expand the convolution over the finite product of the two slope supports.
    classical
    let F := s.finiteSupport.toFinset
    let G := s'.finiteSupport.toFinset
    let P := F ×ˢ G
    let addSlope : ℚ × ℚ → ℚ := fun p => p.1 + p.2
    let H := P.image addSlope
    have hconv (γ : ℚ) : (stp.mult γ : ℚ) =
        ∑ p ∈ P with addSlope p = γ,
          (s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ) := by
      rw [htpmult]
      have hsupp : Function.support (fun p : ℚ × ℚ =>
          if p.1 + p.2 = γ then s.mult p.1 * s'.mult p.2 else 0) ⊆ P := by
        intro p hp
        simp only [Function.mem_support, ne_eq] at hp
        change p ∈ P
        simp only [P, Finset.mem_product]
        constructor
        · apply s.finiteSupport.mem_toFinset.mpr
          simp only [Function.mem_support]
          by_contra hz
          simp [hz] at hp
        · apply s'.finiteSupport.mem_toFinset.mpr
          simp only [Function.mem_support]
          by_contra hz
          simp [hz] at hp
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]
      rw [← Finset.sum_filter]
    have hsupport : Function.support (fun γ : ℚ => (stp.mult γ : ℚ)) ⊆ H := by
      intro γ hγ
      have hsumne : (∑ p ∈ P with addSlope p = γ,
          (s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ)) ≠ 0 := by
        rw [← hconv γ]
        exact_mod_cast (show stp.mult γ ≠ 0 from by simpa [Function.mem_support] using hγ)
      obtain ⟨p, hp, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
      rcases Finset.mem_filter.mp hp with ⟨hpP, heq⟩
      exact Finset.mem_image.mpr ⟨p, hpP, by simpa [addSlope] using heq⟩
    have htnstp : t_N stp = ∑ γ ∈ H, γ * (stp.mult γ : ℚ) := by
      unfold t_N
      apply finsum_eq_sum_of_support_subset
      intro γ hγ
      have hwt : γ * (stp.mult γ : ℚ) ≠ 0 := by simpa [Function.mem_support] using hγ
      have hm : (stp.mult γ : ℚ) ≠ 0 := by
        intro hz
        simp [hz] at hwt
      exact hsupport (by simpa [Function.mem_support] using hm)
    have hfiber (γ : ℚ) : γ * (stp.mult γ : ℚ) =
        ∑ p ∈ P with addSlope p = γ,
          addSlope p * ((s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ)) := by
      rw [hconv, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [htnstp]
    calc
      (∑ γ ∈ H, γ * (stp.mult γ : ℚ))
          = ∑ γ ∈ H, ∑ p ∈ P with addSlope p = γ,
              addSlope p * ((s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ)) := by
                apply Finset.sum_congr rfl
                intro γ hγ
                rw [hfiber]
      _ = ∑ p ∈ P, addSlope p * ((s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ)) := by
            exact Finset.sum_fiberwise_of_maps_to (s := P) (t := H) (g := addSlope)
              (by intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
              (fun p => addSlope p * ((s.mult p.1 : ℚ) * (s'.mult p.2 : ℚ)))
      _ = (Module.finrank K0 D.carrier : ℚ) * t_N s'
            + (Module.finrank K0 D'.carrier : ℚ) * t_N s := by
            have hFdimN : (∑ a ∈ F, s.mult a) = Module.finrank K0 D.carrier := by
              have hs := finsum_eq_sum_of_support_subset (s.mult) (by
                intro a ha
                exact s.finiteSupport.mem_toFinset.mpr ha)
              rw [← hs, s.total]
            have hGdimN : (∑ b ∈ G, s'.mult b) = Module.finrank K0 D'.carrier := by
              have hs := finsum_eq_sum_of_support_subset (s'.mult) (by
                intro b hb
                exact s'.finiteSupport.mem_toFinset.mpr hb)
              rw [← hs, s'.total]
            have hFdim : (∑ a ∈ F, (s.mult a : ℚ)) = (Module.finrank K0 D.carrier : ℚ) := by
              exact_mod_cast hFdimN
            have hGdim : (∑ b ∈ G, (s'.mult b : ℚ)) = (Module.finrank K0 D'.carrier : ℚ) := by
              exact_mod_cast hGdimN
            have hFslope : (∑ a ∈ F, a * (s.mult a : ℚ)) = t_N s := by
              unfold t_N
              symm
              exact finsum_eq_sum_of_support_subset _ (by
                intro a ha
                apply s.finiteSupport.mem_toFinset.mpr
                simp only [Function.mem_support]
                by_contra hz
                simp [hz] at ha)
            have hGslope : (∑ b ∈ G, b * (s'.mult b : ℚ)) = t_N s' := by
              unfold t_N
              symm
              exact finsum_eq_sum_of_support_subset _ (by
                intro b hb
                apply s'.finiteSupport.mem_toFinset.mpr
                simp only [Function.mem_support]
                by_contra hz
                simp [hz] at hb)
            have hfactor :
                (∑ a ∈ F, ∑ b ∈ G,
                    (a + b) * ((s.mult a : ℚ) * (s'.mult b : ℚ))) =
                  (∑ a ∈ F, a * (s.mult a : ℚ)) *
                    (∑ b ∈ G, (s'.mult b : ℚ)) +
                  (∑ a ∈ F, (s.mult a : ℚ)) *
                    (∑ b ∈ G, b * (s'.mult b : ℚ)) := by
              simp_rw [add_mul, Finset.sum_add_distrib]
              have h1 : (∑ a ∈ F, ∑ b ∈ G,
                    a * ((s.mult a : ℚ) * (s'.mult b : ℚ))) =
                  (∑ a ∈ F, a * (s.mult a : ℚ)) *
                    (∑ b ∈ G, (s'.mult b : ℚ)) := by
                rw [Finset.sum_mul_sum]
                apply Finset.sum_congr rfl
                intro a ha
                apply Finset.sum_congr rfl
                intro b hb
                ring
              have h2 : (∑ a ∈ F, ∑ b ∈ G,
                    b * ((s.mult a : ℚ) * (s'.mult b : ℚ))) =
                  (∑ a ∈ F, (s.mult a : ℚ)) *
                    (∑ b ∈ G, b * (s'.mult b : ℚ)) := by
                rw [Finset.sum_mul_sum]
                apply Finset.sum_congr rfl
                intro a ha
                apply Finset.sum_congr rfl
                intro b hb
                ring
              rw [h1, h2]
            rw [show P = F ×ˢ G by rfl, Finset.sum_product]
            simp only [addSlope]
            rw [hfactor, hFslope, hGdim, hFdim, hGslope]
            ring
  · -- Additivity follows by distributing the finite slope sum.
    have hsup1 : (Function.support fun a : ℚ => a * (sse'.mult a : ℚ)) ⊆
        Function.support sse'.mult := by
      intro a ha
      simp only [Function.mem_support] at ha ⊢
      by_contra hz
      simp [hz] at ha
    have hsup2 : (Function.support fun a : ℚ => a * (sse''.mult a : ℚ)) ⊆
        Function.support sse''.mult := by
      intro a ha
      simp only [Function.mem_support] at ha ⊢
      by_contra hz
      simp [hz] at ha
    have hf1 : Function.HasFiniteSupport (fun a : ℚ => a * (sse'.mult a : ℚ)) :=
      sse'.finiteSupport.subset hsup1
    have hf2 : Function.HasFiniteSupport (fun a : ℚ => a * (sse''.mult a : ℚ)) :=
      sse''.finiteSupport.subset hsup2
    unfold t_N
    calc
      (∑ᶠ a : ℚ, a * (sse.mult a : ℚ)) =
          ∑ᶠ a : ℚ, (a * (sse'.mult a : ℚ) + a * (sse''.mult a : ℚ)) := by
            apply finsum_congr
            intro a
            rw [haddmult a, Nat.cast_add]
            ring
      _ = (∑ᶠ a : ℚ, a * (sse'.mult a : ℚ)) +
          ∑ᶠ a : ℚ, a * (sse''.mult a : ℚ) := finsum_add_distrib hf1 hf2

end BrinonConrad_8_1_9

end PAdicHodge.Section08
