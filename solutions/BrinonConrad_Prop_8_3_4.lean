import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

structure FilVS (F : Type*) [Field F] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : Module.Finite F carrier]
  Fil : ℤ → Submodule F carrier
  antitone : Antitone Fil
  exhaustive : ∃ a : ℤ, Fil a = ⊤
  separated : ∃ b : ℤ, Fil b = ⊥

attribute [instance] FilVS.addCommGroup FilVS.module FilVS.finite

abbrev FilVS.gr {F : Type*} [Field F] (D : FilVS F) (i : ℤ) : Type _ :=
  (D.Fil i) ⧸ (Submodule.comap (D.Fil i).subtype (D.Fil (i + 1)))

noncomputable def t_H {F : Type*} [Field F] (D : FilVS F) : ℤ :=
  ∑ᶠ i : ℤ, i * (Module.finrank F (D.gr i) : ℤ)

structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

structure SlopeData {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} (D : Isocrystal K0 σ) where
  mult : ℚ → ℕ
  finiteSupport : (Function.support mult).Finite
  total : ∑ᶠ α : ℚ, mult α = Module.finrank K0 D.carrier

noncomputable def t_N {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : ℚ :=
  ∑ᶠ α : ℚ, α * (s.mult α : ℚ)

structure PhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0) where
  iso : Isocrystal.{u, _} K0 σ
  N : iso.carrier →ₗ[K0] iso.carrier
  comm : ∀ d : iso.carrier, N (iso.φ d) = p • iso.φ (N d)

structure FilPhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (K : Type*) [Field K] [Algebra K0 K] where
  phiN : PhiNModule.{u, _} K0 σ p
  filt : FilVS.{u, _} K
  scalarExt : filt.carrier ≃ₗ[K] (K ⊗[K0] phiN.iso.carrier)

section OneDimChar

variable {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
variable {K : Type*} [Field K] [Algebra K0 K]
variable {G : Type*} [Group G]

private lemma tH_eq_jump (D : FilVS K) (r : ℤ)
    (hD : Module.finrank K D.carrier = 1)
    (hFil : D.Fil r = ⊤) (hFil1 : D.Fil (r + 1) = ⊥) : t_H D = r := by
  unfold t_H
  rw [finsum_eq_single _ r]
  · have hgr : Module.finrank K (D.gr r) = 1 := by
      change Module.finrank K
        ((D.Fil r) ⧸ Submodule.comap (D.Fil r).subtype (D.Fil (r + 1))) = 1
      rw [hFil, hFil1]
      rw [show Submodule.comap (⊤ : Submodule K D.carrier).subtype ⊥ = ⊥ by simp]
      have htop : Module.finrank K (⊤ : Submodule K D.carrier) = 1 := by
        simpa using hD
      have hq := Submodule.finrank_quotient_add_finrank (R := K)
        (M := (⊤ : Submodule K D.carrier)) (N := ⊥)
      simpa [htop] using hq
    simp [hgr]
  · intro j hj
    by_cases hjr : j < r
    · have hj0 : D.Fil j = ⊤ := by
        apply top_unique
        simpa [hFil] using D.antitone (show j ≤ r by omega)
      have hj1 : D.Fil (j + 1) = ⊤ := by
        apply top_unique
        simpa [hFil] using D.antitone (show j + 1 ≤ r by omega)
      have hgr : Module.finrank K (D.gr j) = 0 := by
        change Module.finrank K
          ((D.Fil j) ⧸ Submodule.comap (D.Fil j).subtype (D.Fil (j + 1))) = 0
        rw [hj0, hj1]
        simp
      simp [hgr]
    · have hjr' : r < j := by omega
      have hj0 : D.Fil j = ⊥ := by
        apply bot_unique
        simpa [hFil1] using D.antitone (show r + 1 ≤ j by omega)
      have hj1 : D.Fil (j + 1) = ⊥ := by
        apply bot_unique
        simpa [hFil1] using D.antitone (show r + 1 ≤ j + 1 by omega)
      have hgr : Module.finrank K (D.gr j) = 0 := by
        change Module.finrank K
          ((D.Fil j) ⧸ Submodule.comap (D.Fil j).subtype (D.Fil (j + 1))) = 0
        rw [hj0, hj1]
        simp
      simp [hgr]

private lemma filt_finrank_eq (D : FilPhiNModule K0 σ p K)
    (h : Module.finrank K0 D.phiN.iso.carrier = 1) :
    Module.finrank K D.filt.carrier = 1 := by
  rw [D.scalarExt.finrank_eq, Module.finrank_tensorProduct]
  simp [h]

private def ordpUnitsHom (ordp : K0 → ℤ)
    (hord_mul : ∀ x y : K0, x ≠ 0 → y ≠ 0 → ordp (x * y) = ordp x + ordp y) :
    K0ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ordp x)
  map_one' := by
    have h := hord_mul (1 : K0) 1 one_ne_zero one_ne_zero
    simp only [one_mul] at h
    have h0 : ordp 1 = 0 := by linarith
    exact congrArg Multiplicative.ofAdd h0
  map_mul' x y := by
    apply congrArg Multiplicative.ofAdd
    exact hord_mul x y x.ne_zero y.ne_zero

theorem prop_8_3_4
    (ordp : K0 → ℤ)
    (hord_mul : ∀ x y : K0, x ≠ 0 → y ≠ 0 → ordp (x * y) = ordp x + ordp y)
    (hord_p : ordp p = 1) (hp : p ≠ 0)
    (hord_σ : ∀ x : K0, x ≠ 0 → ordp (σ x) = ordp x)
    (D D' : FilPhiNModule K0 σ p K)
    (hdim : Module.finrank K0 D.phiN.iso.carrier = 1)
    (hdim' : Module.finrank K0 D'.phiN.iso.carrier = 1)
    (e : D.phiN.iso.carrier) (he : e ≠ 0)
    (e' : D'.phiN.iso.carrier) (he' : e' ≠ 0)
    (lam lam' : K0) (hlam : lam ≠ 0) (hlam' : lam' ≠ 0)
    (hφe : D.phiN.iso.φ e = lam • e) (hφe' : D'.phiN.iso.φ e' = lam' • e')
    (r r' : ℤ)
    (hFil : D.filt.Fil r = ⊤) (hFil1 : D.filt.Fil (r + 1) = ⊥)
    (hFil' : D'.filt.Fil r' = ⊤) (hFil1' : D'.filt.Fil (r' + 1) = ⊥)
    (sD : SlopeData D.phiN.iso) (sD' : SlopeData D'.phiN.iso)
    (hslope : t_N sD = (ordp lam : ℚ)) (hslope' : t_N sD' = (ordp lam' : ℚ))
    (hwa : t_N sD = (t_H D.filt : ℚ)) (hwa' : t_N sD' = (t_H D'.filt : ℚ)) :
    (ordp lam = r ∧ ∃ lam0 : K0, lam0 ≠ 0 ∧ ordp lam0 = 0 ∧ lam = p ^ r * lam0) ∧
    ((r = r' ∧ ∃ f : D.phiN.iso.carrier ≃ₗ[K0] D'.phiN.iso.carrier,
        ∀ x, f (D.phiN.iso.φ x) = D'.phiN.iso.φ (f x)) ↔
      (r = r' ∧ ∃ c : K0, c ≠ 0 ∧ lam' = σ c * lam * c⁻¹)) := by
  have htdim := tH_eq_jump D.filt r (filt_finrank_eq σ p D hdim) hFil hFil1
  have ht'dim := tH_eq_jump D'.filt r' (filt_finrank_eq σ p D' hdim') hFil' hFil1'
  have hval : ordp lam = r := by
    have hq : (ordp lam : ℚ) = (r : ℚ) := by
      rw [← hslope, hwa, htdim]
    exact_mod_cast hq
  have hone : ordp (1 : K0) = 0 := by
    have h := hord_mul (1 : K0) 1 one_ne_zero one_ne_zero
    simp only [one_mul] at h
    linarith
  have hpval : ordp (p ^ r) = r := by
    let H := ordpUnitsHom ordp hord_mul
    have hz := H.map_zpow (Units.mk0 p hp) r
    have h : ordp (p ^ r) = r * ordp p := by
      simpa [H, ordpUnitsHom] using congrArg Multiplicative.toAdd hz
    simpa [hord_p] using h
  have hpz : p ^ r ≠ 0 := zpow_ne_zero r hp
  have hpinv : ordp ((p ^ r)⁻¹) = -r := by
    have h := hord_mul (p ^ r) ((p ^ r)⁻¹) hpz (inv_ne_zero hpz)
    rw [mul_inv_cancel₀ hpz] at h
    rw [hone, hpval] at h
    linarith
  have hlam0 : lam * (p ^ r)⁻¹ ≠ 0 := mul_ne_zero hlam (inv_ne_zero hpz)
  have hval0 : ordp (lam * (p ^ r)⁻¹) = 0 := by
    rw [hord_mul lam ((p ^ r)⁻¹) hlam (inv_ne_zero hpz), hval, hpinv]
    ring
  have heq : lam = p ^ r * (lam * (p ^ r)⁻¹) := by field_simp
  constructor
  · exact ⟨hval, ⟨lam * (p ^ r)⁻¹, hlam0, hval0, heq⟩⟩
  · constructor
    · rintro ⟨hrr, f, hf⟩
      refine ⟨hrr, ?_⟩
      obtain ⟨a, ha⟩ :=
        (finrank_eq_one_iff_of_nonzero' e' he').mp hdim' (f e)
      have ha0 : a ≠ 0 := by
        intro hzero
        apply he
        apply f.injective
        rw [← ha, hzero]
        simp
      have hscalar : lam * a = σ a * lam' := by
        have hleft : f (D.phiN.iso.φ e) = (lam * a) • e' := by
          rw [hφe, f.map_smul, ← ha, smul_smul]
        have hright : D'.phiN.iso.φ (f e) =
            (((σ : K0 →+* K0) a) * lam') • e' := by
          rw [← ha, map_smulₛₗ, hφe', smul_smul]
        have hf' := hf e
        rw [hleft, hright] at hf'
        exact smul_left_injective K0 he' hf'
      have hσa : σ a ≠ 0 := by simpa using σ.injective.ne ha0
      refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
      calc
        lam' = (σ a)⁻¹ * (σ a * lam') := by
          calc
            lam' = 1 * lam' := by simp
            _ = ((σ a)⁻¹ * σ a) * lam' := by rw [inv_mul_cancel₀ hσa]
            _ = (σ a)⁻¹ * (σ a * lam') := by rw [mul_assoc]
        _ = (σ a)⁻¹ * (lam * a) := by rw [← hscalar]
        _ = σ (a⁻¹) * lam * (a⁻¹)⁻¹ := by simp [map_inv₀, mul_assoc]
    · rintro ⟨hrr, c, hc, hparam⟩
      refine ⟨hrr, ?_⟩
      let b := FiniteDimensional.basisSingleton Unit hdim e he
      let b' := FiniteDimensional.basisSingleton Unit hdim' e' he'
      let f0 := b.equiv b' (Equiv.refl Unit)
      let u : K0ˣ := Units.mk0 c hc
      let f := f0.trans (LinearEquiv.smulOfUnit u⁻¹)
      refine ⟨f, ?_⟩
      have hb : b default = e := FiniteDimensional.basisSingleton_apply Unit hdim e he default
      have hb' : b' default = e' := FiniteDimensional.basisSingleton_apply Unit hdim' e' he' default
      have hf0 : f0 e = e' := by
        change (b.equiv b' (Equiv.refl Unit)) e = e'
        rw [← hb, Module.Basis.equiv_apply, Equiv.refl_apply, hb']
      have hfe : f e = c⁻¹ • e' := by
        change ↑(u⁻¹) • f0 e = c⁻¹ • e'
        rw [hf0]
        calc
          (↑(u⁻¹) : K0) • e' = ((↑u : K0)⁻¹) • e' := by rw [Units.val_inv_eq_inv_val]
          _ = c⁻¹ • e' := by rw [Units.val_mk0]
      have hcscalar : lam * c⁻¹ = σ (c⁻¹) * lam' := by
        rw [hparam, map_inv₀]
        have hσc : σ c ≠ 0 := by simpa using σ.injective.ne hc
        field_simp [hσc]
      have hcscalar' : lam * c⁻¹ = ((σ : K0 →+* K0) (c⁻¹)) * lam' := by
        simpa [RingEquiv.coe_toRingHom] using hcscalar
      have heigen : f (D.phiN.iso.φ e) = D'.phiN.iso.φ (f e) := by
        rw [hφe, f.map_smul, hfe, map_smulₛₗ, hφe', smul_smul]
        simp only [smul_smul]
        change (lam * c⁻¹) • e' = (((σ : K0 →+* K0) (c⁻¹)) * lam') • e'
        exact congrArg (fun z : K0 => z • e') hcscalar'
      intro x
      obtain ⟨a, rfl⟩ :=
        (finrank_eq_one_iff_of_nonzero' e he).mp hdim x
      have hφsmul : D.phiN.iso.φ (a • e) = σ a • D.phiN.iso.φ e := by
        simpa [RingEquiv.coe_toRingHom] using D.phiN.iso.φ.map_smulₛₗ a e
      have hφ'smul : D'.phiN.iso.φ (a • f e) = σ a • D'.phiN.iso.φ (f e) := by
        simpa [RingEquiv.coe_toRingHom] using D'.phiN.iso.φ.map_smulₛₗ a (f e)
      calc
        f (D.phiN.iso.φ (a • e)) = f (σ a • D.phiN.iso.φ e) := by rw [hφsmul]
        _ = σ a • f (D.phiN.iso.φ e) := by rw [f.map_smul]
        _ = σ a • D'.phiN.iso.φ (f e) := by rw [heigen]
        _ = D'.phiN.iso.φ (a • f e) := by rw [hφ'smul]
        _ = D'.phiN.iso.φ (f (a • e)) := by rw [f.map_smul]

end OneDimChar

end PAdicHodge.Section08
