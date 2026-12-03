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

def SlopeData.slopes {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) : Set ℚ := Function.support s.mult

def SlopeData.IsIsoclinic {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {D : Isocrystal K0 σ}
    (s : SlopeData D) (α0 : ℚ) : Prop :=
  1 ≤ s.mult α0 ∧ ∀ α : ℚ, α ≠ α0 → s.mult α = 0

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

def IsWeaklyAdmissibleN {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} {p : K0}
    {K : Type*} [Field K] [Algebra K0 K] (D : FilPhiNModule K0 σ p K)
    {ι : Type*} (sub : ι → FilPhiNModule K0 σ p K)
    (subS : ∀ i, SlopeData (sub i).phiN.iso) (sD : SlopeData D.phiN.iso) : Prop :=
  (∀ i : ι, (t_H (sub i).filt : ℚ) ≤ t_N (subS i)) ∧ (t_N sD = (t_H D.filt : ℚ))

theorem prop_8_2_10 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    {K : Type*} [Field K] [Algebra K0 K]
    (D D' D'' : FilPhiNModule K0 σ p K)
    {ι ι' ι'' : Type*}
    (sub : ι → FilPhiNModule K0 σ p K) (subS : ∀ i, SlopeData (sub i).phiN.iso)
    (sub' : ι' → FilPhiNModule K0 σ p K) (subS' : ∀ i, SlopeData (sub' i).phiN.iso)
    (sub'' : ι'' → FilPhiNModule K0 σ p K) (subS'' : ∀ i, SlopeData (sub'' i).phiN.iso)
    (sD : SlopeData D.phiN.iso) (sD' : SlopeData D'.phiN.iso) (sD'' : SlopeData D''.phiN.iso)
    (i : D'.phiN.iso.carrier →ₗ[K0] D.phiN.iso.carrier)
    (q : D.phiN.iso.carrier →ₗ[K0] D''.phiN.iso.carrier)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    (hHadd : (t_H D.filt : ℚ) = (t_H D'.filt : ℚ) + (t_H D''.filt : ℚ))
    (hNadd : t_N sD = t_N sD' + t_N sD'')
    (hup' : ∀ i' : ι', ∃ i : ι,
      t_H (sub i).filt = t_H (sub' i').filt ∧ t_N (subS i) = t_N (subS' i'))
    (hdown'' : ∀ i'' : ι'', ∃ i : ι,
      t_H (sub i).filt = t_H D'.filt + t_H (sub'' i'').filt ∧
      t_N (subS i) = t_N sD' + t_N (subS'' i''))
    (hsplit : ∀ i : ι, ∃ (i' : ι') (i'' : ι''),
      (t_H (sub i).filt ≤ t_H (sub' i').filt + t_H (sub'' i'').filt) ∧
      t_N (subS i) = t_N (subS' i') + t_N (subS'' i'')) :
    (IsWeaklyAdmissibleN D sub subS sD ∧ IsWeaklyAdmissibleN D'' sub'' subS'' sD''
        → IsWeaklyAdmissibleN D' sub' subS' sD') ∧
    (IsWeaklyAdmissibleN D sub subS sD ∧ IsWeaklyAdmissibleN D' sub' subS' sD'
        → IsWeaklyAdmissibleN D'' sub'' subS'' sD'') ∧
    (IsWeaklyAdmissibleN D' sub' subS' sD' ∧ IsWeaklyAdmissibleN D'' sub'' subS'' sD''
        → IsWeaklyAdmissibleN D sub subS sD) := by
  constructor
  · rintro ⟨⟨hD, hDt⟩, ⟨hD'', hD''t⟩⟩
    constructor
    · intro i'
      obtain ⟨j, hH, hN⟩ := hup' i'
      rw [← hH, ← hN]
      exact hD j
    · calc
        t_N sD' = t_N sD - t_N sD'' := by rw [hNadd]; ring
        _ = (t_H D.filt : ℚ) - t_N sD'' := by rw [hDt]
        _ = (t_H D'.filt : ℚ) := by rw [hD''t, hHadd]; ring
  constructor
  · rintro ⟨⟨hD, hDt⟩, ⟨hD', hD't⟩⟩
    constructor
    · intro i''
      obtain ⟨j, hH, hN⟩ := hdown'' i''
      have hj := hD j
      have hHq : (t_H (sub j).filt : ℚ) =
          (t_H D'.filt : ℚ) + (t_H (sub'' i'').filt : ℚ) := by exact_mod_cast hH
      rw [hN, hD't] at hj
      linarith
    · rw [hNadd, hD't, hHadd] at hDt
      linarith
  · rintro ⟨⟨hD', hD't⟩, ⟨hD'', hD''t⟩⟩
    constructor
    · intro j
      obtain ⟨j', j'', hH, hN⟩ := hsplit j
      have h1 := hD' j'
      have h2 := hD'' j''
      rw [hN]
      have hHq : (t_H (sub j).filt : ℚ) ≤
          (t_H (sub' j').filt : ℚ) + (t_H (sub'' j'').filt : ℚ) := by exact_mod_cast hH
      exact hHq.trans (add_le_add h1 h2)
    · rw [hNadd, hD't, hD''t, hHadd]

end PAdicHodge.Section08
