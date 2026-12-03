/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
-/

import Common.LocalClassField.ConcreteLocalValuation
import Common.LocalClassField.AbstractDegreeValuation

set_option autoImplicit false

namespace ClassFormation

noncomputable section

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Reduction of the normalized local value group modulo `n`. -/
def concreteValueGroupReduction (n : ℕ) (hn : 0 < n) :
    (concreteBaseValuation K).range →+ ZMod n :=
  valueGroupReduction (concreteBaseValuation K).range n hn

theorem concreteValueGroupReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (concreteValueGroupReduction K n hn) := by
  intro a
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  let z : (concreteBaseValuation K).range :=
    ⟨Int.castRingHom ZHat m, concreteBaseValuation_integers_mem K m⟩
  refine ⟨z, ?_⟩
  exact zHatReduction_int n hn m

theorem concreteValueGroupReduction_ker (n : ℕ) (hn : 0 < n) :
    (concreteValueGroupReduction K n hn).ker =
      nsmulWithin (concreteBaseValuation K).range n := by
  apply le_antisymm
  · intro z hz
    have hzInt : (z : ZHat) ∈
        (Int.castRingHom ZHat).toAddMonoidHom.range := by
      rw [← concreteBaseValuation_range K]
      exact z.property
    obtain ⟨m, hm⟩ := hzInt
    change Int.castRingHom ZHat m = (z : ZHat) at hm
    have hmod : (m : ZMod n) = 0 := by
      have hz0 : concreteValueGroupReduction K n hn z = 0 := hz
      change zHatReduction n hn (z : ZHat) = 0 at hz0
      rw [← hm, zHatReduction_int] at hz0
      exact hz0
    have hdiv : (n : ℤ) ∣ m := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hdiv
    let w : (concreteBaseValuation K).range :=
      ⟨Int.castRingHom ZHat k, concreteBaseValuation_integers_mem K k⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    change n • Int.castRingHom ZHat k = (z : ZHat)
    rw [← map_nsmul]
    have hnk : n • k = m := by
      simpa [nsmul_eq_mul] using hk.symm
    rw [hnk, hm]
  · rintro z ⟨w, rfl⟩
    change zHatReduction n hn (n • (w : ZHat)) = 0
    rw [map_nsmul]
    simp [nsmul_eq_mul]

/-- The canonical quotient reduction required by local reciprocity. -/
theorem concreteCanonicalValueQuotientMap_bijective
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (canonicalValueQuotientMap (concreteBaseValuation K).range n hn) := by
  constructor
  · intro q₁ q₂
    refine Quotient.inductionOn' q₁ ?_
    intro z₁
    refine Quotient.inductionOn' q₂ ?_
    intro z₂ h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← concreteValueGroupReduction_ker K n hn]
    change concreteValueGroupReduction K n hn (z₁ - z₂) = 0
    rw [map_sub]
    change concreteValueGroupReduction K n hn z₁ =
      concreteValueGroupReduction K n hn z₂ at h
    rw [h, sub_self]
  · intro a
    obtain ⟨z, hz⟩ := concreteValueGroupReduction_surjective K n hn a
    refine ⟨QuotientAddGroup.mk'
      (nsmulWithin (concreteBaseValuation K).range n) z, ?_⟩
    exact hz

end

end ClassFormation
