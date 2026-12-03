import Mathlib

/- ═══════════ [AM 5.14] Galois descent for the integral closure (Ch 5, Ex 14) ═══════════ -/

namespace AM_5_ex14

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Algebra A L] [IsScalarTower A K L]

theorem statement_a (σ : L ≃ₐ[K] L) :
    (integralClosure A L).map (σ.toAlgHom.restrictScalars A)
      = integralClosure A L := by
  simpa using (integralClosure_map_algEquiv (R := A) (σ.restrictScalars A))

theorem statement_b (x : L) :
    (x ∈ integralClosure A L ∧ ∀ σ : L ≃ₐ[K] L, σ x = x)
      ↔ x ∈ (algebraMap A L).range := by
  constructor
  · rintro ⟨hx, hfix⟩
    have hxfix : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact hfix σ
    have hxbot : x ∈ (⊥ : IntermediateField K L) := by
      simpa using hxfix
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hxbot
    have hxint : IsIntegral A (algebraMap K L k) := by
      simpa [hk] using ((mem_integralClosure_iff (R := A) (A := L)).mp hx)
    have hkint : IsIntegral A k :=
      (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective K L)).mp hxint
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hkint
    refine ⟨a, ?_⟩
    calc
      algebraMap A L a = algebraMap K L (algebraMap A K a) :=
        IsScalarTower.algebraMap_apply A K L a
      _ = algebraMap K L k := congrArg (algebraMap K L) ha
      _ = x := hk
  · rintro ⟨a, rfl⟩
    constructor
    · exact (mem_integralClosure_iff (R := A) (A := L)).mpr (by exact isIntegral_algebraMap)
    · intro σ
      rw [IsScalarTower.algebraMap_apply A K L a]
      exact σ.commutes _

end AM_5_ex14
