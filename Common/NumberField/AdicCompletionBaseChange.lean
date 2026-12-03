/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the Iwasawalib LICENSE file.
Adapted from Iwasawalib.NumberTheory.CFT.AdicCompletionBaseChange for Lean 4.29.1.
-/
import Common.NumberField.LocalValuationBaseChange

namespace LeanNTBench.NumberField

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZeroTopology
open scoped WithZero

noncomputable section

variable {A B K L : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [FaithfulSMul A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- The inclusion of fraction fields extends to local adic completions. -/
def adicCompletionComap : v.adicCompletion K →+* w.adicCompletion L :=
  UniformSpace.Completion.mapRingHom
    (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
    (uniformContinuous_algebraMap_liesOver L v w).continuous

@[simp] theorem adicCompletionComap_coe (x : K) :
    adicCompletionComap (K := K) (L := L) v w
      ((WithVal.toVal (v.valuation K) x) : v.adicCompletion K) =
      ((WithVal.toVal (w.valuation L) (algebraMap K L x)) : w.adicCompletion L) := by
  simpa [adicCompletionComap] using
    (UniformSpace.Completion.mapRingHom_coe
      (uniformContinuous_algebraMap_liesOver L v w).continuous
      (WithVal.toVal (v.valuation K) x))

@[simp] theorem adicCompletionComap_algebraMap (x : K) :
    adicCompletionComap (K := K) (L := L) v w
      (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  simpa only [] using adicCompletionComap_coe (K := K) (L := L) v w x

theorem valued_adicCompletionComap (x : v.adicCompletion K) :
    (Valued.v (adicCompletionComap (K := K) (L := L) v w x) : ℤᵐ⁰) =
      (Valued.v x : ℤᵐ⁰) ^ v.asIdeal.ramificationIdx w.asIdeal := by
  have hcont₁ : Continuous fun x : v.adicCompletion K ↦
      (Valued.v (adicCompletionComap (K := K) (L := L) v w x) : ℤᵐ⁰) :=
    (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective L w)).comp
      (UniformSpace.Completion.continuous_map)
  have hcont₂ : Continuous fun x : v.adicCompletion K ↦
      (Valued.v x : ℤᵐ⁰) ^ v.asIdeal.ramificationIdx w.asIdeal :=
    (continuous_pow _).comp
      (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v))
  have h := Continuous.ext_on (denseRange_algebraMap (R := A) (K := K) (v := v))
    hcont₁ hcont₂ ?_
  · exact congrFun h x
  · rintro _ ⟨k, rfl⟩
    change Valued.v (adicCompletionComap (K := K) (L := L) v w
      (algebraMap K (v.adicCompletion K) k)) =
      Valued.v (algebraMap K (v.adicCompletion K) k) ^ _
    rw [adicCompletionComap_algebraMap]
    change Valued.v (((algebraMap K L k : L) : w.adicCompletion L)) =
      Valued.v ((k : K) : v.adicCompletion K) ^ _
    rw [valuedAdicCompletion_eq_valuation', valuedAdicCompletion_eq_valuation']
    exact (valuation_liesOver L v w k).symm

theorem adicCompletionComap_mapsTo_integers :
    Set.MapsTo (adicCompletionComap (K := K) (L := L) v w)
      (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) := by
  intro x hx
  rw [SetLike.mem_coe, mem_adicCompletionIntegers,
    valued_adicCompletionComap]
  exact pow_le_one₀ (by simp) hx

end

end LeanNTBench.NumberField
