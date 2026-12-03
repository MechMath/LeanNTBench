/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under Apache 2.0 license as described in the Iwasawalib LICENSE file.
Adapted from Iwasawalib.NumberTheory.CFT.FiniteAdeleBaseChange for Lean 4.29.1.
-/
import Common.NumberField.AdicCompletionBaseChange
import Mathlib.NumberTheory.NumberField.AdeleRing

namespace LeanNTBench.NumberField

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open scoped RestrictedProduct

noncomputable section

variable {A B K L : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [FaithfulSMul A B]
  [Algebra.IsIntegral A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

instance liesOver_under (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under A).asIdeal := ⟨rfl⟩

omit [FaithfulSMul A B] in
theorem finite_under_fibre (v : HeightOneSpectrum A) :
    {w : HeightOneSpectrum B | w.under A = v}.Finite := by
  refine Set.Finite.of_finite_image (f := fun w : HeightOneSpectrum B ↦ w.asIdeal) ?_
    (fun w _ w' _ h ↦ HeightOneSpectrum.ext h)
  refine (primesOver_finite v.asIdeal B).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.isPrime, ⟨by rw [← hw]; rfl⟩⟩

omit [FaithfulSMul A B] in
private theorem tendsto_under :
    Tendsto (fun w : HeightOneSpectrum B ↦ w.under A) cofinite cofinite :=
  Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v ↦
    (finite_under_fibre v).to_subtype

/-- Extension of scalars on finite adeles, assembled from actual maps on completions. -/
def finiteAdeleBaseChange : FiniteAdeleRing A K →+* FiniteAdeleRing B L :=
  RestrictedProduct.mapAlongRingHom
    (fun v : HeightOneSpectrum A ↦ v.adicCompletion K)
    (fun w : HeightOneSpectrum B ↦ w.adicCompletion L)
    (fun w ↦ w.under A) tendsto_under
    (fun w ↦ adicCompletionComap (K := K) (L := L) (w.under A) w)
    (Eventually.of_forall fun w ↦ adicCompletionComap_mapsTo_integers
      (K := K) (L := L) (w.under A) w)

@[simp] theorem finiteAdeleBaseChange_apply (x : FiniteAdeleRing A K)
    (w : HeightOneSpectrum B) :
    finiteAdeleBaseChange (A := A) (B := B) (K := K) (L := L) x w =
      adicCompletionComap (K := K) (L := L) (w.under A) w (x (w.under A)) := rfl

@[simp] theorem finiteAdeleBaseChange_algebraMap (x : K) :
    finiteAdeleBaseChange (A := A) (B := B) (K := K) (L := L)
      (algebraMap K (FiniteAdeleRing A K) x) =
      algebraMap L (FiniteAdeleRing B L) (algebraMap K L x) := by
  apply FiniteAdeleRing.ext L
  intro w
  change adicCompletionComap (K := K) (L := L) (w.under A) w
    ((algebraMap K (FiniteAdeleRing A K) x) (w.under A)) =
    (algebraMap L (FiniteAdeleRing B L) (algebraMap K L x)) w
  change adicCompletionComap (K := K) (L := L) (w.under A) w
    (algebraMap K ((w.under A).adicCompletion K) x) =
    algebraMap L (w.adicCompletion L) (algebraMap K L x)
  exact adicCompletionComap_algebraMap (K := K) (L := L) (w.under A) w x

end

end LeanNTBench.NumberField
