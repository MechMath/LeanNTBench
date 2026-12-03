import Common.PAdicHodge.AdicEtaleLift
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Formally etale residue maps lift to the actual adic inverse limit, without
assuming that the ring before completion is complete. -/
namespace LeanNTBench.PAdicHodge

noncomputable section
open Algebra
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [FormallyEtale R A]
variable (I : Ideal B)

/-- The compatible infinitesimal lifts define a map into the actual completion. -/
def etaleCompletionLift (f : A →ₐ[R] B ⧸ I) : A →ₐ[R] AdicCompletion I B :=
  AdicCompletion.liftAlgHom I (etaleQuotientLift I f)
    (etaleQuotientLift_compatible I f)

@[simp]
theorem etaleCompletionLift_projection (f : A →ₐ[R] B ⧸ I) (n : ℕ) (a : A) :
    AdicCompletion.evalₐ I n (etaleCompletionLift I f a) =
      etaleQuotientLift I f n a :=
  AdicCompletion.evalₐ_liftAlgHom I _ _ n a

/-- The lifted map reduces to the specified map on the first quotient. -/
theorem etaleCompletionLift_residue (f : A →ₐ[R] B ⧸ I) (a : A) :
    AdicCompletion.evalOneₐ I (etaleCompletionLift I f a) = f a := by
  unfold etaleCompletionLift
  rw [AdicCompletion.evalOneₐ_liftAlgHom]
  exact AlgHom.congr_fun (etaleQuotientLift_residue I f 1 (by omega)) a

/-- A map from a formally etale algebra to the actual completion is uniquely
determined by its residue. -/
theorem etaleCompletionLift_unique (f : A →ₐ[R] B ⧸ I)
    (g : A →ₐ[R] AdicCompletion I B)
    (hg : ((AdicCompletion.evalOneₐ I).restrictScalars R).comp g = f) :
    g = etaleCompletionLift I f := by
  apply AlgHom.ext
  intro a
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [etaleCompletionLift_projection]
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (B ⧸ I ^ 0) := by simp
    exact Subsingleton.elim _ _
  have hlevel : ((Ideal.Quotient.factorₐ R (I.pow_le_self hn)).comp
      (((AdicCompletion.evalₐ I n).restrictScalars R).comp g)) = f := by
    apply AlgHom.ext
    intro x
    have h := AlgHom.congr_fun hg x
    change AdicCompletion.evalOneₐ I (g x) = f x at h
    change Ideal.Quotient.factor (I.pow_le_self hn)
      (AdicCompletion.evalₐ I n (g x)) = f x
    calc
      _ = Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)
          (AdicCompletion.evalₐ I 1 (g x)) := by
            obtain ⟨r, hr⟩ := AdicCompletion.mk_surjective I B (g x)
            rw [← hr]
            simp [AdicCompletion.evalₐ_mk, Ideal.Quotient.factor]
            have hc := AdicCompletion.AdicCauchySequence.mk_eq_mk
              (I := I) (Nat.one_le_iff_ne_zero.mpr hn) r
            change (Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal B)) (r n) =
              (Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal B)) (r 1) at hc
            have hi : (I ^ 1 • ⊤ : Ideal B) = I := by simp
            rw [hi] at hc
            exact hc
      _ = f x := h
  exact AlgHom.congr_fun
    (etaleQuotientLift_unique I f n hn
      (((AdicCompletion.evalₐ I n).restrictScalars R).comp g) hlevel) a

end
end LeanNTBench.PAdicHodge
