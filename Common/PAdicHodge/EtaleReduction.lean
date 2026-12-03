import Common.PAdicHodge.AdicEtaleLift
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Group.Units.Equiv

/-! Full faithfulness of reduction for the finite étale Cohen extension step.
The maps are the actual quotient maps and unique adic lifts. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (p : ℕ)

/-- Reduction modulo p of an actual algebra map. -/
def primeReductionMap (f : A →ₐ[R] B) :
    (A ⧸ Ideal.span {(p : A)}) →ₐ[R] (B ⧸ Ideal.span {(p : B)}) :=
  Ideal.quotientMapₐ _ f (Ideal.map_le_iff_le_comap.mp (by
    simp [Ideal.map_span]))

@[simp] theorem primeReductionMap_mk (f : A →ₐ[R] B) (x : A) :
    primeReductionMap p f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

variable [FormallyEtale R A] [IsAdicComplete (Ideal.span {(p : B)}) B]

/-- Algebra maps on a finite étale source correspond to actual maps of its
residue quotient when the target is p-adically complete. -/
def etalePrimeReductionEquiv : (A →ₐ[R] B) ≃
    ((A ⧸ Ideal.span {(p : A)}) →ₐ[R] (B ⧸ Ideal.span {(p : B)})) where
  toFun := primeReductionMap p
  invFun f := adicEtaleLift _ (f.comp (Ideal.Quotient.mkₐ R _))
  left_inv f := by
    symm
    apply adicEtaleLift_unique
    rfl
  right_inv f := by
    apply AlgHom.ext
    intro x
    refine Quotient.inductionOn' x ?_
    intro a
    exact AlgHom.congr_fun (adicEtaleLift_residue _
      (f.comp (Ideal.Quotient.mkₐ R _))) a

/-- Reduction preserves the actual endomorphism composition law. -/
def etalePrimeEndomorphismEquiv [IsAdicComplete (Ideal.span {(p : A)}) A] :
    (A →ₐ[R] A) ≃* ((A ⧸ Ideal.span {(p : A)}) →ₐ[R]
      (A ⧸ Ideal.span {(p : A)})) where
  __ := etalePrimeReductionEquiv (R := R) (A := A) (B := A) p
  map_mul' f g := by
    apply AlgHom.ext
    intro x
    refine Quotient.inductionOn' x ?_
    intro a
    rfl

/-- The automorphism group of a complete formally étale algebra is identified
with the actual automorphism group of its residue quotient, via reduction. -/
def etalePrimeAutomorphismEquiv [IsAdicComplete (Ideal.span {(p : A)}) A] :
    (A ≃ₐ[R] A) ≃* ((A ⧸ Ideal.span {(p : A)}) ≃ₐ[R]
      (A ⧸ Ideal.span {(p : A)})) :=
  (AlgEquiv.algHomUnitsEquiv R A).symm.trans
    ((Units.mapEquiv (etalePrimeEndomorphismEquiv (R := R) (A := A) p)).trans
      (AlgEquiv.algHomUnitsEquiv R (A ⧸ Ideal.span {(p : A)})))

@[simp] theorem etalePrimeAutomorphismEquiv_mk
    [IsAdicComplete (Ideal.span {(p : A)}) A] (σ : A ≃ₐ[R] A) (x : A) :
    etalePrimeAutomorphismEquiv p σ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (σ x) := rfl

end
end LeanNTBench.PAdicHodge
