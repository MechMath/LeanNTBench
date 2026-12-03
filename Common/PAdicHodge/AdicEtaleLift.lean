import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! Unique lifting from a residue quotient through an adically complete target.
This supplies the finite étale lifting step needed to construct Frobenius on
unramified Cohen extensions; it contains no Fontaine descent assertion. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [FormallyEtale R A]
variable (I : Ideal B)

private theorem quotientToResidue_nilpotent (n : ℕ) (hn : n ≠ 0) :
    IsNilpotent (RingHom.ker
      ((Ideal.Quotient.factorₐ R (I.pow_le_self hn)) : B ⧸ I ^ n →+* B ⧸ I)) := by
  change IsNilpotent (RingHom.ker (Ideal.Quotient.factor (I.pow_le_self hn)))
  rw [Ideal.Quotient.factor_ker]
  exact ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩

/-- The unique infinitesimal lift into B/I^n of a residue algebra map. -/
def etaleQuotientLift (f : A →ₐ[R] B ⧸ I) (n : ℕ) : A →ₐ[R] B ⧸ I ^ n := by
  classical
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (B ⧸ I ^ 0) := by simp
    exact default
  · exact FormallySmooth.liftOfSurjective f
      (Ideal.Quotient.factorₐ R (I.pow_le_self hn))
      (Ideal.Quotient.factor_surjective (I.pow_le_self hn)) (quotientToResidue_nilpotent I n hn)

theorem etaleQuotientLift_residue (f : A →ₐ[R] B ⧸ I) (n : ℕ) (hn : n ≠ 0) :
    (Ideal.Quotient.factorₐ R (I.pow_le_self hn)).comp (etaleQuotientLift I f n) = f := by
  simpa only [etaleQuotientLift, dif_neg hn] using
    (FormallySmooth.comp_liftOfSurjective f
    (Ideal.Quotient.factorₐ R (I.pow_le_self hn))
    (Ideal.Quotient.factor_surjective (I.pow_le_self hn)) (quotientToResidue_nilpotent I n hn))

theorem etaleQuotientLift_unique (f : A →ₐ[R] B ⧸ I) (n : ℕ) (hn : n ≠ 0)
    (g : A →ₐ[R] B ⧸ I ^ n)
    (hg : (Ideal.Quotient.factorₐ R (I.pow_le_self hn)).comp g = f) :
    g = etaleQuotientLift I f n :=
  FormallyUnramified.lift_unique'
    (Ideal.Quotient.factorₐ R (I.pow_le_self hn))
    (quotientToResidue_nilpotent I n hn) _ _
    (hg.trans (etaleQuotientLift_residue I f n hn).symm)

/-- The infinitesimal lifts form the compatible family required by completion. -/
theorem etaleQuotientLift_compatible (f : A →ₐ[R] B ⧸ I)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp
      (etaleQuotientLift I f n) = etaleQuotientLift I f m := by
  by_cases hm : m = 0
  · subst m
    apply AlgHom.ext
    intro a
    haveI : Subsingleton (B ⧸ I ^ 0) := by simp
    exact Subsingleton.elim _ _
  have hn : n ≠ 0 := by omega
  apply etaleQuotientLift_unique I f m hm
  have hcomp :
      (Ideal.Quotient.factorₐ R (I.pow_le_self hm)).comp
        (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)) =
      Ideal.Quotient.factorₐ R (I.pow_le_self hn) := by
    apply AlgHom.ext
    intro x
    refine Quotient.inductionOn' x ?_
    intro b
    rfl
  rw [← AlgHom.comp_assoc, hcomp]
  exact etaleQuotientLift_residue I f n hn

variable [IsAdicComplete I B]

/-- Lift a residue map from a formally étale algebra into an adically complete
ring by the actual inverse-limit construction. -/
def adicEtaleLift (f : A →ₐ[R] B ⧸ I) : A →ₐ[R] B :=
  IsAdicComplete.liftAlgHom I (etaleQuotientLift I f)
    (etaleQuotientLift_compatible I f)

theorem adicEtaleLift_residue (f : A →ₐ[R] B ⧸ I) :
    (Ideal.Quotient.mkₐ R I).comp (adicEtaleLift I f) = f := by
  apply AlgHom.ext
  intro a
  have h := AlgHom.congr_fun (etaleQuotientLift_residue I f 1 (by omega)) a
  have heval := IsAdicComplete.mk_liftAlgHom I (etaleQuotientLift I f)
    (etaleQuotientLift_compatible I f) 1 a
  change Ideal.Quotient.mk I (adicEtaleLift I f a) = _
  have hfactor (b : B) :
      Ideal.Quotient.factor (I.pow_le_self (show 1 ≠ 0 by omega))
        (Ideal.Quotient.mk (I ^ 1) b) = Ideal.Quotient.mk I b := rfl
  rw [← hfactor, adicEtaleLift, heval]
  exact h

/-- The adic lift is uniquely determined by its residue value. -/
theorem adicEtaleLift_unique (f : A →ₐ[R] B ⧸ I) (g : A →ₐ[R] B)
    (hg : (Ideal.Quotient.mkₐ R I).comp g = f) : g = adicEtaleLift I f := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' I
  intro n a
  change Ideal.Quotient.mk (I ^ n) (g a) =
    Ideal.Quotient.mk (I ^ n) (adicEtaleLift I f a)
  rw [adicEtaleLift, IsAdicComplete.mk_liftAlgHom]
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (B ⧸ I ^ 0) := by simp
    exact Subsingleton.elim _ _
  have h : (Ideal.Quotient.mkₐ R (I ^ n)).comp g = etaleQuotientLift I f n := by
    apply etaleQuotientLift_unique I f n hn
    apply AlgHom.ext
    intro x
    exact AlgHom.congr_fun hg x
  exact AlgHom.congr_fun h a

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open Algebra

/-- Twisting the target scalar map turns a semilinear residue map into an
algebra map. Thus finite étale Frobenius lifting needs no assumed lift or
uniqueness field: both follow from formal étaleness and completeness. -/
theorem existsUnique_semilinear_adicEtaleLift
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [FormallyEtale R A]
    (I : Ideal B) [IsAdicComplete I B] (φ : R →+* R)
    (f : A →+* B ⧸ I)
    (hf : ∀ r, f (algebraMap R A r) =
      Ideal.Quotient.mk I (algebraMap R B (φ r))) :
    ∃! g : A →+* B,
      (∀ r, g (algebraMap R A r) = algebraMap R B (φ r)) ∧
      (Ideal.Quotient.mk I).comp g = f := by
  let b : R →+* B := (algebraMap R B).comp φ
  letI : Algebra R B := b.toAlgebra
  let f' : A →ₐ[R] B ⧸ I := { f with commutes' := hf }
  let g := adicEtaleLift I f'
  refine ⟨g.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · intro r
    exact g.commutes r
  · exact congrArg AlgHom.toRingHom (adicEtaleLift_residue I f')
  · intro h hh
    let h' : A →ₐ[R] B := { h with commutes' := hh.1 }
    have heq : (Ideal.Quotient.mkₐ R I).comp h' = f' := by
      apply AlgHom.ext
      exact RingHom.congr_fun hh.2
    exact congrArg AlgHom.toRingHom (adicEtaleLift_unique I f' h' heq)

end
end LeanNTBench.PAdicHodge
