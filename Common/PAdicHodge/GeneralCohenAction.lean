import Common.PAdicHodge.GeneralCohenDeRhamLift
import Common.PAdicHodge.WittConstantsAction

/-! The actual absolute Galois action fixes the constructed Cohen coefficients
and the formally etale base-field lift. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 800000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

/-- Reduction of the completed action is the original action on C_p. -/
theorem deRhamReduction_galois
    (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : ValuedFontaine.deRhamPlus (Completed K) p) :
    ValuedFontaine.deRhamReduction (Completed K) p
      (deRhamPlusGaloisHom K p σ x) =
    completedGaloisAut K σ
      (ValuedFontaine.deRhamReduction (Completed K) p x) := by
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  let τ := completedGaloisValuedHom K σ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (ValuedFontaine.deRhamProjection (Completed K) p 1 x)
  change RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p)
      (AdicCompletion.evalOneₐ I
        (ValuedFontaine.valuedAutomorphismDeRhamPlus (Completed K) p τ x)) =
    completedGaloisAut K σ
      (RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p)
      (AdicCompletion.evalOneₐ I x))
  rw [← AdicCompletion.factorₐ_evalₐ_one,
    ← AdicCompletion.factorₐ_evalₐ_one]
  change (RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p))
      (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)
        (ValuedFontaine.deRhamProjection (Completed K) p 1
          (ValuedFontaine.valuedAutomorphismDeRhamPlusMap (Completed K) p τ x))) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlusMap_projection]
  rw [← ha, ValuedFontaine.valuedAutomorphismDeRhamLevel_mk]
  have ha' : AdicCompletion.evalₐ I 1 x = Ideal.Quotient.mk (I ^ 1) a := ha.symm
  rw [ha']
  simp only [Ideal.Quotient.factor_mk]
  change (RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p))
      (Ideal.Quotient.mk I
        (ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p τ a)) =
    completedGaloisAut K σ
      ((RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p))
        (Ideal.Quotient.mk I a))
  change ValuedFontaine.thetaQ (Completed K) p
    (ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p τ a) =
      completedGaloisAut K σ
        (ValuedFontaine.thetaQ (Completed K) p a)
  exact congrArg (fun h : ValuedFontaine.AInfInvertP (Completed K) p →+* (Completed K) => h a)
    (ValuedFontaine.thetaQ_valuedAutomorphismAInfInvertP (Completed K) p τ)


/-- Cohen constants are actual base-field integers and are therefore fixed. -/
theorem galois_cohenIntegers (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : CoefficientRing K p) :
    ValuedFontaine.valuedAutomorphismIntegers (Completed K)
      (completedGaloisValuedHom K σ) (cohenToCompletedIntegers K p x) =
      cohenToCompletedIntegers K p x := by
  apply Subtype.ext
  change completedGaloisAut K σ
    (algebraMap K (Completed K)
      ((canonicalCohenMap p (baseIntegers K) x : baseIntegers K) : K)) = _
  rw [completedGaloisAut_algebraMap]
  rfl

/-- The actual coefficient field is fixed in the rational Witt period ring. -/
theorem galois_cohenToAInfInvertP (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : CoefficientField K p) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) (cohenToAInfInvertP K p x) =
      cohenToAInfInvertP K p x :=
  ValuedFontaine.valuedAutomorphism_wittConstantsQ (Completed K) p _
    (cohenToCompletedIntegers K p) (completedGaloisValuedHom K σ)
    (galois_cohenIntegers K p σ) x

local instance instAnonGeneralCohenAction1 : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
local instance instAnonGeneralCohenAction2 : CharZero (CoefficientField K p) :=
  (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
local instance instAnonGeneralCohenAction3 : Algebra.FormallyEtale (CoefficientField K p) K :=
  Algebra.FormallyEtale.of_isSeparable (CoefficientField K p) K
local instance instAnonGeneralCohenAction4 : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance instAnonGeneralCohenAction5 : IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))
local instance instAnonGeneralCohenAction6 : Algebra (CoefficientField K p) (ValuedFontaine.AInfInvertP (Completed K) p) :=
  (cohenToAInfInvertP K p).toAlgebra


/-- The actual absolute Galois action fixes the lifted base field. -/
theorem galois_generalDeRhamLift (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : K) :
    deRhamPlusGaloisHom K p σ (generalDeRhamLift K p x) =
      generalDeRhamLift K p x := by
  let B := ValuedFontaine.AInfInvertP (Completed K) p
  let I := RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)
  let g : K →ₐ[CoefficientField K p] ValuedFontaine.deRhamPlus (Completed K) p :=
    { toRingHom := (deRhamPlusGaloisHom K p σ).toRingHom.comp (generalDeRhamLift K p)
      commutes' := by
        intro y
        change deRhamPlusGaloisHom K p σ
          (generalDeRhamLift K p (cohenCoefficientToBase K p y)) =
          ValuedFontaine.toDeRhamPlus (Completed K) p (cohenToAInfInvertP K p y)
        rw [generalDeRhamLift_commutes]
        change ValuedFontaine.valuedAutomorphismDeRhamPlus (Completed K) p
          (completedGaloisValuedHom K σ)
          (ValuedFontaine.toDeRhamPlus (Completed K) p (cohenToAInfInvertP K p y)) = _
        rw [ValuedFontaine.valuedAutomorphismDeRhamPlus_toDeRhamPlus,
          galois_cohenToAInfInvertP] }
  have hg : ((AdicCompletion.evalOneₐ I).restrictScalars (CoefficientField K p)).comp g =
      cohenBaseToThetaResidue K p := by
    apply AlgHom.ext
    intro y
    apply (RingHom.kerLift_injective (ValuedFontaine.thetaQ (Completed K) p))
    change ValuedFontaine.deRhamReduction (Completed K) p
      (deRhamPlusGaloisHom K p σ (generalDeRhamLift K p y)) =
      cohenThetaResidueEquiv K p (cohenBaseToThetaResidue K p y)
    rw [deRhamReduction_galois, deRhamReduction_generalDeRhamLift,
      completedGaloisAut_algebraMap]
    simp [cohenBaseToThetaResidue]
  have heq := etaleCompletionLift_unique I (cohenBaseToThetaResidue K p) g hg
  exact congrArg (fun f : K →ₐ[CoefficientField K p]
    ValuedFontaine.deRhamPlus (Completed K) p => f x) heq

end
end LeanNTBench.PAdicHodge.GeneralBase
