import Common.PAdicHodge.GeneralCohenAlgebra
import Common.PAdicHodge.AdicEtaleCompletionLift
import Common.PAdicHodge.ValuedThetaSurjectivity
import Mathlib.RingTheory.Etale.Field

/-! The concrete Cohen coefficient embedding lifts the actual base field
into its theta-adic period ring by formal etaleness. Finite generation of
the integer extension is discharged by the Cohen construction separately. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

local instance instAnonGeneralCohenDeRhamLift1 : Module.Finite (CoefficientField K p) K := finite_coefficientExtension K p
local instance instAnonGeneralCohenDeRhamLift2 : CharZero (CoefficientField K p) :=
  (RingHom.charZero_iff (cohenCoefficientToBase K p).injective).mpr inferInstance
local instance instAnonGeneralCohenDeRhamLift3 : Algebra.FormallyEtale (CoefficientField K p) K :=
  Algebra.FormallyEtale.of_isSeparable (CoefficientField K p) K
local instance instAnonGeneralCohenDeRhamLift4 : Algebra (CoefficientField K p) (Completed K) :=
  (cohenCoefficientToCompleted K p).toAlgebra
local instance instAnonGeneralCohenDeRhamLift5 : IsScalarTower (CoefficientField K p) K (Completed K) :=
  IsScalarTower.of_algebraMap_eq (R := CoefficientField K p) (S := K)
    (A := Completed K) (fun x =>
      congrArg (fun f : CoefficientField K p →+* Completed K => f x)
        (cohenCoefficientToCompleted_eq_base K p))
local instance instAnonGeneralCohenDeRhamLift6 : Algebra (CoefficientField K p) (ValuedFontaine.AInfInvertP (Completed K) p) :=
  (cohenToAInfInvertP K p).toAlgebra

/-- Fontaine's rational residue map with the actual coefficient scalars. -/
def cohenThetaAlg : ValuedFontaine.AInfInvertP (Completed K) p →ₐ[CoefficientField K p]
    Completed K :=
  { ValuedFontaine.thetaQ (Completed K) p with
    commutes' := fun x => congrArg (fun f : CoefficientField K p →+* Completed K => f x)
      (thetaQ_cohenToAInfInvertP K p) }

/-- The actual theta residue identifies with the completed algebraic closure. -/
def cohenThetaResidueEquiv :
    (ValuedFontaine.AInfInvertP (Completed K) p ⧸
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ≃ₐ[CoefficientField K p]
      Completed K :=
  Ideal.quotientKerAlgEquivOfSurjective (f := cohenThetaAlg K p)
    (ValuedFontaine.thetaQ_surjective (Completed K) p)

/-- The ordinary base inclusion transported into the actual theta residue. -/
def cohenBaseToThetaResidue : K →ₐ[CoefficientField K p]
    (ValuedFontaine.AInfInvertP (Completed K) p ⧸
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) :=
  (cohenThetaResidueEquiv K p).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom (CoefficientField K p) K (Completed K))

/-- The canonical lift of the actual base field to its de Rham plus ring. -/
def generalDeRhamLift : K →+* ValuedFontaine.deRhamPlus (Completed K) p :=
  (etaleCompletionLift (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p))
    (cohenBaseToThetaResidue K p)).toRingHom

/-- Reduction of the lift is the given base-field inclusion, not a chosen section. -/
theorem deRhamReduction_generalDeRhamLift (x : K) :
    ValuedFontaine.deRhamReduction (Completed K) p (generalDeRhamLift K p x) =
      algebraMap K (Completed K) x := by
  change RingHom.kerLift (ValuedFontaine.thetaQ (Completed K) p)
    (AdicCompletion.evalOneₐ _ (etaleCompletionLift _ (cohenBaseToThetaResidue K p) x)) = _
  rw [etaleCompletionLift_residue]
  change cohenThetaResidueEquiv K p (cohenBaseToThetaResidue K p x) = _
  simp [cohenBaseToThetaResidue]

/-- The constructed base map is an embedding. -/
theorem generalDeRhamLift_injective : Function.Injective (generalDeRhamLift K p) := by
  intro x y h
  apply (algebraMap K (Completed K)).injective
  simpa only [deRhamReduction_generalDeRhamLift] using
    congrArg (ValuedFontaine.deRhamReduction (Completed K) p) h


/-- The base-field lift extends the actual rational Cohen coefficients. -/
theorem generalDeRhamLift_commutes (x : CoefficientField K p) :
    generalDeRhamLift K p (cohenCoefficientToBase K p x) =
      ValuedFontaine.toDeRhamPlus (Completed K) p (cohenToAInfInvertP K p x) :=
  (etaleCompletionLift (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p))
    (cohenBaseToThetaResidue K p)).commutes x

end
end LeanNTBench.PAdicHodge.GeneralBase
