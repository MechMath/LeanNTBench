import Common.PAdicHodge.GeneralCompletedClosure
import Common.PAdicHodge.ValuedThetaSurjectivity
import Common.PAdicHodge.DeRhamLocalizationAction

/-! Actual period objects for a general complete characteristic-zero
nonarchimedean base field. No finite residue field or finite Q_p-degree
hypothesis is used. The embedding of K into the period ring is constructed
separately; it is not an arbitrary parameter of these definitions. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

/-- The actual theta-kernel quotient is the completed algebraic closure. -/
def thetaResidueEquiv :
    (ValuedFontaine.AInfInvertP (Completed K) p ⧸
      RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)) ≃+* Completed K :=
  (ValuedFontaine.thetaQ (Completed K) p).quotientKerEquivOfSurjective
    (ValuedFontaine.thetaQ_surjective (Completed K) p)

/-- The absolute Galois action on the actual generator-localized period ring. -/
def deRhamGaloisHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →*
      (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p ≃+*
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) :=
  (ValuedFontaine.valuedAutomorphismDeRhamLocalizationHom (Completed K) p).comp
    (completedGaloisValuedHom K)

end
end LeanNTBench.PAdicHodge.GeneralBase
