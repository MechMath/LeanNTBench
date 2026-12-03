import Common.PAdicHodge.GeneralCohenConstants
import Common.PAdicHodge.GeneralWittTheta
import Common.PAdicHodge.GeneralIntegerMaps

/-! The perfect residue field of a general complete mixed-characteristic
discretely valued field supplies actual constants in its Fontaine rings. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
local instance cohenBaseNormValued : Valued K ℝ≥0 := NormedField.toValued
variable [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

private instance cohenBasePrimeNonzero : Fact (Valued.v (p : K) ≠ 0) :=
  ⟨by simp only [ne_eq, map_eq_zero]; exact_mod_cast
    (Fact.out : p.Prime).ne_zero⟩
private instance cohenBasePrimeSmall : Fact (Valued.v (p : K) < 1) :=
  ⟨(Fact.out : ‖(p : K)‖ < 1)⟩

private instance baseIntegersAdicComplete :
    IsAdicComplete (Ideal.span {(p : baseIntegers K)}) (baseIntegers K) :=
  ValuedFontaine.integers_adicComplete K p

/-- The canonical Cohen map followed by the actual inclusion into the
completed algebraic closure's integer ring. -/
def cohenToCompletedIntegers :
    WittVector p (IsLocalRing.ResidueField (baseIntegers K)) →+*
      ValuedFontaine.Integers (Completed K) :=
  (integersToCompleted K).comp (canonicalCohenMap p (baseIntegers K))

/-- The actual coefficient field embeds in the original base field. -/
def cohenCoefficientToBase :
    ValuedFontaine.WittCoefficientField p
      (IsLocalRing.ResidueField (baseIntegers K)) →+* K :=
  Localization.awayLift
    (((Valued.v : Valuation K ℝ≥0).valuationSubring.subtype).comp
      (canonicalCohenMap p (baseIntegers K)))
    (p : WittVector p (IsLocalRing.ResidueField (baseIntegers K))) (by
      apply isUnit_iff_ne_zero.mpr
      simp only [map_natCast]
      exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- Actual rational Witt constants of a general base field in `A_inf[1/p]`. -/
def cohenToAInfInvertP :
    ValuedFontaine.WittCoefficientField p
      (IsLocalRing.ResidueField (baseIntegers K)) →+*
      ValuedFontaine.AInfInvertP (Completed K) p :=
  ValuedFontaine.wittConstantsQ (Completed K) p _
    (cohenToCompletedIntegers K p)

/-- Ordinary inclusion of the same coefficient field into the completed
algebraic closure, induced by the constructed Cohen map. -/
def cohenCoefficientToCompleted :
    ValuedFontaine.WittCoefficientField p
      (IsLocalRing.ResidueField (baseIntegers K)) →+* Completed K :=
  ValuedFontaine.wittCoefficientToC (Completed K) p _
    (cohenToCompletedIntegers K p)

/-- The completed coefficient map is exactly the original K-inclusion. -/
theorem cohenCoefficientToCompleted_eq_base :
    cohenCoefficientToCompleted K p =
      (algebraMap K (Completed K)).comp (cohenCoefficientToBase K p) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (p : WittVector p
      (IsLocalRing.ResidueField (baseIntegers K))))
  ext x
  change cohenCoefficientToCompleted K p (algebraMap _ _ x) =
    algebraMap K (Completed K) (cohenCoefficientToBase K p (algebraMap _ _ x))
  rw [cohenCoefficientToCompleted, cohenCoefficientToBase]
  unfold ValuedFontaine.wittCoefficientToC
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  change ((cohenToCompletedIntegers K p x :
    ValuedFontaine.Integers (Completed K)) : Completed K) =
      algebraMap K (Completed K)
        ((canonicalCohenMap p (baseIntegers K) x : baseIntegers K) : K)
  exact integersToCompleted_coe K _

/-- Fontaine theta respects the canonical Cohen coefficients for every
complete mixed-characteristic DVR with perfect residue field. -/
theorem thetaQ_cohenToAInfInvertP :
    (ValuedFontaine.thetaQ (Completed K) p).comp (cohenToAInfInvertP K p) =
      cohenCoefficientToCompleted K p :=
  ValuedFontaine.thetaQ_wittConstantsQ (Completed K) p _
    (cohenToCompletedIntegers K p)

end
end LeanNTBench.PAdicHodge.GeneralBase
