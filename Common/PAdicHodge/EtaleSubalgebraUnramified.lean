import Common.PAdicHodge.CohenPeriodRing
import Common.PAdicHodge.SubalgebraFractionField
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! A finite étale integrally closed subalgebra determines an actual finite
unramified intermediate field, with its genuine integral closure. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open scoped nonZeroDivisors

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O]

/-- The finite étale subalgebra and the integral closure of its generated
fraction field are the same up to their canonical integral-closure equivalence. -/
def etaleSubalgebraIntegralClosureEquiv (S : Subalgebra O (CohenAlgebraicClosure O))
    [Module.Finite O S] [IsIntegrallyClosed S] :
    S ≃ₐ[O] integralClosure O (subalgebraFractionField (F := CohenFractionField O) S) := by
  haveI := subalgebraFraction_isIntegralClosure (F := CohenFractionField O) S
  exact IsIntegralClosure.equiv O S
    (subalgebraFractionField (F := CohenFractionField O) S) _

/-- The generated field satisfies the actual definition used in the maximal
unramified Cohen extension. -/
theorem etaleSubalgebra_isFiniteUnramified (S : Subalgebra O (CohenAlgebraicClosure O))
    [Module.Finite O S] [Algebra.Etale O S] [IsIntegrallyClosed S] :
    IsFiniteUnramified O (subalgebraFractionField (F := CohenFractionField O) S) := by
  let L := subalgebraFractionField (F := CohenFractionField O) S
  haveI : IsFractionRing S L := subalgebraFraction_isFractionRing (F := CohenFractionField O) S
  haveI : IsIntegralClosure S O L :=
    subalgebraFraction_isIntegralClosure (F := CohenFractionField O) S
  haveI : Algebra.IsAlgebraic (CohenFractionField O) L :=
    isAlgebraic_of_isFractionRing (R := O) (S := S) (CohenFractionField O) L
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S O⁰) L :=
    IsIntegralClosure.isLocalization O (CohenFractionField O) L S
  have hfin : Module.Finite (CohenFractionField O) L :=
    Module.Finite.of_isLocalization O S O⁰
  let e := etaleSubalgebraIntegralClosureEquiv O S
  exact ⟨hfin, Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

end
end LeanNTBench.PAdicHodge
