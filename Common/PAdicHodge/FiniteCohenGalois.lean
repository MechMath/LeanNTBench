import Common.PAdicHodge.FiniteCohenLift
import Common.PAdicHodge.EtaleReduction
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! Actual finite unramified field automorphisms are identified with the
automorphisms of the integral residue quotient. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O))

/-- Residue identification for the actual finite unramified extension. This
is built from integral restriction and proved adic lifting, not assumed. -/
def finiteCohenGaloisReduction (D : CohenData p E O) (hL : IsFiniteUnramified O L) :
    (L ≃ₐ[CohenFractionField O] L) ≃*
      ((integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)}) ≃ₐ[O]
       (integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)})) := by
  haveI : FiniteDimensional (CohenFractionField O) L := hL.1
  haveI : Algebra.Etale O (integralClosure O L) := hL.2.2
  haveI := finiteCohen_isAdicComplete p E O L D hL
  exact (galRestrict O (CohenFractionField O) L (integralClosure O L)).trans
    (etalePrimeAutomorphismEquiv p)

/-- The reduction equivalence is the actual action on residue classes. -/
theorem finiteCohenGaloisReduction_mk (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) (σ : L ≃ₐ[CohenFractionField O] L)
    (x : integralClosure O L) :
    finiteCohenGaloisReduction p E O L D hL σ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)})
        (galRestrict' O (integralClosure O L) (integralClosure O L) σ.toAlgHom x) := rfl

end
end LeanNTBench.PAdicHodge
