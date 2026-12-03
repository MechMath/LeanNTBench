import Common.PAdicHodge.FiniteCohenLift
import Common.PAdicHodge.AdicResidueIdempotent
import Common.PAdicHodge.ConnectedEtaleField
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Field

/-! The actual finite unramified residue algebras, obtained by base change
of their integral closures. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O))

/-- The residue algebra is the quotient by the extended base maximal ideal. -/
abbrev finiteCohenResidueAlgebra := integralClosure O L ⧸
  (IsLocalRing.maximalIdeal O).map (algebraMap O (integralClosure O L))

instance finiteCohenResidueAlgebra_algebra :
    Algebra (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

/-- Identification with the literal modulo-p quotient used for Frobenius. -/
def finiteCohenResiduePrimeEquiv (D : CohenData p E O) :
    finiteCohenResidueAlgebra O L ≃ₐ[O]
      (integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)}) :=
  Ideal.quotientEquivAlgOfEq O (by rw [D.maximalIdeal_eq]; simp [Ideal.map_span])

/-- Étaleness descends by the actual tensor-product base change. -/
theorem finiteCohenResidue_etale (hL : IsFiniteUnramified O L) :
    Algebra.Etale (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) := by
  change Algebra.Etale (O ⧸ IsLocalRing.maximalIdeal O) _
  haveI : Algebra.Etale O (integralClosure O L) := hL.2.2
  exact Algebra.Etale.of_equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor
      (integralClosure O L) (IsLocalRing.maximalIdeal O)).symm

/-- Finiteness also descends; the quotient is an actual finite étale algebra
over the Cohen residue field, not an arbitrary field supplied by an interface. -/
theorem finiteCohenResidue_finite (hL : IsFiniteUnramified O L) :
    Module.Finite (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) := by
  change Module.Finite (O ⧸ IsLocalRing.maximalIdeal O) _
  haveI : Module.Finite O (integralClosure O L) := hL.2.1
  exact Module.Finite.equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor
      (integralClosure O L) (IsLocalRing.maximalIdeal O)).symm.toLinearEquiv

/-- The integral-closure domain and adic completeness force the finite
étale residue algebra to be a field, without assuming this in its carrier. -/
theorem finiteCohenResidue_isField (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) : IsField (finiteCohenResidueAlgebra O L) := by
  let I := (IsLocalRing.maximalIdeal O).map (algebraMap O (integralClosure O L))
  have hI : I = Ideal.span {(p : integralClosure O L)} := by
    simp [I, D.maximalIdeal_eq, Ideal.map_span]
  haveI : IsAdicComplete I (integralClosure O L) := by
    rw [hI]
    exact finiteCohen_isAdicComplete p E O L D hL
  have hproper : I ≠ ⊤ := by
    intro htop
    haveI : IsAdicComplete (⊤ : Ideal (integralClosure O L)) (integralClosure O L) := by
      rw [← htop]
      infer_instance
    haveI : Subsingleton (integralClosure O L) :=
      IsAdicComplete.subsingleton (integralClosure O L)
        (inferInstance : IsAdicComplete (⊤ : Ideal (integralClosure O L)) (integralClosure O L))
    exact zero_ne_one (Subsingleton.elim (0 : integralClosure O L) 1)
  haveI : Nontrivial (finiteCohenResidueAlgebra O L) :=
    Ideal.Quotient.nontrivial_iff.mpr hproper
  haveI : Algebra.Etale (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) :=
    finiteCohenResidue_etale O L hL
  apply etale_isField_of_trivial_idempotents (IsLocalRing.ResidueField O)
  exact residue_idempotent_eq_zero_or_one I

/-- Field structure on the concrete finite residue quotient, obtained from
the proved field property. -/
abbrev finiteCohenResidueFieldStructure (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) : Field (finiteCohenResidueAlgebra O L) :=
  (finiteCohenResidue_isField p E O L D hL).toField

/-- The finite residue extension is separable, as required for embedding it
in the actual separable closure of the base residue field. -/
theorem finiteCohenResidue_separable (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) :
    letI := finiteCohenResidueFieldStructure p E O L D hL
    Algebra.IsSeparable (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) := by
  letI := finiteCohenResidueFieldStructure p E O L D hL
  haveI : Algebra.Etale (IsLocalRing.ResidueField O) (finiteCohenResidueAlgebra O L) :=
    finiteCohenResidue_etale O L hL
  exact Algebra.FormallyUnramified.isSeparable _ _

/-- An actual finite residue embedding. Choosing embeddings at all finite
levels independently does not establish their compatibility in the union. -/
def finiteCohenResidueEmbedding (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) :
    finiteCohenResidueAlgebra O L →ₐ[IsLocalRing.ResidueField O]
      SeparableClosure (IsLocalRing.ResidueField O) := by
  letI := finiteCohenResidueFieldStructure p E O L D hL
  haveI := finiteCohenResidue_separable p E O L D hL
  exact IsSepClosed.lift

end
end LeanNTBench.PAdicHodge
