import Common.PAdicHodge.CohenTensorMaps

/-! Compatibility needed to identify the actual invariant functors with their
Frobenius and Galois structures in the source theorem. -/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The concrete D-maps commute with the induced Frobenius. -/
theorem representationInvariantsMap_frobenius
    (F : CohenFrobeniusPresentation p E O D P)
    {V W : IntegralRepresentation p (SeparableGaloisGroup E)} (f : V ⟶ W)
    (x : representationInvariants p E O D P V) :
    representationInvariantsMap p E O D P f
      (representationInvariantsFrobenius p E O D P F V x) =
    representationInvariantsFrobenius p E O D P F W
      (representationInvariantsMap p E O D P f x) := by
  have h (y : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier) :
      representationTensorMap p E O f (representationTensorFrobenius p E O D P F V y) =
      representationTensorFrobenius p E O D P F W (representationTensorMap p E O f y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  exact Subtype.ext (h x.val)

/-- The concrete V-maps commute with the induced Galois operators. -/
theorem phiModuleInvariantsMap_galois
    (F : CohenFrobeniusPresentation p E O D P)
    {M N : EtalePhiModule O D.frobeniusLift} (f : M ⟶ N)
    (σ : SeparableGaloisGroup E) (x : phiModuleInvariants p E O D P F M) :
    phiModuleInvariantsMap p E O D P F f
      (phiModuleInvariantsAction p E O D P F M σ x) =
    phiModuleInvariantsAction p E O D P F N σ
      (phiModuleInvariantsMap p E O D P F f x) := by
  have h (y : cohenPeriodRing p O ⊗[O] M.carrier) :
      phiModuleTensorMap p E O D f (phiModuleTensorAction p E O D P M σ y) =
      phiModuleTensorAction p E O D P N σ (phiModuleTensorMap p E O D f y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b m => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  exact Subtype.ext (h x.val)

end
end LeanNTBench.PAdicHodge
