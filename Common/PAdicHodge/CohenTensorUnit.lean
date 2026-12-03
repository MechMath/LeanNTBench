import Common.PAdicHodge.CohenInvariantAction

/-! The actual tensor units and scalar maps for the integral Fontaine functors.
The assertions that the scalar comparisons are isomorphisms belong to the
exercise, not to these definitions. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
universe u
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- The unit Frobenius module: the coefficient ring with its given Frobenius. -/
abbrev etalePhiUnit (O : Type u) [CommRing O] (φ : O →+* O) :
    EtalePhiModule O φ where
  carrier := ModuleCat.of O O
  finite := inferInstance
  frobenius := {
    toFun := φ
    map_add' := map_add φ
    map_smul' := fun a b => map_mul φ a b }
  etale := by
    apply top_unique
    intro a _
    have h : (1 : O) ∈ Submodule.span O (Set.range φ) :=
      Submodule.subset_span ⟨1, map_one φ⟩
    simpa using (Submodule.span O (Set.range φ)).smul_mem a h

/-- The trivial rank-one p-adic representation; ULift matches the group universe. -/
abbrev integralRepresentationUnit (p : ℕ) [Fact p.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] : IntegralRepresentation p G where
  carrier := ModuleCat.of ℤ_[p] (ULift.{u} ℤ_[p])
  finite := Module.Finite.equiv (ULift.moduleEquiv.symm)
  action := 1
  continuous := by
    intro x n
    simpa using isOpen_univ (X := G)

variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The literal scalar map into D of the trivial representation. -/
def representationInvariantsUnitComparison :
    O →ₗ[O] representationInvariants p E O D P
      (integralRepresentationUnit p (SeparableGaloisGroup E)) :=
  LinearMap.toSpanSingleton O _ ⟨1 ⊗ₜ[ℤ_[p]] ULift.up 1, by
    intro σ
    change residueGaloisMap p E O D P σ 1 ⊗ₜ[ℤ_[p]] ULift.up 1 = _
    rw [map_one]⟩

/-- The literal p-adic scalar map into V of the coefficient Frobenius module. -/
def phiModuleInvariantsUnitComparison (F : CohenFrobeniusPresentation p E O D P) :
    ULift.{u} ℤ_[p] →ₗ[ℤ_[p]] phiModuleInvariants p E O D P F
      (etalePhiUnit O D.frobeniusLift) :=
  (LinearMap.toSpanSingleton ℤ_[p] _ ⟨1 ⊗ₜ[O] (1 : O), by
    change completedFrobenius p E O D P F 1 ⊗ₜ[O] D.frobeniusLift 1 = _
    rw [map_one, map_one]⟩).comp ULift.moduleEquiv.toLinearMap

theorem representationInvariantsUnitComparison_frobenius
    (F : CohenFrobeniusPresentation p E O D P) (a : O) :
    representationInvariantsFrobenius p E O D P F
      (integralRepresentationUnit p (SeparableGaloisGroup E))
      (representationInvariantsUnitComparison p E O D P a) =
    representationInvariantsUnitComparison p E O D P (D.frobeniusLift a) := by
  apply Subtype.ext
  change representationTensorFrobenius p E O D P F _
    (a • (1 ⊗ₜ[ℤ_[p]] ULift.up 1)) = D.frobeniusLift a • _
  rw [representationTensorFrobenius_smul]
  change D.frobeniusLift a •
    (completedFrobenius p E O D P F 1 ⊗ₜ[ℤ_[p]] ULift.up 1) = _
  rw [map_one]

theorem phiModuleInvariantsUnitComparison_galois
    (F : CohenFrobeniusPresentation p E O D P)
    (σ : SeparableGaloisGroup E) (a : ULift.{u} ℤ_[p]) :
    phiModuleInvariantsRepresentation p E O D P F (etalePhiUnit O D.frobeniusLift) σ
      (phiModuleInvariantsUnitComparison p E O D P F a) =
    phiModuleInvariantsUnitComparison p E O D P F a := by
  apply Subtype.ext
  change phiModuleTensorAction p E O D P _ σ
    (a.down • (1 ⊗ₜ[O] (1 : O))) = a.down • _
  rw [phiModuleTensorAction_smul]
  change a.down • (residueGaloisMap p E O D P σ 1 ⊗ₜ[O] (1 : O)) = _
  rw [map_one]

end
end LeanNTBench.PAdicHodge
