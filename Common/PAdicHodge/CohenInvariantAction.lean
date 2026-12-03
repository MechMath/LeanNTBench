import Common.PAdicHodge.CohenTensorMaps

/-! The actual Galois representation on the Frobenius-fixed tensor module.
Continuity and finiteness are not presumed. -/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

theorem residueGaloisCohenLinear_one :
    residueGaloisCohenLinear p E O D P 1 = LinearMap.id := by
  apply LinearMap.ext
  intro b
  change periodGaloisMap p O (P.galois 1) b = b
  rw [map_one, periodGaloisMap_one]
  rfl

theorem residueGaloisCohenLinear_mul (σ τ : SeparableGaloisGroup E) :
    residueGaloisCohenLinear p E O D P (σ * τ) =
      (residueGaloisCohenLinear p E O D P σ).comp
        (residueGaloisCohenLinear p E O D P τ) := by
  apply LinearMap.ext
  intro b
  change periodGaloisMap p O (P.galois (σ * τ)) b =
    periodGaloisMap p O (P.galois σ) (periodGaloisMap p O (P.galois τ) b)
  rw [map_mul, periodGaloisMap_mul]
  rfl

theorem phiModuleTensorAction_one (M : EtalePhiModule O D.frobeniusLift) :
    phiModuleTensorAction p E O D P M 1 = LinearMap.id := by
  unfold phiModuleTensorAction
  rw [residueGaloisCohenLinear_one, TensorProduct.map_id]

theorem phiModuleTensorAction_mul (M : EtalePhiModule O D.frobeniusLift)
    (σ τ : SeparableGaloisGroup E) :
    phiModuleTensorAction p E O D P M (σ * τ) =
      (phiModuleTensorAction p E O D P M σ).comp
        (phiModuleTensorAction p E O D P M τ) := by
  unfold phiModuleTensorAction
  rw [residueGaloisCohenLinear_mul, ← TensorProduct.map_comp, LinearMap.id_comp]

variable (F : CohenFrobeniusPresentation p E O D P)

theorem phiModuleInvariantsAction_one (M : EtalePhiModule O D.frobeniusLift) :
    phiModuleInvariantsAction p E O D P F M 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (phiModuleTensorAction_one p E O D P M) x.val

theorem phiModuleInvariantsAction_mul (M : EtalePhiModule O D.frobeniusLift)
    (σ τ : SeparableGaloisGroup E) :
    phiModuleInvariantsAction p E O D P F M (σ * τ) =
      (phiModuleInvariantsAction p E O D P F M σ).comp
        (phiModuleInvariantsAction p E O D P F M τ) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (phiModuleTensorAction_mul p E O D P M σ τ) x.val

/-- The genuine Galois action on V(M), built from the completed ring action. -/
def phiModuleInvariantsRepresentation (M : EtalePhiModule O D.frobeniusLift) :
    SeparableGaloisGroup E →*
      (phiModuleInvariants p E O D P F M ≃ₗ[ℤ_[p]]
        phiModuleInvariants p E O D P F M) where
  toFun σ := LinearEquiv.ofLinear
    (phiModuleInvariantsAction p E O D P F M σ)
    (phiModuleInvariantsAction p E O D P F M σ⁻¹)
    (by rw [← phiModuleInvariantsAction_mul, mul_inv_cancel, phiModuleInvariantsAction_one])
    (by rw [← phiModuleInvariantsAction_mul, inv_mul_cancel, phiModuleInvariantsAction_one])
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun (phiModuleInvariantsAction_one p E O D P F M) x
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun (phiModuleInvariantsAction_mul p E O D P F M σ τ) x

end
end LeanNTBench.PAdicHodge
