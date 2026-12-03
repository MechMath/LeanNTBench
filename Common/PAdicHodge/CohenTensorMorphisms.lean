import Common.PAdicHodge.CohenTensorComparison
import Common.PAdicHodge.CohenInvariantAction

/-! The tensor comparison maps as actual morphisms in the target
categories. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
open scoped TensorProduct
universe u
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)
variable (F : CohenFrobeniusPresentation p E O D P)

/-- Ambient multiplication commutes with the diagonal Frobenius on
representation tensors. -/
theorem cohenTensorComparison_frobenius
    (V W : IntegralRepresentation p (SeparableGaloisGroup E))
    (x : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier)
    (y : cohenPeriodRing p O ⊗[ℤ_[p]] W.carrier) :
    representationTensorFrobenius p E O D P F
      (integralRepresentationTensor p (SeparableGaloisGroup E) V W)
      (cohenTensorComparison p E O D V.carrier W.carrier (x ⊗ₜ[O] y)) =
    cohenTensorComparison p E O D V.carrier W.carrier
      ((representationTensorFrobenius p E O D P F V x) ⊗ₜ[O]
        (representationTensorFrobenius p E O D P F W y)) := by
  dsimp only [representationTensorFrobenius, integralRepresentationTensor] at *
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul b v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul c w =>
      change (completedFrobenius p E O D P F (b * c)) ⊗ₜ[ℤ_[p]]
        (v ⊗ₜ[ℤ_[p]] w) =
        (completedFrobenius p E O D P F b * completedFrobenius p E O D P F c)
          ⊗ₜ[ℤ_[p]] (v ⊗ₜ[ℤ_[p]] w)
      rw [map_mul]

/-- The D tensor comparison commutes with the actual φ operators. -/
theorem representationInvariantsTensorComparison_frobenius
    (V W : IntegralRepresentation p (SeparableGaloisGroup E))
    (x : representationInvariants p E O D P V ⊗[O]
      representationInvariants p E O D P W) :
    representationInvariantsFrobenius p E O D P F
      (integralRepresentationTensor p (SeparableGaloisGroup E) V W)
      (representationInvariantsTensorComparison p E O D P V W x) =
    representationInvariantsTensorComparison p E O D P V W
      ((TensorProduct.map
        (representationInvariantsFrobenius p E O D P F V)
        (representationInvariantsFrobenius p E O D P F W)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    apply Subtype.ext
    exact cohenTensorComparison_frobenius p E O D P F V W x.val y.val

/-- The V tensor comparison commutes with the diagonal Galois operators. -/
theorem cohenPhiTensorComparison_galois
    (M N : EtalePhiModule O D.frobeniusLift)
    (σ : SeparableGaloisGroup E)
    (x : cohenPeriodRing p O ⊗[O] M.carrier)
    (y : cohenPeriodRing p O ⊗[O] N.carrier) :
    phiModuleTensorAction p E O D P (etalePhiTensor O D.frobeniusLift M N) σ
      (cohenPhiTensorComparison p E O D M.carrier N.carrier (x ⊗ₜ[ℤ_[p]] y)) =
    cohenPhiTensorComparison p E O D M.carrier N.carrier
      ((phiModuleTensorAction p E O D P M σ x) ⊗ₜ[ℤ_[p]]
        (phiModuleTensorAction p E O D P N σ y)) := by
  dsimp only [phiModuleTensorAction, etalePhiTensor] at *
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul b m =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul c n =>
      change (residueGaloisMap p E O D P σ (b * c)) ⊗ₜ[O] (m ⊗ₜ[O] n) =
        (residueGaloisMap p E O D P σ b * residueGaloisMap p E O D P σ c)
          ⊗ₜ[O] (m ⊗ₜ[O] n)
      rw [map_mul]

/-- The V tensor comparison commutes with the actual Galois actions. -/
theorem phiModuleInvariantsTensorComparison_galois
    (M N : EtalePhiModule O D.frobeniusLift)
    (σ : SeparableGaloisGroup E)
    (x : phiModuleInvariants p E O D P F M ⊗[ℤ_[p]]
      phiModuleInvariants p E O D P F N) :
    phiModuleInvariantsRepresentation p E O D P F
      (etalePhiTensor O D.frobeniusLift M N) σ
      (phiModuleInvariantsTensorComparison p E O D P F M N x) =
    phiModuleInvariantsTensorComparison p E O D P F M N
      ((TensorProduct.map
        (phiModuleInvariantsAction p E O D P F M σ)
        (phiModuleInvariantsAction p E O D P F N σ)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    apply Subtype.ext
    exact cohenPhiTensorComparison_galois p E O D P M N σ x.val y.val

/-- Tensoring morphisms of étale Frobenius modules. -/
def etalePhiTensorMap {M M' N N' : EtalePhiModule O D.frobeniusLift}
    (f : M ⟶ M') (g : N ⟶ N') :
    etalePhiTensor O D.frobeniusLift M N ⟶
      etalePhiTensor O D.frobeniusLift M' N' :=
  ⟨TensorProduct.map f.1 g.1, by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [TensorProduct.map_tmul, f.2, g.2]⟩

/-- Tensoring morphisms of continuous integral representations. -/
def integralRepresentationTensorMap
    {V V' W W' : IntegralRepresentation p (SeparableGaloisGroup E)}
    (f : V ⟶ V') (g : W ⟶ W') :
    integralRepresentationTensor p (SeparableGaloisGroup E) V W ⟶
      integralRepresentationTensor p (SeparableGaloisGroup E) V' W' :=
  ⟨TensorProduct.map f.1 g.1, by
    intro σ x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      change f.1 (V.action σ x) ⊗ₜ[ℤ_[p]] g.1 (W.action σ y) =
        (V'.action σ (f.1 x)) ⊗ₜ[ℤ_[p]] (W'.action σ (g.1 y))
      rw [f.2, g.2]⟩

end
end LeanNTBench.PAdicHodge
