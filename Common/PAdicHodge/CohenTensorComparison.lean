import Common.PAdicHodge.CohenPadicScalars
import Common.PAdicHodge.CohenTensorInvariants
import Common.PAdicHodge.IntegralRepresentationTensor
import Common.PAdicHodge.EtalePhiTensor

/-! The ambient multiplication map underlying Fontaine's tensor comparison.
Its bijectivity on invariants is a theorem conclusion, not a library assumption. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- Multiply the two period-ring coefficients and tensor the module factors. -/
def cohenTensorComparison (V W : Type*) [AddCommGroup V] [AddCommGroup W]
    [Module ℤ_[p] V] [Module ℤ_[p] W] :
    (cohenPeriodRing p O ⊗[ℤ_[p]] V) ⊗[O] (cohenPeriodRing p O ⊗[ℤ_[p]] W) →ₗ[O]
      cohenPeriodRing p O ⊗[ℤ_[p]] (V ⊗[ℤ_[p]] W) := by
  letI := cohenPadicAlgebra p E O D
  letI := cohenPeriodPadicTower p E O D
  exact (TensorProduct.AlgebraTensorModule.map (LinearMap.mul' O (cohenPeriodRing p O))
      (LinearMap.id : V ⊗[ℤ_[p]] W →ₗ[ℤ_[p]] V ⊗[ℤ_[p]] W)).comp
    (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
      ℤ_[p] ℤ_[p] O O (cohenPeriodRing p O) V (cohenPeriodRing p O) W).toLinearMap

@[simp] theorem cohenTensorComparison_tmul
    (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module ℤ_[p] V] [Module ℤ_[p] W]
    (b c : cohenPeriodRing p O) (v : V) (w : W) :
    cohenTensorComparison p E O D V W ((b ⊗ₜ[ℤ_[p]] v) ⊗ₜ[O] (c ⊗ₜ[ℤ_[p]] w)) =
      (b * c) ⊗ₜ[ℤ_[p]] (v ⊗ₜ[ℤ_[p]] w) := rfl

/-- The analogous ambient map for V uses a Z_p tensor on the outside and
O tensors on the module factors. -/
def cohenPhiTensorComparison (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Module O M] [Module O N] :
    (cohenPeriodRing p O ⊗[O] M) ⊗[ℤ_[p]] (cohenPeriodRing p O ⊗[O] N) →ₗ[ℤ_[p]]
      cohenPeriodRing p O ⊗[O] (M ⊗[O] N) := by
  letI := cohenPadicAlgebra p E O D
  letI := cohenPeriodPadicTower p E O D
  let f : (cohenPeriodRing p O ⊗[O] M) ⊗[O] (cohenPeriodRing p O ⊗[O] N) →ₗ[O]
      cohenPeriodRing p O ⊗[O] (M ⊗[O] N) :=
    (TensorProduct.map (LinearMap.mul' O (cohenPeriodRing p O))
      (LinearMap.id : M ⊗[O] N →ₗ[O] M ⊗[O] N)).comp
      (TensorProduct.tensorTensorTensorComm O (cohenPeriodRing p O) M
        (cohenPeriodRing p O) N).toLinearMap
  exact (f.restrictScalars ℤ_[p]).comp
    (TensorProduct.mapOfCompatibleSMul O ℤ_[p] ℤ_[p]
      (cohenPeriodRing p O ⊗[O] M) (cohenPeriodRing p O ⊗[O] N))

@[simp] theorem cohenPhiTensorComparison_tmul
    (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module O M] [Module O N]
    (b c : cohenPeriodRing p O) (m : M) (n : N) :
    cohenPhiTensorComparison p E O D M N ((b ⊗ₜ[O] m) ⊗ₜ[ℤ_[p]] (c ⊗ₜ[O] n)) =
      (b * c) ⊗ₜ[O] (m ⊗ₜ[O] n) := rfl

variable (P : CohenResiduePresentation p E O D)

/-- Multiplication of period coefficients commutes with the diagonal Galois
operators, so the comparison restricts to the literal invariant modules. -/
theorem cohenTensorComparison_galois
    (V W : IntegralRepresentation p (SeparableGaloisGroup E))
    (σ : SeparableGaloisGroup E)
    (x : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier)
    (y : cohenPeriodRing p O ⊗[ℤ_[p]] W.carrier) :
    representationTensorAction p E O D P
      (integralRepresentationTensor p (SeparableGaloisGroup E) V W) σ
      (cohenTensorComparison p E O D V.carrier W.carrier (x ⊗ₜ[O] y)) =
    cohenTensorComparison p E O D V.carrier W.carrier
      ((representationTensorAction p E O D P V σ x) ⊗ₜ[O]
        (representationTensorAction p E O D P W σ y)) := by
  dsimp only [representationTensorAction, integralRepresentationTensor, integralTensorAction] at *
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul b v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul c w =>
      change (residueGaloisMap p E O D P σ (b * c)) ⊗ₜ[ℤ_[p]]
        ((V.action σ v) ⊗ₜ[ℤ_[p]] (W.action σ w)) =
        (residueGaloisMap p E O D P σ b * residueGaloisMap p E O D P σ c) ⊗ₜ[ℤ_[p]]
        ((V.action σ v) ⊗ₜ[ℤ_[p]] (W.action σ w))
      rw [map_mul]

/-- The canonical D tensor comparison; bijectivity is left to the exercise. -/
def representationInvariantsTensorComparison
    (V W : IntegralRepresentation p (SeparableGaloisGroup E)) :
    representationInvariants p E O D P V ⊗[O] representationInvariants p E O D P W →ₗ[O]
      representationInvariants p E O D P
        (integralRepresentationTensor p (SeparableGaloisGroup E) V W) := by
  let f := (cohenTensorComparison p E O D V.carrier W.carrier).comp
    (TensorProduct.map (representationInvariants p E O D P V).subtype
      (representationInvariants p E O D P W).subtype)
  refine f.codRestrict _ ?_
  intro x σ
  dsimp only [representationTensorAction, integralRepresentationTensor, integralTensorAction]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change representationTensorAction p E O D P
        (integralRepresentationTensor p (SeparableGaloisGroup E) V W) σ
        (cohenTensorComparison p E O D V.carrier W.carrier (x.val ⊗ₜ[O] y.val)) =
      cohenTensorComparison p E O D V.carrier W.carrier (x.val ⊗ₜ[O] y.val)
    exact (cohenTensorComparison_galois p E O D P V W σ x.val y.val).trans
      (congrArg₂ (fun a b => cohenTensorComparison p E O D V.carrier W.carrier (a ⊗ₜ[O] b))
        (x.property σ) (y.property σ))


/-- Multiplication of period coefficients also commutes with tensor Frobenius. -/
theorem cohenPhiTensorComparison_frobenius
    (F : CohenFrobeniusPresentation p E O D P)
    (M N : EtalePhiModule O D.frobeniusLift)
    (x : cohenPeriodRing p O ⊗[O] M.carrier)
    (y : cohenPeriodRing p O ⊗[O] N.carrier) :
    phiModuleTensorFrobenius p E O D P F (etalePhiTensor O D.frobeniusLift M N)
      (cohenPhiTensorComparison p E O D M.carrier N.carrier (x ⊗ₜ[ℤ_[p]] y)) =
    cohenPhiTensorComparison p E O D M.carrier N.carrier
      ((phiModuleTensorFrobenius p E O D P F M x) ⊗ₜ[ℤ_[p]]
        (phiModuleTensorFrobenius p E O D P F N y)) := by
  dsimp only [phiModuleTensorFrobenius, etalePhiTensor] at *
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul b m =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul c n =>
      change (completedFrobenius p E O D P F (b * c)) ⊗ₜ[O]
        ((M.frobenius m) ⊗ₜ[O] (N.frobenius n)) =
        (completedFrobenius p E O D P F b * completedFrobenius p E O D P F c) ⊗ₜ[O]
        ((M.frobenius m) ⊗ₜ[O] (N.frobenius n))
      rw [map_mul]

/-- The canonical V tensor comparison; no invertibility has been assumed. -/
def phiModuleInvariantsTensorComparison
    (F : CohenFrobeniusPresentation p E O D P)
    (M N : EtalePhiModule O D.frobeniusLift) :
    phiModuleInvariants p E O D P F M ⊗[ℤ_[p]] phiModuleInvariants p E O D P F N →ₗ[ℤ_[p]]
      phiModuleInvariants p E O D P F (etalePhiTensor O D.frobeniusLift M N) := by
  let f := (cohenPhiTensorComparison p E O D M.carrier N.carrier).comp
    (TensorProduct.map (phiModuleInvariants p E O D P F M).subtype
      (phiModuleInvariants p E O D P F N).subtype)
  refine f.codRestrict _ ?_
  intro x
  change phiModuleTensorFrobenius p E O D P F (etalePhiTensor O D.frobeniusLift M N)
    (f x) = f x
  dsimp only [phiModuleTensorFrobenius, etalePhiTensor]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    have h := cohenPhiTensorComparison_frobenius p E O D P F M N x.val y.val
    exact h.trans
      (congrArg₂ (fun a b => cohenPhiTensorComparison p E O D M.carrier N.carrier
        (a ⊗ₜ[ℤ_[p]] b)) x.property y.property)


end
end LeanNTBench.PAdicHodge
