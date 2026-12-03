import Common.PAdicHodge.CohenTensorMorphisms

/-! Naturality of the prescribed tensor comparisons. -/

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


/-- Naturality of the D comparison on the actual invariant modules. -/
theorem representationInvariantsTensorComparison_natural
    {V V' W W' : IntegralRepresentation p (SeparableGaloisGroup E)}
    (f : V ⟶ V') (g : W ⟶ W')
    (x : representationInvariants p E O D P V ⊗[O]
      representationInvariants p E O D P W) :
    representationInvariantsMap p E O D P
      (integralRepresentationTensorMap p E f g)
      (representationInvariantsTensorComparison p E O D P V W x) =
    representationInvariantsTensorComparison p E O D P V' W'
      ((TensorProduct.map (representationInvariantsMap p E O D P f)
        (representationInvariantsMap p E O D P g)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    apply Subtype.ext
    change representationTensorMap p E O (integralRepresentationTensorMap p E f g)
        (cohenTensorComparison p E O D V.carrier W.carrier (x.val ⊗ₜ[O] y.val)) =
      cohenTensorComparison p E O D V'.carrier W'.carrier
        ((representationTensorMap p E O f x.val) ⊗ₜ[O]
          (representationTensorMap p E O g y.val))
    induction x.val using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a v =>
      induction y.val using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul b w => rfl

/-- Naturality of the V comparison on the actual fixed modules. -/
theorem phiModuleInvariantsTensorComparison_natural
    {M M' N N' : EtalePhiModule O D.frobeniusLift}
    (f : M ⟶ M') (g : N ⟶ N')
    (x : phiModuleInvariants p E O D P F M ⊗[ℤ_[p]]
      phiModuleInvariants p E O D P F N) :
    phiModuleInvariantsMap p E O D P F
      (etalePhiTensorMap p E O D f g)
      (phiModuleInvariantsTensorComparison p E O D P F M N x) =
    phiModuleInvariantsTensorComparison p E O D P F M' N'
      ((TensorProduct.map (phiModuleInvariantsMap p E O D P F f)
        (phiModuleInvariantsMap p E O D P F g)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    apply Subtype.ext
    change phiModuleTensorMap p E O D (etalePhiTensorMap p E O D f g)
        (cohenPhiTensorComparison p E O D M.carrier N.carrier
          (x.val ⊗ₜ[ℤ_[p]] y.val)) =
      cohenPhiTensorComparison p E O D M'.carrier N'.carrier
        ((phiModuleTensorMap p E O D f x.val) ⊗ₜ[ℤ_[p]]
          (phiModuleTensorMap p E O D g y.val))
    induction x.val using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a m =>
      induction y.val using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul b n => rfl

end
end LeanNTBench.PAdicHodge
