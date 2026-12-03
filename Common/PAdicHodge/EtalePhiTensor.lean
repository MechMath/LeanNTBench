import Common.PAdicHodge.EtalePhiModule

/-! The actual tensor product of finite étale Frobenius modules, needed to
state tensor compatibility in the Fontaine equivalence. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
universe u
variable (O : Type u) [CommRing O] (φ : O →+* O)

private theorem tensorFrobenius_etale (M N : EtalePhiModule O φ) :
    Submodule.span O (Set.range (TensorProduct.map M.frobenius N.frobenius)) = ⊤ := by
  let S := Submodule.span O (Set.range (TensorProduct.map M.frobenius N.frobenius))
  have ht (m : M.carrier) (n : N.carrier) : m ⊗ₜ[O] n ∈ S := by
    have hm : m ∈ Submodule.span O (Set.range M.frobenius) := by rw [M.etale]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      have hn : n ∈ Submodule.span O (Set.range N.frobenius) := by rw [N.etale]; trivial
      induction hn using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := hz
        exact Submodule.subset_span ⟨a ⊗ₜ[O] b, rfl⟩
      | zero => simpa only [TensorProduct.tmul_zero] using S.zero_mem
      | add x y _ _ hx hy => simpa only [TensorProduct.tmul_add] using S.add_mem hx hy
      | smul r x _ hx => simpa only [TensorProduct.tmul_smul] using S.smul_mem r hx
    | zero => simpa only [TensorProduct.zero_tmul] using S.zero_mem
    | add x y _ _ hx hy => simpa only [TensorProduct.add_tmul] using S.add_mem hx hy
    | smul r x _ hx => simpa only [TensorProduct.smul_tmul'] using S.smul_mem r hx
  apply top_unique
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul m n => exact ht m n
  | add x y hx hy => exact S.add_mem (hx (by trivial)) (hy (by trivial))

/-- The tensor carrier and Frobenius are the literal module tensor product
and the tensor of the two semilinear operators. -/
abbrev etalePhiTensor (M N : EtalePhiModule O φ) : EtalePhiModule O φ where
  carrier := ModuleCat.of O (M.carrier ⊗[O] N.carrier)
  finite := inferInstance
  frobenius := TensorProduct.map M.frobenius N.frobenius
  etale := tensorFrobenius_etale O φ M N

end
end LeanNTBench.PAdicHodge
