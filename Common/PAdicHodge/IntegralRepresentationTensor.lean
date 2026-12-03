import Common.PAdicHodge.EtalePhiModule

/-! The actual tensor product of continuous finite integral representations,
using the p-adic continuity condition of the benchmark's representation category. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct
universe u

private theorem linearMap_mem_ideal_smul
    {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (I : Ideal R) (f : M →ₗ[R] N) {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : f x ∈ I • (⊤ : Submodule R N) := by
  have h := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at h
  exact (show I • (⊤ : Submodule R M).map f ≤ I • (⊤ : Submodule R N) from
    smul_mono_right I le_top) h

/-- The subgroup fixing a vector modulo an ideal. -/
def representationModStabilizer
    {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G]
    (ρ : G →* (M ≃ₗ[R] M)) (I : Ideal R) (x : M) : Subgroup G where
  carrier := {g | ρ g x - x ∈ I • (⊤ : Submodule R M)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hm := (I • (⊤ : Submodule R M)).add_mem
      (linearMap_mem_ideal_smul I (ρ g).toLinearMap hh) hg
    change ρ (g * h) x - x ∈ I • (⊤ : Submodule R M)
    rw [map_mul, LinearEquiv.mul_apply]
    change ρ g (ρ h x - x) + (ρ g x - x) ∈ I • (⊤ : Submodule R M) at hm
    simpa only [map_sub, sub_add_sub_cancel] using hm
  inv_mem' {g} hg := by
    have hm := (I • (⊤ : Submodule R M)).neg_mem
      (linearMap_mem_ideal_smul I (ρ g⁻¹).toLinearMap hg)
    simpa [map_sub] using hm

variable (p : ℕ) [Fact p.Prime]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The diagonal action on the literal tensor product. -/
def integralTensorAction (V W : IntegralRepresentation p G) :
    G →* ((V.carrier ⊗[ℤ_[p]] W.carrier) ≃ₗ[ℤ_[p]]
      (V.carrier ⊗[ℤ_[p]] W.carrier)) where
  toFun g := TensorProduct.congr (V.action g) (W.action g)
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro x y
    simp
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro x y
    simp

private theorem integralTensorAction_continuous (V W : IntegralRepresentation p G)
    (x : V.carrier ⊗[ℤ_[p]] W.carrier) (n : ℕ) :
    IsOpen {g : G | integralTensorAction p G V W g x - x ∈
      ((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ :
        Submodule ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier))} := by
  let I : Ideal ℤ_[p] := (Ideal.span {(p : ℤ_[p])}) ^ n
  let ρ := integralTensorAction p G V W
  change IsOpen (representationModStabilizer ρ I x : Set G)
  induction x using TensorProduct.induction_on with
  | zero => simpa [representationModStabilizer] using isOpen_univ (X := G)
  | tmul v w =>
    let H := representationModStabilizer V.action I v ⊓ representationModStabilizer W.action I w
    have hH : IsOpen (H : Set G) := (V.continuous v n).inter (W.continuous w n)
    apply Subgroup.isOpen_mono (H₁ := H) _ hH
    intro g hg
    have h1 := linearMap_mem_ideal_smul I
      ((TensorProduct.mk ℤ_[p] V.carrier W.carrier).flip (W.action g w)) hg.1
    have h2 := linearMap_mem_ideal_smul I
      (TensorProduct.mk ℤ_[p] V.carrier W.carrier v) hg.2
    have h := (I • (⊤ : Submodule ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier))).add_mem h1 h2
    change ρ g (v ⊗ₜ[ℤ_[p]] w) - v ⊗ₜ[ℤ_[p]] w ∈
      I • (⊤ : Submodule ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier))
    simpa [ρ, integralTensorAction, TensorProduct.sub_tmul, TensorProduct.tmul_sub] using h
  | add x y hx hy =>
    apply Subgroup.isOpen_mono
      (H₁ := representationModStabilizer ρ I x ⊓ representationModStabilizer ρ I y)
      _ (hx.inter hy)
    intro g hg
    have h := (I • (⊤ : Submodule ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier))).add_mem hg.1 hg.2
    change ρ g (x + y) - (x + y) ∈
      I • (⊤ : Submodule ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier))
    simpa only [map_add, add_sub_add_comm] using h

/-- Tensor product in the continuous integral representation category. -/
abbrev integralRepresentationTensor (V W : IntegralRepresentation p G) : IntegralRepresentation p G where
  carrier := ModuleCat.of ℤ_[p] (V.carrier ⊗[ℤ_[p]] W.carrier)
  finite := inferInstance
  action := integralTensorAction p G V W
  continuous := integralTensorAction_continuous p G V W

end
end LeanNTBench.PAdicHodge
