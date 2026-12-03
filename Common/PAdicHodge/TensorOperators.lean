import Mathlib

/-! Scalar compatibility needed to define the two actual tensor-invariant modules. -/
namespace LeanNTBench.PAdicHodge
open scoped TensorProduct

variable {R S A M : Type*} [CommRing R] [CommRing S]
  [AddCommGroup A] [AddCommGroup M] [Module R A] [Module S A]
  [SMulCommClass R S A] [Module R M] {φ : R →+* R}

/-- Scalar semilinearity passes from the left factor to a tensor operator. -/
theorem tensorMap_semilinearScalar (ψ : S →+* S)
    (f : A →ₛₗ[φ] A) (g : M →ₛₗ[φ] M)
    (hf : ∀ (s : S) a, f (s • a) = ψ s • f a) (s : S) (x : A ⊗[R] M) :
    TensorProduct.map f g (s • x) = ψ s • TensorProduct.map f g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a m => simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, hf]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- A tensor operator commutes with the extra scalars when its left factor does. -/
theorem tensorMap_commutesScalar (f : A →ₛₗ[φ] A) (g : M →ₛₗ[φ] M)
    (hf : ∀ (s : S) a, f (s • a) = s • f a) (s : S) (x : A ⊗[R] M) :
    TensorProduct.map f g (s • x) = s • TensorProduct.map f g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a m => simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, hf]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Extension on the second factor, linear for the commuting scalars on the
first factor; no algebra structure S over R is required. -/
def tensorMapRight {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : A ⊗[R] M →ₗ[S] A ⊗[R] N where
  toFun := TensorProduct.map (LinearMap.id : A →ₗ[R] A) f
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, RingHom.id_apply]
    | tmul a m => rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end LeanNTBench.PAdicHodge
