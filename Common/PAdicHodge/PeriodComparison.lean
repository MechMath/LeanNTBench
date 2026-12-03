import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Invariants and the canonical period comparison map.
This is only the tensor/invariant construction; period rings, scalar embeddings
and Galois actions must be supplied by their concrete definitions when used in
a benchmark. No dimension, comparison, or filtration theorem is assumed. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct
variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))

/-- The actual diagonal tensor map built from the two specified actions. -/
def diagonal (g : G) : (B ⊗[F] V) →ₗ[F] (B ⊗[F] V) :=
  TensorProduct.map ((actB g).restrictScalars F).toLinearMap (ρ g).toLinearMap

private theorem diagonal_smul (g : G) (c : K) (x : B ⊗[F] V) :
    diagonal actB ρ g (c • x) = c • diagonal actB ρ g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      simp only [TensorProduct.smul_tmul', diagonal, TensorProduct.map_tmul,
        AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
        LinearEquiv.coe_coe, map_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Invariant vectors, as a K-subspace of the ambient tensor product. -/
def invariants : Submodule K (B ⊗[F] V) where
  carrier := {x | ∀ g : G, diagonal actB ρ g x = x}
  zero_mem' := by intro g; exact map_zero _
  add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g]
  smul_mem' := by intro c x hx g; rw [diagonal_smul, hx g]

/-- Canonical comparison: b tensor d maps to b times the invariant vector d. -/
def comparison : (B ⊗[K] invariants actB ρ) →ₗ[B] (B ⊗[F] V) :=
  (invariants actB ρ).subtype.liftBaseChange B

/-- Period admissibility means precisely that the canonical comparison is bijective. -/
def IsAdmissible : Prop := Function.Bijective (comparison actB ρ)

/-- Filtration on the ambient tensor product, induced by the actual period filtration. -/
def ambientFiltration (FilB : ℤ → Submodule K B) (i : ℤ) :
    Submodule K (B ⊗[F] V) :=
  Submodule.span K {x | ∃ b ∈ FilB i, ∃ v : V, x = b ⊗ₜ[F] v}

/-- The invariant filtration is the pullback of the ambient filtration. -/
def invariantFiltration (FilB : ℤ → Submodule K B) (i : ℤ) :
    Submodule K (invariants actB ρ) :=
  (ambientFiltration (V := V) FilB i).comap (invariants actB ρ).subtype

/-- The convolution filtration on the source of the comparison map. -/
def sourceFiltration (FilB : ℤ → Submodule K B) (n : ℤ) :
    Submodule K (B ⊗[K] invariants actB ρ) :=
  ⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
    Submodule.span K {x | ∃ b ∈ FilB pq.1.1, ∃ d : invariants actB ρ,
      d ∈ invariantFiltration actB ρ FilB pq.1.2 ∧ x = b ⊗ₜ[K] d}

end
end LeanNTBench.PAdicHodge.PeriodComparison
