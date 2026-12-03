import Common.PAdicHodge.PeriodComparison
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Linear algebra reduction of the dimension criterion to bijectivity of
the canonical comparison. Period fieldhood and comparison injectivity must
be proved independently for the actual period objects. -/
namespace LeanNTBench.PAdicHodge.PeriodComparison
noncomputable section
open scoped TensorProduct

variable {F K B G V : Type*} [Field F] [Field K] [Algebra F K]
  [Field B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
  [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (actB : G →* (B ≃ₐ[K] B)) (ρ : G →* (V ≃ₗ[F] V))

/-- For a field of periods, injectivity plus the source's dimension
condition makes the canonical comparison bijective. -/
theorem comparison_bijective_of_injective_and_dimension
    [FiniteDimensional K (invariants actB ρ)]
    (hdim : Module.finrank K (invariants actB ρ) = Module.finrank F V)
    (hinj : Function.Injective (comparison actB ρ)) :
    Function.Bijective (comparison actB ρ) := by
  have hfinrank : Module.finrank B (B ⊗[K] invariants actB ρ) =
      Module.finrank B (B ⊗[F] V) := by
    haveI : Module.Free K (invariants actB ρ) :=
      Module.Free.of_divisionRing K (invariants actB ρ)
    rw [Module.finrank_baseChange, Module.finrank_baseChange]
    exact hdim
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

end
end LeanNTBench.PAdicHodge.PeriodComparison
