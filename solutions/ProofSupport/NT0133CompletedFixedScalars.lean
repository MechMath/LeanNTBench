import Common.PAdicHodge.GeneralCompletedClosure
import Mathlib.FieldTheory.Galois.Infinite

/-! Fixed scalars on the dense algebraic subfield of the completed closure. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem algebraic_fixed_iff_base (a : Algebraic K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, σ a = a) ↔
      ∃ k : K, algebraMap K (Algebraic K) k = a := by
  letI : Normal K (Algebraic K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  letI : IsGalois K (Algebraic K) :=
    { to_isSeparable := inferInstance
      to_normal := inferInstance }
  rw [← Set.mem_range]
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed a).symm

theorem completed_algebraic_fixed_iff_base (a : Algebraic K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ (a : Completed K) = (a : Completed K)) ↔
      ∃ k : K, algebraMap K (Algebraic K) k = a := by
  rw [← algebraic_fixed_iff_base K a]
  constructor
  · intro h σ
    apply UniformSpace.Completion.coe_injective (Algebraic K)
    exact (completedGaloisAut_coe K σ a).symm.trans (h σ)
  · intro h σ
    rw [completedGaloisAut_coe, h σ]

omit [CharZero K] in
theorem completed_base_range_closed :
    IsClosed (Set.range (algebraMap K (Completed K))) := by
  exact (algebraMap_isometry K (Completed K)).isClosedEmbedding.isClosed_range

omit [CharZero K] in
theorem completed_fixed_locus_closed :
    IsClosed {x : Completed K | ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ x = x} := by
  have hset : {x : Completed K | ∀ σ : Algebraic K ≃ₐ[K] Algebraic K,
      completedGaloisAut K σ x = x} =
      ⋂ σ : Algebraic K ≃ₐ[K] Algebraic K,
        {x : Completed K | completedGaloisAut K σ x = x} := by
    ext x
    simp
  rw [hset]
  apply isClosed_iInter
  intro σ
  exact isClosed_eq (completedGaloisAut_isometry K σ).continuous continuous_id

end
end LeanNTBench.PAdicHodge.GeneralBase
