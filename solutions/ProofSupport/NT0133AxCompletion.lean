import Common.PAdicHodge.GeneralCompletedClosure
import Mathlib.Tactic

/-! Completion step for the uniform Ax estimate. The estimate is a proof
obligation, not an additional hypothesis of the benchmark statement. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- A uniform algebraic approximation estimate identifies the fixed locus
in the actual completed algebraic closure. -/
theorem completed_fixed_of_uniform_approximation
    (C : ℝ) (hC : 0 ≤ C)
    (hAx : ∀ (a : Algebraic K) (r : ℝ), 0 < r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ k : K, dist a (algebraMap K (Algebraic K) k) ≤ C*r)
    (x : Completed K)
    (hx : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) :
    ∃ k : K, algebraMap K (Completed K) k=x := by
  have hc : IsClosed (Set.range (algebraMap K (Completed K))) :=
    (algebraMap_isometry K (Completed K)).isClosedEmbedding.isClosed_range
  apply hc.closure_eq ▸ (show x ∈ closure (Set.range (algebraMap K (Completed K))) from ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε/(2*C+1)
  have hden : 0 < 2*C+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have heq : δ*(2*C+1)=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ 2*δ := by
    intro σ
    have he : dist (x : Completed K) ((σ a : Algebraic K) : Completed K) =
        dist x (a : Completed K) := by
      have hh := (completedGaloisAut_isometry K σ).dist_eq x (a : Completed K)
      simpa only [hx σ, completedGaloisAut_coe] using hh
    have ht := dist_triangle (a : Completed K) x ((σ a : Algebraic K) : Completed K)
    rw [UniformSpace.Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completed K) x] at ht
    linarith
  obtain ⟨k,hk⟩ := hAx a (2*δ) (by positivity) hdisp
  refine ⟨algebraMap K (Completed K) k, ⟨k,rfl⟩, ?_⟩
  have hk' : dist (a : Completed K) (algebraMap K (Completed K) k) ≤ C*(2*δ) := by
    rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
    change dist (a : Completed K) (((algebraMap K (Algebraic K)) k : Algebraic K) : Completed K) ≤ _
    simpa only [UniformSpace.Completion.dist_eq] using hk
  have ht := dist_triangle x (a : Completed K) (algebraMap K (Completed K) k)
  nlinarith

/-- Both directions, with the forward direction reduced solely to the
uniform algebraic estimate above. -/
theorem completed_fixed_iff_base_of_uniform_approximation
    (C : ℝ) (hC : 0 ≤ C)
    (hAx : ∀ (a : Algebraic K) (r : ℝ), 0 < r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ k : K, dist a (algebraMap K (Algebraic K) k) ≤ C*r)
    (x : Completed K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) ↔
      ∃ k : K, algebraMap K (Completed K) k=x := by
  constructor
  · exact completed_fixed_of_uniform_approximation K C hC hAx x
  · rintro ⟨k,rfl⟩ σ
    exact completedGaloisAut_algebraMap K σ k

end
end LeanNTBench.PAdicHodge.GeneralBase
