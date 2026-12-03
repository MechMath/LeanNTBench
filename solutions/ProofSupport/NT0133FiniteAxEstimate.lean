import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! Finite Galois averaging estimate, the finite layer of Ax approximation. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped BigOperators

variable {K L G : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [Group G] [Fintype G] [CharZero K]
  (act : G →* (L ≃ₐ[K] L))

private def galoisAverage (x : L) : L :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, act g x

omit [CharZero K] in
theorem galoisAverage_fixed (x : L) (h : G) :
    act h (galoisAverage act x) = galoisAverage act x := by
  unfold galoisAverage
  rw [map_smul, map_sum]
  simp_rw [← AlgEquiv.mul_apply, ← map_mul]
  rw [Function.Bijective.sum_comp (Group.mulLeft_bijective h) (fun g => act g x)]

theorem galoisAverage_sub_eq (x : L) :
    x - galoisAverage act x =
      (Fintype.card G : K)⁻¹ • ∑ g : G, (x - act g x) := by
  unfold galoisAverage
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  rw [smul_sub]
  have hn : (Fintype.card G : K) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hscale : (Fintype.card G : K)⁻¹ • ((Fintype.card G : L) * x) = x := by
    calc
      _ = (algebraMap K L ((Fintype.card G : K)⁻¹) *
          algebraMap K L (Fintype.card G : K)) * x := by
            rw [Algebra.smul_def, map_natCast, mul_assoc]
      _ = x := by rw [← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [hscale]

theorem galoisAverage_norm_bound (x : L) :
    ‖x - galoisAverage act x‖ ≤
      ‖(Fintype.card G : K)⁻¹‖ * ∑ g : G, ‖x - act g x‖ := by
  rw [galoisAverage_sub_eq, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)

/-- Averaging gives an explicit base-field approximant at every finite
Galois layer. The factor depending on the group order is not uniform
over an algebraic tower; Ax's theorem supplies a stronger bound. -/
theorem finite_galois_approximation [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (x : L) :
    ∃ k : K, ‖x - algebraMap K L k‖ ≤
      ‖(Fintype.card (L ≃ₐ[K] L) : K)⁻¹‖ *
        ∑ σ : L ≃ₐ[K] L, ‖x - σ x‖ := by
  let act : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L) := MonoidHom.id _
  have hfixed : ∀ σ : L ≃ₐ[K] L,
      σ (galoisAverage act x) = galoisAverage act x := by
    intro σ
    exact galoisAverage_fixed act x σ
  obtain ⟨k, hk⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (galoisAverage act x)).2 hfixed
  refine ⟨k, ?_⟩
  rw [hk]
  exact galoisAverage_norm_bound act x

end
end LeanNTBench.PAdicHodge
