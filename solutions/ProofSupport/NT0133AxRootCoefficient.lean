import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Normed.Group.Ultra

/-! The nonarchimedean root-to-coefficient bound in Ax's 1970 proof,
Lemma 1 and the first step of Lemma 2. -/
namespace LeanNTBench.PAdicHodge
noncomputable section

variable {C ι : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fintype ι] [DecidableEq ι]

private theorem norm_finset_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → C) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem norm_esymm_roots_le (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (n : ℕ) :
    ‖∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, z i‖ ≤ r ^ n := by
  apply norm_finset_sum_le (Finset.univ.powersetCard n)
    (fun s => ∏ i ∈ s, z i) (pow_nonneg hr n)
  intro s hs
  have hcard : s.card = n := (Finset.mem_powersetCard.mp hs).2
  calc
    ‖∏ i ∈ s, z i‖ = ∏ i ∈ s, ‖z i‖ := norm_prod _ _
    _ ≤ ∏ _i ∈ s, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hz i)
    _ = r ^ n := by rw [Finset.prod_const, hcard]

/-- Ax's first coefficient estimate: every coefficient of a monic
polynomial with all roots in the closed radius-r disk has the expected
nonarchimedean bound. -/
theorem norm_split_polynomial_coeff_le (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ‖((Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod).coeff k‖ ≤
      r ^ (Fintype.card ι - k) := by
  let s : Multiset C := Finset.univ.val.map z
  have hs : s.card = Fintype.card ι := by simp [s]
  have hcoeff := Multiset.prod_X_sub_C_coeff s (hs ▸ hk)
  have hmap : (s.map fun t => Polynomial.X - Polynomial.C t).prod =
      (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod := by
    simp only [s, Multiset.map_map]
    rfl
  rw [← hmap, hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hs, Finset.esymm_map_val]
  exact norm_esymm_roots_le z r hr hz (Fintype.card ι - k)

end
end LeanNTBench.PAdicHodge
