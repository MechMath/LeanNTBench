/- @problem
id:          NT-0013
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/22
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators Topology

/-! ### Exercise 13.13 -/
namespace Apostol_Ch13_Ex13

private lemma exponent_bound (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * q ^ e := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ q⁻¹ := le_of_lt (inv_pos.mpr hq0)
  have hr1 : q⁻¹ < 1 := (inv_lt_one₀ hq0).mpr hq
  have ht := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  have hb (e : ℕ) : ((e : ℝ) + 1) / q ^ e ≤ C := by
    simpa [add_mul, div_eq_mul_inv, inv_pow] using hC (Set.mem_range_self e)
  refine ⟨max C 1, le_max_right _ _, fun e => ?_⟩
  exact (div_le_iff₀ (pow_pos hq0 e)).mp ((hb e).trans (le_max_left _ _))
private lemma two_bound (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  exact_mod_cast Nat.lt_two_pow_self (n := e)
private lemma divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  have hb : ∀ p : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      (p.Prime → ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((p : ℝ) ^ ε) ^ e) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨C,hC,h⟩ := exponent_bound ((p : ℝ) ^ ε)
        (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hε)
      exact ⟨C,hC,fun _ => h⟩
    · exact ⟨1,le_rfl,fun h => (hp h).elim⟩
  choose c hc hc' using hb
  let S := Finset.range N
  let C := ∏ p ∈ S, c p
  have hC : 0 < C := Finset.prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (hc p))
  refine ⟨C,hC,fun n hn => ?_⟩
  have hpow : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finset_prod_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg _) _) ε]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  have heach (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p ∈ S then c p else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    by_cases hpS : p ∈ S
    · simpa [hpS] using hc' p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
    · simp only [hpS, ↓reduceIte, one_mul]
      exact (two_bound _).trans (pow_le_pow_left₀ (by norm_num)
        (hN p (by simpa [S] using hpS)) _)
  have hcprod : (∏ p ∈ n.primeFactors, if p ∈ S then c p else 1) ≤ C := by
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (by intro p hp; exact (Finset.mem_filter.mp hp).2)
      (fun p _ => le_trans zero_le_one (hc p)) (fun p _ _ => hc p)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]; push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        ((if p ∈ S then c p else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) :=
      Finset.prod_le_prod (fun p _ => by positivity) heach
    _ = (∏ p ∈ n.primeFactors, if p ∈ S then c p else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpow]
    _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hcprod (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The divisor power-sum `σ_α(n) = ∑_{d ∣ n} d^α`. -/
noncomputable def sigmaAlpha (α : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors n, (d : ℝ) ^ α

/-- Exercise 13.  If `α ≥ 0` and `σ_α(n) = ∑_{d ∣ n} d^α`, then for every `δ > 0`,
`σ_α(n) = o(n^{α+δ})` as `n → ∞`.

In LaTeX: for `\alpha\ge 0` and every `\delta>0`,
`\sigma_{\alpha}(n)=\sum_{d\mid n}d^{\alpha}=o\!\left(n^{\alpha+\delta}\right)
\quad(n\to\infty).`

(Apostol Ch.13, Ex. 13) -/
theorem statement (α : ℝ) (hα : 0 ≤ α) (δ : ℝ) (hδ : 0 < δ) :
    (fun n : ℕ => sigmaAlpha α n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α + δ) := by
  obtain ⟨C, hC, hbound⟩ := divisor_bound (δ / 2) (by positivity)
  have hnonneg (n : ℕ) : 0 ≤ sigmaAlpha α n :=
    Finset.sum_nonneg fun d _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum (n : ℕ) (hn : 0 < n) :
      sigmaAlpha α n ≤ C * (n : ℝ) ^ (α + δ / 2) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      sigmaAlpha α n ≤ ∑ d ∈ n.divisors, (n : ℝ) ^ α := by
        apply Finset.sum_le_sum
        intro d hd
        exact Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) hα
      _ = (n.divisors.card : ℝ) * (n : ℝ) ^ α := by simp
      _ ≤ (C * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (hbound n hn.ne') (Real.rpow_nonneg hnR.le _)
      _ = C * (n : ℝ) ^ (α + δ / 2) := by
        rw [Real.rpow_add hnR]; ring
  apply isLittleO_of_tendsto'
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
        exact fun h => (ne_of_gt (Real.rpow_pos_of_pos hnR _) h).elim)
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (hnonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  calc
    sigmaAlpha α n / (n : ℝ) ^ (α + δ) ≤
        (C * (n : ℝ) ^ (α + δ / 2)) / (n : ℝ) ^ (α + δ) :=
      div_le_div_of_nonneg_right (hsum n hn') (Real.rpow_nonneg hnR.le _)
    _ = C * (n : ℝ) ^ (-(δ / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hnR]
      congr 2
      ring

end Apostol_Ch13_Ex13
