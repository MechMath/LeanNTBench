/- @problem
id: NT-0375
book: PanPan
source: Pan & Pan, Foundations of Analytic Number Theory, P396.Ex3
difficulty: hard
origin: NTbenchmark@21f1a31:hard/PanPan_P396_Ex3.lean
status: proved
targets: statement
interface: none
issue: https://github.com/EonMath/LeanNTBench/issues/384
-/
import Mathlib

/- The coefficient and divisor-bound argument is adapted from the NT-0377
   Perron development; the divisor bound retains its NT-0013 attribution. -/
namespace NT0377PerronBridge

open Complex Filter Topology Asymptotics MeasureTheory Set
open scoped BigOperators Classical Interval

set_option maxHeartbeats 1000000

noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

private def coeff : ℕ → ArithmeticFunction ℕ
  | 0 => ArithmeticFunction.zeta
  | k + 1 => ArithmeticFunction.zeta * coeff k

private def coeffC : ℕ → ArithmeticFunction ℂ
  | 0 => (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  | k + 1 => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * coeffC k

private theorem coeffC_apply (k n : ℕ) : coeffC k n = (coeff k n : ℂ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [coeffC, coeff, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    push_cast
    exact Finset.sum_congr rfl (fun d hd => by simp [ih])

private theorem dk_eq_coeff (k n : ℕ) (hn : n ≠ 0) :
    dk (k + 1) n = coeff k n := by
  induction k generalizing n with
  | zero => simp [dk, coeff, ArithmeticFunction.zeta, hn]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega, dk, coeff,
      ArithmeticFunction.zeta_mul_apply]
    exact Finset.sum_congr rfl (fun l hl =>
      ih l (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors hl) (Nat.pos_of_ne_zero hn))))

private theorem coeffC_lseries_summable (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coeffC k) s := by
  induction k with
  | zero =>
      change LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s
      exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  | succ k ih =>
      rw [coeffC]
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs) ih

private theorem coeffC_lseries (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeffC k) s = riemannZeta s ^ (k + 1) := by
  induction k with
  | zero =>
      change LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s =
        riemannZeta s ^ (0 + 1)
      rw [zero_add, pow_one]
      have hz := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
      calc
        LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s =
          LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℂ)) s := by
            apply LSeries_congr
            intro n hn
            simp [ArithmeticFunction.zeta_apply_ne hn]
        _ = riemannZeta s := hz
  | succ k ih =>
      calc
        LSeries (coeffC (k + 1)) s =
            LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s *
              LSeries (fun n => coeffC k n) s :=
          ArithmeticFunction.LSeries_mul'
            (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
            (coeffC_lseries_summable k hs)
        _ = riemannZeta s * riemannZeta s ^ (k + 1) := by
          rw [show LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s =
            riemannZeta s from ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ih]
        _ = riemannZeta s ^ (k + 2) := by rw [pow_succ']; ring

theorem dk_lseries_summable (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((dk k n : ℕ) : ℂ)) s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  exact (LSeriesSummable_congr s (fun hn => by
    rw [dk_eq_coeff j _ hn, coeffC_apply])).mpr (coeffC_lseries_summable j hs)

theorem dk_lseries (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((dk k n : ℕ) : ℂ)) s = riemannZeta s ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  calc
    LSeries (fun n => ((dk (j + 1) n : ℕ) : ℂ)) s =
        LSeries (coeffC j) s := by
      apply LSeries_congr
      intro n hn
      rw [dk_eq_coeff j n hn, coeffC_apply]
    _ = riemannZeta s ^ (j + 1) := coeffC_lseries j hs

private theorem card_divisors_mono_of_dvd {l n : ℕ} (hn : n ≠ 0) (hln : l ∣ n) :
    l.divisors.card ≤ n.divisors.card := by
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd hn hln)

theorem dk_le_card_divisors_pow (k n : ℕ) (hk : 1 ≤ k) :
    dk k n ≤ n.divisors.card ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j generalizing n with
  | zero => simp [dk]
  | succ j ih =>
      have hrec : dk (j + 2) n = ∑ l ∈ n.divisors, dk (j + 1) l := rfl
      by_cases hn : n = 0
      · subst n
        simp [show 1 + (j + 1) = j + 2 by omega, dk]
      rw [show 1 + (j + 1) = j + 2 by omega, hrec]
      calc
        (∑ l ∈ n.divisors, dk (j + 1) l) ≤
            ∑ _l ∈ n.divisors, n.divisors.card ^ j := by
              apply Finset.sum_le_sum
              intro l hl
              have h1 : dk (j + 1) l ≤ l.divisors.card ^ j := by
                simpa [add_comm] using ih l (by omega)
              exact h1.trans (Nat.pow_le_pow_left
                (card_divisors_mono_of_dvd hn (Nat.dvd_of_mem_divisors hl)) j)
        _ = n.divisors.card ^ ((j + 2) - 1) := by
          simp [pow_succ, mul_comm]

/- Adapted from the divisor bound in the complete NT-0013 solution,
   `solutions/Apostol_Ch13_Ex13.lean`, with attribution retained for final inlining. -/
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
    _ ≤ C * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hcprod (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem dk_rpow_bound (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (dk k n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let j := k - 1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ' : 0 < δ / k := div_pos hδ hkpos
  obtain ⟨C, hC, hbound⟩ := divisor_bound (δ / k) hδ'
  refine ⟨C ^ j, pow_pos hC _, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hτ : (n.divisors.card : ℝ) ^ j ≤ (C * (n : ℝ) ^ (δ / k)) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound n hn) j
  have hjle : (j : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k 1)
  have hexp : (δ / k) * (j : ℝ) ≤ δ := by
    apply (mul_le_mul_of_nonneg_left hjle (le_of_lt hδ')).trans_eq
    field_simp
  calc
    (dk k n : ℝ) ≤ (n.divisors.card : ℝ) ^ j := by
      exact_mod_cast dk_le_card_divisors_pow k n hk
    _ ≤ (C * (n : ℝ) ^ (δ / k)) ^ j := hτ
    _ = C ^ j * (n : ℝ) ^ ((δ / k) * (j : ℝ)) := by
      rw [mul_pow, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
    _ ≤ C ^ j * (n : ℝ) ^ δ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp)
        (pow_nonneg hC.le j)

theorem dk_weight_summable (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) :
    Summable (fun n : ℕ => (dk k n : ℝ) / (n : ℝ) ^ b) := by
  have hsum := (dk_lseries_summable k hk (s := (b : ℂ)) (by simpa using hb)).norm
  convert hsum using 1
  funext n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp only [↓reduceIte, Nat.cast_zero]
    simp [Real.zero_rpow (by linarith : b ≠ 0)]
  · simp only [hn, ↓reduceIte, Complex.ofReal_re]
    norm_cast


end NT0377PerronBridge


namespace PanPan_P396_Ex3_Work

open Complex MeasureTheory
open scoped BigOperators

/- Adapted from Jason Hickey and Claude, `Salt/MR/MVHilbertFinset.lean`,
   Apache 2.0: finite Dirichlet polynomial mean-square expansion. -/

noncomputable def dpoly (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n + 1))

theorem dpoly_sq_norm (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖dpoly s a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s,
        (starRingEnd ℂ) (a n) * a m *
          Complex.exp (Complex.I * (t : ℂ) *
            ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))) := by
  have hcm : ((‖dpoly s a t‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (dpoly s a t) * dpoly s a t := by
    rw [Complex.sq_norm]
    exact Complex.normSq_eq_conj_mul_self
  rw [hcm]
  have hconj : (starRingEnd ℂ) (dpoly s a t) =
      ∑ n ∈ s, (starRingEnd ℂ) (a n) *
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n + 1) : ℂ))) := by
    unfold dpoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  unfold dpoly
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  have hexp :
      Complex.exp (Complex.I * (t : ℂ) * (Real.log (m + 1) : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n + 1) : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show (starRingEnd ℂ) (a n) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n + 1) : ℂ))) *
          (a m * Complex.exp (Complex.I * (t : ℂ) * (Real.log (m + 1) : ℂ))) =
        (starRingEnd ℂ) (a n) * a m *
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log (m + 1) : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n + 1) : ℂ)))) from by ring,
      hexp]

theorem dpoly_l2_expand (s : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    ((∫ t in (0 : ℝ)..T, ‖dpoly s a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s,
        (starRingEnd ℂ) (a n) * a m *
          ∫ t in (0 : ℝ)..T,
            Complex.exp (Complex.I * (t : ℂ) *
              ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))) := by
  have hInt1 : ∀ n m : ℕ, IntervalIntegrable
      (fun t : ℝ => (starRingEnd ℂ) (a n) * a m *
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))))
      volume 0 T := by
    intro n m
    apply Continuous.intervalIntegrable
    fun_prop
  have hInt2 : ∀ n ∈ s, IntervalIntegrable
      (fun t : ℝ => ∑ m ∈ s,
        (starRingEnd ℂ) (a n) * a m *
          Complex.exp (Complex.I * (t : ℂ) *
            ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))))
      volume 0 T := by
    intro n _
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [dpoly_sq_norm s a]
  rw [intervalIntegral.integral_finset_sum hInt2]
  apply Finset.sum_congr rfl
  intro n _
  rw [intervalIntegral.integral_finset_sum (fun m _ => hInt1 n m)]
  apply Finset.sum_congr rfl
  intro m _
  simpa only [mul_assoc] using
    (intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := T)
      ((starRingEnd ℂ) (a n) * a m)
      (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) *
        ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ)))))

theorem dpoly_l2_diagonal (s : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    ((∫ t in (0 : ℝ)..T, ‖dpoly s a t‖ ^ 2 : ℝ) : ℂ) =
      (T : ℂ) * ∑ n ∈ s, ((‖a n‖ ^ 2 : ℝ) : ℂ) +
        ∑ n ∈ s, ∑ m ∈ s.erase n,
          (starRingEnd ℂ) (a n) * a m *
            ∫ t in (0 : ℝ)..T,
              Complex.exp (Complex.I * (t : ℂ) *
                ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))) := by
  rw [dpoly_l2_expand]
  have hdiag : ∀ n : ℕ, (∫ t in (0 : ℝ)..T,
      Complex.exp (Complex.I * (t : ℂ) *
        ((Real.log (n + 1) : ℂ) - (Real.log (n + 1) : ℂ)))) = (T : ℂ) := by
    intro n
    simp only [sub_self, mul_zero, Complex.exp_zero]
    rw [intervalIntegral.integral_const, sub_zero]
    change (T : ℂ) * 1 = (T : ℂ)
    rw [mul_one]
  have hconjsq : ∀ n : ℕ,
      (starRingEnd ℂ) (a n) * a n = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  have hsplit : ∀ n ∈ s,
      (∑ m ∈ s, (starRingEnd ℂ) (a n) * a m *
          ∫ t in (0 : ℝ)..T,
            Complex.exp (Complex.I * (t : ℂ) *
              ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ)))) =
        ((‖a n‖ ^ 2 : ℝ) : ℂ) * (T : ℂ) +
          ∑ m ∈ s.erase n, (starRingEnd ℂ) (a n) * a m *
            ∫ t in (0 : ℝ)..T,
              Complex.exp (Complex.I * (t : ℂ) *
                ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ))) := by
    intro n hn
    rw [← Finset.add_sum_erase _ _ hn]
    congr 1
    rw [hdiag n, hconjsq n]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring


end PanPan_P396_Ex3_Work


namespace PanPan_P396_Ex3_Work

open Complex MeasureTheory

/-- A nonzero frequency contributes a uniformly bounded interval integral. -/
theorem oscillatory_integral_norm_le (a T : ℝ) (ha : a ≠ 0) :
    ‖∫ t in (0 : ℝ)..T, Complex.exp ((a * Complex.I) * t)‖ ≤
      2 / |a| := by
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast ha) I_ne_zero)]
  simp only [Complex.ofReal_zero, mul_zero, exp_zero]
  rw [norm_div, norm_mul, norm_real, norm_I]
  have hn : ‖Complex.exp ((a * Complex.I) * T) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp ((a * Complex.I) * T)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [Complex.norm_exp]
        have hre : ((a * Complex.I) * (T : ℂ)).re = 0 := by
          simp
        norm_num [hre]
  simpa only [mul_one, Real.norm_eq_abs] using
    (div_le_div_of_nonneg_right hn (abs_nonneg a))


end PanPan_P396_Ex3_Work


namespace PanPan_P396_Ex3_Work

open Complex

open NT0377PerronBridge

private theorem shifted_term_eq (k n : ℕ) (σ t : ℝ) :
    LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
      ((σ : ℂ) + t * Complex.I) (n + 1) =
      (((dk k (n + 1) : ℝ) * Real.rpow ((n : ℝ) + 1) (-σ)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * Real.log (n + 1))) := by
  rw [LSeries.term_of_ne_zero (by omega : n + 1 ≠ 0)]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : n + 1 ≠ 0))]
  have hrexp :
      ((Real.rpow ((n : ℝ) + 1) (-σ)) : ℂ) =
        Complex.exp (-(σ : ℂ) * Real.log (n + 1)) := by
    calc
      _ = ((Real.exp (Real.log ((n : ℝ) + 1) * (-σ))) : ℂ) := by
        exact_mod_cast Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1) (-σ)
      _ = _ := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  rw [hrexp]
  rw [mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← Complex.natCast_log]
  push_cast
  ring

theorem zeta_pow_as_shifted_series (k : ℕ) (hk : 1 ≤ k)
    (σ t : ℝ) (hσ : 1 < σ) :
    HasSum (fun n : ℕ =>
      (((dk k (n + 1) : ℝ) * Real.rpow ((n : ℝ) + 1) (-σ)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * Real.log (n + 1))))
      (riemannZeta ((σ : ℂ) + t * Complex.I) ^ k) := by
  have hs : LSeriesSummable (fun n => ((dk k n : ℕ) : ℂ))
      ((σ : ℂ) + t * Complex.I) := by
    apply (LSeriesSummable_iff_of_re_eq_re (s := (σ : ℂ))
      (s' := ((σ : ℂ) + t * Complex.I)) (by simp)).mp
    exact dk_lseries_summable k hk (by simpa using hσ)
  have h : HasSum (LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
      ((σ : ℂ) + t * Complex.I))
      (riemannZeta ((σ : ℂ) + t * Complex.I) ^ k) := by
    convert hs.hasSum using 1
    exact (dk_lseries k hk (s := ((σ : ℂ) + t * Complex.I)) (by simpa using hσ)).symm
  have hshift := (hasSum_nat_add_iff' 1).2 h
  have hzero : LSeries.term (fun n => ((dk k n : ℕ) : ℂ))
      ((σ : ℂ) + t * Complex.I) 0 = 0 := rfl
  simp_rw [shifted_term_eq k] at hshift
  simpa only [Finset.sum_range_one, hzero, sub_zero] using hshift


end PanPan_P396_Ex3_Work


namespace PanPan_P396_Ex3_Work

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

open NT0377PerronBridge

theorem diagonal_series_summable (k : ℕ) (hk : 1 ≤ k)
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ =>
      (dk k (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))) := by
  let δ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hdk⟩ := dk_rpow_bound k hk δ hδ
  have hp : -(σ + 1) < -1 := by linarith
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(σ + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hp))
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hs.mul_left (C ^ 2))
  have hn0 : (n + 1 : ℕ) ≠ 0 := by omega
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := hdk (n + 1) hn0
  simp only [Nat.cast_add, Nat.cast_one] at hd
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ dk k (n + 1)) hd 2
  calc
    (dk k (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))
        ≤ (C * ((n : ℝ) + 1) ^ δ) ^ 2 *
            ((n : ℝ) + 1) ^ (-(2 * σ)) := by gcongr
    _ = C ^ 2 * ((n : ℝ) + 1) ^ (-(σ + 1)) := by
      rw [mul_pow]
      rw [← Real.rpow_mul_natCast (le_of_lt hn)]
      rw [mul_assoc, ← Real.rpow_add hn]
      congr 2
      dsimp [δ]
      ring


end PanPan_P396_Ex3_Work


namespace NT0375OffDiagonal
open scoped BigOperators

 theorem log_ratio_lower {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (n-m)/n ≤ Real.log (n/m) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hn hm)
  have he : 1 - (n/m)⁻¹ = (n-m)/n := by field_simp
  rwa [he] at h

 theorem power_kernel_bound (s m k : ℝ) (hs : 1 ≤ s) (hm : 0 < m) (hk : 0 < k) :
    m ^ (-s) * (m+k) ^ (-s) / Real.log ((m+k)/m) ≤
      m ^ (-s) * k ^ (-s) := by
  have hn : 0 < m+k := by positivity
  have hl : 0 < Real.log ((m+k)/m) := Real.log_pos ((one_lt_div hm).2 (by linarith))
  have hlow : k/(m+k) ≤ Real.log ((m+k)/m) := by
    simpa using log_ratio_lower hm hn
  have hp : (m+k) ^ (1-s) ≤ k ^ (1-s) :=
    Real.rpow_le_rpow_of_nonpos hk (by linarith) (by linarith)
  have hid (x : ℝ) (hx : 0 < x) : x ^ (-s) * x = x ^ (1-s) := by
    calc
      x ^ (-s) * x = x ^ (-s) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (-s + 1) := (Real.rpow_add hx _ _).symm
      _ = x ^ (1-s) := by congr 1; ring
  calc
    m ^ (-s) * (m+k) ^ (-s) / Real.log ((m+k)/m)
      ≤ m ^ (-s) * (m+k) ^ (-s) / (k/(m+k)) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hk hn) hlow
    _ = m ^ (-s) * (m+k) ^ (1-s) / k := by
      rw [← hid (m+k) hn]; field_simp
    _ ≤ m ^ (-s) * k ^ (1-s) / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hk.le
    _ = m ^ (-s) * k ^ (-s) := by
      rw [← hid k hk]; field_simp

 theorem summable_power_kernel (s : ℝ) (hs : 1 < s) :
    Summable (fun p : ℕ × ℕ =>
      ((p.1+1 : ℕ) : ℝ) ^ (-s) * ((p.1+1+p.2+1 : ℕ) : ℝ) ^ (-s) /
        Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ))) := by
  have hsum : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ) ^ (-s)) := by
    exact (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))
  have hprod := hsum.mul_of_nonneg hsum (fun _ => by positivity) (fun _ => by positivity)
  apply hprod.of_nonneg_of_le
  · intro p
    have hlog : 0 ≤ Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      apply (one_le_div (by positivity)).2
      exact_mod_cast (show p.1+1 ≤ p.1+1+p.2+1 by omega)
    positivity
  · intro p
    convert power_kernel_bound s (p.1+1) (p.2+1) hs.le (by positivity) (by positivity) using 1 <;> push_cast <;> ring_nf

theorem summable_weighted_kernel (a : ℕ → ℝ) (C s : ℝ) (hC : 0 ≤ C) (hs : 1 < s)
    (ha : ∀ n : ℕ, 0 < n → |a n| ≤ C * (n : ℝ) ^ (-s)) :
    Summable (fun p : ℕ × ℕ =>
      |a (p.1+1)| * |a (p.1+1+p.2+1)| /
        Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ))) := by
  have hsum := (summable_power_kernel s hs).mul_left (C*C)
  apply hsum.of_nonneg_of_le
  · intro p
    have hl : 0 ≤ Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      apply (one_le_div (by positivity)).2
      exact_mod_cast (show p.1+1 ≤ p.1+1+p.2+1 by omega)
    positivity
  · intro p
    have hl : 0 ≤ Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      apply (one_le_div (by positivity)).2
      exact_mod_cast (show p.1+1 ≤ p.1+1+p.2+1 by omega)
    have hab := mul_le_mul (ha (p.1+1) (by omega))
      (ha (p.1+1+p.2+1) (by omega)) (abs_nonneg _) (by positivity)
    have hh := div_le_div_of_nonneg_right hab hl
    convert hh using 1 <;> ring


theorem summable_dk_kernel (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun p : ℕ × ℕ =>
      ((NT0377PerronBridge.dk k (p.1+1) : ℝ) * ((p.1+1 : ℕ) : ℝ) ^ (-σ)) *
      ((NT0377PerronBridge.dk k (p.1+1+p.2+1) : ℝ) *
        ((p.1+1+p.2+1 : ℕ) : ℝ) ^ (-σ)) /
        Real.log (((p.1+1+p.2+1 : ℕ) : ℝ) / ((p.1+1 : ℕ) : ℝ))) := by
  let δ : ℝ := (σ-1)/2
  let s : ℝ := (σ+1)/2
  obtain ⟨C,hC,hbound⟩ := NT0377PerronBridge.dk_rpow_bound k hk δ (by dsimp [δ]; linarith)
  have hs : 1 < s := by dsimp [s]; linarith
  have hb (n : ℕ) (hn : 0 < n) :
      |(NT0377PerronBridge.dk k n : ℝ) * (n : ℝ) ^ (-σ)| ≤ C*(n:ℝ)^(-s) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      (NT0377PerronBridge.dk k n : ℝ) * (n : ℝ) ^ (-σ)
        ≤ (C*(n:ℝ)^δ) * (n:ℝ)^(-σ) :=
          mul_le_mul_of_nonneg_right (hbound n (by omega)) (by positivity)
      _ = C*(n:ℝ)^(-s) := by
        rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hn)]
        congr 2
        dsimp [δ,s]
        ring
  have hh := summable_weighted_kernel
    (fun n => (NT0377PerronBridge.dk k n : ℝ) * (n:ℝ)^(-σ)) C s hC.le hs hb
  convert hh using 1
  ext p
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]



def gapIndex (p : ℕ × ℕ) : ℕ × ℕ := (p.1+1,p.1+1+p.2+1)

theorem gapIndex_injective : Function.Injective gapIndex := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [gapIndex] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem summable_upper_of_gap (f : ℕ × ℕ → ℝ)
    (hzero : ∀ p, ¬ (0 < p.1 ∧ p.1 < p.2) → f p = 0)
    (hf : Summable (fun p => f (gapIndex p))) : Summable f := by
  apply (gapIndex_injective.summable_iff ?_).mp hf
  intro p hp
  apply hzero
  rintro ⟨h1,h2⟩
  apply hp
  refine ⟨(p.1-1,p.2-p.1-1), ?_⟩
  apply Prod.ext <;> dsimp [gapIndex] <;> omega


theorem summable_symmetric_of_upper (f : ℕ × ℕ → ℝ)
    (hzero : ∀ p, p.1=0 ∨ p.2=0 ∨ p.1=p.2 → f p=0)
    (hsym : ∀ m n, f (m,n) = f (n,m))
    (hs : Summable (fun p => f (gapIndex p))) : Summable f := by
  let upper : ℕ × ℕ → ℝ := fun p => if 0<p.1 ∧ p.1<p.2 then f p else 0
  have hu : Summable upper := by
    apply summable_upper_of_gap upper
    · intro p hp; simp [upper,hp]
    · convert hs using 1
      ext p
      simp [upper,gapIndex]
  have hl := hu.comp_injective (show Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) from Prod.swap_injective)
  have ht := hu.add hl
  apply ht.congr
  intro p
  dsimp [upper,Function.comp_def]
  by_cases h0 : p.1=0 ∨ p.2=0 ∨ p.1=p.2
  · rw [hzero p h0, ← hsym]
    simp [hzero p h0]
  · have hp : 0<p.1 ∧ 0<p.2 ∧ p.1≠p.2 := by omega
    rcases lt_or_gt_of_ne hp.2.2 with hlt|hgt
    · simp [hp.1,hlt,show ¬p.2<p.1 by omega]
    · simp only [hp.2.1,hgt,show ¬p.1<p.2 by omega,and_true,and_false,ite_true,ite_false,zero_add]
      exact hsym p.2 p.1


theorem summable_full_dk_kernel (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun p : ℕ × ℕ =>
      if p.1=0 ∨ p.2=0 ∨ p.1=p.2 then 0 else
      ((NT0377PerronBridge.dk k p.1 : ℝ) * (p.1 : ℝ) ^ (-σ)) *
      ((NT0377PerronBridge.dk k p.2 : ℝ) * (p.2 : ℝ) ^ (-σ)) /
        |Real.log ((p.2 : ℝ)/(p.1 : ℝ))|) := by
  apply summable_symmetric_of_upper
  · intro p hp; simp [hp]
  · intro m n
    by_cases h0 : m=0 ∨ n=0 ∨ m=n
    · have h0' : n=0 ∨ m=0 ∨ n=m := by omega
      simp [h0,h0']
    · have h0' : ¬(n=0 ∨ m=0 ∨ n=m) := by omega
      simp only [h0,h0',ite_false]
      have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
      have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
      rw [Real.log_div hn hm,Real.log_div hm hn,abs_sub_comm]
      ring
  · convert summable_dk_kernel k hk σ hσ using 1
    ext p
    dsimp [gapIndex]
    rw [if_neg (by omega)]
    rw [abs_of_pos (Real.log_pos ((one_lt_div (by positivity)).2 (by push_cast; linarith)))]


noncomputable def fullKernel (k : ℕ) (σ : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1=0 ∨ p.2=0 ∨ p.1=p.2 then 0 else
    ((NT0377PerronBridge.dk k p.1 : ℝ) * (p.1:ℝ)^(-σ)) *
    ((NT0377PerronBridge.dk k p.2 : ℝ) * (p.2:ℝ)^(-σ)) /
    |Real.log ((p.2:ℝ)/(p.1:ℝ))|

theorem fullKernel_nonneg (k : ℕ) (σ : ℝ) (p : ℕ × ℕ) : 0 ≤ fullKernel k σ p := by
  unfold fullKernel
  split_ifs <;> positivity

set_option backward.isDefEq.respectTransparency false in
theorem finite_offdiagonal_bound (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ)
    (s : Finset ℕ) :
    ∑ m ∈ s, ∑ n ∈ s, fullKernel k σ (m+1,n+1) ≤
      ∑' p : ℕ × ℕ, fullKernel k σ p := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1+1,p.2+1)
  have hinj : Function.Injective f := by intro p q h; apply Prod.ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> dsimp [f] at * <;> omega
  have hs := (summable_full_dk_kernel k hk σ hσ).sum_le_tsum
    ((s.product s).image f) (fun p _ => fullKernel_nonneg k σ p)
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hs
  have he := Finset.sum_product s s (fun p => fullKernel k σ (f p))
  exact he.symm.le.trans hs

end NT0375OffDiagonal


namespace PanPan_P396_Ex3_Work

open Complex Filter MeasureTheory Topology
open scoped BigOperators
open NT0377PerronBridge

noncomputable def coeff (k : ℕ) (σ : ℝ) (n : ℕ) : ℂ :=
  ((dk k (n + 1) : ℝ) * Real.rpow ((n : ℝ) + 1) (-σ) : ℝ)

theorem coeff_norm (k : ℕ) (σ : ℝ) (n : ℕ) :
    ‖coeff k σ n‖ = (dk k (n + 1) : ℝ) * Real.rpow ((n : ℝ) + 1) (-σ) := by
  rw [coeff, norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem coeff_norm_summable (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖coeff k σ n‖) := by
  rw [show (fun n : ℕ => ‖coeff k σ n‖) =
      (fun n : ℕ => (dk k (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ σ) by
    funext n
    rw [coeff_norm, div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))]
    norm_cast]
  exact (summable_nat_add_iff 1).2 (dk_weight_summable k hk σ hσ)

theorem dpoly_tendsto_zeta_minus (k : ℕ) (hk : 1 ≤ k) (σ t : ℝ) (hσ : 1 < σ) :
    Tendsto (fun N => dpoly (Finset.range N) (coeff k σ) t) atTop
      (𝓝 (riemannZeta ((σ : ℂ) - t * Complex.I) ^ k)) := by
  have h := zeta_pow_as_shifted_series k hk σ (-t) hσ
  have ht := h.tendsto_sum_nat
  convert ht using 1
  · funext N
    unfold dpoly coeff
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul]
    congr 1
    congr 1
    push_cast
    ring
  · congr 2
    push_cast
    ring

theorem zeta_norm_even (k : ℕ) (hk : 1 ≤ k) (σ t : ℝ) (hσ : 1 < σ) :
    ‖riemannZeta ((σ : ℂ) - t * Complex.I) ^ k‖ =
      ‖riemannZeta ((σ : ℂ) + t * Complex.I) ^ k‖ := by
  have hp := zeta_pow_as_shifted_series k hk σ t hσ
  have hm := zeta_pow_as_shifted_series k hk σ (-t) hσ
  have hc := hp.map (starRingEnd ℂ) (by fun_prop)
  have hterms : (fun n : ℕ => (starRingEnd ℂ)
      (coeff k σ n * Complex.exp (-(Complex.I * (t : ℂ) * Real.log (n + 1))))) =
      (fun n : ℕ => coeff k σ n *
        Complex.exp (Complex.I * (t : ℂ) * Real.log (n + 1))) := by
    funext n
    rw [map_mul, ← Complex.exp_conj]
    simp only [coeff, Complex.conj_ofReal, map_neg, map_mul, Complex.conj_I]
    congr 1
    ring
  have hc' : HasSum (fun n : ℕ => coeff k σ n *
      Complex.exp (Complex.I * (t : ℂ) * Real.log (n + 1)))
      ((starRingEnd ℂ) (riemannZeta ((σ : ℂ) + t * Complex.I) ^ k)) := by
    rw [← hterms]
    convert hc using 1
    funext n
    simp only [Function.comp_apply, coeff, Complex.ofReal_mul]
  have hm' : HasSum (fun n : ℕ => coeff k σ n *
      Complex.exp (Complex.I * (t : ℂ) * Real.log (n + 1)))
      (riemannZeta ((σ : ℂ) - t * Complex.I) ^ k) := by
    have hm0 := hm
    convert hm0 using 1
    · funext n
      simp only [coeff, Complex.ofReal_mul]
      congr 1
      push_cast
      ring
    · congr 2
      push_cast
      ring
  have heq := HasSum.unique hm' hc'
  have hh := congrArg (fun z : ℂ => ‖z‖) heq
  simpa using hh

theorem integral_dpoly_sq_tendsto (k : ℕ) (hk : 1 ≤ k)
    (σ T : ℝ) (hσ : 1 < σ) :
    Tendsto (fun N => ∫ t in (0 : ℝ)..T,
        ‖dpoly (Finset.range N) (coeff k σ) t‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k))) := by
  let A := ∑' n : ℕ, ‖coeff k σ n‖
  have hsum := coeff_norm_summable k hk σ hσ
  have hbound (N : ℕ) (t : ℝ) :
      ‖(‖dpoly (Finset.range N) (coeff k σ) t‖ ^ 2 : ℝ)‖ ≤ A ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd : ‖dpoly (Finset.range N) (coeff k σ) t‖ ≤ A := by
      calc
        _ ≤ ∑ n ∈ Finset.range N, ‖coeff k σ n *
            Complex.exp (Complex.I * (t : ℂ) * Real.log (n + 1))‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖coeff k σ n‖ := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, Complex.norm_exp]
          simp
        _ ≤ A := hsum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := (0 : ℝ)) (b := T) (μ := volume)
    (F := fun N t => ‖dpoly (Finset.range N) (coeff k σ) t‖ ^ 2)
    (f := fun t => ‖riemannZeta ((σ : ℂ) - t * Complex.I) ^ k‖ ^ 2)
    (fun _ => A ^ 2)
    (by filter_upwards; intro N
        have hc : Continuous (fun t : ℝ => dpoly (Finset.range N) (coeff k σ) t) := by
          unfold dpoly
          apply continuous_finset_sum
          intro n _
          fun_prop
        exact (hc.norm.pow 2).aestronglyMeasurable)
    (by filter_upwards; intro N; filter_upwards with t ht; exact hbound N t)
    intervalIntegrable_const
    (by filter_upwards with t ht
        exact ((dpoly_tendsto_zeta_minus k hk σ t hσ).norm.pow 2))
  have heq : (∫ t in (0 : ℝ)..T,
      ‖riemannZeta ((σ : ℂ) - t * Complex.I) ^ k‖ ^ 2) =
      (∫ t in (0 : ℝ)..T,
        ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change ‖riemannZeta ((σ : ℂ) - t * Complex.I) ^ k‖ ^ 2 = _
    rw [zeta_norm_even k hk σ t hσ, norm_pow]
    change (‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ k) ^ 2 =
      ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k)
    rw [← pow_mul]
    congr 1
    omega
  exact heq ▸ ht


end PanPan_P396_Ex3_Work


namespace PanPan_P396_Ex3_Work

open Complex Filter MeasureTheory Topology Asymptotics
open scoped BigOperators
open NT0375OffDiagonal

private theorem offdiag_term_bound (k : ℕ) (σ T : ℝ) (m n : ℕ) (hmn : m ≠ n) :
    ‖(starRingEnd ℂ) (coeff k σ m) * coeff k σ n *
      ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (n + 1) : ℂ) - (Real.log (m + 1) : ℂ)))‖
      ≤ 2 * fullKernel k σ (m + 1, n + 1) := by
  let a : ℝ := Real.log (n + 1) - Real.log (m + 1)
  have hne : a ≠ 0 := by
    intro h
    have he := Real.log_injOn_pos (by positivity : 0 < (n : ℝ) + 1)
      (by positivity : 0 < (m : ℝ) + 1)
    apply hmn
    exact_mod_cast (by have := he (sub_eq_zero.mp h); linarith : (m : ℝ) = n)
  have hi : (∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (n + 1) : ℂ) - (Real.log (m + 1) : ℂ)))) =
      ∫ t in (0 : ℝ)..T, Complex.exp ((a * Complex.I) * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [hi, norm_mul, norm_mul, Complex.norm_conj, coeff_norm, coeff_norm]
  have hb := oscillatory_integral_norm_le a T hne
  have hprod : 0 ≤ (NT0377PerronBridge.dk k (m + 1) : ℝ) *
      ((m : ℝ) + 1) ^ (-σ) *
      ((NT0377PerronBridge.dk k (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-σ)) := by positivity
  have hh := mul_le_mul_of_nonneg_left hb hprod
  have hlog : a = Real.log (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    dsimp [a]
    rw [Real.log_div (by positivity) (by positivity)]
    push_cast
    rfl
  calc
    _ = ((NT0377PerronBridge.dk k (m + 1) : ℝ) * ((m : ℝ) + 1) ^ (-σ) *
        ((NT0377PerronBridge.dk k (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-σ))) *
          ‖∫ t in (0 : ℝ)..T, Complex.exp ((a * Complex.I) * t)‖ := by
            change ((NT0377PerronBridge.dk k (m + 1) : ℝ) * ((m : ℝ) + 1) ^ (-σ) *
              ((NT0377PerronBridge.dk k (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-σ))) *
                ‖∫ t in (0 : ℝ)..T, Complex.exp ((a * Complex.I) * t)‖ = _
            ring
    _ ≤ ((NT0377PerronBridge.dk k (m + 1) : ℝ) * ((m : ℝ) + 1) ^ (-σ) *
        ((NT0377PerronBridge.dk k (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-σ))) *
          (2 / |a|) := hh
    _ = 2 * fullKernel k σ (m + 1, n + 1) := by
      unfold fullKernel
      rw [if_neg (by omega), ← hlog]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

theorem finite_mean_square_error (k : ℕ) (hk : 1 ≤ k) (σ T : ℝ) (hσ : 1 < σ)
    (s : Finset ℕ) :
    |(∫ t in (0 : ℝ)..T, ‖dpoly s (coeff k σ) t‖ ^ 2) -
      T * ∑ n ∈ s, ‖coeff k σ n‖ ^ 2| ≤
      2 * ∑' p : ℕ × ℕ, fullKernel k σ p := by
  let E : ℂ := ∑ n ∈ s, ∑ m ∈ s.erase n,
      (starRingEnd ℂ) (coeff k σ n) * coeff k σ m *
        ∫ t in (0 : ℝ)..T,
          Complex.exp (Complex.I * (t : ℂ) *
            ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ)))
  have hE : (((∫ t in (0 : ℝ)..T, ‖dpoly s (coeff k σ) t‖ ^ 2) -
      T * ∑ n ∈ s, ‖coeff k σ n‖ ^ 2 : ℝ) : ℂ) = E := by
    have hh := dpoly_l2_diagonal s (coeff k σ) T
    push_cast at hh ⊢
    dsimp [E]
    linear_combination hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hE]
  calc
    ‖E‖ ≤ ∑ n ∈ s, ∑ m ∈ s.erase n,
        ‖(starRingEnd ℂ) (coeff k σ n) * coeff k σ m *
        ∫ t in (0 : ℝ)..T,
          Complex.exp (Complex.I * (t : ℂ) *
            ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ)))‖ := by
      dsimp [E]
      calc
        _ ≤ ∑ n ∈ s, ‖∑ m ∈ s.erase n,
          (starRingEnd ℂ) (coeff k σ n) * coeff k σ m *
            ∫ t in (0 : ℝ)..T,
              Complex.exp (Complex.I * (t : ℂ) *
                ((Real.log (m + 1) : ℂ) - (Real.log (n + 1) : ℂ)))‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum (fun n hn => norm_sum_le _ _)
    _ ≤ ∑ n ∈ s, ∑ m ∈ s.erase n, 2 * fullKernel k σ (n + 1, m + 1) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      exact offdiag_term_bound k σ T n m (Finset.ne_of_mem_erase hm).symm
    _ ≤ 2 * ∑' p : ℕ × ℕ, fullKernel k σ p := by
      have hh := finite_offdiagonal_bound k hk σ hσ s
      calc
        _ ≤ ∑ n ∈ s, ∑ m ∈ s, 2 * fullKernel k σ (n + 1, m + 1) := by
          apply Finset.sum_le_sum
          intro n hn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun m _ _ => mul_nonneg (by norm_num) (fullKernel_nonneg k σ (n + 1, m + 1)))
        _ = 2 * (∑ n ∈ s, ∑ m ∈ s, fullKernel k σ (n + 1, m + 1)) := by
          simp only [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

theorem coeff_norm_sq (k n : ℕ) (σ : ℝ) :
    ‖coeff k σ n‖ ^ 2 =
      (NT0377PerronBridge.dk k (n + 1) : ℝ) ^ 2 *
        ((n : ℝ) + 1) ^ (-(2 * σ)) := by
  rw [coeff_norm, mul_pow]
  congr 1
  calc
    (Real.rpow ((n : ℝ) + 1) (-σ)) ^ 2 = Real.rpow ((n : ℝ) + 1) ((-σ) * (2 : ℝ)) :=
      (Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ) + 1) (-σ) 2).symm
    _ = ((n : ℝ) + 1) ^ (-(2 * σ)) := by congr 1 <;> ring

theorem mean_square_error_bound (k : ℕ) (hk : 1 ≤ k) (σ T : ℝ) (hσ : 1 < σ) :
    |(∫ t in (0 : ℝ)..T,
      ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k)) -
      T * (∑' n : ℕ, (NT0377PerronBridge.dk k (n + 1) : ℝ) ^ 2 *
        ((n : ℝ) + 1) ^ (-(2 * σ)))| ≤
      2 * ∑' p : ℕ × ℕ, fullKernel k σ p := by
  let F : ℕ → ℝ := fun N =>
    (∫ t in (0 : ℝ)..T, ‖dpoly (Finset.range N) (coeff k σ) t‖ ^ 2) -
      T * ∑ n ∈ Finset.range N, ‖coeff k σ n‖ ^ 2
  have hs := diagonal_series_summable k hk σ hσ
  have hdiag : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖coeff k σ n‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (NT0377PerronBridge.dk k (n + 1) : ℝ) ^ 2 *
        ((n : ℝ) + 1) ^ (-(2 * σ)))) := by
    convert hs.hasSum.tendsto_sum_nat using 1
    funext N
    apply Finset.sum_congr rfl
    intro n _
    exact coeff_norm_sq k n σ
  have hF : Tendsto F atTop (𝓝 ((∫ t in (0 : ℝ)..T,
      ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k)) -
      T * (∑' n : ℕ, (NT0377PerronBridge.dk k (n + 1) : ℝ) ^ 2 *
        ((n : ℝ) + 1) ^ (-(2 * σ))))) := by
    exact (integral_dpoly_sq_tendsto k hk σ T hσ).sub (tendsto_const_nhds.mul hdiag)
  have hb : ∀ N, |F N| ≤ 2 * ∑' p : ℕ × ℕ, fullKernel k σ p := by
    intro N
    exact finite_mean_square_error k hk σ T hσ (Finset.range N)
  exact le_of_tendsto hF.abs (Filter.Eventually.of_forall hb)

theorem mean_square_isBigO (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) :
    (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ^ (2 * k)) -
        T * (∑' n : ℕ, (NT0377PerronBridge.dk k (n + 1) : ℝ) ^ 2 *
          ((n : ℝ) + 1) ^ (-(2 * σ))))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  apply IsBigO.of_bound (2 * ∑' p : ℕ × ℕ, fullKernel k σ p)
  filter_upwards [] with T
  simpa only [norm_one, mul_one, Real.norm_eq_abs] using mean_square_error_bound k hk σ T hσ

end PanPan_P396_Ex3_Work

namespace PanPan_P396_Ex3.PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

noncomputable def dk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | (k + 2), n => ∑ l ∈ n.divisors, dk (k + 1) l

private theorem dk_eq_bridge (k n : ℕ) : dk k n = NT0377PerronBridge.dk k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [dk, NT0377PerronBridge.dk]
      exact Finset.sum_congr rfl (fun l hl => ih l)

namespace P396_Ex3

theorem statement (k : ℕ) (hk : 1 ≤ k) (σ : ℝ) (hσ : 1 < σ) (ε : ℝ) (hε : 0 < ε) :
    (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, ‖riemannZeta (σ + t * Complex.I)‖ ^ (2 * k))
          - T * (∑' n : ℕ, (dk k (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  simpa only [dk_eq_bridge] using PanPan_P396_Ex3_Work.mean_square_isBigO k hk σ hσ

end P396_Ex3
end PanPan_P396_Ex3.PanPan.FoundationsAnalyticNT
