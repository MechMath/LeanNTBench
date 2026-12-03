import Mathlib

open Filter Asymptotics
open scoped BigOperators

namespace Apostol_Ch3_Ex10

local notation "φ" => Nat.totient

private lemma prime_le_pred_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ≤ (p - 1) ^ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have htwo : 2 ≤ p - 1 := by omega
  calc
    p = 1 + (p - 1) := by omega
    _ ≤ (p - 1) + (p - 1) := Nat.add_le_add_right (by omega) _
    _ = 2 * (p - 1) := by omega
    _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ htwo
    _ = (p - 1) ^ 2 := by simp [pow_two]

private lemma prod_primeFactors_le_two_mul_prod_pred_sq (n : ℕ) :
    (∏ p ∈ n.primeFactors, p) ≤ 2 * (∏ p ∈ n.primeFactors, (p - 1)) ^ 2 := by
  classical
  rw [← Finset.prod_pow]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h2]
    norm_num
    gcongr with p hp
    exact prime_le_pred_sq (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) (by
      intro h
      subst p
      exact (Finset.mem_erase.mp hp).1 rfl)
  · calc
      (∏ p ∈ n.primeFactors, p) ≤ ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := by
        gcongr with p hp
        exact prime_le_pred_sq (Nat.prime_of_mem_primeFactors hp) (by
          intro h
          subst p
          exact h2 hp)
      _ ≤ 2 * ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)

private lemma le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * (φ n) ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  let P := ∏ p ∈ n.primeFactors, p
  let Q := ∏ p ∈ n.primeFactors, (p - 1)
  have hP : P ∣ n := Nat.prod_primeFactors_dvd n
  have hQ : φ n = (n / P) * Q := Nat.totient_eq_div_primeFactors_mul n
  have hr : 1 ≤ n / P := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hP)
    (Nat.pos_of_dvd_of_pos hP (Nat.pos_of_ne_zero hn))
  rw [hQ, pow_two]
  change n ≤ 2 * ((n / P * Q) * (n / P * Q))
  calc
    n = (n / P) * P := (Nat.div_mul_cancel hP).symm
    _ ≤ (n / P) * (2 * Q ^ 2) := Nat.mul_le_mul_left _ (prod_primeFactors_le_two_mul_prod_pred_sq n)
    _ ≤ 2 * ((n / P * Q) * (n / P * Q)) := by
      calc
        (n / P) * (2 * Q ^ 2) ≤ (n / P) * ((n / P) * (2 * Q ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = 2 * (((n / P) * Q) * ((n / P) * Q)) := by
          simp only [pow_two]
          ac_rfl

private noncomputable def reciprocalTotientKernel : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (ArithmeticFunction.moebius n : ℝ) ^ 2 / φ n, by simp⟩

private lemma reciprocalTotientKernel_apply {n : ℕ} (hn : n ≠ 0) :
    reciprocalTotientKernel n = (ArithmeticFunction.moebius n : ℝ) ^ 2 / φ n := by
  simp [reciprocalTotientKernel, hn]

private lemma reciprocalTotientKernel_nonneg (n : ℕ) : 0 ≤ reciprocalTotientKernel n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [reciprocalTotientKernel_apply hn]
    positivity

private lemma reciprocalTotientKernel_isMultiplicative :
    ArithmeticFunction.IsMultiplicative reciprocalTotientKernel := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [reciprocalTotientKernel]
  · intro m n hm hn hmn
    rw [reciprocalTotientKernel_apply (mul_ne_zero hm hn),
      reciprocalTotientKernel_apply hm, reciprocalTotientKernel_apply hn,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
      Nat.totient_mul hmn]
    push_cast
    field_simp

private noncomputable def totientRatio : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (n : ℝ) / φ n, by simp⟩

private lemma totientRatio_apply {n : ℕ} (hn : n ≠ 0) :
    totientRatio n = (n : ℝ) / φ n := by simp [totientRatio, hn]

private lemma totientRatio_isMultiplicative :
    ArithmeticFunction.IsMultiplicative totientRatio := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [totientRatio]
  · intro m n hm hn hmn
    rw [totientRatio_apply (mul_ne_zero hm hn), totientRatio_apply hm,
      totientRatio_apply hn, Nat.totient_mul hmn]
    push_cast
    field_simp

private lemma totientRatio_eq_kernel_mul_zeta :
    totientRatio = reciprocalTotientKernel * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers totientRatio
    totientRatio_isMultiplicative _
    (reciprocalTotientKernel_isMultiplicative.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast)).2
  intro p i hp
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ reciprocalTotientKernel a *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)]
  simp only [ArithmeticFunction.natCoe_apply]
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [ArithmeticFunction.zeta_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hq (j : ℕ) (hj : j ≤ i) : p ^ i / p ^ j ≠ 0 := by
    apply Nat.ne_of_gt
    apply Nat.div_pos
    · exact pow_le_pow_right₀ hp.one_le hj
    · exact pow_pos hp.pos _
  rw [Finset.sum_congr rfl (fun j hj ↦ by
    rw [if_neg (hq j (by simpa using hj)), mul_one])]
  cases i with
  | zero =>
      simp [hp.ne_zero, reciprocalTotientKernel, totientRatio]
  | succ k =>
      rw [← Finset.sum_range_add_sum_Ico (f := fun j ↦ reciprocalTotientKernel (p ^ j))
        (show 2 ≤ k + 1 + 1 by omega)]
      have htail : (∑ j ∈ Finset.Ico 2 (k + 1 + 1), reciprocalTotientKernel (p ^ j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [reciprocalTotientKernel_apply (pow_ne_zero _ hp.ne_zero),
          ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
        simp
      rw [htail, add_zero]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        pow_one]
      rw [totientRatio_apply (pow_ne_zero _ hp.ne_zero),
        reciprocalTotientKernel_apply (by norm_num),
        reciprocalTotientKernel_apply hp.ne_zero,
        Nat.totient_prime_pow_succ hp k]
      have hmu1 : ArithmeticFunction.moebius 1 = 1 := by simp [ArithmeticFunction.moebius]
      rw [hmu1, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one,
        Nat.totient_prime hp]
      norm_num
      have hp2 := hp.two_le
      have hpred : (p - 1 : ℕ) + 1 = p := by omega
      have hpred0 : (↑(p - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show p - 1 ≠ 0 by omega)
      rw [pow_succ]
      have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      rw [show (p : ℝ) ^ k * p = p ^ k * p from rfl]
      rw [mul_div_mul_left _ _ hpk]
      have hcast : (p : ℝ) = (↑(p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hpred.symm
      rw [hcast]
      rw [add_div, div_self hpred0, one_div]

private noncomputable def weightedKernel : ArithmeticFunction ℝ :=
  ⟨fun n ↦ reciprocalTotientKernel n / n, by simp [reciprocalTotientKernel]⟩

private noncomputable def harmonicKernel : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else 1 / n, by simp⟩

private lemma weightedKernel_apply (n : ℕ) :
    weightedKernel n = reciprocalTotientKernel n / n := rfl

private lemma weightedKernel_nonneg (n : ℕ) : 0 ≤ weightedKernel n := by
  rw [weightedKernel_apply]
  exact div_nonneg (reciprocalTotientKernel_nonneg n) (Nat.cast_nonneg _)

private lemma reciprocalTotient_eq_weighted_convolution {n : ℕ} (hn : n ≠ 0) :
    (1 / (φ n : ℝ)) = (weightedKernel * harmonicKernel) n := by
  have hratio := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
    totientRatio_eq_kernel_mul_zeta
  change totientRatio n = (reciprocalTotientKernel *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n at hratio
  rw [totientRatio_apply hn, ArithmeticFunction.coe_mul_zeta_apply] at hratio
  rw [ArithmeticFunction.mul_apply]
  calc
    1 / (φ n : ℝ) = ((n : ℝ) / φ n) / n := by
      field_simp
    _ = (∑ d ∈ n.divisors, reciprocalTotientKernel d) / n := by rw [hratio]
    _ = ∑ d ∈ n.divisors, reciprocalTotientKernel d / n := by rw [Finset.sum_div]
    _ = ∑ x ∈ n.divisorsAntidiagonal, weightedKernel x.1 * harmonicKernel x.2 := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ weightedKernel a * harmonicKernel b)]
      apply Finset.sum_congr rfl
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hnd0 : n / d ≠ 0 := by
        apply Nat.ne_of_gt
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
          (Nat.pos_of_ne_zero hd0)
      change reciprocalTotientKernel d / (n : ℝ) =
        (reciprocalTotientKernel d / (d : ℝ)) *
          (if n / d = 0 then 0 else 1 / (↑(n / d : ℕ) : ℝ))
      rw [if_neg hnd0]
      have hfac : (n : ℝ) = (d : ℝ) * (↑(n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdn).symm
      rw [hfac]
      ring

private lemma weightedKernel_le_pseries (n : ℕ) :
    weightedKernel n ≤ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn, weightedKernel, reciprocalTotientKernel]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hφpos : (0 : ℝ) < φ n := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  have hφbound : (n : ℝ) ≤ 2 * (φ n : ℝ) ^ 2 := by
    exact_mod_cast le_two_mul_totient_sq n
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * (φ n : ℝ) := by
    nlinarith [Real.sq_sqrt hnpos.le, Real.sqrt_nonneg (n : ℝ)]
  have hmu : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
    have hmuZ : ArithmeticFunction.moebius n ^ 2 ≤ (1 : ℤ) := by
      rw [ArithmeticFunction.moebius_sq]
      split_ifs <;> norm_num
    exact_mod_cast hmuZ
  have hkernel : reciprocalTotientKernel n ≤ 2 / Real.sqrt (n : ℝ) := by
    rw [reciprocalTotientKernel_apply hn]
    have hsqrtpos := Real.sqrt_pos.2 hnpos
    apply (div_le_div_of_nonneg_right hmu hφpos.le).trans
    apply (div_le_div_iff₀ hφpos hsqrtpos).2
    nlinarith
  rw [weightedKernel_apply]
  have hprod : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (n : ℝ) * Real.sqrt n = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
  rw [← hprod]
  apply (div_le_div_of_nonneg_right hkernel hnpos.le).trans
  exact le_of_eq (by ring)

private lemma weightedKernel_summable : Summable (fun n : ℕ ↦ weightedKernel n) := by
  have hs : Summable (fun n : ℕ ↦ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    convert (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left 2
      using 1
    funext n
    ring
  exact Summable.of_nonneg_of_le weightedKernel_nonneg weightedKernel_le_pseries hs

private lemma sum_harmonicKernel (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, harmonicKernel n = (harmonic N : ℝ) := by
  have hset : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  simp [harmonicKernel, hn0, one_div]

private lemma sum_reciprocalTotient_bound (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (1 / (φ n : ℝ))) ≤
      (harmonic N : ℝ) * (∑' n : ℕ, weightedKernel n) := by
  calc
    (∑ n ∈ Finset.Ioc 0 N, (1 / (φ n : ℝ))) =
        ∑ n ∈ Finset.Ioc 0 N, (weightedKernel * harmonicKernel) n := by
          apply Finset.sum_congr rfl
          intro n hn
          apply reciprocalTotient_eq_weighted_convolution
          have := (Finset.mem_Ioc.mp hn).1
          omega
    _ = ∑ n ∈ Finset.Ioc 0 N, weightedKernel n *
        ∑ m ∈ Finset.Ioc 0 (N / n), harmonicKernel m :=
          ArithmeticFunction.sum_Ioc_mul_eq_sum_sum _ _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, weightedKernel n * (harmonic N : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          apply mul_le_mul_of_nonneg_left _ (weightedKernel_nonneg n)
          rw [← sum_harmonicKernel]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_self N n)
          · intro m hm _
            change 0 ≤ if m = 0 then (0 : ℝ) else 1 / m
            split_ifs <;> positivity
    _ = (harmonic N : ℝ) * ∑ n ∈ Finset.Ioc 0 N, weightedKernel n := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ (harmonic N : ℝ) * (∑' n : ℕ, weightedKernel n) := by
      apply mul_le_mul_of_nonneg_left
      · exact weightedKernel_summable.sum_le_tsum _ (fun n hn ↦ weightedKernel_nonneg n)
      · rw [← sum_harmonicKernel]
        exact Finset.sum_nonneg (fun n hn ↦ by
          change 0 ≤ if n = 0 then (0 : ℝ) else 1 / n
          split_ifs <;> positivity)

theorem statement :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (φ n : ℝ)))
      =O[atTop] (fun x : ℝ => Real.log x) := by
  let C : ℝ := ∑' n : ℕ, weightedKernel n
  have hC : 0 ≤ C := by
    exact tsum_nonneg (fun n ↦ weightedKernel_nonneg n)
  apply IsBigO.of_bound (2 * C)
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := by
    have he := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact hx
  have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsum : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (φ n : ℝ)) := by
    exact Finset.sum_nonneg (fun n hn ↦ by positivity)
  have hbound := sum_reciprocalTotient_bound ⌊x⌋₊
  rw [← hset] at hbound
  have hH := harmonic_floor_le_one_add_log x hx1
  have hmul : (harmonic ⌊x⌋₊ : ℝ) * C ≤ (1 + Real.log x) * C :=
    mul_le_mul_of_nonneg_right hH hC
  have hlast : (1 + Real.log x) * C ≤ (2 * C) * Real.log x := by
    nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hsum,
    abs_of_nonneg (le_trans zero_le_one hlog)] using hbound.trans (hmul.trans hlast)

end Apostol_Ch3_Ex10
