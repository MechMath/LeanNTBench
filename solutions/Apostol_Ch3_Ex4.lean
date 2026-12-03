/- @problem
id:          NT-0025
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex4.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/34
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators
open scoped LSeries.notation

/-! ### Exercise 4 -/
namespace Apostol_Ch3_Ex4

open ArithmeticFunction

/-- The Möbius function `μ`. -/
local notation "μ" => ArithmeticFunction.moebius

private lemma mobius_square_tsum :
    (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 1 / (riemannZeta (2 : ℂ)).re := by
  have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) := by
    apply hdom.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have hcomplex :
      (∑' n : ℕ, ((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) =
        (riemannZeta (2 : ℂ))⁻¹ := by
    have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius
      (s := (2 : ℂ)) (by norm_num)
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num)] at hprod
    have hseries : L ↗(μ : ArithmeticFunction ℂ) (2 : ℂ) =
        (∑' n : ℕ, ((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [LSeries]
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · rw [LSeries.term_of_ne_zero hn]
        simp [div_eq_mul_inv]
    rw [← hseries]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hprod)
  have hIm : (riemannZeta (2 : ℂ)).im = 0 := by
    exact riemannZeta_im_eq_zero_of_one_lt (x := 2) (by norm_num)
  have hreal : (riemannZeta (2 : ℂ)).re ≠ 0 := by
    exact (riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)).ne'
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.ofReal_tsum] at hre
  simp only [Complex.ofReal_re] at hre
  rw [Complex.inv_re] at hre
  simp [Complex.normSq, hIm] at hre
  field_simp [hreal] at hre ⊢
  exact hre

private lemma inv_square_tail_bound (N : ℕ) (hN : 0 < N) :
    (∑' m : ℕ, (1 : ℝ) / (N + m + 1 : ℝ) ^ 2) ≤ 1 / N := by
  let f : ℕ → ℝ := fun m => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2
  let g : ℕ → ℝ := fun m => (1 : ℝ) / (N + m : ℝ) -
    (1 : ℝ) / (N + m + 1 : ℝ)
  have hgnonneg : ∀ m, 0 ≤ g m := by
    intro m
    dsimp [g]
    have hm : (0 : ℝ) < N + m := by exact_mod_cast (Nat.add_pos_left hN m)
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hm
    linarith
  have hpartial (k : ℕ) : (∑ m ∈ Finset.range k, g m) =
      1 / (N : ℝ) - 1 / (N + k : ℝ) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [g]
      push_cast
      ring
  have hden : Tendsto (fun k : ℕ => (N + k : ℝ)) atTop atTop := by
    exact Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun k => by
        have hk : (k : ℝ) ≤ (N : ℝ) + k := by
          exact_mod_cast (Nat.le_add_left k N)
        simpa [Nat.cast_add] using hk)
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ => (N + k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hlim : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, g m) atTop
      (nhds (1 / (N : ℝ))) := by
    have hsub : Tendsto (fun k : ℕ => (1 / (N : ℝ)) - (N + k : ℝ)⁻¹) atTop
        (nhds ((1 / (N : ℝ)) - 0)) := tendsto_const_nhds.sub hinv
    have heq : ∀ k : ℕ,
        (1 / (N : ℝ)) - (N + k : ℝ)⁻¹ = ∑ m ∈ Finset.range k, g m := by
      intro k
      symm
      simpa [one_div] using hpartial k
    simpa using hsub.congr heq
  have hsumg : HasSum g (1 / (N : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hgnonneg _).2 hlim
  have hf_nonneg : ∀ m, 0 ≤ f m := by
    intro m
    dsimp [f]
    positivity
  have hcmp : ∀ m, f m ≤ g m := by
    intro m
    dsimp [f, g]
    have hm : (0 : ℝ) < N + m := by exact_mod_cast (Nat.add_pos_left hN m)
    have hn : (0 : ℝ) < N + m + 1 := by positivity
    rw [one_div, one_div]
    field_simp
    nlinarith
  have hf : Summable f := hsumg.summable.of_nonneg_of_le hf_nonneg hcmp
  calc
    ∑' m, f m ≤ ∑' m, g m := Summable.tsum_le_tsum hcmp hf hsumg.summable
    _ = 1 / (N : ℝ) := hsumg.tsum_eq

private lemma mobius_square_cutoff_error (N : ℕ) (hN : 0 < N) :
    ‖(∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2) -
        1 / (riemannZeta (2 : ℂ)).re‖ ≤ 1 / N := by
  let a : ℕ → ℝ := fun n => (μ n : ℝ) / (n : ℝ) ^ 2
  have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable a := by
    apply hdom.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have hshift : Summable (fun n : ℕ => a (n + 1)) :=
    (summable_nat_add_iff (f := a) 1).mpr hsum
  have hshift_eq : (∑' n : ℕ, a (n + 1)) = ∑' n : ℕ, a n := by
    have ha0 : a 0 = 0 := by simp [a]
    have := hsum.sum_add_tsum_nat_add 1
    simpa [ha0] using this
  have hfinite : (∑ n ∈ Finset.Icc 1 N, a n) =
      ∑ n ∈ Finset.range N, a (n + 1) := by
    symm
    apply Finset.sum_bij (fun n _ => n + 1)
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro n hn
      rfl
  have htail : (∑' m : ℕ, a (N + m + 1)) =
      (∑' n : ℕ, a n) - (∑ n ∈ Finset.Icc 1 N, a n) := by
    have hsplit := hshift.sum_add_tsum_nat_add N
    have hsum' : (∑ n ∈ Finset.range N, a (n + 1)) +
        (∑' m : ℕ, a (m + N + 1)) = ∑' n : ℕ, a (n + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsplit
    rw [← hfinite, hshift_eq] at hsum'
    have hidx : ∀ m : ℕ, a (m + N + 1) = a (N + m + 1) := by
      intro m
      congr 1
      omega
    rw [tsum_congr hidx] at hsum'
    linarith
  have htailSummable : Summable (fun m : ℕ => a (N + m + 1)) := by
    convert hshift.comp_injective (i := fun m : ℕ => N + m)
      (by intro x y h; exact Nat.add_left_cancel h) using 1
  have hdomtail : Summable (fun m : ℕ => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2) := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (N + 1)).mpr hdom
    convert h using 1 <;> ext m <;> push_cast <;> ring
  have htail_bound : ‖∑' m : ℕ, a (N + m + 1)‖ ≤ 1 / N := by
    calc
      ‖∑' m : ℕ, a (N + m + 1)‖ ≤ ∑' m : ℕ, ‖a (N + m + 1)‖ := by
        exact norm_tsum_le_tsum_norm htailSummable.norm
      _ ≤ ∑' m : ℕ, (1 : ℝ) / (N + m + 1 : ℝ) ^ 2 := by
        apply Summable.tsum_le_tsum (f := fun m : ℕ => ‖a (N + m + 1)‖)
          (g := fun m : ℕ => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2)
        · intro m
          dsimp [a]
          rw [abs_div]
          rw [abs_of_nonneg (sq_nonneg ((N + m + 1 : ℕ) : ℝ))]
          have hden : ((N + m + 1 : ℕ) : ℝ) = (N : ℝ) + m + 1 := by push_cast; ring
          rw [hden]
          have hμ : |(μ (N + m + 1) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          exact div_le_div_of_nonneg_right hμ (by positivity)
        · exact htailSummable.norm
        · exact hdomtail
      _ ≤ 1 / N := inv_square_tail_bound N hN
  rw [mobius_square_tsum] at htail
  calc
    ‖(∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2) -
        1 / (riemannZeta (2 : ℂ)).re‖ =
        ‖-∑' m : ℕ, a (N + m + 1)‖ := by rw [htail]; simp [a]
    _ = ‖∑' m : ℕ, a (N + m + 1)‖ := norm_neg _
    _ ≤ 1 / N := htail_bound

private lemma nat_floor_linear_error {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    |(⌊x / n⌋₊ : ℝ) - x / n| ≤ 1 := by
  have hy : 0 ≤ x / n := div_nonneg hx (by positivity)
  have hlow : (⌊x / n⌋₊ : ℝ) ≤ x / n := Nat.floor_le hy
  have hupp : x / n < (⌊x / n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma nat_floor_square_error {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    |(⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2| ≤ 2 * x / n := by
  have hy : 0 ≤ x / n := div_nonneg hx (by positivity)
  have hlow : (⌊x / n⌋₊ : ℝ) ≤ x / n := Nat.floor_le hy
  have hq : 0 ≤ (⌊x / n⌋₊ : ℝ) := Nat.cast_nonneg _
  have hupp : x / n < (⌊x / n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : 0 ≤ x / n - (⌊x / n⌋₊ : ℝ) ∧
      x / n - (⌊x / n⌋₊ : ℝ) ≤ 1 := by constructor <;> linarith
  have hsum : 0 ≤ (x / n) + (⌊x / n⌋₊ : ℝ) ∧
      (x / n) + (⌊x / n⌋₊ : ℝ) ≤ 2 * (x / n) := by
    constructor <;> linarith
  have hdiff : 0 ≤ (x / n) ^ 2 - (⌊x / n⌋₊ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x / n) - (⌊x / n⌋₊ : ℝ))]
  rw [abs_of_nonpos (by linarith : (⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2 ≤ 0)]
  calc
    -((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2) =
        (x / n) ^ 2 - (⌊x / n⌋₊ : ℝ) ^ 2 := by ring
    _ =
        (x / n - (⌊x / n⌋₊ : ℝ)) * (x / n + (⌊x / n⌋₊ : ℝ)) := by ring
    _ ≤ 1 * (x / n + (⌊x / n⌋₊ : ℝ)) :=
      mul_le_mul_of_nonneg_right hgap.2 hsum.1
    _ ≤ 2 * (x / n) := by simpa using hsum.2
    _ = 2 * x / n := by ring

private lemma reciprocal_finite_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) ≤ 1 + Real.log N := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n hn
    simp [one_div]
  rw [hsum]
  have hh := harmonic_floor_le_one_add_log (N : ℝ) (by exact_mod_cast hN)
  simpa using hh

private lemma mobius_floor_square_error {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N,
        (μ n : ℝ) * ((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2))‖ ≤
      2 * x * (1 + Real.log N) := by
  calc
    ‖∑ n ∈ Finset.Icc 1 N,
        (μ n : ℝ) * ((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2)‖ ≤
        ∑ n ∈ Finset.Icc 1 N,
          ‖(μ n : ℝ) * ((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 * x / n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have herr := nat_floor_square_error hx n hnpos
      rw [norm_mul, Real.norm_eq_abs]
      calc
        |(μ n : ℝ)| * |(⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2| ≤
            1 * (2 * x / n) := by
          exact mul_le_mul hμ herr (abs_nonneg _) (by positivity)
        _ = 2 * x / n := by ring
    _ = 2 * x * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * x * (1 + Real.log N) := by
      apply mul_le_mul_of_nonneg_left (reciprocal_finite_sum_le N hN)
      positivity

private lemma mobius_floor_linear_error {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N,
        ((μ n : ℝ) / n) * ((⌊x / n⌋₊ : ℝ) - x / n))‖ ≤
      1 + Real.log N := by
  calc
    ‖∑ n ∈ Finset.Icc 1 N,
        ((μ n : ℝ) / n) * ((⌊x / n⌋₊ : ℝ) - x / n)‖ ≤
        ∑ n ∈ Finset.Icc 1 N,
          ‖((μ n : ℝ) / n) * ((⌊x / n⌋₊ : ℝ) - x / n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have herr := nat_floor_linear_error hx n hnpos
      simp only [norm_mul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
      rw [div_eq_mul_inv]
      calc
        |(μ n : ℝ)| * (n : ℝ)⁻¹ * |(⌊x / n⌋₊ : ℝ) - x / n| ≤
            1 * (n : ℝ)⁻¹ * |(⌊x / n⌋₊ : ℝ) - x / n| := by
          gcongr
        _ ≤ 1 * (n : ℝ)⁻¹ * 1 := by gcongr
        _ = 1 / n := by ring
    _ ≤ 1 + Real.log N := reciprocal_finite_sum_le N hN

/-- (Apostol Ch.3, Ex. 4(a))
If $x \ge 2$ then
\[ \sum_{n\le x}\mu(n)\left[\frac{x}{n}\right]^2 = \frac{x^2}{\zeta(2)} + O(x\log x). \] -/
theorem statement_a :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * (⌊x / n⌋₊ : ℝ) ^ 2)
        - x ^ 2 / (riemannZeta 2).re)
      =O[atTop] (fun x : ℝ => x * Real.log x) := by
  apply IsBigO.of_bound 10
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hNlow : 2 ≤ N := by
    apply Nat.le_floor
    exact_mod_cast hx
  have hNpos : 0 < N := by omega
  have hNreal : (N : ℝ) ≤ x := by
    dsimp [N]
    exact Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one x
  have hxhalf : x / 2 ≤ N := by
    have hNN : (N : ℝ) + 1 ≤ 2 * N := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
    linarith
  have hratio : x / N ≤ 2 := (div_le_iff₀ (by exact_mod_cast hNpos)).2 (by linarith)
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N)) hNreal
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := by
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hrecip := reciprocal_finite_sum_le N (by omega)
  have hrecipx : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) ≤ 1 + Real.log x := by linarith
  let C : ℝ := 1 / (riemannZeta (2 : ℂ)).re
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (⌊x / n⌋₊ : ℝ) ^ 2
  let M : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N,
      (μ n : ℝ) * ((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2)
  have hmodel : S - x ^ 2 * C = E + x ^ 2 * (M - C) := by
    have hV : (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (x / n) ^ 2) = x ^ 2 * M := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
      field_simp [hnpos]
    have hdiff : S - (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (x / n) ^ 2) = E := by
      dsimp [S, E]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    calc
      S - x ^ 2 * C =
          (S - (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (x / n) ^ 2)) +
            ((∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (x / n) ^ 2) - x ^ 2 * C) := by ring
      _ = E + x ^ 2 * (M - C) := by rw [hdiff, hV]; ring
  have hE : ‖E‖ ≤ 2 * x * (1 + Real.log x) := by
    dsimp [E]
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          (μ n : ℝ) * ((⌊x / n⌋₊ : ℝ) ^ 2 - (x / n) ^ 2)‖ ≤ 2 * x * (1 + Real.log N) :=
        mobius_floor_square_error hx0 N (by omega)
      _ ≤ 2 * x * (1 + Real.log x) := by gcongr
  have htail := mobius_square_cutoff_error N hNpos
  have htailM : ‖M - C‖ ≤ 1 / N := by simpa [M, C] using htail
  have htail' : ‖x ^ 2 * (M - C)‖ ≤ x ^ 2 / N := by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg x)]
    calc
      x ^ 2 * ‖M - C‖ ≤ x ^ 2 * (1 / N) :=
          mul_le_mul_of_nonneg_left htailM (sq_nonneg x)
      _ = x ^ 2 / N := by ring
  have hbound : ‖S - x ^ 2 * C‖ ≤ 10 * (x * Real.log x) := by
    rw [hmodel]
    calc
      ‖E + x ^ 2 * (M - C)‖ ≤ ‖E‖ + ‖x ^ 2 * (M - C)‖ := norm_add_le _ _
      _ ≤ 2 * x * (1 + Real.log x) + x ^ 2 / N := add_le_add hE htail'
      _ ≤ 10 * (x * Real.log x) := by
        have hratio' : x ^ 2 / N ≤ 2 * x := by
          rw [div_le_iff₀ (by exact_mod_cast hNpos)]
          nlinarith
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hlogx)]
  have htarget : 0 ≤ x * Real.log x := mul_nonneg hx0 (le_trans (by norm_num) hlogx)
  have hS : S - x ^ 2 * C =
      (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (⌊x / n⌋₊ : ℝ) ^ 2) -
        x ^ 2 / (riemannZeta (2 : ℂ)).re := by
    dsimp [S, C]
    ring
  rw [← hS, Real.norm_of_nonneg htarget]
  exact hbound

/-- (Apostol Ch.3, Ex. 4(b))
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{\mu(n)}{n}\left[\frac{x}{n}\right] = \frac{x}{\zeta(2)} + O(\log x). \] -/
theorem statement_b :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℝ) / n) * (⌊x / n⌋₊ : ℝ))
        - x / (riemannZeta 2).re)
      =O[atTop] (fun x : ℝ => Real.log x) := by
  apply IsBigO.of_bound 7
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hNlow : 2 ≤ N := by
    apply Nat.le_floor
    exact_mod_cast hx
  have hNpos : 0 < N := by omega
  have hNreal : (N : ℝ) ≤ x := by
    dsimp [N]
    exact Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one x
  have hxhalf : x / 2 ≤ N := by
    have hNN : (N : ℝ) + 1 ≤ 2 * N := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
    linarith
  have hratio : x / N ≤ 2 := (div_le_iff₀ (by exact_mod_cast hNpos)).2 (by linarith)
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N)) hNreal
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := by
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log x := Real.log_le_log (by norm_num) hx
  let C : ℝ := 1 / (riemannZeta (2 : ℂ)).re
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (⌊x / n⌋₊ : ℝ)
  let M : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N,
      ((μ n : ℝ) / n) * ((⌊x / n⌋₊ : ℝ) - x / n)
  have hmodel : S - x * C = E + x * (M - C) := by
    have hV : (∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (x / n)) = x * M := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
      field_simp [hnpos]
    have hdiff : S - (∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (x / n)) = E := by
      dsimp [S, E]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    calc
      S - x * C =
          (S - (∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (x / n))) +
            ((∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (x / n)) - x * C) := by ring
      _ = E + x * (M - C) := by rw [hdiff, hV]; ring
  have hE : ‖E‖ ≤ 1 + Real.log x := by
    dsimp [E]
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          ((μ n : ℝ) / n) * ((⌊x / n⌋₊ : ℝ) - x / n)‖ ≤ 1 + Real.log N :=
        mobius_floor_linear_error hx0 N (by omega)
      _ ≤ 1 + Real.log x := by gcongr
  have htail := mobius_square_cutoff_error N hNpos
  have htailM : ‖M - C‖ ≤ 1 / N := by simpa [M, C] using htail
  have htail' : ‖x * (M - C)‖ ≤ 2 := by
    rw [norm_mul, Real.norm_of_nonneg hx0]
    calc
      x * ‖M - C‖ ≤ x * (1 / N) := mul_le_mul_of_nonneg_left htailM hx0
      _ ≤ 2 := by simpa [div_eq_mul_inv] using hratio
  have hbound : ‖S - x * C‖ ≤ 7 * Real.log x := by
    rw [hmodel]
    calc
      ‖E + x * (M - C)‖ ≤ ‖E‖ + ‖x * (M - C)‖ := norm_add_le _ _
      _ ≤ (1 + Real.log x) + 2 := add_le_add hE htail'
      _ ≤ 7 * Real.log x := by nlinarith [hlogx]
  have htarget : 0 ≤ Real.log x := le_trans (by norm_num) hlogx
  have hS : S - x * C =
      (∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / n) * (⌊x / n⌋₊ : ℝ)) -
        x / (riemannZeta (2 : ℂ)).re := by
    dsimp [S, C]
    ring
  rw [← hS, Real.norm_of_nonneg htarget]
  exact hbound

end Apostol_Ch3_Ex4
