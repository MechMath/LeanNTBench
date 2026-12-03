/- @problem
id:          NT-0012
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex4.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/21
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.4 -/
namespace Apostol_Ch11_Ex4

/-- Exercise 4. Let `F(s) = ∑ f(n) n^{-s}` where `f` is completely multiplicative
and the series converges absolutely for `σ > σ_a`. Then for `σ > σ_a`,
`F'(s)/F(s) = -∑ f(n) lamC(n) n^{-s}`.

`f` completely multiplicative is `f 1 = 1` together with `f(mn) = f(m) f(n)` for
all `m, n`. Absolute convergence for `σ > σ_a` is
`LSeries.abscissaOfAbsConv (fun n => f n) < (s.re : EReal)`.

In LaTeX: for completely multiplicative `f` and `\sigma>\sigma_a`,
`\dfrac{F'(s)}{F(s)}=-\sum_{n=1}^{\infty}\dfrac{f(n)\Lambda(n)}{n^{s}}`.

(Apostol Ch.11, Ex. 4) -/
theorem statement (f : ArithmeticFunction ℂ)
    (hf1 : f 1 = 1) (hcm : ∀ m n, f (m * n) = f m * f n)
    {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv (fun n => f n) < (s.re : EReal)) :
    deriv (LSeries (fun n => f n)) s / LSeries (fun n => f n) s
      = -LSeries (fun n => f n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  let lamC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩
  let q : ArithmeticFunction ℂ := f.pmul lamC
  let muC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.moebius n : ℂ), by simp⟩
  let g : ArithmeticFunction ℂ := f.pmul muC
  let logC : ArithmeticFunction ℂ := ⟨fun n : ℕ => (Real.log (n : ℝ) : ℂ), by simp⟩
  have hlog : LSeries.logMul (fun n : ℕ => f n) =
      fun n : ℕ => (Real.log (n : ℝ) : ℂ) * f n := by
    funext n
    simp [LSeries.logMul]
  have hprod : f * q = f.pmul logC := by
    ext n
    rw [ArithmeticFunction.mul_apply, ← Nat.map_div_left_divisors, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    simp only [q, ArithmeticFunction.pmul, lamC]
    change (∑ d ∈ n.divisors, f (n / d) * (f d * (ArithmeticFunction.vonMangoldt d : ℂ)))
      = f n * (Real.log (n : ℝ) : ℂ)
    have hΛsum : (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ))
        = (Real.log (n : ℝ) : ℂ) := by
      exact_mod_cast (ArithmeticFunction.vonMangoldt_sum (n := n))
    calc
      (∑ d ∈ n.divisors, f (n / d) * (f d * (ArithmeticFunction.vonMangoldt d : ℂ)))
          = ∑ d ∈ n.divisors, f n * (ArithmeticFunction.vonMangoldt d : ℂ) := by
              apply Finset.sum_congr rfl
              intro d hd
              have hn : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
              calc
                f (n / d) * (f d * (ArithmeticFunction.vonMangoldt d : ℂ))
                    = f (n / d) * f d * (ArithmeticFunction.vonMangoldt d : ℂ) := by ring
                _ = f ((n / d) * d) * (ArithmeticFunction.vonMangoldt d : ℂ) := by rw [hcm]
                _ = f n * (ArithmeticFunction.vonMangoldt d : ℂ) := by rw [hn]
      _ = f n * (∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ)) := by
            rw [← Finset.mul_sum]
      _ = f n * (Real.log (n : ℝ) : ℂ) := by rw [hΛsum]
  have hmuCconv : f * g = (1 : ArithmeticFunction ℂ) := by
    ext n
    rw [ArithmeticFunction.mul_apply, ← Nat.map_div_left_divisors, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    simp only [g, ArithmeticFunction.pmul, muC]
    change (∑ d ∈ n.divisors, f (n / d) * (f d * (ArithmeticFunction.moebius d : ℂ)))
      = (if n = 1 then 1 else 0)
    by_cases hn : n = 1
    · subst n
      simp [hf1]
    · have hsum : (∑ d ∈ n.divisors, muC d) = 0 := by
        have hz : ((↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
            (↑ArithmeticFunction.moebius : ArithmeticFunction ℂ)) n =
            (1 : ArithmeticFunction ℂ) n := congrArg (fun u : ArithmeticFunction ℂ => u n)
          (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ))
        rw [ArithmeticFunction.coe_zeta_mul_apply] at hz
        simpa [hn, muC] using hz
      calc
        (∑ d ∈ n.divisors, f (n / d) * (f d * (ArithmeticFunction.moebius d : ℂ)))
            = ∑ d ∈ n.divisors, f n * (ArithmeticFunction.moebius d : ℂ) := by
                apply Finset.sum_congr rfl
                intro d hd
                have hn' : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
                calc
                  f (n / d) * (f d * (ArithmeticFunction.moebius d : ℂ))
                      = f (n / d) * f d * (ArithmeticFunction.moebius d : ℂ) := by ring
                  _ = f ((n / d) * d) * (ArithmeticFunction.moebius d : ℂ) := by rw [hcm]
                  _ = f n * (ArithmeticFunction.moebius d : ℂ) := by rw [hn']
        _ = f n * (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) := by
              rw [← Finset.mul_sum]
        _ = 0 := by simpa [muC] using congrArg (fun x : ℂ => f n * x) hsum
        _ = (if n = 1 then 1 else 0) := by simp [hn]
  have hfs : LSeriesSummable (fun n => f n) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  have hlogsum : LSeriesSummable (LSeries.logMul (fun n => f n)) s :=
    LSeriesSummable_logMul_of_lt_re hs
  have hqs : LSeriesSummable (fun n => q n) s := by
    refine (summable_norm_iff.mpr hlogsum).of_norm_bounded_eventually ?_
    filter_upwards [] with n
    by_cases hne : n = 0
    · simp [hne]
    · rw [LSeries.term_of_ne_zero hne, LSeries.term_of_ne_zero hne]
      simp only [q, ArithmeticFunction.pmul, lamC]
      have hlamC : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hlamCle : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      have hlognonneg : 0 ≤ Real.log n := Real.log_nonneg (by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne))
      have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ‖(Real.log n : ℂ)‖ := by
        calc
          ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlamC]
          _ ≤ Real.log n := hlamCle
          _ = ‖(Real.log n : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognonneg]
      calc
        ‖f n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s‖
            = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖f n / (n : ℂ) ^ s‖ := by
                rw [mul_comm (f n) (ArithmeticFunction.vonMangoldt n : ℂ), mul_div_assoc, norm_mul]
        _ ≤ ‖(Real.log n : ℂ)‖ * ‖f n / (n : ℂ) ^ s‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖(Real.log (n : ℝ) : ℂ) * (f n / (n : ℂ) ^ s)‖ := by rw [norm_mul]
        _ = ‖LSeries.logMul (fun n => f n) n / (n : ℂ) ^ s‖ := by
                rw [← mul_div_assoc, ← congrFun hlog n]
  have hgs : LSeriesSummable (fun n => g n) s := by
    refine (summable_norm_iff.mpr hfs).of_norm_bounded_eventually ?_
    filter_upwards [] with n
    by_cases hne : n = 0
    · simp [hne]
    · rw [LSeries.term_of_ne_zero hne, LSeries.term_of_ne_zero hne]
      simp only [g, ArithmeticFunction.pmul, muC]
      have hmuCbound : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      calc
        ‖f n * (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s‖
            = ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖f n / (n : ℂ) ^ s‖ := by
                rw [mul_comm (f n) (ArithmeticFunction.moebius n : ℂ), mul_div_assoc, norm_mul]
        _ ≤ ‖f n / (n : ℂ) ^ s‖ := by nlinarith [norm_nonneg (f n / (n : ℂ) ^ s)]
  have hFne : LSeries (fun n => f n) s ≠ 0 := by
    have hmul := ArithmeticFunction.LSeries_mul' hfs hgs
    rw [hmuCconv, ArithmeticFunction.one_eq_delta, LSeries_delta] at hmul
    intro hzero
    rw [hzero] at hmul
    simp at hmul
  have hidentity : LSeries (LSeries.logMul (fun n => f n)) s
      = LSeries (fun n => f n) s * LSeries (fun n => q n) s := by
    apply (LSeries_congr ?_ s).trans (ArithmeticFunction.LSeries_mul' hfs hqs)
    intro n hn
    rw [hprod]
    simp [LSeries.logMul, ArithmeticFunction.pmul, logC, Complex.natCast_log, mul_comm]
  calc
    deriv (LSeries (fun n => f n)) s / LSeries (fun n => f n) s
        = (-LSeries (LSeries.logMul (fun n => f n)) s) / LSeries (fun n => f n) s := by
            rw [LSeries_deriv hs]
    _ = -LSeries (fun n => q n) s := by
          rw [hidentity]
          field_simp
    _ = -LSeries (fun n => f n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
          apply congrArg Neg.neg
          exact LSeries_congr (by intro n hn; simp [q, lamC, ArithmeticFunction.pmul]) s

end Apostol_Ch11_Ex4
