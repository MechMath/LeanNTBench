/- @problem
id:          NT-0011
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex3.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/20
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology MeasureTheory

/-! ### Exercise 11.3 -/
namespace Apostol_Ch11_Ex3

/-- Exercise 3.
* (a) The series `∑ n^{-1-it}` has bounded partial sums if `t ≠ 0`. (When `t = 0`
  the partial sums are unbounded — the harmonic series — which is the negation of
  boundedness; we record the substantive `t ≠ 0` claim.)
* (b) The series `∑ n^{-1-it}` diverges for all real `t`; i.e. the Dirichlet
  series for `ζ(s)` diverges everywhere on the line `σ = 1`.

Here `∑ n^{-1-it}` is the Dirichlet series with all coefficients `1` evaluated at
`s = 1 + it`; "diverges" is failure of summability of the terms
`n ↦ n^{-(1+it)}`.

In LaTeX:
(a) `t\neq 0 \implies \exists M,\ \forall N,\ \bigl|\sum_{n=1}^{N} n^{-1-it}\bigr|\le M`;
(b) `\forall t,\ \sum n^{-1-it}` diverges.

(Apostol Ch.11, Ex. 3) -/
theorem statement_a {t : ℝ} (ht : t ≠ 0) :
    ∃ M : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + t * Complex.I))‖ ≤ M := by
  classical
  let s : ℂ := 1 + t * Complex.I
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  have hsne : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hexpne : -s ≠ 0 := neg_ne_zero.mpr hsne
  have hden : 1 - s ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    exact ht (by simpa [s] using him)
  let M : ℝ := 3 + ‖s‖ * (2 / ‖1 - s‖ + 1)
  refine ⟨M, ?_⟩
  intro N
  by_cases hN : N < 1
  · have hsum : Finset.Icc 1 N = ∅ := Finset.Icc_eq_empty_of_lt hN
    simp [hsum]
    dsimp [M]
    positivity
  · have hN' : 1 ≤ N := le_of_not_gt hN
    have hderiv (x : ℝ) (hx : x ∈ Set.Icc 1 (N : ℝ)) :
        DifferentiableAt ℝ f x := by
      apply differentiableAt_id.ofReal_cpow_const
      · have : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        exact this.ne'
      · exact hexpne
    have hint (x : ℝ) (hx : x ∈ Set.Icc 1 (N : ℝ)) :
        deriv f x = (-s) * (x : ℂ) ^ (-s - 1) := by
      apply Complex.deriv_ofReal_cpow_const
      · have : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        exact this.ne'
      · exact hexpne
    have hcont : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1))
        (Set.Icc 1 (N : ℝ)) := by
      apply ContinuousOn.mul continuousOn_const
      refine continuousOn_of_forall_continuousAt fun x hx => ?_
      exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
        (Or.inr (by have : 0 < x := lt_of_lt_of_le zero_lt_one hx.1; exact this.ne')))
    have hintg : IntegrableOn (deriv f) (Set.Icc 1 (N : ℝ)) := by
      apply (hcont.integrableOn_Icc).congr_fun
      · intro x hx
        exact (hint x hx).symm
      · exact measurableSet_Icc
    have habel : (∑ n ∈ Finset.Ioc 1 N, f n) =
        f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 2 -
          ∫ x in Set.Ioc (1 : ℝ) N,
            deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ) := by
      simpa [f] using
        (sum_mul_eq_sub_sub_integral_mul (fun _ : ℕ => (1 : ℂ))
          (show 0 ≤ (1 : ℝ) by norm_num) (by exact_mod_cast hN') hderiv hintg)
    have habel' : (∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-s)) =
        f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 2 -
          ∫ x in Set.Ioc (1 : ℝ) N,
            deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ) := by
      simpa [f] using habel
    have hsplit : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) =
        f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 1 -
          ∫ x in Set.Ioc (1 : ℝ) N,
            deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ) := by
      rw [Finset.Icc_eq_cons_Ioc hN']
      simp only [Finset.sum_cons]
      rw [habel']
      simp [f]
      ring
    let ρ : ℝ → ℝ := fun x => (⌊x⌋₊ : ℝ) + 1 - x
    have hdecomp (x : ℝ) :
        deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ) =
          deriv f x * (x : ℂ) + deriv f x * (ρ x : ℂ) := by
      rw [← mul_add]
      congr 1
      simp [ρ]
    have h1cont : ContinuousOn
        (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1) * (x : ℂ))
        (Set.Icc 1 (N : ℝ)) := by
      exact hcont.mul Complex.continuous_ofReal.continuousOn
    have h1int : IntegrableOn (fun x : ℝ => deriv f x * (x : ℂ))
        (Set.Icc 1 (N : ℝ)) := by
      apply h1cont.integrableOn_Icc.congr_fun
      · intro x hx
        change (-s) * (x : ℂ) ^ (-s - 1) * (x : ℂ) = deriv f x * (x : ℂ)
        rw [← hint x hx]
      · exact measurableSet_Icc
    have hwhole0 := integrableOn_mul_sum_Icc (c := fun _ : ℕ => (1 : ℂ))
      (m := 0) (show 0 ≤ (1 : ℝ) by norm_num) hintg
    have hwhole : IntegrableOn
        (fun x : ℝ => deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ))
        (Set.Icc 1 (N : ℝ)) := by
      simpa using hwhole0
    have h2int : IntegrableOn (fun x : ℝ => deriv f x * (ρ x : ℂ))
        (Set.Icc 1 (N : ℝ)) := by
      apply (hwhole.sub h1int).congr_fun
      · intro x hx
        change deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ) - deriv f x * (x : ℂ) =
          deriv f x * (ρ x : ℂ)
        rw [hdecomp x]
        ring
      · exact measurableSet_Icc
    have hsub : Set.Ioc (1 : ℝ) N ⊆ Set.Icc 1 (N : ℝ) := Set.Ioc_subset_Icc_self
    have hsplitInt :
        (∫ x in Set.Ioc (1 : ℝ) N,
          deriv f x * ((⌊x⌋₊ + 1 : ℕ) : ℂ)) =
          (∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (x : ℂ)) +
          (∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (ρ x : ℂ)) := by
      calc
        _ = ∫ x in Set.Ioc (1 : ℝ) N,
              (deriv f x * (x : ℂ) + deriv f x * (ρ x : ℂ)) := by
                apply setIntegral_congr_ae measurableSet_Ioc
                filter_upwards [] with x hx
                exact hdecomp x
        _ = _ := integral_add (h1int.mono_set hsub) (h2int.mono_set hsub)
    have hmain : (∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (x : ℂ)) =
        -s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN')]
      calc
        (∫ x in (1 : ℝ)..N, deriv f x * (x : ℂ)) =
            ∫ x in (1 : ℝ)..N, (-s) * (x : ℂ) ^ (-s) := by
              apply intervalIntegral.integral_congr
              intro x hx
              rw [Set.uIcc_of_le (by exact_mod_cast hN')] at hx
              have hx' : x ∈ Set.Icc 1 (N : ℝ) := hx
              change deriv f x * (x : ℂ) = (-s) * (x : ℂ) ^ (-s)
              rw [hint x hx']
              have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hx'.1])
              calc
                (-s) * (x : ℂ) ^ (-s - 1) * (x : ℂ) =
                    (-s) * ((x : ℂ) ^ (-s - 1) * (x : ℂ)) := by ring
                _ = (-s) * ((x : ℂ) ^ (-s - 1) * (x : ℂ) ^ (1 : ℂ)) :=
                    congrArg (fun z : ℂ => (-s) * ((x : ℂ) ^ (-s - 1) * z))
                      (Complex.cpow_one (x : ℂ)).symm
                _ = (-s) * (x : ℂ) ^ ((-s - 1) + 1) := by
                      rw [← Complex.cpow_add _ _ hxne]
                      
                _ = (-s) * (x : ℂ) ^ (-s) := by
                      rw [show (-s - 1) + 1 = -s by ring]
        _ = -s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
              calc
                (∫ x in (1 : ℝ)..(N : ℝ), (-s) * (x : ℂ) ^ (-s)) =
                    (-s) * ∫ x in (1 : ℝ)..(N : ℝ), (x : ℂ) ^ (-s) := by
                  exact intervalIntegral.integral_const_mul (-s) (fun x : ℝ => (x : ℂ) ^ (-s))
                _ = (-s) * (((N : ℂ) ^ ((-s) + 1) - 1) / ((-s) + 1)) := by
                  rw [integral_cpow (r := -s)]
                  · simp
                  · right
                    constructor
                    · intro heq
                      apply hden
                      linear_combination heq
                    · rw [Set.uIcc_of_le (by exact_mod_cast hN')]
                      simp
                _ = -s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
                  congr 1
                  ring_nf
    have hmainnorm : ‖-s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s))‖ ≤
        ‖s‖ * (2 / ‖1 - s‖) := by
      have hpow : ‖(N : ℂ) ^ (1 - s)‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
          (by exact_mod_cast hN' : 0 < (N : ℝ))]
        simp [s]
      have hnum : ‖(N : ℂ) ^ (1 - s) - 1‖ ≤ 2 := by
        calc
          _ ≤ ‖(N : ℂ) ^ (1 - s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hpow]; norm_num
      rw [norm_mul, norm_neg, norm_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnum (norm_nonneg (1 - s))) (norm_nonneg s)
    have hfnorm : ‖f (N : ℝ)‖ = 1 / (N : ℝ) := by
      dsimp [f]
      change ‖((N : ℝ) : ℂ) ^ (-s)‖ = _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hN' : 0 < (N : ℝ))]
      simp [s, Real.rpow_neg_one]
    have hboundary : ‖f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 1‖ ≤ 3 := by
      calc
        _ ≤ ‖f (N : ℝ) * ((N + 1 : ℕ) : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖f (N : ℝ)‖ * ‖((N + 1 : ℕ) : ℂ)‖ + 1 := by rw [norm_mul]; norm_num
        _ = (1 / (N : ℝ)) * ((N : ℝ) + 1) + 1 := by
          rw [hfnorm]
          rw [← Complex.ofReal_natCast, Complex.norm_of_nonneg]
          · norm_num
          · positivity
        _ ≤ 3 := by
          have hNp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hN')
          have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN'
          rw [one_div]
          have : (N : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hNp).2 hNreal
          have hid : (N : ℝ)⁻¹ * ((N : ℝ) + 1) = 1 + (N : ℝ)⁻¹ := by
            field_simp
          rw [hid]
          linarith
    have hpowint : IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℝ)) volume 1 N := by
      apply intervalIntegral.intervalIntegrable_rpow
      right
      rw [Set.uIcc_of_le (by exact_mod_cast hN')]
      simp
    have hgint : IntervalIntegrable (fun x : ℝ => ‖s‖ * x ^ (-2 : ℝ)) volume 1 N := by
      exact hpowint.const_mul ‖s‖
    have hρbound (x : ℝ) (hx : x ∈ Set.Ioc 1 (N : ℝ)) : 0 ≤ ρ x ∧ ρ x ≤ 1 := by
      have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (le_trans (by norm_num) hx.1.le)
      have hxf : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp [ρ]
      constructor <;> linarith
    have hpoint (x : ℝ) (hx : x ∈ Set.Ioc 1 (N : ℝ)) :
        ‖deriv f x * (ρ x : ℂ)‖ ≤ ‖s‖ * x ^ (-2 : ℝ) := by
      have hxicc : x ∈ Set.Icc 1 (N : ℝ) := ⟨hx.1.le, hx.2⟩
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxicc.1
      have hrho := hρbound x hx
      have hexp : (-s - 1).re = -2 := by norm_num [s]
      rw [hint x hxicc, norm_mul, norm_mul, norm_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hexp,
        Complex.norm_of_nonneg hrho.1]
      calc
        ‖s‖ * x ^ (-2 : ℝ) * ρ x ≤ ‖s‖ * x ^ (-2 : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hrho.2 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hxpos) _))
        _ = ‖s‖ * x ^ (-2 : ℝ) := by ring
    have havoid : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hN')]
      simp
    have hpintval : (∫ x in (1 : ℝ)..N, x ^ (-2 : ℝ)) = 1 - 1 / (N : ℝ) := by
      rw [integral_rpow (r := -2) (Or.inr ⟨by norm_num, havoid⟩)]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num]
      simp only [Real.rpow_neg_one]
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp
      ring
    have hremnorm : ‖∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (ρ x : ℂ)‖ ≤ ‖s‖ := by
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN')]
      have hlocal : ∀ᵐ x ∂volume, x ∈ Set.Ioc 1 (N : ℝ) →
          ‖deriv f x * (ρ x : ℂ)‖ ≤ ‖s‖ * x ^ (-2 : ℝ) :=
        Eventually.of_forall fun x hx => hpoint x hx
      calc
        ‖∫ x in (1 : ℝ)..N, deriv f x * (ρ x : ℂ)‖ ≤
            ∫ x in (1 : ℝ)..N, ‖s‖ * x ^ (-2 : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le (by exact_mod_cast hN') hlocal hgint
        _ = ‖s‖ * (1 - 1 / (N : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, hpintval]
        _ ≤ ‖s‖ := by
          have hNp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hN')
          have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN'
          have hInv : (N : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hNp).2 hNreal
          have hfactor : 1 - 1 / (N : ℝ) ≤ 1 := by
            rw [one_div]
            linarith [inv_nonneg.mpr (le_of_lt hNp)]
          simpa using mul_le_mul_of_nonneg_left hfactor (norm_nonneg s)
    calc
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ =
          ‖(f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 1) -
          (((-s) * (((N : ℂ) ^ (1 - s) - 1) / (1 - s))) +
              ∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (ρ x : ℂ))‖ := by
            rw [hsplit, hsplitInt, hmain]
      _ ≤ ‖f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 1‖ +
            ‖((-s) * (((N : ℂ) ^ (1 - s) - 1) / (1 - s))) +
              ∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (ρ x : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖f (N : ℝ) * ((N + 1 : ℕ) : ℂ) - 1‖ +
            (‖(-s) * (((N : ℂ) ^ (1 - s) - 1) / (1 - s))‖ +
              ‖∫ x in Set.Ioc (1 : ℝ) N, deriv f x * (ρ x : ℂ)‖) := by
            gcongr
            exact norm_add_le _ _
      _ ≤ 3 + ‖s‖ * (2 / ‖1 - s‖ + 1) := by
            nlinarith [hboundary, hmainnorm, hremnorm]
      _ = M := rfl

theorem statement_b (t : ℝ) :
    ¬ Summable
        (fun n : ℕ => LSeries.term (fun _ => (1 : ℂ)) (1 + t * Complex.I) n) := by
  intro h
  have hnorm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (1 + t * Complex.I) n‖) := h.norm
  have hnorm' : Summable (fun n : ℕ => if n = 0 then 0 else (1 : ℝ) / n) := by
    apply hnorm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  have hEq : (fun n : ℕ => if n = 0 then 0 else (1 : ℝ) / n) =
      fun n : ℕ => (1 : ℝ) / n := by
    funext n
    by_cases hn : n = 0 <;> simp [hn]
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / n) := by
    rw [← hEq]
    exact hnorm'
  exact Real.not_summable_one_div_natCast hsum

end Apostol_Ch11_Ex3
