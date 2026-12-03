/- @problem
id:          NT-0006
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex1.lean
status:      in-review
targets:     statement, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/15
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.1 -/
namespace Apostol_Ch11_Ex1

open scoped BigOperators
open Asymptotics MeasureTheory

private theorem integral_of_bounded (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) * (x:ℂ)^(-s-1) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖f k‖) =O[atTop]
      fun n => (n:ℝ)^(1:ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    simp only [Real.rpow_one, one_mul, Real.norm_natCast,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i hi => norm_nonneg _))]
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := Finset.sum_le_sum (fun k hk => hf k)
      _ = n := by simp
  have hi := LSeries_eq_mul_integral' f (by norm_num : (0:ℝ) ≤ 1) hs hO
  simpa only [neg_add_rev, sub_eq_add_neg, add_comm, integral_Ici_eq_integral_Ioi] using hi

private theorem zeta_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ x in Set.Ici (1:ℝ), (⌊x⌋₊:ℂ) * (x:ℂ)^(-s-1) := by
  have h := integral_of_bounded (fun _ => (1:ℂ)) (by intro n; norm_num) hs
  have hz : LSeries (fun _ : ℕ => (1:ℂ)) s = riemannZeta s := LSeries_one_eq_riemannZeta hs
  rw [hz] at h
  simpa using h
private theorem moebius_integral {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n:ℂ)) * (x:ℂ)^(-s-1) := by
  have h := integral_of_bounded (fun n => (ArithmeticFunction.moebius n:ℂ)) (by
    intro n
    change ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one) hs
  have hm := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hm
  have he : LSeries (fun n => (ArithmeticFunction.moebius n:ℂ)) s = (riemannZeta s)⁻¹ := by
    apply (mul_left_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs))
    simpa only [mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs)] using hm
  rw [he] at h
  exact h
private theorem mangoldt_integral {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)) * (x:ℂ)^(-s-1) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n => (n:ℝ)^(1:ℝ) := by
    apply IsBigO.of_bound (Real.log 4 + 4)
    filter_upwards [] with n
    simp only [Real.rpow_one, Real.norm_natCast,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i hi => ArithmeticFunction.vonMangoldt_nonneg))]
    have hc := Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (by positivity)
    have heq : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    simpa only [Chebyshev.psi, Nat.floor_natCast, heq] using hc
  have hi := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
    (by norm_num : (0:ℝ) ≤ 1) hs hO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have he : LSeries (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) s =
      -deriv riemannZeta s / riemannZeta s := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [he] at hi
  simpa only [neg_add_rev, sub_eq_add_neg, add_comm, integral_Ici_eq_integral_Ioi] using hi
private theorem primes_integral {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, (p:ℂ)^(-s)) = s * ∫ x in Set.Ici (1:ℝ),
      (Nat.primeCounting ⌊x⌋₊:ℂ) * (x:ℂ)^(-s-1) := by
  classical
  let f : ℕ → ℂ := fun n => if n.Prime then 1 else 0
  have hi := integral_of_bounded f (by intro n; dsimp [f]; split <;> norm_num) hs
  have hc (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k = (Nat.primeCounting n:ℂ) := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1,h2⟩,hk⟩; exact ⟨by omega,hk⟩
    · rintro ⟨h1,hk⟩; exact ⟨⟨hk.one_lt.le,by omega⟩,hk⟩
  simp_rw [hc] at hi
  rw [← hi, LSeries]
  have ht := tsum_subtype (s := {n : ℕ | n.Prime}) (f := fun n : ℕ => (n:ℂ)^(-s))
  change (∑' p : Nat.Primes, (p:ℂ)^(-s)) = _ at ht
  rw [ht]
  apply tsum_congr
  intro n
  by_cases hn : n.Prime
  · simp only [LSeries.term_of_ne_zero hn.ne_zero, f, if_pos hn]
    simp [Complex.cpow_neg, Set.indicator, hn]
  · simp [Set.indicator, LSeries.term_def, f, hn]
private theorem character_integral {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x:ℂ)^(-s-1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact integral_of_bounded (fun n => χ n) (fun n => χ.norm_le_one _) hs
private theorem char_sum_bound {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ i ∈ Finset.range n, χ i‖ ≤ k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hzero : ∑ i ∈ Finset.range k, χ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have he := (ZMod.finEquiv k).toEquiv.sum_comp χ
    have heq (i : Fin k) : (ZMod.finEquiv k) i = (i.val : ZMod k) := by
      cases k with
      | zero => exact (hk.false).elim
      | succ k => exact (ZMod.natCast_zmod_val (n:=k+1) i).symm
    have he' : ∑ i : Fin k, χ ((ZMod.finEquiv k) i) = 0 := he.trans (χ.sum_eq_zero_of_ne_one hχ)
    simpa only [heq] using he'
  have hperiod (m : ℕ) : ∑ i ∈ Finset.range (m+k), χ i = ∑ i ∈ Finset.range m, χ i := by
    rw [Nat.add_comm m k, Finset.sum_range_add, hzero, zero_add]
    simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnk : n < k
    · calc
        _ ≤ ∑ i ∈ Finset.range n, ‖χ (i:ZMod k)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun i hi => χ.norm_le_one _)
        _ = n := by simp
        _ ≤ k := by exact_mod_cast hnk.le
    · have hkn : k ≤ n := by omega
      have he : n-k+k=n := Nat.sub_add_cancel hkn
      rw [← he, hperiod]
      exact ih (n-k) (by omega)
private theorem char_Icc_bound {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ i ∈ Finset.Icc 1 n, χ i‖ ≤ 2*k := by
  have heq : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [heq, Finset.sum_Ico_eq_sub _ (by omega)]
  calc
    _ ≤ ‖∑ i ∈ Finset.range (n+1), χ (i:ZMod k)‖ + ‖∑ i ∈ Finset.range 1, χ (i:ZMod k)‖ := norm_sub_le _ _
    _ ≤ k + k := add_le_add (char_sum_bound χ hχ _) (char_sum_bound χ hχ _)
    _ = _ := by ring
private theorem integral_analytic (A : ℝ → ℂ) (hA : Measurable A)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x ≥ 1, ‖A x‖ ≤ C) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x in Set.Ioi (1:ℝ), A x * (x:ℂ)^(-s-1))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let ε := s.re / 4
  have he : 0 < ε := by dsimp [ε]; exact div_pos hs (by norm_num)
  let F := fun s : ℂ => fun x : ℝ => A x * (x:ℂ)^(-s-1)
  let F' := fun s : ℂ => fun x : ℝ => -(A x * ((x:ℂ)^(-s-1) * Complex.log x))
  let bound := fun x : ℝ => (C / ε) * x ^ (-s.re / 2 - 1)
  have hm (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 1)) := by
    exact (hA.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hdm (z : ℂ) : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 1)) := by
    exact (hA.mul ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_log.comp Complex.measurable_ofReal))).neg.aestronglyMeasurable
  have hbi : Integrable bound (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp [ε] at he; linarith : -s.re / 2 - 1 < -1)
      (by norm_num : (0:ℝ)<1)).const_mul (C/ε)
  have hfi : Integrable (F s) (volume.restrict (Set.Ioi 1)) := by
    apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1)
      (by norm_num : (0:ℝ)<1)).const_mul C) (hm s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    dsimp [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x)]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_right (hb x hx.le) (Real.rpow_nonneg (by linarith) _)
  have hdiff : ∀ᵐ x ∂volume.restrict (Set.Ioi (1:ℝ)), ∀ z ∈ Metric.ball s ε,
      HasDerivAt (fun z => F z x) (F' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    intro z hz
    have hd := (((hasDerivAt_id z).neg.sub_const 1).const_cpow
      (c:=(x:ℂ)) (Or.inl (by exact_mod_cast (ne_of_gt (lt_trans (by norm_num) hx))))).const_mul (A x)
    convert hd using 1 <;> dsimp [F,F'] <;> ring
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioi (1:ℝ)), ∀ z ∈ Metric.ball s ε,
      ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    intro z hz
    have hzre : s.re - ε < z.re := by
      have hh := Complex.abs_re_le_norm (z-s)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [sub_re] at hh
      have := neg_le_abs (z.re-s.re)
      linarith
    dsimp [F',bound]
    rw [norm_neg, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x),
      ← Complex.ofReal_log (by linarith : 0≤x), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le)]
    simp only [sub_re, neg_re, one_re]
    calc
      _ ≤ C * (x^(-z.re-1) * (x^ε / ε)) :=
        mul_le_mul (hb x hx.le)
          (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by linarith) he)
            (Real.rpow_nonneg (by linarith) _))
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx.le)) hC
      _ = C/ε * x^(-z.re-1+ε) := by rw [Real.rpow_add (by linarith : 0<x)]; ring
      _ ≤ C/ε * x^(-s.re/2-1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hx.le
        dsimp [ε] at hzre ⊢
        linarith
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s he) (Filter.Eventually.of_forall hm) hfi (hdm s)
    hbound hbi hdiff).2.differentiableAt).differentiableWithinAt

private theorem character_integral_pos {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x:ℂ)^(-s-1) := by
  let A : ℝ → ℂ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n
  let F : ℂ → ℂ := fun z => z * ∫ x in Set.Ioi (1:ℝ), A x * (x:ℂ)^(-z-1)
  have hopen : IsOpen {z:ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : Measurable A :=
    (measurable_of_countable (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, χ (i:ZMod k))).comp Nat.measurable_floor
  have hd : DifferentiableOn ℂ F {z:ℂ | 0 < z.re} :=
    differentiableOn_id.mul (integral_analytic A hA (2*k) (by positivity)
      (fun x hx => char_Icc_bound χ hχ _))
  have hL : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z:ℂ | 0 < z.re} :=
    fun z hz => (χ.differentiableAt_LFunction z (Or.inr hχ)).differentiableWithinAt
  have he : DirichletCharacter.LFunction χ =ᶠ[nhds (2:ℂ)] F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
    exact (character_integral χ hz).trans (by rw [integral_Ici_eq_integral_Ioi])
  have hall := (hL.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {z:ℂ | 0 < z.re} by norm_num) he
  simpa only [F, A, integral_Ici_eq_integral_Ioi] using hall hs


/-- Exercise 1. Derive the following identities, valid for `σ > 1`.

* (a) `ζ(s) = s ∫₁^∞ ⌊x⌋ · x^{-s-1} dx`.
* (b) `∑_p p^{-s} = s ∫₁^∞ π(x) · x^{-s-1} dx`, the sum extended over all primes,
  where `π(x)` is the number of primes `≤ x`.
* (c) `1/ζ(s) = s ∫₁^∞ M(x) · x^{-s-1} dx`, where `M(x) = ∑_{n≤x} μ(n)`.
* (d) `-ζ'(s)/ζ(s) = s ∫₁^∞ ψ(x) · x^{-s-1} dx`, where `ψ(x) = ∑_{n≤x} Λ(n)`.

In LaTeX, for `\sigma > 1`:
`\zeta(s)=s\int_{1}^{\infty}\lfloor x\rfloor\,x^{-s-1}\,dx`,
`\sum_{p}p^{-s}=s\int_{1}^{\infty}\pi(x)\,x^{-s-1}\,dx`,
`\zeta(s)^{-1}=s\int_{1}^{\infty}M(x)\,x^{-s-1}\,dx`,
`-\zeta'(s)/\zeta(s)=s\int_{1}^{\infty}\psi(x)\,x^{-s-1}\,dx`.

Part (e) (Dirichlet `L`-function) is stated separately as `statement_e`.

(Apostol Ch.11, Ex. 1) -/
theorem statement {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s
        = s * ∫ x in Set.Ici (1 : ℝ), (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) ∧
    ((∑' p : Nat.Primes, (p : ℂ) ^ (-s))
        = s * ∫ x in Set.Ici (1 : ℝ),
            (Nat.primeCounting ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) ∧
    ((riemannZeta s)⁻¹
        = s * ∫ x in Set.Ici (1 : ℝ),
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ))
              * (x : ℂ) ^ (-s - 1)) ∧
    (-deriv riemannZeta s / riemannZeta s
        = s * ∫ x in Set.Ici (1 : ℝ),
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ))
              * (x : ℂ) ^ (-s - 1)) := by
  exact ⟨zeta_integral hs, primes_integral hs, moebius_integral hs, mangoldt_integral hs⟩

/-- Exercise 1(e). For a Dirichlet character `χ mod k`:
`L(s, χ) = s ∫₁^∞ A(x) · x^{-s-1} dx`, where `A(x) = ∑_{n≤x} χ(n)`. The identity
holds for `σ > 1`, and is also valid for `σ > 0` when `χ` is nonprincipal.

In LaTeX: `L(s,\chi)=s\int_{1}^{\infty}A(x)\,x^{-s-1}\,dx`, `A(x)=\sum_{n\le x}\chi(n)`,
valid for `\sigma>1`, and for `\sigma>0` if `\chi` is nonprincipal.

(Apostol Ch.11, Ex. 1(e)) -/
theorem statement_e {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    (∀ s : ℂ, 1 < s.re →
        DirichletCharacter.LFunction χ s
          = s * ∫ x in Set.Ici (1 : ℝ),
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x : ℂ) ^ (-s - 1)) ∧
    (χ ≠ 1 → ∀ s : ℂ, 0 < s.re →
        DirichletCharacter.LFunction χ s
          = s * ∫ x in Set.Ici (1 : ℝ),
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x : ℂ) ^ (-s - 1)) := by
  exact ⟨fun s hs => character_integral χ hs, fun hχ s hs => character_integral_pos χ hχ hs⟩

end Apostol_Ch11_Ex1
