/- @problem
id:          NT-0053
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex22
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch12_Ex22.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/62
upstream:
reviewed_by:
defects:
-/
import Mathlib

open Complex HurwitzZeta MeasureTheory Filter Topology Asymptotics
open scoped Real BigOperators

theorem NT0053_sum_rpow_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-δ)) ≤ (N : ℝ) ^ (1-δ) / (1-δ) := by
  have heq : Finset.Icc 1 N = insert 1 (Finset.Ico 2 (N+1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [heq, Finset.sum_insert (by simp)]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-δ)) (Set.Icc 1 N) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (by have := ha.1; linarith) hab (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico (a := 1) (b := N)
    (f := fun x : ℝ => x ^ (-δ)) hN (by simpa only [Nat.cast_one] using hanti)
  have hsum : (∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-δ)) =
      ∑ n ∈ Finset.Ico 2 (N+1), (n : ℝ) ^ (-δ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ (-δ)) 1 N (c := 1))
  rw [hsum] at hint
  calc
    _ ≤ 1 + ∫ x in (1:ℝ)..N, x ^ (-δ) := by simpa using add_le_add_left hint 1
    _ = 1 + (((N:ℝ) ^ (1-δ) - 1) / (1-δ)) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp only [Real.one_rpow]
      simp only [show -δ + 1 = 1 - δ by ring]
    _ ≤ (N : ℝ) ^ (1-δ) / (1-δ) := by
      have hd : 0 < 1-δ := by linarith
      have hn : 1 ≤ (N : ℝ) ^ (1-δ) := Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
      field_simp
      nlinarith


namespace Apostol_Ch12_Ex22
noncomputable section

-- Adapted from solutions/Apostol_Ch11_Ex1.lean (NT-0006), including its analytic continuation argument.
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

private theorem character_integral {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = s * ∫ x in Set.Ici (1:ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x:ℂ)^(-s-1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact integral_of_bounded (fun n => χ n) (fun n => χ.norm_le_one _) hs

-- Adapted from the character-sum argument in solutions/Apostol_Ch11_Ex1.lean.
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
    have he' : ∑ i : Fin k, χ ((ZMod.finEquiv k) i) = 0 :=
      he.trans (χ.sum_eq_zero_of_ne_one hχ)
    simpa only [heq] using he'
  have hperiod (m : ℕ) :
      ∑ i ∈ Finset.range (m+k), χ i = ∑ i ∈ Finset.range m, χ i := by
    rw [Nat.add_comm m k, Finset.sum_range_add, hzero, zero_add]
    simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnk : n < k
    · calc
        _ ≤ ∑ i ∈ Finset.range n, ‖χ (i:ZMod k)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, (1:ℝ) :=
          Finset.sum_le_sum (fun i hi => χ.norm_le_one _)
        _ = n := by simp
        _ ≤ k := by exact_mod_cast hnk.le
    · have hkn : k ≤ n := by omega
      have he : n-k+k=n := Nat.sub_add_cancel hkn
      rw [← he, hperiod]
      exact ih (n-k) (by omega)

private theorem char_Icc_bound {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.Icc 1 n, χ i‖ ≤ 2 * k := by
  have heq : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [heq, Finset.sum_Ico_eq_sub _ (by omega)]
  calc
    _ ≤ ‖∑ i ∈ Finset.range (n+1), χ (i:ZMod k)‖ +
        ‖∑ i ∈ Finset.range 1, χ (i:ZMod k)‖ := norm_sub_le _ _
    _ ≤ k + k := add_le_add (char_sum_bound χ hχ _) (char_sum_bound χ hχ _)
    _ = _ := by ring

private theorem bound_one {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (B : ℝ) (hB : ∀ x : ℝ, ‖S x‖ ≤ B) : 1 ≤ B := by
  have hS1 : S 1 = 1 := by
    rw [hS]
    norm_num
  simpa [hS1] using hB 1

private theorem partial_sum_kernel_integrable {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => S x * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hA : Measurable S := by
    have hm : Measurable (fun x : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) :=
      (measurable_of_countable
        (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, χ (i : ZMod k))).comp
        Nat.measurable_floor
    simpa only [← hS] using hm
  have hm : AEStronglyMeasurable
      (fun x : ℝ => S x * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi 1)) :=
    (hA.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  apply Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt
      (by linarith : -s.re - 1 < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul (2 * k)) hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 1 < x at hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right
    (by rw [hS x]; exact char_Icc_bound χ hχ ⌊x⌋₊)
    (Real.rpow_nonneg (by linarith) _)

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

private theorem base_case {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      χ 1 / (1 : ℂ) ^ s +
        s * ∫ x in Set.Ioi (1 : ℝ), (S x - S 1) / (x : ℂ) ^ (s + 1) := by
  have hmain := character_integral_pos χ hχ hs
  rw [integral_Ici_eq_integral_Ioi] at hmain
  have hS1 : S 1 = 1 := by rw [hS]; norm_num
  have hker : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s - 1).re < -1)
      (by norm_num : (0 : ℝ) < 1)
  have hfi := partial_sum_kernel_integrable χ hχ S hS hs
  have hsub : IntegrableOn
      (fun x : ℝ => (S x - S 1) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
    convert hfi.sub hker using 1
    funext x
    simp [hS1, sub_mul]
  have hsum : (∫ x in Set.Ioi (1 : ℝ), S x * (x : ℂ) ^ (-s - 1)) =
      (∫ x in Set.Ioi (1 : ℝ),
        (S x - S 1) * (x : ℂ) ^ (-s - 1)) +
      (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1)) := by
    rw [← integral_add]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      rw [hS1]
      ring
    · exact hsub
    · exact hker
  have hkernel : (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1)) = s⁻¹ := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith : (-s - 1).re < -1)
      (by norm_num : (0 : ℝ) < 1)]
    simp
  have hdiv : (∫ x in Set.Ioi (1 : ℝ),
        (S x - S 1) / (x : ℂ) ^ (s + 1)) =
      (∫ x in Set.Ioi (1 : ℝ),
        (S x - S 1) * (x : ℂ) ^ (-s - 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp
    rw [div_eq_mul_inv, ← cpow_neg]
    congr 2
    ring
  have hmain' : DirichletCharacter.LFunction χ s =
      s * ∫ x in Set.Ioi (1 : ℝ), S x * (x : ℂ) ^ (-s - 1) := by
    simpa only [← hS] using hmain
  rw [hmain', hsum, hkernel, hdiv]
  simp only [map_one, one_cpow, div_one, mul_add]
  rw [mul_inv_cancel₀ (ne_zero_of_re_pos hs)]
  ring

private theorem partial_sum_unit_interval {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (N : ℝ) (N + 1)) :
    S x = S N := by
  rw [hS x, hS N, Nat.floor_eq_on_Ico N x hx]
  simp

private theorem kernel_tail (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * (∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-s - 1)) =
      (N : ℂ) ^ (-s) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN)
  rw [integral_Ioi_cpow_of_lt
    (by simp; linarith : (-s - 1).re < -1) hNpos]
  have hsne : s ≠ 0 := ne_zero_of_re_pos hs
  have he : -s - 1 + 1 = -s := by ring
  rw [he, neg_div_neg_eq, mul_div_cancel₀ _ hsne]
  norm_cast

private theorem partial_sum_succ {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) (hN : 1 ≤ N) :
    S ((N + 1 : ℕ) : ℝ) = S N + χ (N + 1) := by
  simp only [hS, Nat.floor_natCast]
  have heq : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq]
  rw [Finset.sum_insert (by simp)]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem shifted_integrable {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ =>
      (S x - S N) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSN : IntegrableOn (fun x : ℝ =>
      S x * (x : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) :=
    (partial_sum_kernel_integrable χ hχ S hS hs).mono_set
      (Set.Ioi_subset_Ioi hNreal)
  have hk : IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp; linarith : (-s - 1).re < -1)
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN))
  convert hSN.sub (hk.const_mul (S N)) using 1
  funext x
  dsimp
  ring

private theorem shifted_tail_step {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ)
    (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * (∫ x in Set.Ioi (N : ℝ),
        (S x - S N) * (x : ℂ) ^ (-s - 1)) =
      χ (N + 1) / ((N + 1 : ℕ) : ℂ) ^ s +
        s * (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
          (S x - S ((N + 1 : ℕ) : ℝ)) * (x : ℂ) ^ (-s - 1)) := by
  let f : ℝ → ℂ := fun x => (S x - S N) * (x : ℂ) ^ (-s - 1)
  have hNreal : (N : ℝ) ≤ ↑(N + 1) := by exact_mod_cast Nat.le_succ N
  have hfi : IntegrableOn f (Set.Ioi (N : ℝ)) :=
    shifted_integrable χ hχ S hS N hN hs
  have hloc : ∫ x in (N : ℝ)..((N + 1 : ℕ) : ℝ), f x = 0 := by
    rw [intervalIntegral.integral_of_le hNreal, integral_Ioc_eq_integral_Ioo]
    have hzero : (fun x : ℝ => f x) =ᵐ[volume.restrict
        (Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx' : x ∈ Set.Ico (N : ℝ) (N + 1) := by
        constructor
        · exact hx.1.le
        · simpa only [Nat.cast_add, Nat.cast_one] using hx.2
      simp [f, partial_sum_unit_interval χ S hS N hx']
    exact integral_congr_ae hzero |>.trans (integral_zero _ _)
  have htail : ∫ x in Set.Ioi (N : ℝ), f x =
      ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x := by
    have hi := intervalIntegral.integral_interval_add_Ioi hfi
      (hfi.mono_set (Set.Ioi_subset_Ioi hNreal))
    rw [hloc, zero_add] at hi
    exact hi.symm
  have hfi' := shifted_integrable χ hχ S hS (N + 1) (by omega) hs
  have hk : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1))
      (Set.Ioi ((N + 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp; linarith : (-s - 1).re < -1)
      (by exact_mod_cast (Nat.succ_pos N))
  have hsplit : (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x) =
      (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
        (S x - S ((N + 1 : ℕ) : ℝ)) * (x : ℂ) ^ (-s - 1)) +
      χ (N + 1) * (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
        (x : ℂ) ^ (-s - 1)) := by
    calc
      _ = ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
          (S x - S ((N + 1 : ℕ) : ℝ)) * (x : ℂ) ^ (-s - 1) +
            χ (N + 1) * (x : ℂ) ^ (-s - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp [f]
        rw [partial_sum_succ χ S hS N hN]
        ring
      _ = _ := by
        rw [integral_add hfi' (hk.const_mul _)]
        congr 1
        exact MeasureTheory.integral_const_mul
          (χ (N + 1)) (fun x : ℝ => (x : ℂ) ^ (-s - 1))
          (μ := volume.restrict (Set.Ioi ((N + 1 : ℕ) : ℝ)))
  change s * (∫ x in Set.Ioi (N : ℝ), f x) = _
  rw [htail, hsplit, mul_add]
  have hkt := kernel_tail (N + 1) (by omega) hs
  conv_lhs => rw [show s * (χ (N + 1) *
      ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s - 1)) =
      χ (N + 1) * (s * ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
        (x : ℂ) ^ (-s - 1)) by ring]
  rw [hkt]
  rw [div_eq_mul_inv, ← cpow_neg]
  ring

private theorem tail_div_eq (S : ℝ → ℂ) (N : ℕ) (s : ℂ) :
    (∫ x in Set.Ioi (N : ℝ), (S x - S N) / (x : ℂ) ^ (s + 1)) =
      ∫ x in Set.Ioi (N : ℝ), (S x - S N) * (x : ℂ) ^ (-s - 1) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp
  rw [div_eq_mul_inv, ← cpow_neg]
  congr 2
  ring

theorem statement_a {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ) (hS : ∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s) +
        s * ∫ x in Set.Ioi (N : ℝ), (S x - S N) / (x : ℂ) ^ (s + 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simpa using base_case χ hχ S hS hs
  | succ N hN ih =>
    have heq : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsum : (∑ n ∈ Finset.Icc 1 (N + 1), χ n / (n : ℂ) ^ s) =
        (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s) +
          χ (N + 1) / ((N + 1 : ℕ) : ℂ) ^ s := by
      rw [heq, Finset.sum_insert (by simp)]
      simp only [Nat.cast_add, Nat.cast_one,  ]
      ring
    rw [tail_div_eq] at ih ⊢
    rw [hsum]
    rw [shifted_tail_step χ hχ S hS N hN hs] at ih
    calc
      _ = (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s) +
          (χ (N + 1) / ((N + 1 : ℕ) : ℂ) ^ s +
            s * ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ),
              (S x - S ((N + 1 : ℕ) : ℝ)) * (x : ℂ) ^ (-s - 1)) := ih
      _ = _ := by ring


namespace NT0053C
theorem tail_integral_bound (S : ℝ → ℂ) (B : ℝ)
    (hB : ∀ x, ‖S x‖ ≤ B) (N : ℕ) (hN : 1 ≤ N)
    (s : ℂ) (hs : 0 < s.re) :
    ‖∫ x in Set.Ioi (N : ℝ), (S x - S N) / (x : ℂ) ^ (s + 1)‖ ≤
      2 * B * (N : ℝ) ^ (-s.re) / s.re := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN)
  have hB0 : 0 ≤ B := (norm_nonneg (S 0)).trans (hB 0)
  have hg : IntegrableOn (fun x : ℝ => (2 * B) * x ^ (-s.re - 1))
      (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hNpos).const_mul _
  have hnorm : ‖∫ x in Set.Ioi (N : ℝ),
      (S x - S N) / (x : ℂ) ^ (s + 1)‖ ≤
      ∫ x in Set.Ioi (N : ℝ), (2 * B) * x ^ (-s.re - 1) := by
    apply MeasureTheory.norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hNpos.trans hx
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hsplus : (s + 1).re = s.re + 1 := by simp
    rw [hsplus, Real.rpow_add hxpos]
    have hnum : ‖S x - S N‖ ≤ 2 * B := by
      calc
        ‖S x - S N‖ ≤ ‖S x‖ + ‖S N‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB x) (hB N)
        _ = 2 * B := by ring
    calc
      ‖S x - S N‖ / (x ^ s.re * x ^ (1 : ℝ)) ≤
          (2 * B) / (x ^ s.re * x ^ (1 : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 * B) * x ^ (-s.re - 1) := by
        rw [Real.rpow_sub hxpos]
        simp only [Real.rpow_neg (le_of_lt hxpos), Real.rpow_one]
        ring
  refine hnorm.trans_eq ?_
  rw [MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hNpos]
  have he : -s.re - 1 + 1 = -s.re := by ring
  rw [he]
  ring

theorem tail_term_bound (S : ℝ → ℂ) (B : ℝ)
    (hB : ∀ x, ‖S x‖ ≤ B) (N : ℕ) (hN : 1 ≤ N)
    (s : ℂ) (hs : 0 < s.re) :
    ‖s * ∫ x in Set.Ioi (N : ℝ),
        (S x - S N) / (x : ℂ) ^ (s + 1)‖ ≤
      ‖s‖ * (2 * B * (N : ℝ) ^ (-s.re) / s.re) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (tail_integral_bound S B hB N hN s hs) (norm_nonneg _)

theorem near_one_basic_bounds {k : ℕ} (hk : 3 ≤ k) (s : ℂ)
    (hre : 1 - 1 / Real.log k ≤ s.re) (him : |s.im| ≤ 2) :
    0 < s.re ∧ s.re⁻¹ ≤ (1 - 1 / Real.log 3)⁻¹ ∧
      (k : ℝ) ^ (-s.re) ≤ Real.exp 1 / k ∧ ‖s‖ ≤ s.re + 2 := by
  have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog3 : 1 < Real.log 3 := by
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hlogk : Real.log 3 ≤ Real.log k :=
    Real.log_le_log (by norm_num) hkreal
  have hlogk1 : 1 < Real.log k := hlog3.trans_le hlogk
  have hdelta : 0 < 1 - 1 / Real.log k := by
    rw [sub_pos, div_lt_one (by linarith : 0 < Real.log k)]
    exact hlogk1
  have hspos : 0 < s.re := hdelta.trans_le hre
  refine ⟨hspos, ?_, ?_, ?_⟩
  · have hδpos : 0 < 1 - 1 / Real.log 3 := by
      exact sub_pos.mpr ((div_lt_one (by linarith : 0 < Real.log 3)).mpr hlog3)
    have hδle : 1 - 1 / Real.log 3 ≤ s.re := by
      have hdiv : 1 / Real.log k ≤ 1 / Real.log 3 :=
        one_div_le_one_div_of_le (by linarith) hlogk
      linarith
    exact (inv_le_inv₀ hspos hδpos).mpr hδle
  · rw [Real.rpow_def_of_pos (by positivity)]
    have hexp : Real.log k * (-s.re) ≤ 1 - Real.log k := by
      have hh := mul_le_mul_of_nonneg_left hre (by linarith : 0 ≤ Real.log k)
      field_simp at hh ⊢
      linarith
    calc
      Real.exp (Real.log k * -s.re) ≤ Real.exp (1 - Real.log k) := Real.exp_le_exp.mpr hexp
      _ = Real.exp 1 / k := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
  · calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hspos]
      _ ≤ s.re + 2 := add_le_add_right him _

theorem near_one_rpow_le_div {k n : ℕ} (hk : 3 ≤ k)
    (hn : 1 ≤ n) (hnk : n ≤ k) (σ : ℝ)
    (hσ : 1 - 1 / Real.log k ≤ σ) :
    (n : ℝ) ^ (-σ) ≤ Real.exp 1 / n := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hnkreal : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hlogk : 0 < Real.log k :=
    Real.log_pos (by linarith : (1 : ℝ) < k)
  have hkpos : (0 : ℝ) < k := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hne : (k : ℝ) ≠ 1 := by linarith
  have he : (k : ℝ) ^ (1 / Real.log k) = Real.exp 1 := by
    simpa only [one_div] using Real.rpow_inv_log hkpos hne
  have hpow : (n : ℝ) ^ (1 / Real.log k) ≤ Real.exp 1 := by
    rw [← he]
    exact Real.rpow_le_rpow hnpos.le hnkreal (by positivity)
  have hexp : -σ ≤ -1 + 1 / Real.log k := by linarith
  calc
    (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 + 1 / Real.log k) :=
      Real.rpow_le_rpow_of_exponent_le hnreal hexp
    _ = (n : ℝ) ^ (1 / Real.log k) / n := by
      rw [Real.rpow_add hnpos, Real.rpow_neg_one]
      ring
    _ ≤ Real.exp 1 / n := by
      exact div_le_div_of_nonneg_right hpow hnpos.le

theorem near_one_finite_sum_bound {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ k) (s : ℂ)
    (hσ : 1 - 1 / Real.log k ≤ s.re) :
    ‖∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ) ^ s‖ ≤
      Real.exp 1 * (1 + Real.log k) := by
  calc
    ‖∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ) ^ s‖ ≤
        ∑ n ∈ Finset.Icc 1 k, ‖χ n / (n : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-s.re) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn1)
      have hco : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      rw [norm_div, hco, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      have hχ : ‖χ (n : ZMod k)‖ ≤ 1 := χ.norm_le_one _
      calc
        ‖χ (n : ZMod k)‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hχ (by positivity)
        _ = (n : ℝ) ^ (-s.re) := by
          rw [Real.rpow_neg hnpos.le]
          ring
    _ ≤ ∑ n ∈ Finset.Icc 1 k, Real.exp 1 / n := by
      apply Finset.sum_le_sum
      intro n hn
      exact near_one_rpow_le_div hk (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2 _ hσ
    _ = Real.exp 1 * (harmonic k : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp_rw [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ Real.exp 1 * (1 + Real.log k) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (Real.exp_pos 1).le

theorem near_one_tail_bound {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (S : ℝ → ℂ) (hS : ∀ x, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n)
    (s : ℂ) (hre : 1 - 1 / Real.log k ≤ s.re) (him : |s.im| ≤ 2) :
    ‖s * ∫ x in Set.Ioi (k : ℝ),
        (S x - S k) / (x : ℂ) ^ (s + 1)‖ ≤
      4 * Real.exp 1 * (1 + 2 * (1 - 1 / Real.log 3)⁻¹) := by
  obtain ⟨hspos, hinv, hpow, hnorm⟩ := near_one_basic_bounds hk s hre him
  have hkreal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hB : ∀ x, ‖S x‖ ≤ 2 * (k : ℝ) := by
    intro x
    rw [hS]
    exact char_Icc_bound χ hχ ⌊x⌋₊
  have htail := tail_term_bound S (2 * k) hB k (by omega) s hspos
  have hprod : (k : ℝ) * (k : ℝ) ^ (-s.re) ≤ Real.exp 1 := by
    calc
      (k : ℝ) * (k : ℝ) ^ (-s.re) ≤ k * (Real.exp 1 / k) :=
        mul_le_mul_of_nonneg_left hpow hkreal
      _ = Real.exp 1 := by field_simp
  have hratio : ‖s‖ / s.re ≤ 1 + 2 * (1 - 1 / Real.log 3)⁻¹ := by
    calc
      ‖s‖ / s.re ≤ (s.re + 2) / s.re :=
        div_le_div_of_nonneg_right hnorm hspos.le
      _ = 1 + 2 / s.re := by field_simp
      _ ≤ 1 + 2 * (1 - 1 / Real.log 3)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 2)
        simpa [div_eq_mul_inv] using add_le_add_left this 1
  calc
    _ ≤ ‖s‖ * (2 * (2 * k) * (k : ℝ) ^ (-s.re) / s.re) := htail
    _ = 4 * (k * (k : ℝ) ^ (-s.re)) * (‖s‖ / s.re) := by ring
    _ ≤ 4 * Real.exp 1 * (1 + 2 * (1 - 1 / Real.log 3)⁻¹) := by
      have hratio0 : 0 ≤ ‖s‖ / s.re := by positivity
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [mul_le_mul_of_nonneg_right hprod hratio0,
        mul_le_mul_of_nonneg_left hratio he0]

theorem statement_c (ha : ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ (S : ℝ → ℂ), (∀ x, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) →
      ∀ s : ℂ, 0 < s.re →
      DirichletCharacter.LFunction χ s =
        (∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ) ^ s) +
          s * ∫ x in Set.Ioi (k : ℝ), (S x - S k) / (x : ℂ) ^ (s + 1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 → 2 ≤ k →
      ∀ s : ℂ, 1 - 1 / Real.log k ≤ s.re → |s.im| ≤ 2 →
        ‖DirichletCharacter.LFunction χ s‖ ≤ A * Real.log k := by
  let A := Real.exp 1 * (2 + 4 * (1 + 2 * (1 - 1 / Real.log 3)⁻¹))
  have hlog3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hdelta : 0 < 1 - 1 / Real.log 3 := by
    rw [sub_pos, div_lt_one (by linarith : 0 < Real.log 3)]
    exact hlog3
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro k _ χ hχ hk s hre him
  have hk3 : 3 ≤ k := by
    by_contra hn
    have hk2 : k = 2 := by omega
    subst k
    have hχone : χ = 1 := by
      apply (DirichletCharacter.toUnitHom_inj χ 1).mp
      exact Subsingleton.elim _ _
    exact hχ hχone
  have hlog : 1 ≤ Real.log k := by
    have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    exact le_trans hlog3.le (Real.log_le_log (by norm_num) hkreal)
  have hspos := (near_one_basic_bounds hk3 s hre him).1
  let S : ℝ → ℂ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n
  have hS : ∀ x, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n := fun _ => rfl
  rw [ha χ hχ S hS s hspos]
  have hfinite := near_one_finite_sum_bound hk3 χ s hre
  have htail := near_one_tail_bound hk3 χ hχ S hS s hre him
  have hc : 0 ≤ 4 * Real.exp 1 * (1 + 2 * (1 - 1 / Real.log 3)⁻¹) := by
    have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    have : 0 < 1 - 1 / Real.log 3 := by
      rw [sub_pos, div_lt_one (by linarith : 0 < Real.log 3)]
      exact hlog3
    positivity
  calc
    _ ≤ ‖∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ) ^ s‖ +
        ‖s * ∫ x in Set.Ioi (k : ℝ),
          (S x - S k) / (x : ℂ) ^ (s + 1)‖ := norm_add_le _ _
    _ ≤ Real.exp 1 * (1 + Real.log k) +
        4 * Real.exp 1 * (1 + 2 * (1 - 1 / Real.log 3)⁻¹) :=
      add_le_add hfinite htail
    _ ≤ A * Real.log k := by
      dsimp [A]
      have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hlog),
        mul_nonneg he (sub_nonneg.mpr hlog)]

end NT0053C

namespace NT0053B
private theorem finite_sum_bound {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (B δ : ℝ) (hB : 1 ≤ B)
    (s : ℂ) (hs : δ ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s‖ ≤
      B * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-δ) := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ n / (n : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, B * (n : ℝ) ^ (-δ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hnpos : (0 : ℝ) < n := by positivity
      rw [norm_div]
      change ‖χ (n : ZMod k)‖ / ‖((n : ℝ) : ℂ) ^ s‖ ≤ _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      have hχ : ‖χ (n : ZMod k)‖ ≤ B := (χ.norm_le_one _).trans hB
      have hr : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hnpos)]
      exact mul_le_mul hχ hr (Real.rpow_nonneg (le_of_lt hnpos) _) (by linarith)
    _ = _ := by rw [Finset.mul_sum]

private theorem numeric_bound (δ σ T N q : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : δ ≤ σ)
    (hT : 1 ≤ T) (hNlo : T ≤ N) (hNhi : N ≤ 2 * T)
    (hq : q ≤ σ + T) :
    N ^ (1 - δ) / (1 - δ) +
      q * (2 * N ^ (-σ) / σ) ≤
      (2 / (1 - δ) + 2 + 2 / δ) * T ^ (1 - δ) := by
  have hN1 : 1 ≤ N := hT.trans hNlo
  have hδm : 0 < 1 - δ := by linarith
  have hσ0 : 0 < σ := lt_of_lt_of_le hδ0 hσ
  have hTp : 0 < T := by linarith
  have hNp : 0 < N := by linarith
  have hNr : N ^ (1 - δ) ≤ 2 * T ^ (1 - δ) := by
    calc
      N ^ (1 - δ) ≤ (2*T) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hNhi (by linarith)
      _ = 2 ^ (1 - δ) * T ^ (1 - δ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * T ^ (1 - δ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        calc
          2 ^ (1 - δ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := by norm_num
  have hpow : N ^ (-σ) ≤ T ^ (-δ) := by
    calc
      N ^ (-σ) ≤ N ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ T ^ (-δ) := Real.rpow_le_rpow_of_nonpos hTp hNlo (by linarith)
  have hterm : q * (2 * N ^ (-σ) / σ) ≤
      (2 + 2/δ) * T ^ (1 - δ) := by
    have hqdiv : q / σ ≤ 1 + T / δ := by
      have := div_le_div_of_nonneg_right hq hσ0.le
      have hσinv : T / σ ≤ T / δ := div_le_div_of_nonneg_left (by linarith) hδ0 hσ
      calc
        q / σ ≤ (σ+T)/σ := this
        _ = 1 + T/σ := by field_simp
        _ ≤ 1 + T/δ := by linarith
    have hpow0 : 0 ≤ N ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have hpowT : 0 ≤ T ^ (-δ) := Real.rpow_nonneg (by linarith) _
    have htpow : T ^ (1 - δ) = T * T ^ (-δ) := by
      rw [show 1 - δ = 1 + -δ by ring, Real.rpow_add hTp, Real.rpow_one]
    calc
      q * (2 * N ^ (-σ) / σ) = 2 * (q / σ) * N ^ (-σ) := by ring
      _ ≤ 2 * (1 + T/δ) * T ^ (-δ) := by
        gcongr
      _ ≤ (2 + 2/δ) * T ^ (1 - δ) := by
        rw [htpow]
        have hTpow0 : 0 ≤ T ^ (-δ) := Real.rpow_nonneg (by linarith) _
        have hδinv : 0 ≤ 1 / δ := by positivity
        rw [← mul_assoc (2 + 2 / δ)]
        apply mul_le_mul_of_nonneg_right _ hTpow0
        have hd : T / δ = T * (1 / δ) := by ring
        rw [hd]
        rw [show 2 / δ = 2 * (1 / δ) by ring]
        nlinarith [mul_nonneg hδinv (sub_nonneg.mpr hT)]
  have hsum : N ^ (1 - δ) / (1 - δ) ≤ (2 / (1-δ)) * T ^ (1-δ) := by
    have := div_le_div_of_nonneg_right hNr hδm.le
    convert this using 1 <;> ring
  linarith

private theorem norm_le_re_add_T (s : ℂ) (hs : 0 ≤ s.re) :
    ‖s‖ ≤ s.re + (|s.im| + 1) := by
  calc
    ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ ≤ s.re + (|s.im| + 1) := by rw [abs_of_nonneg hs]; linarith

private theorem choose_N (s : ℂ) :
    let T := |s.im| + 1
    let N := ⌈T⌉₊
    1 ≤ N ∧ 1 ≤ T ∧ T ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * T := by
  dsimp
  have hT : (1 : ℝ) ≤ |s.im| + 1 := by linarith [abs_nonneg s.im]
  have hNlo : |s.im| + 1 ≤ (⌈|s.im| + 1⌉₊ : ℝ) := Nat.le_ceil _
  have hNhi : (⌈|s.im| + 1⌉₊ : ℝ) < (|s.im| + 1) + 1 :=
    Nat.ceil_lt_add_one (by linarith [abs_nonneg s.im])
  have hN : 1 ≤ ⌈|s.im| + 1⌉₊ := by exact_mod_cast hT.trans hNlo
  refine ⟨hN, hT, hNlo, ?_⟩
  linarith

theorem statement_b (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ (B : ℝ) (S : ℝ → ℂ),
        (∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) →
        (∀ x : ℝ, ‖S x‖ ≤ B) →
        ∀ s : ℂ, δ ≤ s.re →
          ‖DirichletCharacter.LFunction χ s‖ ≤
            A * B * (|s.im| + 1) ^ (1 - δ) := by
  refine ⟨2 / (1 - δ) + 2 + 2 / δ, ?_, ?_⟩
  · have : 0 < 1 - δ := by linarith [hδ.1, hδ.2]
    have : 0 < δ := hδ.1
    positivity
  intro k inst χ hχ B S hS hB s hsδ
  have hσ : 0 < s.re := lt_of_lt_of_le hδ.1 hsδ
  have hB1 : 1 ≤ B := by
    have hS1 : S 1 = 1 := by rw [hS]; norm_num
    simpa [hS1] using hB 1
  let T : ℝ := |s.im| + 1
  let N : ℕ := ⌈T⌉₊
  obtain ⟨hN, hT, hNlo, hNhi⟩ := choose_N s
  have hf : ‖∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s‖ ≤
      B * ((N : ℝ) ^ (1 - δ) / (1 - δ)) := by
    calc
      _ ≤ B * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-δ) :=
        finite_sum_bound χ B δ hB1 s hsδ N
      _ ≤ B * ((N : ℝ) ^ (1 - δ) / (1 - δ)) :=
        mul_le_mul_of_nonneg_left (NT0053_sum_rpow_bound δ hδ.1 hδ.2 N hN)
          (by linarith)
  have ht : ‖s * ∫ x in Set.Ioi (N : ℝ),
        (S x - S N) / (x : ℂ) ^ (s + 1)‖ ≤
      B * (‖s‖ * (2 * (N : ℝ) ^ (-s.re) / s.re)) := by
    have h := NT0053C.tail_term_bound S B hB N hN s hσ
    convert h using 1 <;> ring
  have hnum := numeric_bound δ s.re T (N : ℝ) ‖s‖
    hδ.1 hδ.2 hsδ hT hNlo hNhi (norm_le_re_add_T s hσ.le)
  have hL := Apostol_Ch12_Ex22.statement_a χ hχ S hS N hN hσ
  rw [hL]
  calc
    _ ≤ ‖∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s‖ +
        ‖s * ∫ x in Set.Ioi (N : ℝ), (S x - S N) / (x : ℂ) ^ (s + 1)‖ :=
          norm_add_le _ _
    _ ≤ B * ((N : ℝ) ^ (1 - δ) / (1 - δ)) +
        B * (‖s‖ * (2 * (N : ℝ) ^ (-s.re) / s.re)) := add_le_add hf ht
    _ = B * ((N : ℝ) ^ (1 - δ) / (1 - δ) +
        ‖s‖ * (2 * (N : ℝ) ^ (-s.re) / s.re)) := by ring
    _ ≤ B * ((2 / (1 - δ) + 2 + 2 / δ) * T ^ (1 - δ)) :=
      mul_le_mul_of_nonneg_left hnum (by linarith)
    _ = _ := by dsimp [T]; ring

end NT0053B

theorem statement_b (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ (B : ℝ) (S : ℝ → ℂ),
        (∀ x : ℝ, S x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) →
        (∀ x : ℝ, ‖S x‖ ≤ B) →
        ∀ s : ℂ, δ ≤ s.re →
          ‖DirichletCharacter.LFunction χ s‖ ≤
            A * B * (|s.im| + 1) ^ (1 - δ) := by
  exact NT0053B.statement_b δ hδ

theorem statement_c :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 → 2 ≤ k →
      ∀ s : ℂ, 1 - 1 / Real.log k ≤ s.re → |s.im| ≤ 2 →
        ‖DirichletCharacter.LFunction χ s‖ ≤ A * Real.log k := by
  apply NT0053C.statement_c
  intro k inst χ hχ S hS s hs
  exact statement_a χ hχ S hS k (Nat.pos_of_ne_zero (NeZero.ne k)) hs

end
end Apostol_Ch12_Ex22

