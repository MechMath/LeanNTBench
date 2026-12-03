/- @problem
id:          NT-0018
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch14_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/27
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped BigOperators


namespace Apostol_Ch14_Ex4

/-! ### Exercise 14.4 -/

private def den (x : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.Icc 1 n, (1 - x ^ r)

private lemma den_zero (x : ℂ) : den x 0 = 1 := by
  simp [den]

private lemma den_succ (x : ℂ) (n : ℕ) :
    den x (n + 1) = den x n * (1 - x ^ (n + 1)) := by
  rw [den, den, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

private lemma pow_ne_one (x : ℂ) (hx : ‖x‖ < 1) (n : ℕ) (hn : 0 < n) :
    x ^ n ≠ 1 := by
  intro h
  have hp : ‖x‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hx hn.ne'
  rw [← norm_pow, h, norm_one] at hp
  exact (lt_irrefl 1 hp)

private lemma den_ne_zero (x : ℂ) (hx : ‖x‖ < 1) (n : ℕ) : den x n ≠ 0 := by
  induction n with
  | zero => simp [den_zero]
  | succ n ih =>
      rw [den_succ]
      exact mul_ne_zero ih (sub_ne_zero.mpr (Ne.symm (pow_ne_one x hx (n + 1) (by omega))))

private lemma den_eq_prod_range (x : ℂ) (n : ℕ) :
    den x n = ∏ r ∈ Finset.range n, (1 - x ^ (r + 1)) := by
  induction n with
  | zero => simp [den_zero]
  | succ n ih => simp [den_succ, ih, Finset.prod_range_succ]

private lemma summable_norm_powers (x : ℂ) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖-(x ^ (n + 1))‖) := by
  simpa [norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective
      (fun a b : ℕ => by omega)

private lemma multipliable_den (x : ℂ) (hx : ‖x‖ < 1) :
    Multipliable (fun n : ℕ => 1 - x ^ (n + 1)) := by
  simpa only [sub_eq_add_neg] using
    (multipliable_one_add_of_summable (summable_norm_powers x hx))

private lemma tprod_den_ne_zero (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) ≠ 0 := by
  convert tprod_one_add_ne_zero_of_summable
    (f := fun n : ℕ => -(x ^ (n + 1)))
    (fun n => by
      simpa only [sub_eq_add_neg] using
        (sub_ne_zero.mpr (Ne.symm (pow_ne_one x hx (n + 1) (by omega)))))
    (summable_norm_powers x hx) using 1

private lemma tendsto_den (x : ℂ) (hx : ‖x‖ < 1) :
    Filter.Tendsto (den x) Filter.atTop
      (nhds (∏' n : ℕ, (1 - x ^ (n + 1)))) := by
  convert (multipliable_den x hx).hasProd.tendsto_prod_nat using 1
  funext n
  exact den_eq_prod_range x n

private lemma exists_bound_inv_den (x : ℂ) (hx : ‖x‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(den x n)⁻¹‖ ≤ C := by
  have ht := (tendsto_den x hx).inv₀ (tprod_den_ne_zero x hx)
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun n : ℕ => (den x n)⁻¹) ht)
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

private lemma summable_series (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ n / den x n) := by
  obtain ⟨C, hC⟩ := exists_bound_inv_den x hx
  have hgeom : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  apply Summable.of_norm_bounded hgeom
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg z) n))

private noncomputable def series (x z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / den x n

private lemma series_coeff_recurrence (x z : ℂ) (hx : ‖x‖ < 1) (n : ℕ) :
    z ^ (n + 1) / den x (n + 1) - (x * z) ^ (n + 1) / den x (n + 1) =
      z * (z ^ n / den x n) := by
  have hden := den_ne_zero x hx n
  have hpow := pow_ne_one x hx (n + 1) (by omega)
  rw [den_succ, mul_pow]
  have hfactor : 1 - x ^ (n + 1) ≠ 0 := sub_ne_zero.mpr hpow.symm
  field_simp [hden, hfactor]
  ring

private lemma series_functional (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * series x z = series x (x * z) := by
  have hxz : ‖x * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg z]
  have hA := summable_series x z hx hz
  have hB := summable_series x (x * z) hx hxz
  have hA' : Summable (fun n : ℕ => z ^ (n + 1) / den x (n + 1)) :=
    hA.comp_injective (fun a b : ℕ => by omega)
  have hB' : Summable (fun n : ℕ => (x * z) ^ (n + 1) / den x (n + 1)) :=
    hB.comp_injective (fun a b : ℕ => by omega)
  have hdiff :
      (∑' n : ℕ, (z ^ (n + 1) / den x (n + 1) -
        (x * z) ^ (n + 1) / den x (n + 1))) = z * series x z := by
    simp_rw [series_coeff_recurrence x z hx]
    exact tsum_mul_left
  have hsum : series x z - series x (x * z) = z * series x z := by
    rw [series, series, hA.tsum_eq_zero_add, hB.tsum_eq_zero_add]
    simp only [pow_zero, den_zero, div_one]
    rw [hA'.tsum_sub hB'] at hdiff
    have hAsum : series x z =
        1 + ∑' b : ℕ, z ^ (b + 1) / den x (b + 1) := by
      unfold series
      rw [hA.tsum_eq_zero_add]
      simp only [pow_zero, den_zero, div_one]
    conv_rhs => rw [← hAsum]
    conv_rhs => rw [← hdiff]
    ring
  calc
    (1 - z) * series x z = series x z - z * series x z := by ring
    _ = series x (x * z) := by linear_combination hsum

private lemma series_scaled_tendsto_one (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun n : ℕ => series x (x ^ n * z)) Filter.atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := exists_bound_inv_den x hx
  have hbound : Summable (fun k : ℕ => C * ‖z‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  have hterm (k : ℕ) :
      Filter.Tendsto (fun n : ℕ => (x ^ n * z) ^ k / den x k) Filter.atTop
        (nhds (if k = 0 then 1 else 0)) := by
    by_cases hk : k = 0
    · subst k
      simp [den_zero]
    · have hzero : Filter.Tendsto (fun n : ℕ => x ^ n * z) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).mul_const z
      convert (hzero.pow k).div_const (den x k) using 1
      simp [hk]
  have hdom : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, ‖(x ^ n * z) ^ k / den x k‖ ≤ C * ‖z‖ ^ k := by
    filter_upwards [] with n
    intro k
    have hn : ‖x ^ n * z‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_pow]
      nlinarith [mul_le_mul_of_nonneg_right
        (pow_le_one₀ (n := n) (norm_nonneg x) hx.le) (norm_nonneg z)]
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖x ^ n * z‖ ^ k * ‖(den x k)⁻¹‖ ≤ ‖z‖ ^ k * ‖(den x k)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn k) (norm_nonneg _)
      _ ≤ ‖z‖ ^ k * C := mul_le_mul_of_nonneg_left (hC k) (pow_nonneg (norm_nonneg _) _)
      _ = C * ‖z‖ ^ k := mul_comm _ _
  have h := tendsto_tsum_of_dominated_convergence hbound hterm hdom
  simpa [series, den_zero] using h

private lemma scaled_norm_lt_one (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1)
    (n : ℕ) : ‖x ^ n * z‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x) hx.le
  nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hpow (norm_nonneg z)]

private lemma series_step (x w : ℂ) (hx : ‖x‖ < 1) (hw : ‖w‖ < 1) :
    series x w = (1 - w)⁻¹ * series x (x * w) := by
  have hne : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := by linear_combination -h
    simp [this] at hw
  rw [← series_functional x w hx hw]
  field_simp

private lemma series_finite_product (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1)
    (n : ℕ) :
    series x z =
      (∏ m ∈ Finset.range n, (1 - x ^ m * z)⁻¹) * series x (x ^ n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ih, Finset.prod_range_succ,
        series_step x (x ^ n * z) hx (scaled_norm_lt_one x z hx hz n)]
      simp only [pow_succ]
      ring

private lemma multipliable_factors (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    Multipliable (fun m : ℕ => (1 - x ^ m * z)⁻¹) := by
  have hpow : Filter.Tendsto (fun m : ℕ => x ^ m * z) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).mul_const z
  have hbase : Filter.Tendsto (fun m : ℕ => 1 - x ^ m * z) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hinv : Filter.Tendsto (fun m : ℕ => (1 - x ^ m * z)⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using hbase.inv₀ one_ne_zero
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ hinv)
  have hpert : Summable (fun m : ℕ => (1 - x ^ m * z)⁻¹ - 1) := by
    have hg : Summable (fun m : ℕ => (C * ‖z‖) * ‖x‖ ^ m) :=
      (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left _
    apply Summable.of_norm_bounded hg
    intro m
    have hsmall : ‖x ^ m * z‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hp : ‖x‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg x) hx.le
      nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hp (norm_nonneg z)]
    have hne : 1 - x ^ m * z ≠ 0 := by
      intro h
      have heq : x ^ m * z = 1 := by linear_combination -h
      rw [heq, norm_one] at hsmall
      exact (lt_irrefl 1 hsmall)
    have heq : (1 - x ^ m * z)⁻¹ - 1 =
        (x ^ m * z) * (1 - x ^ m * z)⁻¹ := by
      field_simp
      ring
    rw [heq, norm_mul, norm_mul, norm_pow]
    have hbound : ‖(1 - x ^ m * z)⁻¹‖ ≤ C := hC _ ⟨m, rfl⟩
    calc
      ‖x‖ ^ m * ‖z‖ * ‖(1 - x ^ m * z)⁻¹‖ ≤ ‖x‖ ^ m * ‖z‖ * C :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      _ = C * ‖z‖ * ‖x‖ ^ m := by ring
  convert (multipliable_one_add_of_summable hpert.norm) using 1
  funext m
  ring

private lemma qbinomial (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    (∏' m : ℕ, (1 - x ^ m * z)⁻¹) = series x z := by
  have hprod := (multipliable_factors x z hx hz).hasProd.tendsto_prod_nat
  have hseries := series_scaled_tendsto_one x z hx hz
  have hlim := hprod.mul hseries
  have hconst : Filter.Tendsto
      (fun n : ℕ =>
        (∏ m ∈ Finset.range n, (1 - x ^ m * z)⁻¹) * series x (x ^ n * z))
      Filter.atTop (nhds (series x z)) := by
    convert (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℕ => series x z) Filter.atTop (nhds (series x z))) using 1
    funext n
    exact (series_finite_product x z hx hz n).symm
  have heq := tendsto_nhds_unique hlim hconst
  simpa using heq

/-- Exercise 4.  If `|x| < 1` and `|z| < 1` then
`∏_{m=0}^∞ (1 - xᵐ z)⁻¹ = ∑_{n=0}^∞ zⁿ / Pₙ(x)`,
where `Pₙ(x) = ∏_{r=1}^n (1 - xʳ)` (so `P₀(x) = 1`).

In LaTeX:
`\prod_{m=0}^{\infty}(1-x^{m}z)^{-1}
   = \sum_{n=0}^{\infty}\frac{z^{n}}{P_{n}(x)},\qquad
   P_{n}(x)=\prod_{r=1}^{n}(1-x^{r})`.

(The product index is `m : ℕ`, starting at zero; `Pₙ(x)` is the
finite product over `r ∈ Icc 1 n`.)

EDITORIAL CORRECTION (2026-10-11): the printed lower limit 1 makes the identity
false already at x = 0, z = 1/2. Starting the product at 0 restores the
q-binomial identity. This benchmark explicitly uses that corrected version.

(Apostol Ch.14, Ex. 4) -/
theorem statement (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    (∏' m : ℕ, (1 - x ^ m * z)⁻¹) =
      ∑' n : ℕ, z ^ n / (∏ r ∈ Finset.Icc 1 n, (1 - x ^ r)) := by
  exact qbinomial x z hx hz

end Apostol_Ch14_Ex4
