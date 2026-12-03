/- @problem
id:          NT-0373
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P240.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P240_Ex2.lean
status:      in-review
targets:     statement_a, statement_d, statement_e, statement_i
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/382
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- Inlined proof component: NT0373Boundary -/
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

/-!
# The sawtooth value `hurwitzZetaOdd x 0 = 1/2 − x`

`Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean` computes `hurwitzZeta x (−k)` in terms of
Bernoulli polynomials for every `k ≠ 0`, and records in its own TODO that the `k = 0` case is
missing because it "requires Fourier series which are only conditionally convergent".  This file
closes that case for the ODD part, which is the only half `Salt/MR/LandauOdd.lean` needs:

  `hurwitzZetaOdd x 0 = 1/2 − x`  for `x ∈ (0,1)`   (`sawtoothOdd`, i.e. `SawtoothOdd`).

The interval must be open: `hurwitzZetaOdd` is odd on `ℝ/ℤ`, so its value at `0` is `0`.

## The route

Mathlib's odd functional equation `HurwitzZeta.hurwitzZetaOdd_one_sub` at `s = 1` gives
`hurwitzZetaOdd x 0 = sinZeta x 1 / π`, so everything reduces to the boundary value of the sine
zeta function, i.e. to the classical sawtooth Fourier series

  `∑_{n ≥ 1} sin (2πnx) / n = π (1/2 − x)`   (`tendsto_sum_sin_div_nat`),

together with a bridge from that conditionally convergent series to the analytic continuation
`sinZeta x 1`.  Both halves run off the same elementary estimate, **Abel's inequality**
(`abs_sum_mul_le_of_bounded`): if the partial sums of `u` are bounded by `B` and `b` is
nonnegative and antitone, then `|∑_{n < M} u n * b n| ≤ B * b 0`.

* §1 Abel's inequality, and its shifted form (a tail bound).
* §2 `tendsto_tsum_div_rpow`: an Abel limit theorem for Dirichlet series with bounded partial
  sums — `∑ u n / (n+1)^σ → ∑ u n / (n+1)` as `σ → 1⁺`.  This is the bridge mathlib lacks, and it
  is what lets a conditionally convergent series reach the analytic continuation.
* §3 the geometry of `1 − e^{2πix}` (polar form, argument, bounded partial sums of `sin`).
* §4 the sawtooth series itself: Dirichlet's test gives convergence, and mathlib's Abel limit
  theorem (`Real.tendsto_tsum_powerSeries_nhdsWithin_lt`) transfers the value from the power
  series `∑ z^n / n = −log (1 − z)`.
* §5 `sinZeta x 1 = π (1/2 − x)`, then `hurwitzZetaOdd_apply_zero`, and — combining with mathlib's
  `hurwitzZetaEven_apply_zero` — the full `hurwitzZeta_apply_zero : hurwitzZeta x 0 = 1/2 − x`.
* §6 `sawtoothOdd`, and the unconditional instances of the conditional chain of `LandauOdd`.

Nothing in §§1–5 is specific to the Salt program: they are stated for mathlib and could be
upstreamed verbatim (`hurwitzZetaOdd_apply_zero` is exactly mathlib's missing `k = 0` case, and
`hurwitzZeta_apply_zero` closes the TODO of `HurwitzZetaValues.lean` — on `Ioo 0 1`; see the note
there about the endpoint `x = 0`, where the `k = 0` formula genuinely fails).
-/

namespace NT0373Boundary

open Complex Filter Topology Finset

open scoped Real

/-! ## §1 — Abel's inequality -/

section AbelInequality

variable {u b : ℕ → ℝ} {B : ℝ}

/-- **Abel's inequality.**  If the partial sums of `u` are bounded by `B` and `b` is a
nonnegative antitone sequence, then `|∑_{n < M} u n * b n| ≤ B * b 0`. -/
theorem abs_sum_mul_le_of_bounded (hS : ∀ N, |∑ n ∈ range N, u n| ≤ B)
    (hb0 : ∀ n, 0 ≤ b n) (hbanti : Antitone b) (M : ℕ) :
    |∑ n ∈ range M, u n * b n| ≤ B * b 0 := by
  have hB : (0 : ℝ) ≤ B := by simpa using hS 0
  have key : ∑ n ∈ range M, u n * b n =
      b (M - 1) * (∑ i ∈ range M, u i)
        - ∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j := by
    have h := Finset.sum_range_by_parts b u M
    simp only [smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have h1 : |b (M - 1) * ∑ i ∈ range M, u i| ≤ B * b (M - 1) := by
    rw [abs_mul, abs_of_nonneg (hb0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS M) (hb0 _)
  have h2 : |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
      ≤ B * (b 0 - b (M - 1)) := by
    calc |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
        ≤ ∑ i ∈ range (M - 1), |(b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (M - 1), (b i - b (i + 1)) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hbanti (Nat.le_succ i))), neg_sub]
          exact mul_le_mul_of_nonneg_left (hS _) (by linarith [hbanti (Nat.le_succ i)])
      _ = (b 0 - b (M - 1)) * B := by rw [← Finset.sum_mul, Finset.sum_range_sub' b (M - 1)]
      _ = B * (b 0 - b (M - 1)) := mul_comm _ _
  rw [key]
  calc |b (M - 1) * (∑ i ∈ range M, u i)
        - ∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
      ≤ |b (M - 1) * ∑ i ∈ range M, u i|
        + |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j| := abs_sub _ _
    _ ≤ B * b (M - 1) + B * (b 0 - b (M - 1)) := add_le_add h1 h2
    _ = B * b 0 := by ring

/-- The tail form of Abel's inequality: the block of the series starting at `N` is bounded by
`2 B b N`. -/
theorem abs_sum_shift_mul_le_of_bounded (hS : ∀ N, |∑ n ∈ range N, u n| ≤ B)
    (hb0 : ∀ n, 0 ≤ b n) (hbanti : Antitone b) (N M : ℕ) :
    |∑ n ∈ range M, u (n + N) * b (n + N)| ≤ 2 * B * b N := by
  have hS' : ∀ K, |∑ n ∈ range K, u (n + N)| ≤ 2 * B := by
    intro K
    have e1 : ∑ n ∈ Finset.Ico N (N + K), u n = ∑ n ∈ range K, u (n + N) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    have e2 : ∑ n ∈ range N, u n + ∑ n ∈ Finset.Ico N (N + K), u n = ∑ n ∈ range (N + K), u n :=
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N K)
    have e3 : ∑ n ∈ range K, u (n + N) = (∑ n ∈ range (N + K), u n) - ∑ n ∈ range N, u n := by
      rw [← e1, ← e2]; ring
    rw [e3]
    calc |(∑ n ∈ range (N + K), u n) - ∑ n ∈ range N, u n|
        ≤ |∑ n ∈ range (N + K), u n| + |∑ n ∈ range N, u n| := abs_sub _ _
      _ ≤ B + B := add_le_add (hS _) (hS _)
      _ = 2 * B := by ring
  have h := abs_sum_mul_le_of_bounded (u := fun n => u (n + N)) (b := fun n => b (n + N)) hS'
    (fun n => hb0 _) (fun i j hij => hbanti (by omega)) M
  simpa using h

end AbelInequality

/-! ## §2 — an Abel limit theorem for Dirichlet series

A Dirichlet series whose coefficients have bounded partial sums converges absolutely for `σ > 1`,
and its value there tends, as `σ → 1⁺`, to the (conditionally convergent) sum at `σ = 1`.  The
proof is three ε-thirds: the tails at `σ` and at `1` are each `≤ 2B/(N+1)` by Abel's inequality,
and the head is a finite sum, hence continuous in `σ`. -/

set_option maxHeartbeats 400000 in
-- one long ε-argument (two tail bounds, a head continuity, and the `key` split) in a single
-- declaration; splitting it would mean threading a dozen hypotheses through helper lemmas
/-- **Abel's limit theorem for Dirichlet series.** -/
theorem tendsto_tsum_div_rpow {u : ℕ → ℝ} {B T : ℝ}
    (hS : ∀ N, |∑ n ∈ range N, u n| ≤ B)
    (hT : Tendsto (fun N => ∑ n ∈ range N, u n / ((n : ℝ) + 1)) atTop (𝓝 T)) :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, u n / ((n : ℝ) + 1) ^ σ) (𝓝[>] (1 : ℝ)) (𝓝 T) := by
  have hB : (0 : ℝ) ≤ B := by simpa using hS 0
  set b : ℝ → ℕ → ℝ := fun σ n => (((n : ℝ) + 1) ^ σ)⁻¹ with hbdef
  have hbpos : ∀ σ : ℝ, ∀ n, 0 < b σ n := fun σ n => by
    simp only [hbdef]
    positivity
  have hbanti : ∀ σ : ℝ, 0 ≤ σ → Antitone (b σ) := by
    intro σ hσ i j hij
    simp only [hbdef]
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
      (Real.rpow_le_rpow (by positivity) hij' hσ)
  have hbone : ∀ n : ℕ, b 1 n = 1 / ((n : ℝ) + 1) := by
    intro n
    simp [hbdef, Real.rpow_one, one_div]
  have hble : ∀ σ : ℝ, 1 ≤ σ → ∀ n : ℕ, b σ n ≤ 1 / ((n : ℝ) + 1) := by
    intro σ hσ n
    have h1 : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ σ :=
      Real.rpow_le_rpow_of_exponent_le (by simp) hσ
    rw [Real.rpow_one] at h1
    simp only [hbdef, one_div]
    exact inv_anti₀ (by positivity) h1
  have hu2 : ∀ n, |u n| ≤ 2 * B := by
    intro n
    have h1 : u n = (∑ k ∈ range (n + 1), u k) - ∑ k ∈ range n, u k := by
      rw [Finset.sum_range_succ]; ring
    rw [h1]
    calc |(∑ k ∈ range (n + 1), u k) - ∑ k ∈ range n, u k|
        ≤ |∑ k ∈ range (n + 1), u k| + |∑ k ∈ range n, u k| := abs_sub _ _
      _ ≤ B + B := add_le_add (hS _) (hS _)
      _ = 2 * B := by ring
  have hsummable : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => u n / ((n : ℝ) + 1) ^ σ) := by
    intro σ hσ
    have hg : Summable (fun n : ℕ => 2 * B * b σ n) := by
      refine Summable.mul_left _ ?_
      have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) := Real.summable_one_div_nat_rpow.mpr hσ
      have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ σ) :=
        (summable_nat_add_iff 1).mpr h0
      refine h1.congr fun n => ?_
      simp only [hbdef, one_div]
      push_cast
      rfl
    refine Summable.of_norm_bounded hg fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) σ),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hu2 n) (le_of_lt (hbpos σ n))
  -- the tail at exponent `σ`
  have htail : ∀ σ : ℝ, 1 < σ → ∀ N : ℕ,
      |∑' i : ℕ, u (i + N) / (((i + N : ℕ) : ℝ) + 1) ^ σ| ≤ 2 * B * b σ N := by
    intro σ hσ N
    have hsh : Summable (fun i : ℕ => u (i + N) / (((i + N : ℕ) : ℝ) + 1) ^ σ) :=
      (summable_nat_add_iff N).mpr (hsummable σ hσ)
    refine le_of_tendsto hsh.hasSum.tendsto_sum_nat.abs (Eventually.of_forall fun M => ?_)
    have heq : ∑ i ∈ range M, u (i + N) / (((i + N : ℕ) : ℝ) + 1) ^ σ
        = ∑ i ∈ range M, u (i + N) * b σ (i + N) :=
      Finset.sum_congr rfl fun i _ => by simp only [hbdef, div_eq_mul_inv]
    rw [heq]
    exact abs_sum_shift_mul_le_of_bounded (u := u) (b := b σ) hS
      (fun n => (hbpos σ n).le) (hbanti σ (by linarith)) N M
  -- the tail at exponent `1`
  have htail1 : ∀ N : ℕ, |T - ∑ n ∈ range N, u n / ((n : ℝ) + 1)| ≤ 2 * B * b 1 N := by
    intro N
    have hlim : Tendsto (fun M => (∑ n ∈ range (M + N), u n / ((n : ℝ) + 1))
        - ∑ n ∈ range N, u n / ((n : ℝ) + 1)) atTop
        (𝓝 (T - ∑ n ∈ range N, u n / ((n : ℝ) + 1))) :=
      Tendsto.sub_const (hT.comp (Filter.tendsto_add_atTop_nat N)) _
    refine le_of_tendsto hlim.abs (Eventually.of_forall fun M => ?_)
    have e1 : ∑ n ∈ Finset.Ico N (M + N), u n / ((n : ℝ) + 1)
        = ∑ i ∈ range M, u (i + N) * b 1 (i + N) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hbone, mul_one_div, add_comm N i]
    have e2 : ∑ n ∈ range N, u n / ((n : ℝ) + 1)
        + ∑ n ∈ Finset.Ico N (M + N), u n / ((n : ℝ) + 1)
        = ∑ n ∈ range (M + N), u n / ((n : ℝ) + 1) :=
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_left N M)
    have e3 : (∑ n ∈ range (M + N), u n / ((n : ℝ) + 1)) - ∑ n ∈ range N, u n / ((n : ℝ) + 1)
        = ∑ i ∈ range M, u (i + N) * b 1 (i + N) := by
      rw [← e2, ← e1]; ring
    rw [e3]
    exact abs_sum_shift_mul_le_of_bounded (u := u) (b := b 1) hS
      (fun n => (hbpos 1 n).le) (hbanti 1 zero_le_one) N M
  -- the head/tail split
  have key : ∀ (N : ℕ) (σ : ℝ), 1 < σ →
      |(∑' n : ℕ, u n / ((n : ℝ) + 1) ^ σ) - T|
        ≤ |(∑ n ∈ range N, u n / ((n : ℝ) + 1) ^ σ) - ∑ n ∈ range N, u n / ((n : ℝ) + 1)|
          + 4 * B * (1 / ((N : ℝ) + 1)) := by
    intro N σ hσ
    have hsplit := (hsummable σ hσ).sum_add_tsum_nat_add N
    set A := ∑ n ∈ range N, u n / ((n : ℝ) + 1) ^ σ with hA
    set C := ∑ n ∈ range N, u n / ((n : ℝ) + 1) with hC
    set R := ∑' i : ℕ, u (i + N) / (((i + N : ℕ) : ℝ) + 1) ^ σ with hR
    have h1 : (∑' n : ℕ, u n / ((n : ℝ) + 1) ^ σ) = A + R := hsplit.symm
    have h2 : |R| ≤ 2 * B * b σ N := htail σ hσ N
    have h3 : |T - C| ≤ 2 * B * b 1 N := htail1 N
    have h4 : 2 * B * b σ N + 2 * B * b 1 N ≤ 4 * B * (1 / ((N : ℝ) + 1)) := by
      have hσ1 : b σ N ≤ 1 / ((N : ℝ) + 1) := hble σ hσ.le N
      have h11 : b 1 N = 1 / ((N : ℝ) + 1) := hbone N
      have hstep : 2 * B * b σ N ≤ 2 * B * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hσ1 (by linarith)
      rw [h11] at *
      linarith
    have h5 : A + R - T = (A - C) + R - (T - C) := by ring
    rw [h1, h5]
    calc |(A - C) + R - (T - C)| ≤ |(A - C) + R| + |T - C| := abs_sub _ _
      _ ≤ (|A - C| + |R|) + |T - C| := by gcongr; exact abs_add_le _ _
      _ ≤ |A - C| + (2 * B * b σ N + 2 * B * b 1 N) := by linarith
      _ ≤ |A - C| + 4 * B * (1 / ((N : ℝ) + 1)) := by linarith
  -- the ε argument
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 * B * (1 / ((N : ℝ) + 1)) < ε / 2 := by
    have h0 : Tendsto (fun N : ℕ => 4 * B * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * B)
      rwa [mul_zero] at h
    exact (h0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
  have hhead : ContinuousAt (fun σ : ℝ => ∑ n ∈ range N, u n / ((n : ℝ) + 1) ^ σ) 1 := by
    refine Continuous.continuousAt (continuous_finset_sum _ fun n _ => ?_)
    refine continuous_const.div ?_ (fun σ => by positivity)
    exact continuous_iff_continuousAt.mpr fun σ => Real.continuousAt_const_rpow (by positivity)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hhead (ε / 2) (by positivity)
  refine ⟨δ, hδ0, fun σ hσmem hσdist => ?_⟩
  have hσ : 1 < σ := hσmem
  have hd : |(∑ n ∈ range N, u n / ((n : ℝ) + 1) ^ σ)
      - ∑ n ∈ range N, u n / ((n : ℝ) + 1)| < ε / 2 := by
    have h := hδ hσdist
    rw [Real.dist_eq] at h
    have he : ∑ n ∈ range N, u n / ((n : ℝ) + 1) ^ (1 : ℝ)
        = ∑ n ∈ range N, u n / ((n : ℝ) + 1) :=
      Finset.sum_congr rfl fun n _ => by rw [Real.rpow_one]
    rw [← he]
    exact h
  rw [Real.dist_eq]
  linarith [key N σ hσ]

/-! ## §3 — the geometry of `1 − e^{2πix}` -/

section Geometry

variable {x : ℝ}

/-- The `n`-th power of `e^{2πix}` has imaginary part `sin (2πnx)`. -/
theorem exp_pow_im (x : ℝ) (n : ℕ) :
    ((Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)) ^ n).im = Real.sin (2 * Real.pi * x * n) := by
  rw [← Complex.exp_nat_mul,
    show ((n : ℂ) * (((2 * Real.pi * x : ℝ) : ℂ) * I))
      = (((2 * Real.pi * x * n : ℝ) : ℂ)) * I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

/-- `sin (πx) > 0` on `(0,1)`. -/
theorem sin_pi_mul_pos (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * x) := by
  obtain ⟨hx0, hx1⟩ := hx
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  nlinarith only [hx1, Real.pi_pos]

/-- The half-angle identity `1 − cos (2πx) = 2 sin²(πx)`. -/
theorem one_sub_cos_two_pi_mul (x : ℝ) :
    1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

/-- **The polar form of `1 − e^{2πix}`** for `x ∈ (0,1)`: modulus `2 sin (πx) > 0`, argument
`πx − π/2 ∈ (−π/2, π/2)`. -/
theorem one_sub_exp_eq (x : ℝ) :
    1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)
      = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ)
        * (Complex.cos ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ)
          + Complex.sin ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * I) := by
  have h1 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    linarith [one_sub_cos_two_pi_mul x]
  have h2 : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, h1, h2]
  push_cast
  ring

theorem norm_one_sub_exp (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)‖ = 2 * Real.sin (Real.pi * x) := by
  rw [one_sub_exp_eq x, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith [sin_pi_mul_pos hx])]

theorem exp_ne_one (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) ≠ 1 := by
  intro h
  have hn := norm_one_sub_exp hx
  rw [h, sub_self, norm_zero] at hn
  linarith [sin_pi_mul_pos hx]

/-- **The partial sums of `sin (2πnx)` are bounded**, uniformly in `N`. -/
theorem abs_sum_sin_le (hx : x ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    |∑ n ∈ range N, Real.sin (2 * Real.pi * x * n)| ≤ 1 / Real.sin (Real.pi * x) := by
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hzne : z ≠ 1 := exp_ne_one hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have heq : ∑ n ∈ range N, Real.sin (2 * Real.pi * x * n) = (∑ n ∈ range N, z ^ n).im := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun n _ => (exp_pow_im x n).symm
  rw [heq]
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [geom_sum_eq hzne, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, hnz, one_pow, norm_one]
    norm_num
  have hden : ‖z - 1‖ = 2 * Real.sin (Real.pi * x) := by
    rw [← norm_neg, neg_sub]
    exact norm_one_sub_exp hx
  rw [hden, div_le_div_iff₀ (by linarith) hsin]
  nlinarith only [hsin, hnum]

/-- The `n`-th power of `e^{2πix}` has real part `cos (2πnx)`. -/
theorem exp_pow_re (x : ℝ) (n : ℕ) :
    ((Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)) ^ n).re
      = Real.cos (2 * Real.pi * x * n) := by
  rw [← Complex.exp_nat_mul,
    show ((n : ℂ) * (((2 * Real.pi * x : ℝ) : ℂ) * I))
      = (((2 * Real.pi * x * n : ℝ) : ℂ)) * I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- **The partial sums of `cos (2πnx)` are bounded**, uniformly in `N`. -/
theorem abs_sum_cos_le (hx : x ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    |∑ n ∈ range N, Real.cos (2 * Real.pi * x * n)| ≤ 1 / Real.sin (Real.pi * x) := by
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hzne : z ≠ 1 := exp_ne_one hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have heq : ∑ n ∈ range N, Real.cos (2 * Real.pi * x * n)
      = (∑ n ∈ range N, z ^ n).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => (exp_pow_re x n).symm
  rw [heq]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [geom_sum_eq hzne, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, hnz, one_pow, norm_one]
    norm_num
  have hden : ‖z - 1‖ = 2 * Real.sin (Real.pi * x) := by
    rw [← norm_neg, neg_sub]
    exact norm_one_sub_exp hx
  rw [hden, div_le_div_iff₀ (by linarith) hsin]
  nlinarith only [hsin, hnum]


end Geometry

/-! ## §4 — the sawtooth Fourier series -/

/-- **The sawtooth Fourier series** `∑_{n ≥ 1} sin (2πnx) / n = π (1/2 − x)` on `(0,1)`, stated as
a limit of partial sums: the series is only conditionally convergent, so this is deliberately NOT
a `tsum` statement. -/
theorem tendsto_sum_sin_div_nat {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N => ∑ n ∈ range N, Real.sin (2 * Real.pi * x * n) / n) atTop
      (𝓝 (Real.pi * (1 / 2 - x))) := by
  set c : ℕ → ℝ := fun n => Real.sin (2 * Real.pi * x * n) with hc
  set f : ℕ → ℝ := fun n => c n / n with hf
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- Step 1: convergence, by Dirichlet's test.
  have hbdd : ∀ n : ℕ, ‖∑ i ∈ range n, c (i + 1)‖ ≤ 1 / Real.sin (Real.pi * x) := by
    intro n
    have h : ∑ i ∈ range n, c (i + 1) = ∑ i ∈ range (n + 1), c i := by
      rw [Finset.sum_range_succ' c n]
      simp [hc]
    rw [Real.norm_eq_abs, h]
    exact abs_sum_sin_le hx (n + 1)
  have hanti : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
    intro i j hij
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    simp only [one_div]
    exact inv_anti₀ (by positivity) hij'
  have hzero : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hbdd
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  simp only [smul_eq_mul] at hT
  have hTf : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 T) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine hT.congr fun N => ?_
    rw [Finset.sum_range_succ' f N]
    have h0 : f 0 = 0 := by simp [hf, hc]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    push_cast
    ring
  -- Step 2: Abel's limit theorem transfers the value from the power series.
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hTf
  have hval : ∀ r : ℝ, |r| < 1 →
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).im := by
    intro r hr
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hnz, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    have H2 := Complex.hasSum_im (Complex.hasSum_taylorSeries_neg_log hnorm)
    have hcongr : ∀ n : ℕ, (((r : ℂ) * z) ^ n / (n : ℂ)).im = f n * r ^ n := by
      intro n
      have e : ((r : ℂ) * z) ^ n / (n : ℂ) = (((r ^ n / n : ℝ)) : ℂ) * z ^ n := by
        push_cast
        ring
      rw [e, Complex.im_ofReal_mul, exp_pow_im x n]
      simp only [hf, hc]
      ring
    have H3 : HasSum (fun n : ℕ => f n * r ^ n) (-(Complex.log (1 - (r : ℂ) * z))).im :=
      H2.congr_fun fun n => (hcongr n).symm
    rw [H3.tsum_eq, Complex.neg_im]
  have heventually : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).im := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), -1 < r :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
    filter_upwards [h1, h2] with r hr1 hr2
    exact hval r (abs_lt.mpr ⟨hr2, hr1⟩)
  have habel' : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) (𝓝[<] (1 : ℝ)) (𝓝 T) :=
    habel.congr' heventually
  -- Step 3: the limit of the right-hand side, by continuity of `log` at `1 − z`.
  have hpolar : 1 - z = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ)
      * (Complex.cos ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ)
        + Complex.sin ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * I) := one_sub_exp_eq x
  have hre : (1 - z).re = 1 - Real.cos (2 * Real.pi * x) := by
    rw [hz, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have hslit : (1 - z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [hre, one_sub_cos_two_pi_mul]
    positivity
  have hcont : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) (𝓝[<] (1 : ℝ))
      (𝓝 (-(Complex.log (1 - z)).im)) := by
    have h1 : ContinuousAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * z) 1 :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h2 : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * z)) 1 := by
      refine h1.clog ?_
      rw [Complex.ofReal_one, one_mul]
      exact hslit
    have h3 : ContinuousAt (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) 1 :=
      ContinuousAt.neg (ContinuousAt.comp (g := Complex.im)
        Complex.continuous_im.continuousAt h2)
    have h4 := (h3.continuousWithinAt (s := Set.Iio (1 : ℝ))).tendsto
    rw [Complex.ofReal_one, one_mul] at h4
    exact h4
  -- Step 4: the argument of `1 − z`.
  have harg : (Complex.log (1 - z)).im = Real.pi * x - Real.pi / 2 := by
    rw [Complex.log_im, hpolar]
    refine Complex.arg_mul_cos_add_sin_mul_I (by linarith) (Set.mem_Ioc.mpr ⟨?_, ?_⟩)
    · nlinarith only [Real.pi_pos, hx.1]
    · nlinarith only [Real.pi_pos, hx.2, hx.1]
  have hTval : T = Real.pi * (1 / 2 - x) := by
    have h := tendsto_nhds_unique habel' hcont
    rw [harg] at h
    linarith
  rw [← hTval]
  exact hTf

/-! ## §5 — the boundary value of `sinZeta`, and mathlib's missing `k = 0` case -/

/-- **The boundary value of the sine zeta function**: `sinZeta x 1 = π (1/2 − x)` for
`x ∈ (0,1)`.  This is the `k = 0` case of `HurwitzZeta.sinZeta_two_mul_nat_add_one`, which mathlib
states only for `k ≠ 0`. -/
theorem sinZeta_apply_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.sinZeta (x : UnitAddCircle) 1 = ((Real.pi * (1 / 2 - x) : ℝ) : ℂ) := by
  set c : ℕ → ℝ := fun n => Real.sin (2 * Real.pi * x * n) with hc
  set T : ℝ := Real.pi * (1 / 2 - x) with hTdef
  have hc0 : c 0 = 0 := by simp [hc]
  -- (a) absolute convergence for `σ > 1`
  have hsummable : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => c n / (n : ℝ) ^ σ) := by
    intro σ hσ
    refine Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr hσ) fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0, Real.zero_rpow (by linarith : σ ≠ 0)]
    · have hpos : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
      have habs : |c n| ≤ 1 := by
        simp only [hc]
        exact Real.abs_sin_le_one _
      rw [div_le_div_iff₀ hpos hpos]
      nlinarith only [hpos, habs]
  -- (b) the Dirichlet series tends to `T` as `σ → 1⁺`
  have hshiftsum : ∀ σ : ℝ, 1 < σ →
      ∑' n : ℕ, c n / (n : ℝ) ^ σ = ∑' n : ℕ, c (n + 1) / ((n : ℝ) + 1) ^ σ := by
    intro σ hσ
    rw [(hsummable σ hσ).tsum_eq_zero_add]
    have h0 : c 0 / (((0 : ℕ) : ℝ)) ^ σ = 0 := by simp [hc0]
    rw [h0, zero_add]
    exact tsum_congr fun n => by push_cast; ring_nf
  have hlim : Tendsto (fun σ : ℝ => ∑' n : ℕ, c n / (n : ℝ) ^ σ) (𝓝[>] (1 : ℝ)) (𝓝 T) := by
    have hS : ∀ N, |∑ n ∈ range N, c (n + 1)| ≤ 1 / Real.sin (Real.pi * x) := by
      intro N
      have h : ∑ i ∈ range N, c (i + 1) = ∑ i ∈ range (N + 1), c i := by
        rw [Finset.sum_range_succ' c N]
        simp [hc]
      rw [h]
      exact abs_sum_sin_le hx (N + 1)
    have hTT : Tendsto (fun N => ∑ n ∈ range N, c (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 T) := by
      have hbase := tendsto_sum_sin_div_nat hx
      rw [← Filter.tendsto_add_atTop_iff_nat 1] at hbase
      refine hbase.congr fun N => ?_
      rw [Finset.sum_range_succ' (fun n : ℕ => Real.sin (2 * Real.pi * x * n) / n) N]
      simp only [Nat.cast_zero, mul_zero, Real.sin_zero, zero_div, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp only [hc]; push_cast; ring
    have hmain := tendsto_tsum_div_rpow hS hTT
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hshiftsum σ hσ).symm
  -- (c) the same limit, computed through the analytic continuation
  have hcast : ∀ σ : ℝ, 1 < σ →
      HurwitzZeta.sinZeta (x : UnitAddCircle) (σ : ℂ)
        = ((∑' n : ℕ, c n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    intro σ hσ
    have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
    have H := HurwitzZeta.hasSum_nat_sinZeta x hs
    have H2 : HasSum (fun n : ℕ => ((c n / (n : ℝ) ^ σ : ℝ) : ℂ))
        (((∑' n : ℕ, c n / (n : ℝ) ^ σ : ℝ) : ℂ)) :=
      Complex.hasSum_ofReal.mpr (hsummable σ hσ).hasSum
    refine H.unique (H2.congr_fun fun n => ?_)
    rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast
  have hcont : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta (x : UnitAddCircle) (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (HurwitzZeta.sinZeta (x : UnitAddCircle) 1)) := by
    have h2 : ContinuousAt (HurwitzZeta.sinZeta (x : UnitAddCircle)) (((1 : ℝ) : ℂ)) :=
      (HurwitzZeta.differentiableAt_sinZeta _).continuous.continuousAt
    have h1 : ContinuousAt (fun σ : ℝ => HurwitzZeta.sinZeta (x : UnitAddCircle) (σ : ℂ)) 1 :=
      h2.comp Complex.continuous_ofReal.continuousAt
    have h3 := h1.continuousWithinAt (s := Set.Ioi (1 : ℝ))
    simpa using h3.tendsto
  have hcont2 : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta (x : UnitAddCircle) (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 ((T : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.continuousAt (x := T)).tendsto.comp hlim
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hcast σ hσ).symm
  exact tendsto_nhds_unique hcont hcont2

/-- **Mathlib's missing `k = 0` case, odd part**: `hurwitzZetaOdd x 0 = 1/2 − x` on `(0,1)`.
The functional equation `hurwitzZetaOdd_one_sub` at `s = 1` reduces it to `sinZeta x 1`. -/
theorem hurwitzZetaOdd_apply_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (x : UnitAddCircle) 0 = 1 / 2 - (x : ℂ) := by
  have hs : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h1 := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfe := HurwitzZeta.hurwitzZetaOdd_one_sub (x : UnitAddCircle) hs
  rw [show (1 : ℂ) - 1 = 0 by ring] at hfe
  rw [hfe, sinZeta_apply_one hx, Complex.cpow_neg_one, Complex.Gamma_one,
    show ((Real.pi : ℂ) * 1 / 2) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The coercion `ℝ → ℝ/ℤ` is nonzero on `(0,1)`. -/
theorem coe_unitAddCircle_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ((x : UnitAddCircle)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  obtain ⟨h0, h1⟩ := hx
  rw [← hn] at h0 h1
  have hp : (0 : ℤ) < n := by exact_mod_cast h0
  have hq : n < 1 := by exact_mod_cast h1
  omega

/-- **Mathlib's missing `k = 0` case, in full**: `hurwitzZeta x 0 = 1/2 − x` on `(0,1)`, i.e. the
`k = 0` instance of `HurwitzZeta.hurwitzZeta_neg_nat` (whose value there is
`−bernoulli₁(x) = 1/2 − x`).  Note the interval: mathlib states `hurwitzZeta_neg_nat` on the CLOSED
`Icc 0 1`, but at `k = 0` the left endpoint fails (`hurwitzZeta 0 0 = riemannZeta 0 = −1/2`, not
`1/2`), because the even part jumps there (`hurwitzZetaEven_apply_zero`).  The correct `k = 0`
domain is `Ioc 0 1`; `Ioo 0 1` is what the odd half supports and all the present application
needs. -/
theorem hurwitzZeta_apply_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - (x : ℂ) := by
  rw [HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZetaEven_apply_zero,
    if_neg (coe_unitAddCircle_ne_zero hx), hurwitzZetaOdd_apply_zero hx, zero_add]

/-! ## §5b — the cosine twins: the boundary value of `cosZeta`

The `cos` counterparts of §4 and §5.  `cosZeta_apply_one` is genuinely absent from mathlib
and is NOT a template port of its sine sibling: `cosZeta` is not entire — at `a = 0` it IS
`ζ`, whose pole sits at the very `s = 1` being evaluated — so the proof must discharge
`(x : UnitAddCircle) ≠ 0`, an obligation the sine template never incurs.  That asymmetry is
the even/odd split this campaign runs on. -/

/-- **The cosine companion of the sawtooth series** `∑_{n ≥ 1} cos (2πnx) / n = −log (2 sin πx)`
on `(0,1)`, stated as a limit of partial sums: conditionally convergent, so deliberately NOT a
`tsum`.

Template: `tendsto_sum_sin_div_nat` (:358), step for step, with `re` for `im` — EXCEPT step 4,
which is *shorter* here. The sine proof must compute an **argument** (polar form, then
`arg_mul_cos_add_sin_mul_I` with two `nlinarith` side goals); `Complex.log_re` gives
`log ‖1 − z‖` directly, and `‖1 − z‖ = 2 sin (πx)` is the already-landed `norm_one_sub_exp`. -/
theorem tendsto_sum_cos_div_nat {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N => ∑ n ∈ range N, Real.cos (2 * Real.pi * x * n) / n) atTop
      (𝓝 (-Real.log (2 * Real.sin (Real.pi * x)))) := by
  set c : ℕ → ℝ := fun n => Real.cos (2 * Real.pi * x * n) with hc
  set f : ℕ → ℝ := fun n => c n / n with hf
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- Step 1: convergence, by Dirichlet's test.  (Consumes E0.)
  -- NB the small end: `c 0 = cos 0 = 1`, not `0` as in the sine template, so the shifted sum is
  -- `S_{n+1} − 1` and E0's bound does NOT transfer verbatim.  Dirichlet's test needs only SOME
  -- uniform bound (the value of `T` comes from Abel, never from here), so `+ 1` is free.
  have hbdd : ∀ n : ℕ, ‖∑ i ∈ range n, c (i + 1)‖ ≤ 1 / Real.sin (Real.pi * x) + 1 := by
    intro n
    have h : ∑ i ∈ range n, c (i + 1) = ∑ i ∈ range (n + 1), c i - 1 := by
      rw [Finset.sum_range_succ' c n]
      simp [hc]
    rw [Real.norm_eq_abs, h]
    have hb := abs_sum_cos_le hx (n + 1)
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  have hanti : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
    intro i j hij
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    simp only [one_div]
    exact inv_anti₀ (by positivity) hij'
  have hzero : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hbdd
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  simp only [smul_eq_mul] at hT
  have hTf : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 T) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine hT.congr fun N => ?_
    rw [Finset.sum_range_succ' f N]
    have h0 : f 0 = 0 := by simp [hf, hc]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    push_cast
    ring
  -- Step 2: Abel's limit theorem transfers the value from the power series.
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hTf
  have hval : ∀ r : ℝ, |r| < 1 →
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).re := by
    intro r hr
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hnz, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    have H2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hnorm)
    have hcongr : ∀ n : ℕ, (((r : ℂ) * z) ^ n / (n : ℂ)).re = f n * r ^ n := by
      intro n
      have e : ((r : ℂ) * z) ^ n / (n : ℂ) = (((r ^ n / n : ℝ)) : ℂ) * z ^ n := by
        push_cast
        ring
      rw [e, Complex.re_ofReal_mul, exp_pow_re x n]
      simp only [hf, hc]
      ring
    have H3 : HasSum (fun n : ℕ => f n * r ^ n) (-(Complex.log (1 - (r : ℂ) * z))).re :=
      H2.congr_fun fun n => (hcongr n).symm
    rw [H3.tsum_eq, Complex.neg_re]
  have heventually : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).re := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), -1 < r :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
    filter_upwards [h1, h2] with r hr1 hr2
    exact hval r (abs_lt.mpr ⟨hr2, hr1⟩)
  have habel' : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).re) (𝓝[<] (1 : ℝ)) (𝓝 T) :=
    habel.congr' heventually
  -- Step 3: the limit of the right-hand side, by continuity of `log` at `1 − z`.
  have hre : (1 - z).re = 1 - Real.cos (2 * Real.pi * x) := by
    rw [hz, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have hslit : (1 - z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [hre, one_sub_cos_two_pi_mul]
    positivity
  have hcont : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (-(Complex.log (1 - z)).re)) := by
    have h1 : ContinuousAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * z) 1 :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h2 : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * z)) 1 := by
      refine h1.clog ?_
      rw [Complex.ofReal_one, one_mul]
      exact hslit
    have h3 : ContinuousAt (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).re) 1 :=
      ContinuousAt.neg (ContinuousAt.comp (g := Complex.re)
        Complex.continuous_re.continuousAt h2)
    have h4 := (h3.continuousWithinAt (s := Set.Iio (1 : ℝ))).tendsto
    rw [Complex.ofReal_one, one_mul] at h4
    exact h4
  -- Step 4: the MODULUS of `1 − z` — two lines, where the sine twin needs an argument.
  have hlogre : (Complex.log (1 - z)).re = Real.log (2 * Real.sin (Real.pi * x)) := by
    rw [Complex.log_re, norm_one_sub_exp hx]
  have hTval : T = -Real.log (2 * Real.sin (Real.pi * x)) := by
    have h := tendsto_nhds_unique habel' hcont
    rw [hlogre] at h
    linarith
  rw [← hTval]
  exact hTf

/-- **The boundary value of the cosine zeta function**: `cosZeta x 1 = −log (2 sin πx)` for
`x ∈ (0,1)`.  The `k = 0` case, absent from mathlib as priced.

⚠️ This is NOT the sine template with `cos` written in.  `cosZeta` is not entire: at `a = 0` it is
`ζ`, whose pole sits at exactly the `s = 1` this theorem evaluates.  mathlib's signatures record
that asymmetry — `differentiableAt_sinZeta (a) : Differentiable ℂ (sinZeta a)` (everywhere, despite
the name) versus `differentiableAt_cosZeta (a) {s} (hs' : s ≠ 1 ∨ a ≠ 0) : DifferentiableAt ℂ … s`
— so the port must discharge `(x : UnitAddCircle) ≠ 0` and use `.continuousAt`, not
`.continuous.continuousAt`.  The same even/odd parity asymmetry the campaign runs on. -/
theorem cosZeta_apply_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.cosZeta (x : UnitAddCircle) 1
      = ((-Real.log (2 * Real.sin (Real.pi * x)) : ℝ) : ℂ) := by
  set c : ℕ → ℝ := fun n => Real.cos (2 * Real.pi * x * n) with hc
  set T : ℝ := -Real.log (2 * Real.sin (Real.pi * x)) with hTdef
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have hc0 : c 0 = 1 := by simp [hc]
  -- the obligation the sine template never incurs: `ζ`'s pole is at this very point.
  have hane : (x : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (Set.mem_Ico.mpr ⟨le_of_lt hx.1, hx.2⟩)]
    exact ne_of_gt hx.1
  -- (a) absolute convergence for `σ > 1`
  have hsummable : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => c n / (n : ℝ) ^ σ) := by
    intro σ hσ
    refine Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr hσ) fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0, Real.zero_rpow (by linarith : σ ≠ 0)]
    · have hpos : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
      have habs : |c n| ≤ 1 := by
        simp only [hc]
        exact Real.abs_cos_le_one _
      rw [div_le_div_iff₀ hpos hpos]
      nlinarith only [hpos, habs]
  -- (b) the Dirichlet series tends to `T` as `σ → 1⁺`
  have hshiftsum : ∀ σ : ℝ, 1 < σ →
      ∑' n : ℕ, c n / (n : ℝ) ^ σ = ∑' n : ℕ, c (n + 1) / ((n : ℝ) + 1) ^ σ := by
    intro σ hσ
    rw [(hsummable σ hσ).tsum_eq_zero_add]
    have h0 : c 0 / (((0 : ℕ) : ℝ)) ^ σ = 0 := by
      simp [hc0, Real.zero_rpow (by linarith : σ ≠ 0)]
    rw [h0, zero_add]
    exact tsum_congr fun n => by push_cast; ring_nf
  have hlim : Tendsto (fun σ : ℝ => ∑' n : ℕ, c n / (n : ℝ) ^ σ) (𝓝[>] (1 : ℝ)) (𝓝 T) := by
    -- again the small end: `c 0 = 1`, so the shifted sum is `S − 1` and the bound needs `+ 1`.
    have hS : ∀ N, |∑ n ∈ range N, c (n + 1)| ≤ 1 / Real.sin (Real.pi * x) + 1 := by
      intro N
      have h : ∑ i ∈ range N, c (i + 1) = ∑ i ∈ range (N + 1), c i - 1 := by
        rw [Finset.sum_range_succ' c N]
        simp [hc]
      rw [h]
      have hb := abs_sum_cos_le hx (N + 1)
      rw [abs_le] at hb ⊢
      constructor <;> linarith [hb.1, hb.2]
    have hTT : Tendsto (fun N => ∑ n ∈ range N, c (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 T) := by
      have hbase := tendsto_sum_cos_div_nat hx
      rw [← Filter.tendsto_add_atTop_iff_nat 1] at hbase
      refine hbase.congr fun N => ?_
      rw [Finset.sum_range_succ' (fun n : ℕ => Real.cos (2 * Real.pi * x * n) / n) N]
      simp only [Nat.cast_zero, mul_zero, Real.cos_zero, div_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp only [hc]; push_cast; ring
    have hmain := tendsto_tsum_div_rpow hS hTT
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hshiftsum σ hσ).symm
  -- (c) the same limit, computed through the analytic continuation
  have hcast : ∀ σ : ℝ, 1 < σ →
      HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ)
        = ((∑' n : ℕ, c n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    intro σ hσ
    have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
    have H := HurwitzZeta.hasSum_nat_cosZeta x hs
    have H2 : HasSum (fun n : ℕ => ((c n / (n : ℝ) ^ σ : ℝ) : ℂ))
        (((∑' n : ℕ, c n / (n : ℝ) ^ σ : ℝ) : ℂ)) :=
      Complex.hasSum_ofReal.mpr (hsummable σ hσ).hasSum
    refine H.unique (H2.congr_fun fun n => ?_)
    rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast
  have hcont : Tendsto (fun σ : ℝ => HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (HurwitzZeta.cosZeta (x : UnitAddCircle) 1)) := by
    have h2 : ContinuousAt (HurwitzZeta.cosZeta (x : UnitAddCircle)) (((1 : ℝ) : ℂ)) :=
      (HurwitzZeta.differentiableAt_cosZeta _ (Or.inr hane)).continuousAt
    have h1 : ContinuousAt (fun σ : ℝ => HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ)) 1 :=
      h2.comp Complex.continuous_ofReal.continuousAt
    have h3 := h1.continuousWithinAt (s := Set.Ioi (1 : ℝ))
    simpa using h3.tendsto
  have hcont2 : Tendsto (fun σ : ℝ => HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 ((T : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.continuousAt (x := T)).tendsto.comp hlim
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hcast σ hσ).symm
  exact tendsto_nhds_unique hcont hcont2



end NT0373Boundary

/- Inlined proof component: NT0373Basic -/

namespace NT0373Basic

open Complex

theorem primitive_ne_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 3 ≤ q) :
    χ ≠ 1 := by
  intro heq
  have hcon := DirichletCharacter.conductor_one (R := ℂ) (n := q)
    (NeZero.ne q)
  have hprim : DirichletCharacter.conductor χ = q := hχ
  rw [heq, hcon] at hprim
  omega

theorem quadratic_inv_self {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) : χ⁻¹ = χ :=
  hχ.inv

theorem primitive_quadratic_L_one_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (_hreal : χ.IsQuadratic) (hq : 3 ≤ q) :
    DirichletCharacter.LFunction χ 1 ≠ 0 := by
  exact χ.LFunction_apply_one_ne_zero (primitive_ne_one χ hχ hq)

end NT0373Basic

/- Inlined proof component: NT0373LExp -/

namespace NT0373LExp

open Complex HurwitzZeta
open scoped BigOperators ZMod

theorem LFunction_const_mul {q : ℕ} [NeZero q]
    (c : ℂ) (f : ZMod q → ℂ) (s : ℂ) :
    ZMod.LFunction (fun a => c * f a) s = c * ZMod.LFunction f s := by
  unfold ZMod.LFunction
  calc
    _ = q ^ (-s) * (c * ∑ j : ZMod q,
        f j * hurwitzZeta (ZMod.toAddCircle j) s) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by ring

theorem tau_L_eq_expZeta_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (hq : 3 ≤ q) (τ : ℂ)
    (hτ : τ = gaussSum χ ZMod.stdAddChar) :
    τ * DirichletCharacter.LFunction χ 1 =
      ∑ n : ZMod q, χ n * expZeta (ZMod.toAddCircle n) 1 := by
  have hzero : χ (0 : ZMod q) = 0 := χ.map_zero' (by omega)
  have hdft (k : ZMod q) :
      𝓕 χ k = χ (-1) * τ * χ k := by
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hquad.inv, hτ]
    rw [show -k = (-1) * k by ring, map_mul]
    ring
  have hL := ZMod.LFunction_dft (χ : ZMod q → ℂ) (s := (1 : ℂ)) (Or.inl hzero)
  rw [show (𝓕 χ : ZMod q → ℂ) = fun k => χ (-1) * τ * χ k by
    funext k; exact hdft k] at hL
  rw [LFunction_const_mul, show ZMod.LFunction (χ : ZMod q → ℂ) 1 =
    DirichletCharacter.LFunction χ 1 from rfl] at hL
  have hm1 : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul]
    simp
  have hchange :
      (∑ j : ZMod q, χ j * expZeta (ZMod.toAddCircle (-j)) 1) =
      χ (-1) * ∑ n : ZMod q, χ n * expZeta (ZMod.toAddCircle n) 1 := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun n => by
      simp only [Equiv.neg_apply, map_neg]
      have hn : χ (-1) * χ (-n) = χ n := by
        rw [← map_mul]
        congr 1
        ring
      rw [← hn]
      ring)
  rw [hchange] at hL
  calc
    τ * DirichletCharacter.LFunction χ 1
        = (χ (-1) * χ (-1)) * (τ * DirichletCharacter.LFunction χ 1) := by
          rw [hm1, one_mul]
    _ = χ (-1) * (χ (-1) * τ * DirichletCharacter.LFunction χ 1) := by ring
    _ = χ (-1) * (χ (-1) *
        ∑ n : ZMod q, χ n * expZeta (ZMod.toAddCircle n) 1) := by rw [hL]
    _ = _ := by rw [← mul_assoc, hm1, one_mul]

end NT0373LExp

/- Inlined proof component: NT0373BoundaryUse -/

namespace NT0373BoundaryUse
open Complex
open scoped BigOperators ZMod

 theorem expZeta_apply_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.expZeta (x : UnitAddCircle) 1
      = -Complex.log (1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)) := by
  have hsin : 0 < Real.sin (Real.pi * x) := NT0373Boundary.sin_pi_mul_pos hx
  have hθ : (Real.pi * x - Real.pi / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]
  have harg : Complex.arg (1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I))
      = Real.pi * x - Real.pi / 2 := by
    rw [NT0373Boundary.one_sub_exp_eq x]
    exact Complex.arg_mul_cos_add_sin_mul_I (by linarith) hθ
  rw [HurwitzZeta.expZeta, NT0373Boundary.cosZeta_apply_one hx,
    NT0373Boundary.sinZeta_apply_one hx, Complex.log,
    NT0373Boundary.norm_one_sub_exp hx, harg]
  push_cast
  ring

 theorem expZeta_zmod {q : ℕ} [NeZero q] (hq : 3 ≤ q) (n : ZMod q) (hn : n ≠ 0) :
    HurwitzZeta.expZeta (ZMod.toAddCircle n) 1 =
      -Complex.log (1 - Complex.exp (2 * Real.pi * I * (n.val : ℂ) / (q : ℂ))) := by
  have hqpos : 0 < (q : ℝ) := by positivity
  have hnpos : 0 < (n.val : ℝ) := by exact_mod_cast (ZMod.val_pos.mpr hn)
  have hnlt : (n.val : ℝ) < q := by exact_mod_cast ZMod.val_lt n
  have hx : (n.val / q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
  rw [ZMod.toAddCircle_apply, expZeta_apply_one hx]
  congr 4
  push_cast
  field_simp
  <;> ring

 theorem statement_a_first {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ)
      (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (hq : 3 ≤ q)
      (ht : τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * I * (a.val : ℂ) / (q : ℂ))) :
      τ * DirichletCharacter.LFunction χ 1 =
          -∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) *
            Complex.log (1 - Complex.exp (2 * Real.pi * I * (n : ℂ) / (q : ℂ))) := by
  have hτg : τ = gaussSum χ ZMod.stdAddChar := by
    rw [ht]
    unfold gaussSum ZMod.stdAddChar
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [ZMod.cast_eq_val]
    push_cast
    ring
  rw [NT0373LExp.tau_L_eq_expZeta_sum χ hp hr hq τ hτg]
  have hzero : χ (0 : ZMod q) = 0 := χ.map_zero' (by omega)
  have hsum : (∑ n : ZMod q, χ n * HurwitzZeta.expZeta (ZMod.toAddCircle n) 1) =
      ∑ n : ZMod q, χ n *
        (-Complex.log (1 - Complex.exp (2 * Real.pi * I * (n.val : ℂ) / (q : ℂ)))) := by
    apply Finset.sum_congr rfl
    intro n _
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hzero]
    · rw [expZeta_zmod hq n hn]
  rw [hsum]
  have hfin : (∑ n : ZMod q, χ n *
        (-Complex.log (1 - Complex.exp (2 * Real.pi * I * (n.val : ℂ) / (q : ℂ))))) =
      ∑ n ∈ Finset.range q, χ (n : ZMod q) *
        (-Complex.log (1 - Complex.exp (2 * Real.pi * I * (n : ℂ) / (q : ℂ)))) := by
    apply Finset.sum_bij (fun n _ => n.val)
    · intro n _
      exact Finset.mem_range.mpr n.val_lt
    · intro x _ y _ hxy
      exact ZMod.val_injective q hxy
    · intro n hn
      have hnlt := Finset.mem_range.mp hn
      refine ⟨(n : ZMod q), Finset.mem_univ _, ?_⟩
      exact ZMod.val_cast_of_lt hnlt
    · intro n _
      rw [ZMod.natCast_zmod_val]
  rw [hfin]
  have hrange : (∑ n ∈ Finset.range q, χ (n : ZMod q) *
        (-Complex.log (1 - Complex.exp (2 * Real.pi * I * (n : ℂ) / (q : ℂ)))) ) =
      ∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) *
        (-Complex.log (1 - Complex.exp (2 * Real.pi * I * (n : ℂ) / (q : ℂ)))) := by
    apply Finset.sum_bij (fun n _ => if n = 0 then q else n)
    · intro n hn
      simp only [Finset.mem_range] at hn
      by_cases h : n = 0 <;> simp [h] <;> omega
    · intro x hx y hy hxy
      simp only [Finset.mem_range] at hx hy
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> simp [hx0, hy0] at hxy ⊢
      · omega
      · omega
      · exact hxy
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      by_cases h : n = q
      · refine ⟨0, by simp [show 0 < q by omega], by simp [h]⟩
      · refine ⟨n, ?_, by simp [h, show n ≠ 0 by omega]⟩
        simp only [Finset.mem_range]
        omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      by_cases h : n = 0
      · subst n
        simp [hzero]
      · simp [h]
  rw [hrange]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring
end NT0373BoundaryUse

/- Inlined proof component: NT0373Odd -/

namespace NT0373Odd
open Complex
open scoped BigOperators ZMod

 theorem odd_cos_sum_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (ho : χ (-1) = -1) :
      (∑ n : ZMod q, χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1) = 0 := by
  let S := ∑ n : ZMod q, χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1
  have hneg : S = -S := by
    calc
      S = ∑ n : ZMod q, χ (-n) * HurwitzZeta.cosZeta (ZMod.toAddCircle (-n)) 1 := by
        symm
        exact Equiv.sum_comp (Equiv.neg (ZMod q))
          (fun n : ZMod q => χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1)
      _ = ∑ n : ZMod q, -(χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [show χ (-n) = -χ n by rw [← neg_one_mul, map_mul, ho, neg_one_mul]]
        have ht : ZMod.toAddCircle (-n) = -ZMod.toAddCircle n := by
          simp [ZMod.toAddCircle]
        rw [ht, HurwitzZeta.cosZeta_neg]
        ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  have hadd : S + S = 0 := by
    calc S + S = S + -S := congrArg (S + ·) hneg
      _ = 0 := add_neg_cancel S
  have h2 : (2 : ℂ) * S = 0 := (two_mul S).trans hadd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

 theorem odd_exp_sum_eq_I_sin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (ho : χ (-1) = -1) :
      (∑ n : ZMod q, χ n * HurwitzZeta.expZeta (ZMod.toAddCircle n) 1) =
      I * ∑ n : ZMod q, χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1 := by
  simp only [HurwitzZeta.expZeta, mul_add, Finset.sum_add_distrib]
  rw [odd_cos_sum_zero χ ho, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

 theorem sin_sum_eq_weighted {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 3 ≤ q) :
      (∑ n : ZMod q, χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1) =
      -(Real.pi : ℂ) * (q : ℂ)⁻¹ * ∑ n : ZMod q, (n.val : ℂ) * χ n := by
  have hzero : χ (0 : ZMod q) = 0 := χ.map_zero' (by omega)
  have hpoint (n : ZMod q) :
      χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1 =
      χ n * ((Real.pi * (1 / 2 - (n.val : ℝ) / q) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hzero]
    · have hqpos : 0 < (q : ℝ) := by positivity
      have hnpos : 0 < (n.val : ℝ) := by exact_mod_cast (ZMod.val_pos.mpr hn)
      have hnlt : (n.val : ℝ) < q := by exact_mod_cast ZMod.val_lt n
      have hx : (n.val / q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
      rw [ZMod.toAddCircle_apply, NT0373Boundary.sinZeta_apply_one hx]
  rw [show (∑ n : ZMod q, χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1) =
      ∑ n : ZMod q, χ n * ((Real.pi * (1 / 2 - (n.val : ℝ) / q) : ℝ) : ℂ) by
    apply Finset.sum_congr rfl; intro n _; exact hpoint n]
  have hne : χ ≠ 1 := NT0373Basic.primitive_ne_one χ hp hq
  have hsum : ∑ n : ZMod q, χ n = 0 := MulChar.sum_eq_zero_of_ne_one hne
  rw [show (∑ n : ZMod q, χ n * ((Real.pi * (1 / 2 - (n.val : ℝ) / q) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * (1 / 2 : ℂ) * (∑ n : ZMod q, χ n) -
        (Real.pi : ℂ) * (q : ℂ)⁻¹ * ∑ n : ZMod q, (n.val : ℂ) * χ n by
    calc
      _ = ∑ n : ZMod q, ((Real.pi : ℂ) * (1 / 2 : ℂ) * χ n -
          (Real.pi : ℂ) * (q : ℂ)⁻¹ * ((n.val : ℂ) * χ n)) := by
        apply Finset.sum_congr rfl
        intro n _
        push_cast
        field_simp
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]]
  rw [hsum, mul_zero, zero_sub]
  ring

 theorem sum_Icc_weighted_eq_val {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) :
      (∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)) =
      ∑ a : ZMod q, (a.val : ℂ) * χ a := by
  have hzero : χ (0 : ZMod q) = 0 := χ.map_zero' (by omega)
  have hq0 : 0 < q := NeZero.pos q
  have hfin : (∑ a : ZMod q, (a.val : ℂ) * χ a) =
      ∑ n ∈ Finset.range q, (n : ℂ) * χ (n : ZMod q) := by
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a _; exact Finset.mem_range.mpr a.val_lt
    · intro x _ y _ hxy; exact ZMod.val_injective q hxy
    · intro n hn
      refine ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hn)⟩
    · intro a _; rw [ZMod.natCast_zmod_val]
  rw [hfin]
  have hrange : (∑ n ∈ Finset.range q, (n : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q) := by
    apply Finset.sum_bij (fun n _ => if n = 0 then q else n)
    · intro n hn
      simp only [Finset.mem_range] at hn
      by_cases h : n = 0 <;> simp [h] <;> omega
    · intro x hx y hy hxy
      simp only [Finset.mem_range] at hx hy
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> simp [hx0, hy0] at hxy ⊢ <;> omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      by_cases h : n = q
      · refine ⟨0, by simp [hq0], by simp [h]⟩
      · refine ⟨n, ?_, by simp [show n ≠ 0 by omega]⟩
        simp only [Finset.mem_range]
        omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      by_cases h : n = 0
      · subst n; simp [hzero]
      · simp [h]
  exact hrange.symm

 theorem tau_L_odd_formula {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (hq : 3 ≤ q) (ho : χ (-1) = -1) (τ : ℂ)
    (hτ : τ = gaussSum χ ZMod.stdAddChar) :
    τ * DirichletCharacter.LFunction χ 1 =
      -I * Real.pi * (q : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q) := by
  rw [NT0373LExp.tau_L_eq_expZeta_sum χ hprim hquad hq τ hτ,
    odd_exp_sum_eq_I_sin χ ho, sin_sum_eq_weighted χ hprim hq,
    sum_Icc_weighted_eq_val χ hq]
  ring

end NT0373Odd

/- Inlined proof component: NT0373StatementA -/

namespace NT0373StatementA
open Complex
open scoped BigOperators ZMod

 theorem statement_a_test :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ),
      χ.IsPrimitive → χ.IsQuadratic → 3 ≤ q →
      τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) →
      (τ * DirichletCharacter.LFunction χ 1 =
          -∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) *
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)))
        ∧ (χ (-1) = -1 →
            τ * DirichletCharacter.LFunction χ 1 =
              -Complex.I * Real.pi * (q : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))) := by
  intro q _ χ τ hp hr hq hτ
  refine ⟨NT0373BoundaryUse.statement_a_first χ τ hp hr hq hτ, ?_⟩
  intro ho
  have hτg : τ = gaussSum χ ZMod.stdAddChar := by
    rw [hτ]
    unfold gaussSum ZMod.stdAddChar
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [ZMod.cast_eq_val]
    push_cast
    ring
  exact NT0373Odd.tau_L_odd_formula χ hp hr hq ho τ hτg

end NT0373StatementA

/- Inlined proof component: NEWNT0373Arithmetic -/

open Real

namespace NT0373Arithmetic

/-- The final divisibility-to-size step in part (d). The preceding congruence and CRT argument
produce `q ∣ a*S` and `gcd q a ∣ 12`; once `S` is nonzero this forces `q ≤ 12*S`. -/
lemma le_twelve_mul_of_dvd_mul {q a S : ℕ} (hdiv : q ∣ a * S)
    (hgcd : q.gcd a ∣ 12) (hS : S ≠ 0) : q ≤ 12 * S := by
  have hqg : q ∣ q.gcd a * S := dvd_gcd_mul_of_dvd_mul hdiv
  have hq : q ∣ 12 * S := hqg.trans (Nat.mul_dvd_mul_right hgcd S)
  exact Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hS)) hq

lemma real_div_twelve_le_of_nat_le {q S : ℕ} (h : q ≤ 12 * S) :
    (q : ℝ) / 12 ≤ S := by
  have hr : (q : ℝ) ≤ 12 * S := by exact_mod_cast h
  linarith

lemma norm_intCast_eq_natAbs (z : ℤ) :
    ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact (Nat.cast_natAbs z).symm

/-- Combining the relatively prime 2-primary and odd-primary estimates in the CRT step. -/
lemma dvd_twelve_of_coprime_parts {e o A d : ℕ} (heo : e.Coprime o)
    (hdq : d ∣ e * o) (hdA : d ∣ A) (he4 : A.gcd e ∣ 4) (ho3 : A.gcd o ∣ 3) :
    d ∣ 12 := by
  have hde : d.gcd e ∣ 4 := (gcd_dvd_gcd hdA dvd_rfl).trans he4
  have hdo : d.gcd o ∣ 3 := (gcd_dvd_gcd hdA dvd_rfl).trans ho3
  have hprod : d.gcd e * d.gcd o = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime heo).2 hdq
  rw [← hprod]
  simpa using Nat.mul_dvd_mul hde hdo

/-- Transfer an integer congruence to the gcd of an absolute value and its modulus. -/
lemma gcd_natAbs_dvd_of_sub_dvd {m : ℕ} {x y : ℤ}
    (hxy : (m : ℤ) ∣ x - y) : x.natAbs.gcd m ∣ y.natAbs := by
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  have hdx : (x.natAbs.gcd m : ℤ) ∣ x := by
    exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans dvd_rfl)
  have hdm : (x.natAbs.gcd m : ℤ) ∣ (m : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hdsub : (x.natAbs.gcd m : ℤ) ∣ x - y := hdm.trans hxy
  simpa [sub_sub_cancel] using dvd_sub hdx hdsub

/-- If r is congruent to 3 modulo e and eps is plus or minus 1, then the relevant
coefficient has gcd with e dividing 4. -/
lemma gcd_coeff_dvd_four {e r : ℕ} {eps : ℤ}
    (hr : r ≡ 3 [MOD e]) (heps : eps = 1 ∨ eps = -1) :
    (1 - (r : ℤ) * eps).natAbs.gcd e ∣ 4 := by
  rcases heps with rfl | rfl
  · have hsub : (e : ℤ) ∣ (1 - (r : ℤ)) - (-2) := by
      rw [Nat.modEq_iff_dvd] at hr
      rw [show (1 - (r : ℤ)) - (-2) = (3 : ℤ) - r by ring]
      exact hr
    simpa only [mul_one] using
      (gcd_natAbs_dvd_of_sub_dvd hsub).trans (by norm_num : (-2 : ℤ).natAbs ∣ 4)
  · have hsub : (e : ℤ) ∣ (1 - (r : ℤ) * (-1)) - 4 := by
      rw [Nat.modEq_iff_dvd] at hr
      rw [show (1 - (r : ℤ) * (-1)) - 4 = -((3 : ℤ) - r) by ring]
      exact dvd_neg.mpr hr
    exact gcd_natAbs_dvd_of_sub_dvd hsub

/-- If r is congruent to 2 modulo o and eps is plus or minus 1, then the relevant
coefficient has gcd with o dividing 3. -/
lemma gcd_coeff_dvd_three {o r : ℕ} {eps : ℤ}
    (hr : r ≡ 2 [MOD o]) (heps : eps = 1 ∨ eps = -1) :
    (1 - (r : ℤ) * eps).natAbs.gcd o ∣ 3 := by
  rcases heps with rfl | rfl
  · have hsub : (o : ℤ) ∣ (1 - (r : ℤ)) - (-1) := by
      rw [Nat.modEq_iff_dvd] at hr
      rw [show (1 - (r : ℤ)) - (-1) = (2 : ℤ) - r by ring]
      exact hr
    simpa only [mul_one] using
      (gcd_natAbs_dvd_of_sub_dvd hsub).trans (by norm_num : (-1 : ℤ).natAbs ∣ 3)
  · have hsub : (o : ℤ) ∣ (1 - (r : ℤ) * (-1)) - 3 := by
      rw [Nat.modEq_iff_dvd] at hr
      rw [show (1 - (r : ℤ) * (-1)) - 3 = -((2 : ℤ) - r) by ring]
      exact dvd_neg.mpr hr
    exact gcd_natAbs_dvd_of_sub_dvd hsub

/-- The combined CRT coefficient estimate, abstracted from how the CRT witness was obtained. -/
lemma crt_coefficient_gcd_dvd_twelve {e o r : ℕ} {eps : ℤ}
    (heo : e.Coprime o)
    (hre : r ≡ 3 [MOD e]) (hro : r ≡ 2 [MOD o])
    (heps : eps = 1 ∨ eps = -1) :
    (e * o).gcd (1 - (r : ℤ) * eps).natAbs ∣ 12 := by
  let A := (1 - (r : ℤ) * eps).natAbs
  have he4 : A.gcd e ∣ 4 := gcd_coeff_dvd_four hre heps
  have ho3 : A.gcd o ∣ 3 := gcd_coeff_dvd_three hro heps
  apply dvd_twelve_of_coprime_parts heo
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.gcd_dvd_right _ _
  · simpa [Nat.gcd_comm] using he4
  · simpa [Nat.gcd_comm] using ho3

lemma evenPart_coprime_oddPart (q : ℕ) (hq : q ≠ 0) :
    (ordProj[2] q).Coprime (ordCompl[2] q) := by
  exact (Nat.coprime_ordCompl Nat.prime_two hq).pow_left _

/-- The CRT witness used in Pan--Pan's proof. -/
noncomputable def crtWitness (q : ℕ) (hq : q ≠ 0) : ℕ :=
  Nat.chineseRemainder (evenPart_coprime_oddPart q hq) 3 2

lemma crtWitness_modEq_evenPart (q : ℕ) (hq : q ≠ 0) :
    crtWitness q hq ≡ 3 [MOD ordProj[2] q] :=
  (Nat.chineseRemainder (evenPart_coprime_oddPart q hq) 3 2).property.1

lemma crtWitness_modEq_oddPart (q : ℕ) (hq : q ≠ 0) :
    crtWitness q hq ≡ 2 [MOD ordCompl[2] q] :=
  (Nat.chineseRemainder (evenPart_coprime_oddPart q hq) 3 2).property.2

lemma crtWitness_coprime_evenPart (q : ℕ) (hq : q ≠ 0) :
    (crtWitness q hq).Coprime (ordProj[2] q) := by
  rw [Nat.coprime_iff_gcd_eq_one,
    (crtWitness_modEq_evenPart q hq).gcd_eq]
  exact ((by norm_num : (3 : ℕ).Coprime 2).pow_right _).gcd_eq_one

lemma crtWitness_coprime_oddPart (q : ℕ) (hq : q ≠ 0) :
    (crtWitness q hq).Coprime (ordCompl[2] q) := by
  rw [Nat.coprime_iff_gcd_eq_one,
    (crtWitness_modEq_oddPart q hq).gcd_eq]
  exact (Nat.coprime_ordCompl Nat.prime_two hq).gcd_eq_one

lemma crtWitness_coprime (q : ℕ) (hq : q ≠ 0) :
    (crtWitness q hq).Coprime q := by
  have hparts :
      (crtWitness q hq).Coprime (ordProj[2] q * ordCompl[2] q) :=
    (crtWitness_coprime_evenPart q hq).mul_right
      (crtWitness_coprime_oddPart q hq)
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using hparts

noncomputable def crtWitnessUnit (q : ℕ) (hq : q ≠ 0) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (crtWitness q hq) (crtWitness_coprime q hq)

lemma crtWitnessUnit_val (q : ℕ) (hq : q ≠ 0) :
    ((crtWitnessUnit q hq : ZMod q).val) = (crtWitness q hq) % q := by
  rw [crtWitnessUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast]


/-- The weighted character sum is fixed under multiplication by any unit, up to its character
factor. This is the mod-q congruence from part (b) in its natural ZMod form. -/
lemma weighted_sum_mul_unit {q : ℕ} [NeZero q] (f : ZMod q → ZMod q)
    (hmul : ∀ a b, f (a * b) = f a * f b) (u : (ZMod q)ˣ) :
    ((u : ZMod q) * f u) * (∑ a : ZMod q, a * f a) =
      ∑ a : ZMod q, a * f a := by
  calc
    ((u : ZMod q) * f u) * (∑ a : ZMod q, a * f a)
        = ∑ a : ZMod q, ((u : ZMod q) * a) * f ((u : ZMod q) * a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [hmul]
            ring
    _ = ∑ a : ZMod q, a * f a := by
          exact u.mulLeft_bijective.sum_comp (fun a : ZMod q => a * f a)

lemma weighted_sum_annihilated {q : ℕ} [NeZero q] (f : ZMod q → ZMod q)
    (hmul : ∀ a b, f (a * b) = f a * f b) (u : (ZMod q)ˣ) :
    (1 - (u : ZMod q) * f u) * (∑ a : ZMod q, a * f a) = 0 := by
  rw [sub_mul, one_mul, weighted_sum_mul_unit f hmul u, sub_self]

/-- A quadratic complex value has zero imaginary part. -/
lemma quadratic_value_im_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (a : ZMod q) : (χ a).im = 0 := by
  rcases hχ a with h | h | h <;> simp [h]

/-- Package a quadratic complex character as its integer-valued real part. This is used only
inside the proof to turn the weighted sum into an honest integer. -/
noncomputable def quadraticIntValue {q : ℕ} (χ : DirichletCharacter ℂ q)
    (_hχ : χ.IsQuadratic) (a : ZMod q) : ℤ :=
  if χ a = 0 then 0 else if χ a = 1 then 1 else -1

lemma quadraticIntValue_cast {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (a : ZMod q) :
    (quadraticIntValue χ hχ a : ℂ) = χ a := by
  rcases hχ a with h | h | h
  · simp [quadraticIntValue, h]
  · simp [quadraticIntValue, h]
  · rw [h]
    unfold quadraticIntValue
    split_ifs with h0 h1
    · exfalso
      rw [h] at h0
      norm_num at h0
    · exfalso
      rw [h] at h1
      norm_num at h1
    · norm_num

lemma quadraticIntValue_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (a b : ZMod q) :
    quadraticIntValue χ hχ (a * b) =
      quadraticIntValue χ hχ a * quadraticIntValue χ hχ b := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, quadraticIntValue_cast, map_mul]

lemma quadraticIntValue_unit_pm_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (u : (ZMod q)ˣ) :
    quadraticIntValue χ hχ u = 1 ∨ quadraticIntValue χ hχ u = -1 := by
  rcases hχ (u : ZMod q) with h0 | h1 | hm
  · have hu : IsUnit (u : ZMod q) := u.isUnit
    have hmap : IsUnit (χ (u : ZMod q)) := hu.map χ
    rw [h0] at hmap
    exact (not_isUnit_zero hmap).elim
  · left
    apply Int.cast_injective (α := ℂ)
    simpa [h1] using quadraticIntValue_cast χ hχ (u : ZMod q)
  · right
    apply Int.cast_injective (α := ℂ)
    simpa [hm] using quadraticIntValue_cast χ hχ (u : ZMod q)

lemma crtWitnessUnit_coefficient_gcd_dvd_twelve {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) :
    q.gcd
      (1 - ((crtWitnessUnit q (NeZero.ne q) : ZMod q).val : ℤ) *
        quadraticIntValue χ hχ (crtWitnessUnit q (NeZero.ne q))).natAbs ∣ 12 := by
  let hq0 : q ≠ 0 := NeZero.ne q
  let r := crtWitness q hq0
  let u := crtWitnessUnit q hq0
  have hrlt : r < q := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self q 2]
    exact Nat.chineseRemainder_lt_mul
      (evenPart_coprime_oddPart q hq0) 3 2
      (Nat.ordProj_pos q 2).ne' (Nat.ordCompl_pos 2 hq0).ne'
  have huval : (u : ZMod q).val = r := by
    rw [crtWitnessUnit_val]
    exact Nat.mod_eq_of_lt hrlt
  have hcrt := crt_coefficient_gcd_dvd_twelve
    (evenPart_coprime_oddPart q hq0)
    (crtWitness_modEq_evenPart q hq0)
    (crtWitness_modEq_oddPart q hq0)
    (quadraticIntValue_unit_pm_one χ hχ u)
  change q.gcd
      (1 - ((u : ZMod q).val : ℤ) * quadraticIntValue χ hχ u).natAbs ∣ 12
  rw [huval]
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using hcrt

lemma quadraticIntValue_modCast {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (a : ZMod q) :
    (quadraticIntValue χ hχ a : ZMod q) =
      if χ a = 0 then 0 else if χ a = 1 then 1 else -1 := by
  unfold quadraticIntValue
  split_ifs <;> simp

lemma quadraticIntValue_modCast_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (a b : ZMod q) :
    (quadraticIntValue χ hχ (a * b) : ZMod q) =
      (quadraticIntValue χ hχ a : ZMod q) *
        (quadraticIntValue χ hχ b : ZMod q) := by
  rw [quadraticIntValue_mul, Int.cast_mul]

lemma weighted_sum_annihilated_quadratic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (u : (ZMod q)ˣ) :
    (1 - (u : ZMod q) * (quadraticIntValue χ hχ u : ZMod q)) *
      (∑ a : ZMod q, a * (quadraticIntValue χ hχ a : ZMod q)) = 0 :=
  weighted_sum_annihilated
    (fun a => (quadraticIntValue χ hχ a : ZMod q))
    (quadraticIntValue_modCast_mul χ hχ) u

lemma int_weighted_sum_annihilated {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (u : (ZMod q)ˣ) :
    (q : ℤ) ∣
      (1 - (u.val.val : ℤ) * quadraticIntValue χ hχ u) *
        (∑ a : ZMod q, (a.val : ℤ) * quadraticIntValue χ hχ a) := by
  rw [← CharP.intCast_eq_zero_iff (ZMod q) q]
  push_cast
  simpa [ZMod.natCast_zmod_val] using weighted_sum_annihilated_quadratic χ hχ u

lemma natAbs_weighted_sum_divisibility {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (u : (ZMod q)ˣ) :
    q ∣
      (1 - (u.val.val : ℤ) * quadraticIntValue χ hχ u).natAbs *
        (∑ a : ZMod q, (a.val : ℤ) * quadraticIntValue χ hχ a).natAbs := by
  rw [← Int.natAbs_mul]
  exact Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr (int_weighted_sum_annihilated χ hχ u))


lemma complex_weighted_sum_is_integer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) :
    (∑ a : ZMod q, (a.val : ℂ) * χ a) =
      ((∑ a : ZMod q, (a.val : ℤ) * quadraticIntValue χ hχ a : ℤ) : ℂ) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Int.cast_mul, Int.cast_natCast, quadraticIntValue_cast]

lemma sum_Icc_one_q_eq_sum_val {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf0 : f 0 = 0) :
    (∑ n ∈ Finset.Icc 1 q, (n : ℂ) * f (n : ZMod q)) =
      ∑ a : ZMod q, (a.val : ℂ) * f a := by
  have hq0 : 0 < q := NeZero.pos q
  have hzero :
      (∑ n ∈ Finset.Icc 0 (q - 1), (n : ℂ) * f (n : ZMod q)) =
        ∑ a : ZMod q, (a.val : ℂ) * f a := by
    classical
    refine Finset.sum_bij' (s := Finset.Icc 0 (q - 1)) (t := Finset.univ)
      (f := fun n : ℕ => (n : ℂ) * f (n : ZMod q))
      (g := fun a : ZMod q => (a.val : ℂ) * f a)
      (fun n _ => (n : ZMod q)) (fun a _ => a.val) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp
    · intro a ha
      simp only [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.le_pred_of_lt a.val_lt⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simpa using Nat.mod_eq_of_lt (show n < q by omega)
    · intro a ha
      exact ZMod.natCast_zmod_val a
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      change (n : ℂ) * f (n : ZMod q) =
        (((n : ZMod q).val : ℕ) : ℂ) * f (n : ZMod q)
      rw [ZMod.val_cast_of_lt (show n < q by omega)]
  rw [← hzero]
  have hqmem : q ∈ Finset.Icc 1 q := by simp [Nat.one_le_iff_ne_zero, NeZero.ne q]
  have h0mem : 0 ∈ Finset.Icc 0 (q - 1) := by simp
  rw [Finset.sum_eq_sum_diff_singleton_add hqmem,
    Finset.sum_eq_sum_diff_singleton_add h0mem]
  have hsets : (Finset.Icc 1 q).erase q = (Finset.Icc 0 (q - 1)).erase 0 := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hfq : f (q : ZMod q) = 0 := by simpa using hf0
  have hsums := congrArg
    (fun s : Finset ℕ => ∑ n ∈ s, (n : ℂ) * f (n : ZMod q)) hsets
  simpa only [Finset.sdiff_singleton_eq_erase, hfq, hf0, mul_zero, add_zero,
    Nat.cast_zero, zero_mul] using hsums

lemma weighted_sum_norm_lower_of_unit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (u : (ZMod q)ˣ)
    (hq1 : q ≠ 1)
    (hgcd :
      q.gcd (1 - (u.val.val : ℤ) * quadraticIntValue χ hχ u).natAbs ∣ 12)
    (hne : (∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)) ≠ 0) :
    (q : ℝ) / 12 ≤ ‖∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)‖ := by
  let z : ℤ := ∑ a : ZMod q, (a.val : ℤ) * quadraticIntValue χ hχ a
  let c : ℕ := (1 - (u.val.val : ℤ) * quadraticIntValue χ hχ u).natAbs
  letI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq1
  have hsum : (∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)) = (z : ℂ) := by
    rw [sum_Icc_one_q_eq_sum_val χ (MulChar.map_zero χ)]
    exact complex_weighted_sum_is_integer χ hχ
  have hz : z ≠ 0 := by
    intro hz
    apply hne
    rw [hsum, hz]
    norm_num
  have hdiv : q ∣ c * z.natAbs := by
    exact natAbs_weighted_sum_divisibility χ hχ u
  have hnat : q ≤ 12 * z.natAbs :=
    le_twelve_mul_of_dvd_mul hdiv hgcd (Int.natAbs_ne_zero.mpr hz)
  rw [hsum, norm_intCast_eq_natAbs]
  exact real_div_twelve_le_of_nat_le hnat

lemma weighted_sum_norm_lower {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hq1 : q ≠ 1)
    (hne : (∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)) ≠ 0) :
    (q : ℝ) / 12 ≤ ‖∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)‖ := by
  exact weighted_sum_norm_lower_of_unit χ hχ
    (crtWitnessUnit q (NeZero.ne q)) hq1
    (crtWitnessUnit_coefficient_gcd_dvd_twelve χ hχ) hne

private lemma goldenUnit_gt_one :
    1 < (3 + Real.sqrt 5) / 2 := by
  have hs : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

private lemma goldenUnit_mul_conj :
    ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The elementary sharp inequality used after constructing the positive cyclotomic unit in
Pan--Pan, p.240, Exercise 2(f)--(i). -/
lemma abs_log_ge_goldenUnit {x : ℝ} (hx : 0 < x) (htrace : 3 ≤ x + x⁻¹) :
    Real.log ((3 + Real.sqrt 5) / 2) ≤ |Real.log x| := by
  let u : ℝ := (3 + Real.sqrt 5) / 2
  have hu : 1 < u := goldenUnit_gt_one
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have huinv : u⁻¹ = (3 - Real.sqrt 5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    simpa [u] using goldenUnit_mul_conj
  have hpoly : 0 ≤ x ^ 2 - 3 * x + 1 := by
    have := mul_le_mul_of_nonneg_left htrace (le_of_lt hx)
    field_simp at this
    nlinarith
  have hfactor : 0 ≤ (x - u) * (x - u⁻¹) := by
    rw [huinv]
    dsimp [u]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rcases (mul_nonneg_iff.mp hfactor) with h | h
  · have hux : u ≤ x := by linarith
    rw [abs_of_nonneg (Real.log_nonneg (le_trans hu.le hux))]
    exact Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hu0) (Set.mem_Ioi.mpr hx) hux
  · have hxu : x ≤ u⁻¹ := by linarith
    have hlogx : Real.log x ≤ -Real.log u := by
      calc
        Real.log x ≤ Real.log u⁻¹ :=
          Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hx)
            (Set.mem_Ioi.mpr (inv_pos.mpr hu0)) hxu
        _ = -Real.log u := Real.log_inv u
    have hlogx_nonpos : Real.log x ≤ 0 :=
      le_trans hlogx (neg_nonpos.mpr (Real.log_nonneg hu.le))
    rw [abs_of_nonpos hlogx_nonpos]
    linarith

end NT0373Arithmetic

/- Inlined proof component: NT0373StatementD -/

namespace NT0373StatementD
open Complex
open scoped BigOperators ZMod

theorem gaussSum_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (hq : 3 ≤ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  let τ := gaussSum χ ZMod.stdAddChar
  have hdft (k : ZMod q) : ZMod.dft χ k = χ (-k) * τ := by
    rw [hp.fourierTransform_eq_inv_mul_gaussSum, hr.inv]
  have hdd := congrFun (ZMod.dft_dft (χ : ZMod q → ℂ)) (1 : ZMod q)
  have hs : τ ^ 2 = χ (-1) * (q : ℂ) := by
    rw [show ZMod.dft χ = fun k => χ (-k) * τ by funext k; exact hdft k,
      ZMod.dft_mul_const] at hdd
    have hpm : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have hdftneg : ZMod.dft (fun k : ZMod q => χ (-k)) 1 = τ := by
      rw [show (fun k : ZMod q => χ (-k)) = fun k => χ (-1) * χ k by
        funext k; rw [← neg_one_mul, map_mul], ZMod.dft_const_mul]
      change χ (-1) * ZMod.dft χ 1 = _
      rw [hdft]
      change χ (-1) * (χ (-1) * τ) = τ
      rw [← mul_assoc, hpm, one_mul]
    change ZMod.dft (fun k : ZMod q => χ (-k)) 1 * τ = (q : ℂ) * χ (-1) at hdd
    rw [hdftneg] at hdd
    simpa [pow_two, mul_comm] using hdd
  have hnorm := congrArg norm hs
  simp only [norm_pow, Complex.norm_natCast, norm_mul] at hnorm
  have hchar : ‖χ (-1)‖ = 1 := by
    rcases hr (-1) with h | h | h
    · have hpm : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
      rw [h] at hpm
      norm_num at hpm
    · simp [h]
    · simp [h]
  rw [hchar, one_mul] at hnorm
  rw [← Real.sq_sqrt (Nat.cast_nonneg q)] at hnorm
  nlinarith [norm_nonneg τ, Real.sqrt_nonneg q]

theorem statement_d_test :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → 3 ≤ q → χ (-1) = -1 →
      (‖(∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))‖ ≥ (q : ℝ) / 12)
        ∧ ‖DirichletCharacter.LFunction χ 1‖ ≥ (Real.pi / 12) * (q : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro q _ χ hp hr hq ho
  let S : ℂ := ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q)
  let τ : ℂ := gaussSum χ ZMod.stdAddChar
  have hform : τ * DirichletCharacter.LFunction χ 1 =
      -I * Real.pi * (q : ℂ)⁻¹ * S :=
    NT0373Odd.tau_L_odd_formula χ hp hr hq ho τ rfl
  have hτ : τ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, gaussSum_norm χ hp hr hq]
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  have hL := NT0373Basic.primitive_quadratic_L_one_ne_zero χ hp hr hq
  have hS : S ≠ 0 := by
    intro h
    rw [h, mul_zero] at hform
    exact mul_ne_zero hτ hL hform
  have hSlower : (q : ℝ) / 12 ≤ ‖S‖ :=
    NT0373Arithmetic.weighted_sum_norm_lower χ hr (by omega) hS
  refine ⟨hSlower, ?_⟩
  have hnorm := congrArg norm hform
  simp only [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_inv, Complex.norm_natCast] at hnorm
  have hqpos : (0 : ℝ) < q := by positivity
  have hτnorm : ‖τ‖ = Real.sqrt q := gaussSum_norm χ hp hr hq
  rw [hτnorm] at hnorm
  have hsqrt : Real.sqrt q > 0 := Real.sqrt_pos.2 hqpos
  have hLexpr : ‖DirichletCharacter.LFunction χ 1‖ =
      Real.pi * (q : ℝ)⁻¹ * ‖S‖ / Real.sqrt q := by
    apply (eq_div_iff hsqrt.ne').2
    rw [← hnorm]
    ring
  rw [hLexpr]
  have hfac : 0 ≤ Real.pi * (q : ℝ)⁻¹ := mul_nonneg Real.pi_pos.le (inv_nonneg.mpr hqpos.le)
  have hm := mul_le_mul_of_nonneg_left hSlower hfac
  have hpow : (q : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt q)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hqpos.le,
      Real.sqrt_eq_rpow]
  rw [hpow]
  calc
    Real.pi / 12 * (Real.sqrt q)⁻¹
        = (Real.pi * (q : ℝ)⁻¹ * ((q : ℝ) / 12)) / Real.sqrt q := by
            field_simp
    _ ≤ (Real.pi * (q : ℝ)⁻¹ * ‖S‖) / Real.sqrt q :=
      (div_le_div_iff_of_pos_right hsqrt).2 hm

end NT0373StatementD


/- Inlined proof component: NT0373Even -/

namespace NT0373Even
open Complex
open scoped BigOperators ZMod

 theorem even_sin_sum_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (he : χ (-1) = 1) :
      (∑ n : ZMod q, χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1) = 0 := by
  let S := ∑ n : ZMod q, χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1
  have hneg : S = -S := by
    calc
      S = ∑ n : ZMod q, χ (-n) * HurwitzZeta.sinZeta (ZMod.toAddCircle (-n)) 1 := by
        symm
        exact Equiv.sum_comp (Equiv.neg (ZMod q)) (fun n : ZMod q => χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1)
      _ = ∑ n : ZMod q, -(χ n * HurwitzZeta.sinZeta (ZMod.toAddCircle n) 1) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [show χ (-n) = χ n by rw [← neg_one_mul, map_mul, he, one_mul]]
        have ht : ZMod.toAddCircle (-n) = -ZMod.toAddCircle n := by
          simp [ZMod.toAddCircle]
        rw [ht, HurwitzZeta.sinZeta_neg]
        ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  have hadd : S + S = 0 := by
    calc S + S = S + -S := congrArg (S + ·) hneg
      _ = 0 := add_neg_cancel S
  have h2 : (2 : ℂ) * S = 0 := (two_mul S).trans hadd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

 theorem even_exp_sum_eq_cos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (he : χ (-1) = 1) :
      (∑ n : ZMod q, χ n * HurwitzZeta.expZeta (ZMod.toAddCircle n) 1) =
      ∑ n : ZMod q, χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1 := by
  simp only [HurwitzZeta.expZeta, mul_add, Finset.sum_add_distrib]
  have hs := even_sin_sum_zero χ he
  have hi : (∑ x : ZMod q, χ x * (I * HurwitzZeta.sinZeta (ZMod.toAddCircle x) 1)) = 0 := by
    calc
      _ = I * ∑ x : ZMod q, χ x * HurwitzZeta.sinZeta (ZMod.toAddCircle x) 1 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [hs, mul_zero]
  rw [hi, add_zero]
end NT0373Even

namespace NT0373Even
 theorem tau_L_even_cos_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (hq : 3 ≤ q) (he : χ (-1) = 1) (τ : ℂ)
    (hτ : τ = gaussSum χ ZMod.stdAddChar) :
    τ * DirichletCharacter.LFunction χ 1 =
      ∑ n : ZMod q, χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1 := by
  rw [NT0373LExp.tau_L_eq_expZeta_sum χ hprim hquad hq τ hτ]
  exact even_exp_sum_eq_cos χ he
end NT0373Even

namespace NT0373Even
open Complex
open scoped BigOperators ZMod

 theorem tau_L_even_logsin {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (hq : 3 ≤ q) (he : χ (-1) = 1) (τ : ℂ)
    (hτ : τ = gaussSum χ ZMod.stdAddChar) :
    τ * DirichletCharacter.LFunction χ 1 =
      -(1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 (q - 1), χ (n : ZMod q) *
        (Real.log (4 * (Real.sin (Real.pi * n / q)) ^ 2) : ℂ) := by
  rw [tau_L_even_cos_sum χ hprim hquad hq he τ hτ]
  have hzero : χ (0 : ZMod q) = 0 := χ.map_zero' (by omega)
  have hcos : (∑ n : ZMod q, χ n * HurwitzZeta.cosZeta (ZMod.toAddCircle n) 1) =
      ∑ n ∈ Finset.range q, χ (n : ZMod q) *
        ((-Real.log (2 * Real.sin (Real.pi * n / q)) : ℝ) : ℂ) := by
    calc
      _ = ∑ n : ZMod q, χ n * (if n = 0 then 0 else
          ((-Real.log (2 * Real.sin (Real.pi * n.val / q)) : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro n _
        rcases eq_or_ne n 0 with rfl | hn
        · simp [hzero]
        · simp only [hn, ↓reduceIte]
          have hqpos : 0 < (q : ℝ) := by positivity
          have hnpos : 0 < (n.val : ℝ) := by exact_mod_cast (ZMod.val_pos.mpr hn)
          have hnlt : (n.val : ℝ) < q := by exact_mod_cast ZMod.val_lt n
          have hx : (n.val / q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
          rw [ZMod.toAddCircle_apply, NT0373Boundary.cosZeta_apply_one hx]
          congr 4
          ring
      _ = ∑ n ∈ Finset.range q, χ (n : ZMod q) *
          ((-Real.log (2 * Real.sin (Real.pi * n / q)) : ℝ) : ℂ) := by
        apply Finset.sum_bij (fun n _ => n.val)
        · intro n _
          exact Finset.mem_range.mpr n.val_lt
        · intro x _ y _ hxy
          exact ZMod.val_injective q hxy
        · intro n hn
          have hnlt := Finset.mem_range.mp hn
          refine ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_cast_of_lt hnlt⟩
        · intro n _
          rcases eq_or_ne n 0 with rfl | hn
          · simp [hzero]
          · simp only [hn, ↓reduceIte]
            rw [ZMod.natCast_zmod_val]
  rw [hcos]
  have hsets : Finset.range q \ {0} = Finset.Icc 1 (q - 1) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [Finset.sum_eq_sum_diff_singleton_add (s := Finset.range q) (i := 0) (by simp [show 0 < q by omega])]
  have hzterm : χ ((0 : ℕ) : ZMod q) * ((-Real.log (2 * Real.sin (Real.pi * (0 : ℕ) / q)) : ℝ) : ℂ) = 0 := by norm_cast at hzero ⊢; rw [hzero, zero_mul]
  simp only [hzterm, add_zero]
  rw [hsets]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hnlt_nat : n < q := by omega
  have hnlt : (n : ℝ) < q := by exact_mod_cast hnlt_nat
  have hqpos : (0 : ℝ) < q := by positivity
  have hs : 0 < Real.sin (Real.pi * (n / q : ℝ)) :=
    NT0373Boundary.sin_pi_mul_pos ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
  have heq : Real.sin (Real.pi * n / q) = Real.sin (Real.pi * (n / q : ℝ)) := by
    congr 1
    ring
  have hs' : 0 < Real.sin (Real.pi * n / q) := by rwa [heq]
  have hfac : (2 : ℝ) * Real.sin (Real.pi * n / q) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hs')
  have hlog : Real.log (4 * (Real.sin (Real.pi * n / q)) ^ 2) =
      2 * Real.log (2 * Real.sin (Real.pi * n / q)) := by
    rw [show (4 : ℝ) * Real.sin (Real.pi * n / q) ^ 2 =
      (2 * Real.sin (Real.pi * n / q)) * (2 * Real.sin (Real.pi * n / q)) by ring,
      Real.log_mul hfac hfac]
    ring
  rw [hlog]
  push_cast
  ring
end NT0373Even

/- Inlined proof component: NT0373EtaSineAll -/
/- Ported from Jason Hickey's Salt formalization (2026), Apache-2.0. -/

namespace NT0373EtaPort
open IsPrimitiveRoot

noncomputable abbrev zeta (q : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I)

theorem zeta_isPrimitiveRoot {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (zeta q) q := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heq : ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I
      = 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) / ((q : ℕ) : ℂ)) := by
    push_cast
    field_simp
  change IsPrimitiveRoot (Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I)) q
  rw [heq]
  exact Complex.isPrimitiveRoot_exp_of_coprime 1 q hq.ne' (Nat.coprime_one_left q)

theorem zeta_isAlgebraic {q : ℕ} (hq : 0 < q) : IsAlgebraic ℚ (zeta q) := by
  refine ⟨Polynomial.X ^ q - Polynomial.C 1, ?_, ?_⟩
  · intro h
    have hd : (Polynomial.X ^ q - Polynomial.C 1 : Polynomial ℚ).natDegree = q :=
      Polynomial.natDegree_X_pow_sub_C
    rw [h] at hd
    simp at hd
    omega
  · have h := (zeta_isPrimitiveRoot hq).pow_eq_one
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    simpa using h

theorem route_isCyclotomic {q : ℕ} [NeZero q] :
    IsCyclotomicExtension {q} ℚ
      (IntermediateField.adjoin ℚ ({zeta q} : Set ℂ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  change IsCyclotomicExtension {q} ℚ
    (IntermediateField.adjoin ℚ ({zeta q} : Set ℂ)).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (zeta_isAlgebraic hq)]
  exact (zeta_isPrimitiveRoot hq).adjoin_isCyclotomicExtension ℚ

noncomputable abbrev K (q : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zeta q} : Set ℂ)
instance (q : ℕ) [NeZero q] : IsCyclotomicExtension {q} ℚ (K q) := route_isCyclotomic
instance (q : ℕ) [NeZero q] : NumberField (K q) :=
  IsCyclotomicExtension.numberField {q} ℚ _
noncomputable def zetaK (q : ℕ) : K q :=
  ⟨zeta q, IntermediateField.subset_adjoin ℚ _ rfl⟩
theorem zetaK_isPrimitiveRoot {q : ℕ} [NeZero q] : IsPrimitiveRoot (zetaK q) q := by
  apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap (K q) ℂ)
  · exact zeta_isPrimitiveRoot (Nat.pos_of_ne_zero (NeZero.ne q))
  · exact (algebraMap (K q) ℂ).injective
noncomputable def zetaO (q : ℕ) [NeZero q] : NumberField.RingOfIntegers (K q) :=
  zetaK_isPrimitiveRoot.toInteger

theorem card_eq_of_sum_zero {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, f a = 1 ∨ f a = 0 ∨ f a = -1)
    (hsum : ∑ a ∈ s, f a = 0) :
    (s.filter (fun a => f a = 1)).card = (s.filter (fun a => f a = -1)).card := by
  classical
  have hp : ∀ a ∈ s, f a = (if f a = 1 then (1 : ℤ) else 0) -
      (if f a = -1 then (1 : ℤ) else 0) := by
    intro a ha
    rcases hf a ha with h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl hp, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole] at hsum
  omega

namespace Sign
noncomputable def sign {q : ℕ} (χ : DirichletCharacter ℝ q) (a : (ZMod q)ˣ) : ℤ :=
  if χ (a : ZMod q) = 1 then 1 else -1

theorem one {q : ℕ} (χ : DirichletCharacter ℝ q) : sign χ 1 = 1 := by
  unfold sign
  rw [if_pos]
  simp

theorem values {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q)
    (a : ZMod q) : χ a = 1 ∨ χ a = -1 ∨ χ a = 0 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hu : (χ.toUnitHom u) ^ Fintype.card ((ZMod q)ˣ) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have hv : (χ (u : ZMod q)) ^ Fintype.card ((ZMod q)ˣ) = 1 := by
      have hc := congrArg Units.val hu
      rwa [Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom] at hc
    rcases (pow_eq_one_iff_of_ne_zero (by exact Fintype.card_ne_zero)).mp hv with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (χ.map_nonunit ha))

theorem cast {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) (a : (ZMod q)ˣ) :
    ((sign χ a : ℤ) : ℝ) = χ (a : ZMod q) := by
  have hn : χ (a : ZMod q) ≠ 0 := by
    exact Units.ne_zero (χ.toUnitHom a)
  unfold sign
  split_ifs with h
  · simp [h]
  · rcases values χ (a : ZMod q) with h1 | h1 | h1
    · exact absurd h1 h
    · simp [h1]
    · exact absurd h1 hn

theorem mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) (x y : (ZMod q)ˣ) :
    sign χ (x * y) = sign χ x * sign χ y := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℝ)))
  push_cast
  rw [cast, cast, cast, Units.val_mul]
  exact map_mul χ _ _

theorem pm {q : ℕ} (χ : DirichletCharacter ℝ q) (a : (ZMod q)ˣ) :
    sign χ a = 1 ∨ sign χ a = -1 := by
  unfold sign
  split_ifs <;> simp

theorem sum_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) (hχ : χ ≠ 1) :
    ∑ a : (ZMod q)ˣ, sign χ a = 0 := by
  have hc : ((∑ a : (ZMod q)ˣ, sign χ a : ℤ) : ℝ) = 0 := by
    push_cast
    simp_rw [cast]
    have hfull : ∑ a : (ZMod q)ˣ, χ (a : ZMod q) = ∑ a : ZMod q, χ a := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (fun u : (ZMod q)ˣ => (u : ZMod q))))]
      · exact (Finset.sum_image (fun x _ y _ h => Units.ext h)).symm
      · intro a _ hna
        exact χ.map_nonunit fun hu => by
          obtain ⟨u, rfl⟩ := hu
          exact hna (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    rw [hfull]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  exact_mod_cast hc
end Sign

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

theorem fibre_fix (f : G → ℤ) (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1)
    (b : G) (hb : f b=1) (c : ℤ) :
    (Finset.univ.filter (fun a => f a=c)).image (fun a => a*b) =
      Finset.univ.filter (fun a => f a=c) := by
  classical
  have hi : f b⁻¹ = 1 := by
    have h : f b * f b⁻¹ = 1 := by rw [← hm, mul_inv_cancel, ho]
    rw [hb] at h
    simpa using h
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [hm, ha, hb, mul_one]
  · intro hx
    refine ⟨x*b⁻¹, ?_, by group⟩
    rw [hm, hx, hi, mul_one]

theorem fibre_swap (f : G → ℤ) (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1)
    (b : G) (hb : f b=-1) (c : ℤ) :
    (Finset.univ.filter (fun a => f a=c)).image (fun a => a*b) =
      Finset.univ.filter (fun a => f a = -c) := by
  classical
  have hi : f b⁻¹ = -1 := by
    have h : f b * f b⁻¹ = 1 := by rw [← hm, mul_inv_cancel, ho]
    rw [hb] at h
    omega
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [hm, ha, hb]
    ring
  · intro hx
    refine ⟨x*b⁻¹, ?_, by group⟩
    rw [hm, hx, hi]
    ring

variable {M : Type*} [CommMonoid M]
theorem prod_fibre_fix (f : G → ℤ) (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1)
    (b : G) (hb : f b=1) (c : ℤ) (F : G → M) :
    ∏ a ∈ Finset.univ.filter (fun a => f a=c), F (a*b) =
      ∏ a ∈ Finset.univ.filter (fun a => f a=c), F a := by
  classical
  conv_rhs => rw [← fibre_fix f hm ho b hb c]
  rw [Finset.prod_image (fun x _ y _ h => mul_right_cancel h)]

theorem prod_fibre_swap (f : G → ℤ) (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1)
    (b : G) (hb : f b=-1) (c : ℤ) (F : G → M) :
    ∏ a ∈ Finset.univ.filter (fun a => f a=c), F (a*b) =
      ∏ a ∈ Finset.univ.filter (fun a => f a = -c), F a := by
  classical
  conv_rhs => rw [← fibre_swap f hm ho b hb c]
  rw [Finset.prod_image (fun x _ y _ h => mul_right_cancel h)]


theorem eta_inverts {K₁ : Type*} [Field K₁] (f : G → ℤ)
    (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1) (b : G) (hb : f b=-1) (F : G → K₁) :
    (∏ a ∈ Finset.univ.filter (fun a => f a=1), F (a*b)) /
      (∏ a ∈ Finset.univ.filter (fun a => f a=-1), F (a*b)) =
    ((∏ a ∈ Finset.univ.filter (fun a => f a=1), F a) /
      (∏ a ∈ Finset.univ.filter (fun a => f a=-1), F a))⁻¹ := by
  rw [prod_fibre_swap f hm ho b hb 1 F, prod_fibre_swap f hm ho b hb (-1) F]
  norm_num [inv_div]

theorem eta_fixed {K₁ : Type*} [Field K₁] (f : G → ℤ)
    (hm : ∀ x y, f (x*y)=f x*f y) (ho : f 1=1) (b : G) (hb : f b=1) (F : G → K₁) :
    (∏ a ∈ Finset.univ.filter (fun a => f a=1), F (a*b)) /
      (∏ a ∈ Finset.univ.filter (fun a => f a=-1), F (a*b)) =
    (∏ a ∈ Finset.univ.filter (fun a => f a=1), F a) /
      (∏ a ∈ Finset.univ.filter (fun a => f a=-1), F a) := by
  rw [prod_fibre_fix f hm ho b hb 1 F, prod_fibre_fix f hm ho b hb (-1) F]

theorem pow_mod_gen {M₁ : Type*} [Monoid M₁] {q : ℕ} {ζ : M₁} (hζ : ζ^q=1) (n : ℕ) :
    ζ^(n%q)=ζ^n := by
  conv_rhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

theorem pow_val_mul_gen {M₁ : Type*} [Monoid M₁] {q : ℕ} {ζ : M₁} (hζ : ζ^q=1)
    (x y : ZMod q) : ζ^((x*y).val)=ζ^(x.val*y.val) := by
  rw [ZMod.val_mul, pow_mod_gen hζ]

noncomputable def eta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) : K q :=
  (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=1),
    (zetaK q ^ (a : ZMod q).val - 1)) /
  (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1),
    (zetaK q ^ (a : ZMod q).val - 1))

theorem sigma_to_b {q : ℕ} [NeZero q] (σ : K q ≃ₐ[ℚ] K q) :
    ∃ b : (ZMod q)ˣ, σ (zetaK q) = zetaK q ^ (b : ZMod q).val :=
  ⟨IsCyclotomicExtension.Rat.galEquivZMod q (K q) σ,
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq q (K q) σ
      zetaK_isPrimitiveRoot.pow_eq_one⟩

theorem sigma_prod {q : ℕ} [NeZero q] (σ : K q ≃ₐ[ℚ] K q) {b : (ZMod q)ˣ}
    (hb : σ (zetaK q) = zetaK q ^ (b : ZMod q).val) (S : Finset ((ZMod q)ˣ)) :
    σ (∏ a ∈ S, (zetaK q ^ (a : ZMod q).val - 1)) =
      ∏ a ∈ S, (zetaK q ^ (((a*b : (ZMod q)ˣ) : ZMod q).val) - 1) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro a ha
  rw [map_sub, map_pow, map_one, hb, ← pow_mul, Units.val_mul,
    pow_val_mul_gen zetaK_isPrimitiveRoot.pow_eq_one]
  rw [Nat.mul_comm]

theorem eta_gal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q)
    (σ : K q ≃ₐ[ℚ] K q) : σ (eta χ) = eta χ ∨ σ (eta χ) = (eta χ)⁻¹ := by
  obtain ⟨b,hb⟩ := sigma_to_b σ
  have hp := sigma_prod σ hb
    (Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=1))
  have hm := sigma_prod σ hb
    (Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1))
  have hs : σ (eta χ) =
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=1),
        (zetaK q ^ ((a*b : (ZMod q)ˣ) : ZMod q).val - 1)) /
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1),
        (zetaK q ^ ((a*b : (ZMod q)ˣ) : ZMod q).val - 1)) := by
    rw [eta, map_div₀, hp, hm]
  rcases Sign.pm χ b with h | h
  · left
    rw [hs, eta]
    exact eta_fixed (Sign.sign χ) (Sign.mul χ) (Sign.one χ) b h
      (fun a : (ZMod q)ˣ => zetaK q ^ (a : ZMod q).val - 1)
  · right
    rw [hs, eta]
    exact eta_inverts (Sign.sign χ) (Sign.mul χ) (Sign.one χ) b h
      (fun a : (ZMod q)ˣ => zetaK q ^ (a : ZMod q).val - 1)

variable {A : Type*} [CommRing A] [IsDomain A] {ζ : A} {n : ℕ}
theorem prod_associated {ι : Type*} (hζ : IsPrimitiveRoot ζ n) (S : Finset ι)
    (e : ι → ℕ) (hS : ∀ a ∈ S, Nat.Coprime (e a) n) :
    Associated (∏ a ∈ S, (ζ^(e a)-1)) ((ζ-1)^S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 : Associated (ζ^(e a)-1) (ζ-1) :=
      (hζ.associated_sub_one_pow_sub_one_of_coprime (hS a (Finset.mem_insert_self a S))).symm
    have h2 := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ,
      mul_comm ((ζ-1)^S.card) (ζ-1)]
    exact h1.mul_mul h2

theorem assoc_of_card_eq {ι : Type*} (hζ : IsPrimitiveRoot ζ n) (S T : Finset ι)
    (e : ι → ℕ) (hS : ∀ a ∈ S, Nat.Coprime (e a) n)
    (hT : ∀ a ∈ T, Nat.Coprime (e a) n) (hc : S.card=T.card) :
    Associated (∏ a ∈ S, (ζ^(e a)-1)) (∏ a ∈ T, (ζ^(e a)-1)) := by
  have h1 := prod_associated hζ S e hS
  have h2 := prod_associated hζ T e hT
  rw [hc] at h1
  exact h1.trans h2.symm


theorem zetaO_primitive {q : ℕ} [NeZero q] : IsPrimitiveRoot (zetaO q) q :=
  zetaK_isPrimitiveRoot.toInteger_isPrimitiveRoot

theorem eta_products_associated {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℝ q) (hχ : χ ≠ 1) :
    Associated
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=1),
        ((zetaO q)^(a : ZMod q).val-1))
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1),
        ((zetaO q)^(a : ZMod q).val-1)) := by
  classical
  apply assoc_of_card_eq zetaO_primitive _ _ (fun a : (ZMod q)ˣ => (a : ZMod q).val)
  · intro a ha; exact ZMod.val_coe_unit_coprime a
  · intro a ha; exact ZMod.val_coe_unit_coprime a
  · apply card_eq_of_sum_zero Finset.univ (Sign.sign χ)
    · intro a ha
      rcases Sign.pm χ a with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · simpa using Sign.sum_zero χ hχ

theorem associated_quotient {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) {x y : R} (hx : x ≠ 0)
    (h : Associated x y) :
    ∃ u : Rˣ, algebraMap R F y / algebraMap R F x = algebraMap R F (u : R) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_⟩
  have hx0 : algebraMap R F x ≠ 0 := by
    exact fun hc => hx (hinj (by simpa using hc))
  rw [← hu, map_mul]
  field_simp

theorem zetaO_image {q : ℕ} [NeZero q] :
    algebraMap (NumberField.RingOfIntegers (K q)) (K q) (zetaO q) = zetaK q := rfl

theorem prod_image {q : ℕ} [NeZero q] (S : Finset ((ZMod q)ˣ)) :
    algebraMap (NumberField.RingOfIntegers (K q)) (K q)
      (∏ a ∈ S, ((zetaO q)^(a : ZMod q).val-1)) =
      ∏ a ∈ S, ((zetaK q)^(a : ZMod q).val-1) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro a ha
  rw [map_sub, map_pow, map_one, zetaO_image]

theorem eta_unit_image {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) (hχ : χ ≠ 1)
    (hne : (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1),
      ((zetaO q)^(a : ZMod q).val-1)) ≠ 0) :
    ∃ u : (NumberField.RingOfIntegers (K q))ˣ,
      eta χ = algebraMap (NumberField.RingOfIntegers (K q)) (K q)
        (u : NumberField.RingOfIntegers (K q)) := by
  obtain ⟨u,hu⟩ := associated_quotient
    (FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers (K q)) (K q)) hne
    (eta_products_associated χ hχ).symm
  refine ⟨u, ?_⟩
  rw [eta, ← prod_image, ← prod_image, hu]

theorem eta_trace_integer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) (hχ : χ ≠ 1)
    (hne : (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a=-1),
      ((zetaO q)^(a : ZMod q).val-1)) ≠ 0) :
    ∃ z : ℤ, algebraMap ℤ (K q) z = eta χ + (eta χ)⁻¹ := by
  haveI : IsGalois ℚ (K q) := IsCyclotomicExtension.isGalois {q} ℚ _
  obtain ⟨u,hu⟩ := eta_unit_image χ hχ hne
  have hi : IsIntegral ℤ (eta χ + (eta χ)⁻¹) := by
    rw [hu, ← map_units_inv]
    exact (NumberField.RingOfIntegers.isIntegral_coe _).add
      (NumberField.RingOfIntegers.isIntegral_coe _)
  have hf : ∀ σ : K q ≃ₐ[ℚ] K q, σ (eta χ + (eta χ)⁻¹) = eta χ + (eta χ)⁻¹ := by
    intro σ
    rw [map_add, map_inv₀]
    rcases eta_gal χ σ with h | h
    · rw [h]
    · rw [h, inv_inv, add_comm]
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (eta χ + (eta χ)⁻¹)).mpr hf
  have hrint : IsIntegral ℤ r := by
    apply IsIntegral.tower_bot (algebraMap ℚ (K q)).injective
    rw [hr]
    exact hi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hrint
  exact ⟨z, by rw [IsScalarTower.algebraMap_apply ℤ ℚ (K q), hz, hr]⟩


end NT0373EtaPort
/- Ported from Jason Hickey's Salt formalization (2026), Apache-2.0. -/

namespace NT0373EtaPort

theorem norm_add_inv_int {w : ℂ} (hw : w ≠ 0) {z : ℤ}
    (h : w + w⁻¹ = (z : ℂ)) :
    ∃ T : ℤ, ‖w‖ + ‖w‖⁻¹ = (T : ℝ) := by
  have hns : Complex.normSq w ≠ 0 := by
    simpa [Complex.normSq_eq_zero] using hw
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsq : ‖w‖ ^ 2 = Complex.normSq w := Complex.sq_norm w
  have him : w.im + -w.im / Complex.normSq w = 0 := by
    have hh := congrArg Complex.im h
    simpa [Complex.add_im, Complex.inv_im] using hh
  have hfac : w.im * (Complex.normSq w - 1) = 0 := by
    field_simp at him
    nlinarith [him]
  rcases mul_eq_zero.mp hfac with hzero | hone
  · have hre : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hzero])
    have hrene : w.re ≠ 0 := by
      intro hh
      exact hw (by rw [hre, hh]; simp)
    have hz : w.re + (w.re)⁻¹ = (z : ℝ) := by
      have hh : ((w.re + (w.re)⁻¹ : ℝ) : ℂ) = (((z : ℝ)) : ℂ) := by
        push_cast
        rw [← hre]
        exact h
      exact_mod_cast hh
    have hn : ‖w‖ = |w.re| := by
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hflip : -w.re + (-w.re)⁻¹ = -(w.re + (w.re)⁻¹) := by
      field_simp
      ring
    rcases abs_cases w.re with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ⟨z, by rw [hn, ha]; exact hz⟩
    · refine ⟨-z, ?_⟩
      rw [hn, ha, hflip, hz]
      push_cast
      ring
  · have h1 : Complex.normSq w = 1 := by linarith [sub_eq_zero.mp hone]
    have hn1 : ‖w‖ = 1 := by nlinarith [hsq, norm_nonneg w, h1]
    exact ⟨2, by rw [hn1]; norm_num⟩

theorem step3_sin_bridge {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    ‖1 - (zeta q) ^ a‖ = 2 * Real.sin (Real.pi * ((a : ℝ) / q)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) haq)
  have hmem : ((a : ℝ) / q) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast ha) hq,
      (div_lt_one hq).2 (by exact_mod_cast haq)⟩
  have hpow : (zeta q) ^ a =
      Complex.exp (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]
  rw [show (1 : ℂ) - Complex.exp (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) =
      (1 - Real.cos (2 * Real.pi * ((a : ℝ) / q))) -
        (Real.sin (2 * Real.pi * ((a : ℝ) / q))) * Complex.I by
      rw [Complex.exp_mul_I]; push_cast; ring]
  rw [Complex.norm_def]
  have hhalf : 1 - Real.cos (2 * Real.pi * ((a : ℝ) / q)) =
      2 * Real.sin (Real.pi * ((a : ℝ) / q)) ^ 2 := by
    rw [show 2 * Real.pi * ((a : ℝ) / q) = 2 * (Real.pi * ((a : ℝ) / q)) by ring,
      Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ((a : ℝ) / q))]
  have hsin : Real.sin (2 * Real.pi * ((a : ℝ) / q)) =
      2 * Real.sin (Real.pi * ((a : ℝ) / q)) * Real.cos (Real.pi * ((a : ℝ) / q)) := by
    rw [show 2 * Real.pi * ((a : ℝ) / q) = 2 * (Real.pi * ((a : ℝ) / q)) by ring,
      Real.sin_two_mul]
  have hs : 0 < Real.sin (Real.pi * ((a : ℝ) / q)) := by
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      nlinarith [hmem.2, Real.pi_pos])
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,

    Complex.sub_im, Complex.one_im, mul_one, zero_sub]
  rw [hhalf, hsin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  have htrig := Real.sin_sq_add_cos_sq (Real.pi * ((a : ℝ) / q))
  have hsquare :
      2 * Real.sin (Real.pi * ((a : ℝ) / q)) ^ 2 *
          (2 * Real.sin (Real.pi * ((a : ℝ) / q)) ^ 2) +
        -(2 * Real.sin (Real.pi * ((a : ℝ) / q)) *
          Real.cos (Real.pi * ((a : ℝ) / q))) *
        -(2 * Real.sin (Real.pi * ((a : ℝ) / q)) *
          Real.cos (Real.pi * ((a : ℝ) / q))) =
        (2 * Real.sin (Real.pi * ((a : ℝ) / q))) ^ 2 := by
    nlinarith
  rw [hsquare]
  exact Real.sqrt_sq_eq_abs _ |>.trans (abs_of_pos (by positivity))

theorem unit_ne_zero {q : ℕ} (hq : 1 < q) (a : (ZMod q)ˣ) :
    (a : ZMod q) ≠ 0 := by
  haveI : Fact (1 < q) := ⟨hq⟩
  intro h
  have hu : IsUnit (0 : ZMod q) := h ▸ a.isUnit
  rw [isUnit_zero_iff] at hu
  exact zero_ne_one hu

theorem prod_units_eq_prod_Ioo {q : ℕ} [NeZero q] (hq : 1 < q)
    {M : Type*} [CommMonoid M] (F : ℕ → M)
    (hF : ∀ a ∈ Finset.Ioo 0 q, ¬ Nat.Coprime a q → F a = 1) :
    ∏ u : (ZMod q)ˣ, F (u : ZMod q).val =
      ∏ a ∈ Finset.Ioo 0 q, F a := by
  classical
  have hmem : ∀ u : (ZMod q)ˣ, (u : ZMod q).val ∈
      (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q) := by
    intro u
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (unit_ne_zero hq u), ZMod.val_lt _⟩,
        ZMod.val_coe_unit_coprime u⟩
  have hbij : ∏ u : (ZMod q)ˣ, F (u : ZMod q).val =
      ∏ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q), F a := by
    refine Finset.prod_nbij' (fun u : (ZMod q)ˣ => (u : ZMod q).val)
      (fun a : ℕ => if h : Nat.Coprime a q then ZMod.unitOfCoprime a h else 1)
      (fun u _ => hmem u) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro u _
      simp only
      rw [dif_pos (ZMod.val_coe_unit_coprime u)]
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_val, ZMod.cast_id]
    · intro a ha
      obtain ⟨haI, hac⟩ := Finset.mem_filter.mp ha
      simp only
      rw [dif_pos hac, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt (Finset.mem_Ioo.mp haI).2]
  rw [hbij]
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro a ha hnot
  exact hF a ha (fun hc => hnot (Finset.mem_filter.mpr ⟨ha, hc⟩))

theorem char_vanishes_off_units {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℝ q) {a : ℕ} (hncop : ¬ Nat.Coprime a q) :
    χ (a : ZMod q) = 0 := by
  exact MulChar.map_nonunit χ (by rw [ZMod.isUnit_iff_coprime]; exact hncop)

theorem ne_one_of_sum_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℝ q) (hsum : ∑ a : ZMod q, χ a = 0) : χ ≠ 1 := by
  classical
  intro h
  rw [h, MulChar.sum_one_eq_card_units] at hsum
  have hp : 0 < Fintype.card ((ZMod q)ˣ) := Fintype.card_pos
  have hr : (0 : ℝ) < Fintype.card ((ZMod q)ˣ) := by exact_mod_cast hp
  rw [hsum] at hr
  exact lt_irrefl _ hr

theorem fibre_prod_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (S : Finset ((ZMod q)ˣ)) :
    (∏ a ∈ S, (zetaO q ^ (a : ZMod q).val - 1)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  intro hz
  have hone : zetaO q ^ (a : ZMod q).val = 1 := sub_eq_zero.mp hz
  have hdvd : q ∣ (a : ZMod q).val :=
    (zetaO_primitive.pow_eq_one_iff_dvd _).mp hone
  have hp : 0 < (a : ZMod q).val := ZMod.val_pos.mpr (unit_ne_zero hq a)
  exact absurd (Nat.le_of_dvd hp hdvd) (not_le.mpr (ZMod.val_lt _))

theorem fibre_prod_K_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (S : Finset ((ZMod q)ˣ)) :
    (∏ a ∈ S, (zetaK q ^ (a : ZMod q).val - 1)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  intro hz
  have hone : zetaK q ^ (a : ZMod q).val = 1 := sub_eq_zero.mp hz
  have hdvd : q ∣ (a : ZMod q).val :=
    (zetaK_isPrimitiveRoot.pow_eq_one_iff_dvd _).mp hone
  have hp : 0 < (a : ZMod q).val := ZMod.val_pos.mpr (unit_ne_zero hq a)
  exact absurd (Nat.le_of_dvd hp hdvd) (not_le.mpr (ZMod.val_lt _))

theorem eta_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℝ q) : eta χ ≠ 0 := by
  rw [eta]
  exact div_ne_zero (fibre_prod_K_ne_zero hq _) (fibre_prod_K_ne_zero hq _)

theorem eta_image {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) :
    algebraMap (K q) ℂ (eta χ) =
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a = 1),
          (zeta q ^ (a : ZMod q).val - 1)) /
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a = -1),
          (zeta q ^ (a : ZMod q).val - 1)) := by
  classical
  rw [eta, map_div₀, map_prod, map_prod]
  rfl

theorem eta_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) :
    ‖algebraMap (K q) ℂ (eta χ)‖ =
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a = 1),
          ‖zeta q ^ (a : ZMod q).val - 1‖) /
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod q)ˣ => Sign.sign χ a = -1),
          ‖zeta q ^ (a : ZMod q).val - 1‖) := by
  classical
  rw [eta_image, norm_div, norm_prod, norm_prod]

theorem sine_prod_eq_eta_norm_inv {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℝ q) (e : ℕ → ℤ)
    (he : ∀ a, (e a : ℝ) = -χ a) :
    (∏ a ∈ Finset.Ioo 0 q,
        (2 * Real.sin (Real.pi * a / q)) ^ (e a)) =
      ‖algebraMap (K q) ℂ (eta χ)‖⁻¹ := by
  classical
  set g : ℕ → ℝ := fun a => ‖1 - zeta q ^ a‖ with hg
  have hstep : ∀ a ∈ Finset.Ioo 0 q,
      (2 * Real.sin (Real.pi * a / q)) ^ (e a) = g a ^ (e a) := by
    intro a ha
    obtain ⟨h0, hlt⟩ := Finset.mem_Ioo.mp ha
    rw [hg, mul_div_assoc, ← step3_sin_bridge h0 hlt]
  rw [Finset.prod_congr rfl hstep]
  have hoff : ∀ a ∈ Finset.Ioo 0 q, ¬ Nat.Coprime a q → g a ^ (e a) = 1 := by
    intro a _ hnc
    have hz : ((e a : ℤ) : ℝ) = 0 := by
      rw [he a, char_vanishes_off_units χ hnc, neg_zero]
    have hz0 : e a = 0 := by exact_mod_cast hz
    rw [hz0, zpow_zero]
  rw [← prod_units_eq_prod_Ioo hq (fun a => g a ^ (e a)) hoff]
  have hexp : ∀ u : (ZMod q)ˣ,
      e (u : ZMod q).val = -Sign.sign χ u := by
    intro u
    have h1 := he (u : ZMod q).val
    have h2 : (((u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q) := by
      rw [ZMod.natCast_val, ZMod.cast_id]
    rw [h2, ← Sign.cast χ u] at h1
    exact_mod_cast h1
  have hfilt : Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ Sign.sign χ u = 1) =
      Finset.univ.filter (fun u : (ZMod q)ˣ => Sign.sign χ u = -1) := by
    apply Finset.filter_congr
    intro u _
    rcases Sign.pm χ u with h | h <;> simp [h]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun u : (ZMod q)ˣ => Sign.sign χ u = 1)
      (fun u => g (u : ZMod q).val ^ (e (u : ZMod q).val)),
    hfilt, eta_norm]
  have hone : ∀ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => Sign.sign χ u = 1),
      g (u : ZMod q).val ^ (e (u : ZMod q).val) =
        ‖zeta q ^ (u : ZMod q).val - 1‖⁻¹ := by
    intro u hu
    rw [hexp u, (Finset.mem_filter.mp hu).2, hg]
    simp [norm_sub_rev]
  have hneg : ∀ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => Sign.sign χ u = -1),
      g (u : ZMod q).val ^ (e (u : ZMod q).val) =
        ‖zeta q ^ (u : ZMod q).val - 1‖ := by
    intro u hu
    rw [hexp u, (Finset.mem_filter.mp hu).2, hg]
    simp [norm_sub_rev]
  rw [Finset.prod_congr rfl hone, Finset.prod_congr rfl hneg,
    Finset.prod_inv_distrib]
  field_simp

theorem exists_int_add_inv_sine_prod {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℝ q) (hsum : ∑ a : ZMod q, χ a = 0)
    (e : ℕ → ℤ) (he : ∀ a, (e a : ℝ) = -χ a) :
    ∃ T : ℤ,
      (∏ a ∈ Finset.Ioo 0 q, (2 * Real.sin (Real.pi * a / q)) ^ (e a)) +
      (∏ a ∈ Finset.Ioo 0 q, (2 * Real.sin (Real.pi * a / q)) ^ (e a))⁻¹ = T := by
  classical
  by_cases hq : 1 < q
  · set w : ℂ := algebraMap (K q) ℂ (eta χ) with hw
    have hwne : w ≠ 0 := by
      rw [hw]
      exact (map_ne_zero_iff _ (algebraMap (K q) ℂ).injective).mpr (eta_ne_zero hq χ)
    obtain ⟨z, hz⟩ := eta_trace_integer χ (ne_one_of_sum_zero χ hsum)
      (fibre_prod_ne_zero hq _)
    have hzC : w + w⁻¹ = (z : ℂ) := by
      have h := congrArg (algebraMap (K q) ℂ) hz
      rw [map_add, map_inv₀] at h
      rw [hw, ← h]
      simp
    obtain ⟨T, hT⟩ := norm_add_inv_int hwne hzC
    refine ⟨T, ?_⟩
    rw [sine_prod_eq_eta_norm_inv hq χ e he, ← hw, inv_inv, add_comm]
    exact hT
  · have hq1 : q = 1 := by
      have := Nat.pos_of_ne_zero (NeZero.ne q)
      omega
    subst q
    have hempty : Finset.Ioo 0 1 = (∅ : Finset ℕ) := by decide
    refine ⟨2, ?_⟩
    rw [hempty, Finset.prod_empty]
    norm_num

end NT0373EtaPort

/- Inlined proof component: NT0373EvenUnit -/

namespace NT0373EvenUnit

/-- A positive real algebraic unit written through its logarithm. -/
theorem two_cosh_log {x : ℝ} (hx : 0 < x) :
    2 * Real.cosh (Real.log x) = x + x⁻¹ := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hx]
  field_simp

/-- The positive root of `X² - 3X + 1` is the golden-ratio square. -/
theorem golden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- The elementary real inequality underlying the cyclotomic-unit lower bound. -/
theorem cosh_floor {y : ℝ} (hy : 0 ≤ y) (h : 3 ≤ 2 * Real.cosh y) :
    Real.log ((3 + Real.sqrt 5) / 2) ≤ y := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by
    nlinarith only [h5, Real.sqrt_nonneg 5]
  have hs3 : Real.sqrt 5 < 3 := by
    nlinarith only [hs2, h5]
  set t : ℝ := Real.exp y with ht
  have ht0 : 0 < t := Real.exp_pos y
  have ht1 : 1 ≤ t := Real.one_le_exp hy
  have hsum : 3 ≤ t + t⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg] at h
    rw [ht]
    linarith [h]
  have hquad : 0 ≤ t ^ 2 - 3 * t + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt ht0)
    field_simp at hmul
    linarith only [hmul]
  have hroot : (3 + Real.sqrt 5) / 2 ≤ t := by
    nlinarith only [ht1, hs2, hquad, h5]
  calc
    Real.log ((3 + Real.sqrt 5) / 2) ≤ Real.log t :=
      Real.log_le_log (by linarith only [hs3, hs2]) hroot
    _ = y := by rw [ht, Real.log_exp]

/-- If a positive real number and its inverse have an integral sum and the
number is nontrivial, its logarithm is separated from zero by the golden
constant. This is the real-algebraic endpoint of the cyclotomic-unit argument. -/
theorem abs_log_lower_of_int_trace {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (htrace : ∃ z : ℤ, (z : ℝ) = x + x⁻¹) :
    Real.log ((3 + Real.sqrt 5) / 2) ≤ |Real.log x| := by
  obtain ⟨z, hz⟩ := htrace
  have hlog : Real.log x ≠ 0 := by
    intro hzero
    have := congrArg Real.exp hzero
    simp [Real.exp_log hx] at this
    exact hx1 this
  have hcosh : (z : ℝ) = 2 * Real.cosh |Real.log x| := by
    rw [hz, ← two_cosh_log hx, Real.cosh_abs]
  have hgt : (2 : ℝ) < (z : ℝ) := by
    rw [hcosh]
    have := Real.one_lt_cosh.mpr (abs_ne_zero.mpr hlog)
    linarith
  have hz3 : (3 : ℤ) ≤ z := by
    have hz2 : (2 : ℤ) < z := by exact_mod_cast hgt
    omega
  apply cosh_floor (abs_nonneg _)
  rw [← hcosh]
  exact_mod_cast hz3

/-- Equivalent exponential form of the same unit gap. -/
theorem golden_le_max_of_int_trace {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (htrace : ∃ z : ℤ, (z : ℝ) = x + x⁻¹) :
    (3 + Real.sqrt 5) / 2 ≤ max x x⁻¹ := by
  have h := abs_log_lower_of_int_trace hx hx1 htrace
  have hgold : 0 < (3 + Real.sqrt 5) / 2 := by positivity
  have hexp := Real.exp_le_exp.mpr h
  rw [Real.exp_log hgold] at hexp
  rcases le_total 1 x with hxge | hxle
  · rw [abs_of_nonneg (Real.log_nonneg hxge), Real.exp_log hx] at hexp
    have hinv : x⁻¹ ≤ x := by
      have hi : x⁻¹ ≤ 1 := (inv_le_one₀ hx).mpr hxge
      exact hi.trans hxge
    simpa [max_eq_left hinv] using hexp
  · have hxle' : x ≤ 1 := hxle
    have hlogle : Real.log x ≤ 0 := Real.log_nonpos hx.le hxle'
    rw [abs_of_nonpos hlogle, Real.exp_neg, Real.exp_log hx] at hexp
    have hself : x ≤ x⁻¹ := by
      have h1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hxle'
      exact hxle'.trans h1
    simpa [max_eq_right hself] using hexp

end NT0373EvenUnit

/- Inlined proof component: NT0373GaussGeneral -/

namespace NT0373GaussGeneral

open Complex
open scoped ZMod
set_option maxHeartbeats 1000000

theorem gauss_sq_general {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (q : ℂ) := by
  let τ := gaussSum χ ZMod.stdAddChar
  have hdft (k : ZMod q) : 𝓕 χ k = χ (-k) * τ := by
    simpa [τ, hquad.inv] using hprim.fourierTransform_eq_inv_mul_gaussSum k
  have hdouble := congrFun (ZMod.dft_dft (χ : ZMod q → ℂ)) (1 : ZMod q)
  have hdftfun : (𝓕 χ : ZMod q → ℂ) = fun k => χ (-k) * τ :=
    funext hdft
  rw [hdftfun] at hdouble
  have hleft : 𝓕 (fun k : ZMod q => χ (-k) * τ) 1 =
      τ * (χ 1 * τ) := by
    rw [show (fun k : ZMod q => χ (-k) * τ) =
      fun k => (fun j => χ (-j)) k * τ by rfl]
    rw [ZMod.dft_mul_const]
    change 𝓕 (fun j : ZMod q => χ (-j)) 1 * τ = τ * (χ 1 * τ)
    rw [congrFun (ZMod.dft_comp_neg (χ : ZMod q → ℂ)) 1, hdft]
    simp
  rw [hleft] at hdouble
  have hminus : χ (-(1 : ZMod q)) = χ (-1) := by rfl
  simp only [Pi.neg_apply, one_smul, map_one] at hdouble
  rw [hminus] at hdouble
  have hm1sq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul]
    simp
  simpa [τ, pow_two, mul_comm, mul_left_comm, mul_assoc] using hdouble

theorem norm_gauss_general {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (hq : 3 ≤ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have hs := gauss_sq_general χ hprim hquad
  have hm1 : ‖χ (-1)‖ = 1 := by
    rcases hquad (-1) with h0 | h1 | hm1
    · have hu : IsUnit (χ (-1)) := IsUnit.map χ isUnit_neg_one
      exact False.elim (hu.ne_zero h0)
    · simp [h1]
    · simp [hm1]
  have hnorm : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    rw [← norm_pow, hs, norm_mul, hm1, one_mul]
    simp
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  nlinarith [Real.sq_sqrt hq0, norm_nonneg (gaussSum χ ZMod.stdAddChar),
    Real.sqrt_nonneg (q : ℝ)]

end NT0373GaussGeneral

/- Inlined proof component: NT0373I -/

namespace NT0373I
open Complex
open scoped BigOperators ZMod

noncomputable def signRu {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) : ℝˣ := by
  classical exact if χ (a : ZMod q) = 1 then 1 else -1

theorem signRu_coe {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic)
    (a : (ZMod q)ˣ) : (((signRu χ a : ℝ) : ℂ)) = χ (a : ZMod q) := by
  classical
  unfold signRu
  split_ifs with h
  · simp [h]
  · rcases hQ (a : ZMod q) with h0 | h1 | hm
    · have hu : IsUnit (χ (a : ZMod q)) := a.isUnit.map χ
      rw [h0] at hu
      exact (not_isUnit_zero hu).elim
    · exact (h h1).elim
    · simp [hm]

noncomputable def toRHom {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic) :
    (ZMod q)ˣ →* ℝˣ where
  toFun := signRu χ
  map_one' := by
    classical
    unfold signRu
    simp
  map_mul' x y := by
    apply Units.ext
    apply Complex.ofReal_injective
    push_cast
    rw [signRu_coe χ hQ, signRu_coe χ hQ, signRu_coe χ hQ]
    push_cast
    exact map_mul _ _ _

noncomputable def toR {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic) :
    DirichletCharacter ℝ q := MulChar.ofUnitHom (toRHom χ hQ)

theorem toR_cast {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic)
    (a : ZMod q) : (((toR χ hQ a : ℝ) : ℂ)) = χ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [toR, MulChar.ofUnitHom_coe]
    exact signRu_coe χ hQ u
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha]
    simp

theorem toR_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic)
    (hne : χ ≠ 1) : toR χ hQ ≠ 1 := by
  intro h
  apply hne
  ext a
  have hc := toR_cast χ hQ a
  rw [h] at hc
  simpa using hc.symm

noncomputable def exponent {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ) : ℤ := by
  classical exact if χ (a : ZMod q) = 1 then -1 else if χ (a : ZMod q) = -1 then 1 else 0

theorem exponent_spec {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic) (a : ℕ) :
    ((exponent χ a : ℤ) : ℂ) = -χ (a : ZMod q) := by
  classical
  unfold exponent
  split_ifs with h1 hm
  · rw [h1]; norm_num
  · rw [hm]; norm_num
  · rcases hQ (a : ZMod q) with h0 | h1' | hm'
    · rw [h0]; norm_num
    · exact (h1 h1').elim
    · exact (hm hm').elim

theorem exponent_spec_real {q : ℕ} (χ : DirichletCharacter ℂ q) (hQ : χ.IsQuadratic)
    (a : ℕ) : (exponent χ a : ℝ) = -toR χ hQ (a : ZMod q) := by
  apply Complex.ofReal_injective
  push_cast
  rw [toR_cast χ hQ, exponent_spec χ hQ]

private theorem log_base {q n : ℕ} (hn : n ∈ Finset.Ioo 0 q) :
    Real.log (4 * Real.sin (Real.pi * n / q) ^ 2) =
      2 * Real.log (2 * Real.sin (Real.pi * n / q)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioo.mp hn).1
  have hnlt : (n : ℝ) < q := by exact_mod_cast (Finset.mem_Ioo.mp hn).2
  have hqpos : (0 : ℝ) < q := lt_trans hnpos hnlt
  have hs : 0 < Real.sin (Real.pi * (n / q : ℝ)) :=
    NT0373Boundary.sin_pi_mul_pos
      ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
  have hs' : 0 < Real.sin (Real.pi * n / q) := by
    convert hs using 1 <;> ring
  have hb : 2 * Real.sin (Real.pi * n / q) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hs')
  rw [show 4 * Real.sin (Real.pi * n / q) ^ 2 =
      (2 * Real.sin (Real.pi * n / q)) * (2 * Real.sin (Real.pi * n / q)) by ring,
    Real.log_mul hb hb]
  ring

private theorem product_pos {q : ℕ} [NeZero q] (e : ℕ → ℤ) :
    0 < ∏ a ∈ Finset.Ioo 0 q, (2 * Real.sin (Real.pi * a / q)) ^ e a := by
  apply Finset.prod_pos
  intro n hn
  apply zpow_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioo.mp hn).1
  have hnlt : (n : ℝ) < q := by exact_mod_cast (Finset.mem_Ioo.mp hn).2
  have hqpos : (0 : ℝ) < q := lt_trans hnpos hnlt
  have hs := NT0373Boundary.sin_pi_mul_pos
    ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
  apply mul_pos (by norm_num)
  convert hs using 1 <;> ring

 theorem statement_i {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hQ : χ.IsQuadratic) (hq : 3 ≤ q) (heven : χ (-1) = 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≥
      (q : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((3 + Real.sqrt 5) / 2) := by
  classical
  let τ := gaussSum χ ZMod.stdAddChar
  let e := exponent χ
  let P := ∏ a ∈ Finset.Ioo 0 q, (2 * Real.sin (Real.pi * a / q)) ^ e a
  have hne : χ ≠ 1 := NT0373Basic.primitive_ne_one χ hprim hq
  have hsum : ∑ a : ZMod q, toR χ hQ a = 0 :=
    MulChar.sum_eq_zero_of_ne_one (toR_ne_one χ hQ hne)
  obtain ⟨T, hT⟩ := NT0373EtaPort.exists_int_add_inv_sine_prod
    (toR χ hQ) hsum e (exponent_spec_real χ hQ)
  have hPpos : 0 < P := product_pos e
  have hlogP : Real.log P = ∑ n ∈ Finset.Ioo 0 q,
      (e n : ℝ) * Real.log (2 * Real.sin (Real.pi * n / q)) := by
    rw [show P = ∏ n ∈ Finset.Ioo 0 q,
        (2 * Real.sin (Real.pi * n / q)) ^ e n by rfl,
      Real.log_prod]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Real.log_zpow]
    · intro n hn
      apply zpow_ne_zero
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioo.mp hn).1
      have hnlt : (n : ℝ) < q := by exact_mod_cast (Finset.mem_Ioo.mp hn).2
      have hqpos : (0 : ℝ) < q := lt_trans hnpos hnlt
      have hs := NT0373Boundary.sin_pi_mul_pos
        ⟨div_pos hnpos hqpos, (div_lt_one hqpos).mpr hnlt⟩
      exact ne_of_gt (mul_pos (by norm_num) (by convert hs using 1 <;> ring))
  have hτL : τ * DirichletCharacter.LFunction χ 1 = (Real.log P : ℂ) := by
    rw [NT0373Even.tau_L_even_logsin χ hprim hQ hq heven τ rfl]
    rw [show Finset.Icc 1 (q - 1) = Finset.Ioo 0 q by ext n; simp; omega]
    rw [show (∑ n ∈ Finset.Ioo 0 q, χ (n : ZMod q) *
          (Real.log (4 * Real.sin (Real.pi * n / q) ^ 2) : ℂ)) =
        ∑ n ∈ Finset.Ioo 0 q, χ (n : ZMod q) *
          (2 * Real.log (2 * Real.sin (Real.pi * n / q)) : ℂ) by
      apply Finset.sum_congr rfl
      intro n hn
      rw [log_base hn]
      push_cast
      rfl]
    rw [hlogP]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [exponent_spec χ hQ]
    push_cast
    ring
  have hP1 : P ≠ 1 := by
    intro h
    have hz : τ * DirichletCharacter.LFunction χ 1 = 0 := by simpa [h] using hτL
    exact NT0373Basic.primitive_quadratic_L_one_ne_zero χ hprim hQ hq
      ((mul_eq_zero.mp hz).resolve_left (by
        intro ht
        have := NT0373GaussGeneral.norm_gauss_general χ hprim hQ hq
        change gaussSum χ ZMod.stdAddChar = 0 at ht
        rw [ht, norm_zero] at this
        have : (0 : ℝ) = Real.sqrt q := this
        have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 (by positivity)
        linarith))
  have hgold : Real.log ((3 + Real.sqrt 5) / 2) ≤ |Real.log P| :=
    NT0373EvenUnit.abs_log_lower_of_int_trace hPpos hP1 ⟨T, hT.symm⟩
  have hnorm : ‖τ * DirichletCharacter.LFunction χ 1‖ = |Real.log P| := by
    rw [hτL, Complex.norm_real, Real.norm_eq_abs]
  have htau : ‖τ‖ = Real.sqrt q := NT0373GaussGeneral.norm_gauss_general χ hprim hQ hq
  have hsqrt : Real.sqrt q = (q : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hqpos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [← hnorm, norm_mul, htau, hsqrt] at hgold
  have hdiv : Real.log ((3 + Real.sqrt 5) / 2) / (q : ℝ) ^ (1 / 2 : ℝ) ≤
      ‖DirichletCharacter.LFunction χ 1‖ := (div_le_iff₀ hqpos).2 (by simpa [mul_comm] using hgold)
  have heq : (q : ℝ) ^ (-(1 : ℝ) / 2) = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [heq]
  simpa [div_eq_mul_inv, mul_comm] using hdiv

end NT0373I


namespace PanPan_P240_Ex2



namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-! ## Shared preamble shells (honest defining data) -/

/-- `χ` is a **real character** (real non-principal = real primitive / quadratic),
encoded by `MulChar.IsQuadratic` (values in `{0, ±1}`, equivalently `χ² = χ⁰`). -/
def IsRealChar {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop := χ.IsQuadratic


/- ═══════════════ P240, 习题2 — lower bounds for L(1,χ) (Chapter 17) ═══════════════ -/

namespace P240_Ex2

/-- (P240, 习题2(a)).  *Let `χ` be a real primitive character modulo `q` (`q ≥ 3`).
Then `τ(χ) L(1,χ) = -∑_{n=1}^{q} χ(n) log(1 - e(n/q))` (with `e(x) = e^{2πix}` and
`τ(χ)` the Gauss sum); moreover, if `χ(-1) = -1`, then
`τ(χ) L(1,χ) = -iπ q⁻¹ ∑_{n=1}^{q} n χ(n)`.* -/
theorem statement_a :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q →
      τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) →
      (τ * DirichletCharacter.LFunction χ 1 =
          -∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) *
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)))
        ∧ (χ (-1) = -1 →
            τ * DirichletCharacter.LFunction χ 1 =
              -Complex.I * Real.pi * (q : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))) := by
  exact NT0373StatementA.statement_a_test

/-- (P240, 习题2(d)).  *If `χ(-1) = -1`, then `|S| ≥ q/12` (where `S = ∑_{n=1}^{q} n χ(n)`),
and hence (using `|τ(χ)| = √q`) `L(1,χ) ≥ (π/12) q^{-1/2}`.* -/
theorem statement_d :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = -1 →
      (‖(∑ n ∈ Finset.Icc 1 q, (n : ℂ) * χ (n : ZMod q))‖ ≥ (q : ℝ) / 12)
        ∧ ‖DirichletCharacter.LFunction χ 1‖ ≥ (Real.pi / 12) * (q : ℝ) ^ (-(1 : ℝ) / 2) := by
  exact NT0373StatementD.statement_d_test

/-- (P240, 习题2(e)).  *If `χ(-1) = 1` (an even real primitive character), then
`τ(χ) L(1,χ) = -(1/2)∑_{n=1}^{q-1} χ(n) log(4 sin²(πn/q))`.
The source TeX omits the factor `1/2`: pairing `n` and `q-n` in part (a)
replaces two logarithms by `log(4 sin²(πn/q))`.* -/
theorem statement_e :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℂ),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = 1 →
      τ = ∑ a : ZMod q, χ a * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) →
      τ * DirichletCharacter.LFunction χ 1 =
        -(1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 (q - 1), χ (n : ZMod q) *
          (Real.log (4 * (Real.sin (Real.pi * n / q)) ^ 2) : ℂ) := by
  intro q _ χ τ hp hr hq he hτ
  have hτg : τ = gaussSum χ ZMod.stdAddChar := by
    rw [hτ]
    unfold gaussSum ZMod.stdAddChar
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [ZMod.cast_eq_val]
    push_cast
    ring
  exact NT0373Even.tau_L_even_logsin χ hp hr hq he τ hτg

/-- (P240, 习题2(i)).  *If `χ(-1) = 1` (an even real primitive character), then
`L(1,χ) ≥ q^{-1/2} log((3+√5)/2)`.* -/
theorem statement_i :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → IsRealChar χ → 3 ≤ q → χ (-1) = 1 →
      ‖DirichletCharacter.LFunction χ 1‖ ≥
        (q : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((3 + Real.sqrt 5) / 2) := by
  intro q _ χ hp hr hq he
  exact NT0373I.statement_i χ hp hr hq he

end P240_Ex2

end PanPan.FoundationsAnalyticNT

end PanPan_P240_Ex2


#print axioms PanPan_P240_Ex2.PanPan.FoundationsAnalyticNT.P240_Ex2.statement_a
#print axioms PanPan_P240_Ex2.PanPan.FoundationsAnalyticNT.P240_Ex2.statement_d
#print axioms PanPan_P240_Ex2.PanPan.FoundationsAnalyticNT.P240_Ex2.statement_e
#print axioms PanPan_P240_Ex2.PanPan.FoundationsAnalyticNT.P240_Ex2.statement_i
