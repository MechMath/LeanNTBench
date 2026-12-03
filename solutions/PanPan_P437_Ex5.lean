/-
NT-0378, Pan & Pan, Foundations of Analytic Number Theory, P437.Ex5.
Reference proof for PR 824 (head fd90def7c80d25674a59aa667744d0a32a918d9c).

The exponential-sum and sawtooth-Fourier portions are adapted from Salt,
pinned commit 64d4770765f318fca91bdf686c0fa6e05535bc68.
Copyright (c) 2026 Jason Hickey. Apache-2.0. Authors: Jason Hickey, Claude.
The lattice-counting and trapezoid reduction is adapted from the reference proof
for NT-0372 / PanPan P437.Ex4 in this repository.
-/
import Mathlib


/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/


/-!
# The Kusmin–Landau inequality and van der Corput's second-derivative test

This file develops the B-side foundation of the van der Corput exponential-sum
toolkit: the **Kusmin–Landau inequality** (`kusmin_landau`) and the discrete
**second-derivative test** (`vdC_second_derivative`, milestone 2).

## House note on the character

A concurrent executor is building `Salt/ExpSum/Basic.lean` with an additive
character `eR (x : ℝ) : ℂ := Complex.exp (2πi x)` and its API.  To stay
independent this file defines a **private local copy** `eK` with the *same*
definition.  The house should **unify `eK` with `eR` at wire-in** — every use
of `eK` here is exactly `Complex.exp (2 * π * x * I)`.

## Milestone 1 — Kusmin–Landau

Stated discretely on the consecutive differences `g n := f (n+1) - f n`.

**Mathematical note (a real catch).**  The naive discrete hypothesis
"`Int.fract (g n) ∈ [δ, 1-δ]` and `g` monotone" is *insufficient*: without
pinning `g n` into a *single* unit interval the bound degrades to
`O((b-a)/δ)` (each integer that `g` crosses between samples costs `≍ 1/δ` of
total variation).  In the continuous Kusmin–Landau this cannot happen —
continuity + monotonicity + "bounded away from integers" force `g` to stay in
one interval `(m+δ, m+1-δ)`.  We therefore state the honest discrete shadow:
there is a fixed integer `m` with `g n ∈ [m+δ, m+1-δ]` throughout.  This is
exactly the window that milestone 2's decomposition produces, so the two
milestones are internally consistent.

Result: `‖∑ n ∈ Ioc a b, eK (f n)‖ ≤ 1 / δ`  (absolute constant `C = 1`).

The engine is the telescoping weight `w n := (1 - eK (g n))⁻¹`.  Its key
feature (`wK_re`) is that `Re (w n) = 1/2` is *constant*, so the Abel
differences `w (n+1) - w n` are purely imaginary and their total variation
telescopes through `Im (w n) = cot(π · g n)/2`, which is monotone because `g`
is monotone.
-/

namespace Salt.ExpSum

open Real Finset

/-- Private local additive character `eK x = exp(2πi x)`.  **Unify with
`Basic.eR` at wire-in** (identical definition). -/
noncomputable def eK (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

@[simp] lemma eK_norm (x : ℝ) : ‖eK x‖ = 1 := by
  simp only [eK]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eK_add (x y : ℝ) : eK (x + y) = eK x * eK y := by
  simp only [eK, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Periodicity: `eK` is unchanged by adding an integer. -/
lemma eK_add_intCast (x : ℝ) (k : ℤ) : eK (x + (k : ℝ)) = eK x := by
  have h : (((2 * π * (x + (k : ℝ))) : ℝ) : ℂ) * Complex.I
      = (((2 * π * x : ℝ)) : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [eK, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `eK` in real cos/sin form. -/
lemma eK_eq (s : ℝ) :
    eK s = (Real.cos (2 * π * s) : ℂ) + (Real.sin (2 * π * s) : ℂ) * Complex.I := by
  simp only [eK, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma eK_re (s : ℝ) : (eK s).re = Real.cos (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma eK_im (s : ℝ) : (eK s).im = Real.sin (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

lemma one_sub_eK_re (s : ℝ) : (1 - eK s).re = 2 * Real.sin (π * s) ^ 2 := by
  have h1 : (1 - eK s).re = 1 - Real.cos (2 * π * s) := by simp [eK_re]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

lemma one_sub_eK_im (s : ℝ) : (1 - eK s).im = -(2 * Real.sin (π * s) * Real.cos (π * s)) := by
  have h1 : (1 - eK s).im = -Real.sin (2 * π * s) := by simp [eK_im]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.sin_two_mul]

lemma normSq_one_sub_eK (s : ℝ) : Complex.normSq (1 - eK s) = 4 * Real.sin (π * s) ^ 2 := by
  rw [Complex.normSq_apply, one_sub_eK_re, one_sub_eK_im]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

/-- Norm of `1 - eK s` as `2|sin(πs)|`. -/
lemma norm_one_sub_eK (s : ℝ) : ‖1 - eK s‖ = 2 * |Real.sin (π * s)| := by
  rw [Complex.norm_def, normSq_one_sub_eK]
  rw [show (4 : ℝ) * Real.sin (π * s) ^ 2 = (2 * |Real.sin (π * s)|) ^ 2 by
        rw [mul_pow]; rw [sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

/-- The telescoping weight. -/
noncomputable def wK (s : ℝ) : ℂ := (1 - eK s)⁻¹

/-- `Re (wK s) = 1/2` (constant!) whenever `sin(πs) ≠ 0`. -/
lemma wK_re (s : ℝ) (hs : Real.sin (π * s) ≠ 0) : (wK s).re = 1 / 2 := by
  rw [wK, Complex.inv_re, normSq_one_sub_eK, one_sub_eK_re]
  have : Real.sin (π * s) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  ring

/-- `Im (wK s) = cos(πs)/(2 sin(πs)) = cot(πs)/2`. -/
lemma wK_im (s : ℝ) (hs : Real.sin (π * s) ≠ 0) :
    (wK s).im = Real.cos (π * s) / (2 * Real.sin (π * s)) := by
  rw [wK, Complex.inv_im, normSq_one_sub_eK, one_sub_eK_im]
  field_simp
  ring

/-- `‖wK s‖ = 1 / (2|sin(πs)|)`. -/
lemma norm_wK (s : ℝ) : ‖wK s‖ = 1 / (2 * |Real.sin (π * s)|) := by
  rw [wK, norm_inv, norm_one_sub_eK, inv_eq_one_div]

/-- `sin(πs) > 0` for `s ∈ (0,1)`. -/
lemma sin_pi_mul_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < Real.sin (π * s) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

/-- Jordan's inequality, symmetrised: `sin(πs) ≥ 2δ` for `s ∈ [δ, 1-δ]`, `δ ≤ 1/2`. -/
lemma sin_pi_mul_ge {δ s : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hs1 : δ ≤ s)
    (hs2 : s ≤ 1 - δ) : 2 * δ ≤ Real.sin (π * s) := by
  have hkey : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (π * t) := by
    intro t ht0 ht1
    have hj := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
    have hid : 2 / π * (π * t) = 2 * t := by field_simp
    linarith [hid ▸ hj]
  by_cases h : s ≤ 1 / 2
  · exact le_trans (by linarith) (hkey s (by linarith) h)
  · replace h := not_le.mp h
    have hsym : Real.sin (π * s) = Real.sin (π * (1 - s)) := by
      rw [show π * (1 - s) = π - π * s by ring, Real.sin_pi_sub]
    rw [hsym]
    exact le_trans (by linarith) (hkey (1 - s) (by linarith) (by linarith))

/-- Monotonicity of `Im (wK ·) = cot(π ·)/2`: antitone on `(0,1)`. -/
lemma wK_im_antitone {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1) :
    Real.cos (π * s₂) / (2 * Real.sin (π * s₂))
      ≤ Real.cos (π * s₁) / (2 * Real.sin (π * s₁)) := by
  have hs1 : 0 < Real.sin (π * s₁) := sin_pi_mul_pos h1 (lt_of_le_of_lt h12 h2)
  have hs2 : 0 < Real.sin (π * s₂) := sin_pi_mul_pos (lt_of_lt_of_le h1 h12) h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsin : 0 ≤ Real.sin (π * s₂ - π * s₁) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos, mul_pos Real.pi_pos h1]
  rw [Real.sin_sub] at hsin
  nlinarith [hsin]

/-- A purely imaginary complex number has norm equal to `|Im|`. -/
lemma norm_eq_abs_im_of_re_eq_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply, h, zero_mul, zero_add, ← sq,
    Real.sqrt_sq_eq_abs]

/-- Abel summation over `range (N+1)`, telescoped form. -/
lemma abel_range (C B : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), C k * (B k - B (k + 1))
      = C 0 * B 0 - C N * B (N + 1) + ∑ k ∈ range N, (C (k + 1) - C k) * B (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- **The Kusmin–Landau inequality (discrete form).**

Let `g n := f (n+1) - f n` be the consecutive differences of a phase `f`.
If `g` is monotone (increasing) on `(a, b]` and stays in a single unit
interval bounded away from the integers, `g n ∈ [m + δ, m + 1 - δ]` with
`δ ∈ (0, 1/2]`, then the exponential sum obeys
`‖∑ n ∈ Ioc a b, eK (f n)‖ ≤ 1 / δ`.  The constant is absolute (`C = 1`).

See the file header for why the single-interval hypothesis is essential
(the `Int.fract`-only form is genuinely too weak). -/
theorem kusmin_landau {f : ℕ → ℝ} {a b : ℕ} {δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hg_lb : ∀ n, a < n → n ≤ b → (m : ℝ) + δ ≤ f (n + 1) - f n)
    (hg_ub : ∀ n, a < n → n ≤ b → f (n + 1) - f n ≤ (m : ℝ) + 1 - δ)
    (hmono : ∀ n, a < n → n < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ 1 / δ := by
  rcases Nat.lt_or_ge a b with hab | hab
  · -- Main case `a < b`.
    set N : ℕ := b - a - 1 with hNdef
    have hbN : b = a + 1 + N := by omega
    -- reindex `Ioc a b` to `range (N+1)`
    have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range, show b + 1 - (a + 1) = N + 1 by omega]
    -- local sequences
    set σ : ℕ → ℝ := fun k => f (a + 1 + k + 1) - f (a + 1 + k) - (m : ℝ) with hσdef
    set B : ℕ → ℂ := fun k => eK (f (a + 1 + k)) with hBdef
    set W : ℕ → ℂ := fun k => wK (σ k) with hWdef
    -- range facts on `σ`
    have hσ_range : ∀ k, k ≤ N → δ ≤ σ k ∧ σ k ≤ 1 - δ := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k ≤ b := by omega
      have hlb := hg_lb (a + 1 + k) h1 h2
      have hub := hg_ub (a + 1 + k) h1 h2
      simp only [hσdef]; constructor <;> [linarith; linarith]
    have hsin_pos : ∀ k, k ≤ N → 0 < Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_pos (by linarith) (by linarith)
    have hsin_ge : ∀ k, k ≤ N → 2 * δ ≤ Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_ge hδ0 hδ hl hu
    have hσ_mono : ∀ k, k < N → σ k ≤ σ (k + 1) := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k < b := by omega
      have := hmono (a + 1 + k) h1 h2
      simp only [hσdef]
      have he : a + 1 + (k + 1) = a + 1 + k + 1 := by ring
      have he2 : a + 1 + k + 1 + 1 = a + 1 + k + 2 := by ring
      rw [he, he2]; linarith
    -- `Re W = 1/2`, `Im W = cot/2`, monotone, norm-bounded
    have hWre : ∀ k, k ≤ N → (W k).re = 1 / 2 := by
      intro k hk; simp only [hWdef]; exact wK_re _ (ne_of_gt (hsin_pos k hk))
    have hWim : ∀ k, k ≤ N →
        (W k).im = Real.cos (π * σ k) / (2 * Real.sin (π * σ k)) := by
      intro k hk; simp only [hWdef]; exact wK_im _ (ne_of_gt (hsin_pos k hk))
    have hWmono : ∀ k, k < N → (W (k + 1)).im ≤ (W k).im := by
      intro k hk
      rw [hWim (k + 1) (by omega), hWim k (by omega)]
      obtain ⟨hl, _⟩ := hσ_range k (by omega)
      obtain ⟨_, hu⟩ := hσ_range (k + 1) (by omega)
      exact wK_im_antitone (by linarith) (hσ_mono k hk) (by linarith)
    have hWimabs : ∀ k, k ≤ N → |(W k).im| ≤ 1 / (4 * δ) := by
      intro k hk
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [hWim k hk, abs_div, abs_of_pos (mul_pos (by norm_num) hs)]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hs) (by positivity)]
      have hcos : |Real.cos (π * σ k)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [hcos, hsg, hδ0,
        mul_le_mul_of_nonneg_right hcos (by positivity : (0 : ℝ) ≤ 4 * δ)]
    have hWnorm : ∀ k, k ≤ N → ‖W k‖ ≤ 1 / (4 * δ) := by
      intro k hk
      simp only [hWdef, norm_wK]
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [abs_of_pos hs]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    -- pointwise Kusmin–Landau identity
    have hid : ∀ k, k ≤ N → W k * (B k - B (k + 1)) = B k := by
      intro k hk
      have hne : 1 - eK (σ k) ≠ 0 := by
        intro hzero
        rw [← norm_eq_zero, norm_one_sub_eK] at hzero
        have hs := hsin_pos k hk
        have : |Real.sin (π * σ k)| = 0 := by linarith [abs_nonneg (Real.sin (π * σ k))]
        rw [abs_eq_zero] at this; linarith
      have hBrec : B (k + 1) = B k * eK (σ k) := by
        simp only [hBdef]
        rw [show f (a + 1 + (k + 1)) = f (a + 1 + k) + (σ k + (m : ℝ)) by
              simp only [hσdef]; ring]
        rw [eK_add, eK_add_intCast]
      rw [hBrec]
      have hfac : B k - B k * eK (σ k) = B k * (1 - eK (σ k)) := by ring
      rw [hfac]
      simp only [hWdef, wK]
      rw [mul_comm (B k) (1 - eK (σ k)), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    -- Abel + triangle inequality
    have hsumeq : ∑ k ∈ Finset.range (N + 1), B k
        = ∑ k ∈ Finset.range (N + 1), W k * (B k - B (k + 1)) :=
      Finset.sum_congr rfl fun k hk => (hid k (by simpa using Finset.mem_range.mp hk)).symm
    have hBnorm : ∀ k, ‖B k‖ = 1 := fun k => by simp only [hBdef]; exact eK_norm _
    rw [hsumeq, abel_range W B N]
    -- variation telescopes to `Im (W 0) - Im (W N)`
    have hvar : ∀ k, k < N → ‖W (k + 1) - W k‖ = (W k).im - (W (k + 1)).im := by
      intro k hk
      have hre : (W (k + 1) - W k).re = 0 := by
        rw [Complex.sub_re, hWre (k + 1) (by omega), hWre k (by omega)]; ring
      rw [norm_eq_abs_im_of_re_eq_zero hre, Complex.sub_im,
        abs_of_nonpos (by linarith [hWmono k hk])]; ring
    have hvarsum : ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ = (W 0).im - (W N).im := by
      rw [Finset.sum_congr rfl fun k hk => hvar k (Finset.mem_range.mp hk)]
      exact Finset.sum_range_sub' (fun k => (W k).im) N
    calc ‖W 0 * B 0 - W N * B (N + 1)
              + ∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖
        ≤ ‖W 0 * B 0 - W N * B (N + 1)‖
            + ‖∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖ := norm_add_le _ _
      _ ≤ (‖W 0 * B 0‖ + ‖W N * B (N + 1)‖)
            + ∑ k ∈ Finset.range N, ‖(W (k + 1) - W k) * B (k + 1)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = (‖W 0‖ + ‖W N‖) + ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ := by
          simp only [norm_mul, hBnorm, mul_one]
      _ = (‖W 0‖ + ‖W N‖) + ((W 0).im - (W N).im) := by rw [hvarsum]
      _ ≤ (1 / (4 * δ) + 1 / (4 * δ)) + (1 / (4 * δ) + 1 / (4 * δ)) := by
          gcongr
          · exact hWnorm 0 (by omega)
          · exact hWnorm N (by omega)
          · have h0 := le_trans (le_abs_self (W 0).im) (hWimabs 0 (by omega))
            have hN := le_trans (neg_le_abs (W N).im) (hWimabs N (by omega))
            linarith
      _ = 1 / δ := by field_simp; ring
  · -- Empty case `b ≤ a`.
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

/-!
## Milestone 2 — the second-derivative test (RESIDUAL; paper arithmetic recorded)

**Target statement.**  With `g n := f (n+1) - f n`, additionally assume the
second differences obey `λ ≤ g (n+1) - g n ≤ c · λ` for all `n` in range
(`0 < λ`, `1 ≤ c`).  Then, with `L := (b : ℝ) - a`,
`‖∑ n ∈ Ioc a b, eK (f n)‖ ≤ 5 · (c · L · √λ + 1 / √λ)`   (absolute `C' = 5`).

**Paper arithmetic (fully worked; this is the deliverable design).**

Set `δ := √λ`.  Split on the size of `λ`:

* **Case `λ > 1/4`** (so `√λ > 1/2`).  Bound trivially:
  `‖S‖ ≤ #(Ioc a b) = L` (each `‖eK‖ = 1`).  Since `c ≥ 1` and `√λ > 1/2`,
  `L < 2·c·L·√λ ≤ 5·(c L √λ + 1/√λ)`.  ✔

* **Case `λ ≤ 1/4`** (so `δ = √λ ≤ 1/2`, and `λ ≤ 1`).  Because
  `g (n+1) - g n ≥ λ > 0`, `g` is *strictly increasing*.  Decompose
  `Ioc a b` fibrewise by `k := ⌊g n⌋` (`Finset.sum_fiberwise_of_maps_to`):
  each fibre `F_k := {n ∈ Ioc a b : ⌊g n⌋ = k}` is contiguous (`g` mono) and
  the fibres partition the range.  Within `F_k` split by monotonicity into

    - the **good part** `G_k := {n ∈ F_k : g n ∈ [k+δ, k+1-δ]}` — a single
      sub-`Ioc`, so `kusmin_landau` (with this `m := k`) gives
      `‖∑_{G_k} eK (f n)‖ ≤ 1/δ`;
    - the **bad part** `B_k := F_k \ G_k` = `{g n ∈ [k,k+δ) ∪ (k+1-δ,k+1)}`.
      Bound trivially by `#B_k`.  Since `g` increases by `≥ λ` per step, a
      window of `g`-length `w` holds `≤ w/λ + 1` indices, so each of the two
      bad sub-windows (length `δ`) has `≤ δ/λ + 1` indices:
      `#B_k ≤ 2·(δ/λ) + 2`.

  Number of non-empty fibres:
  `K ≤ ⌊g_b⌋ - ⌊g_{a+1}⌋ + 1 ≤ (g_b - g_{a+1}) + 1 ≤ c·λ·L + 1`.

  Summing over the `K` fibres:
  `‖S‖ ≤ K·(1/δ) + K·(2δ/λ + 2) = K·(1/δ + 2δ/λ + 2)`.
  With `δ = √λ`:  `1/δ = 1/√λ`, `2δ/λ = 2/√λ`, so the bracket is
  `3/√λ + 2`, and
  `‖S‖ ≤ (c λ L + 1)·(3/√λ + 2)`
       `= 3 c L √λ + 2 c λ L + 3/√λ + 2`.
  Using `λ ≤ 1` (`⇒ √λ ≤ 1`):  `2 c λ L = 2√λ·(c L √λ) ≤ 2 c L √λ` and
  `2 = 2√λ/√λ ≤ 2/√λ`.  Hence
  `‖S‖ ≤ 5 c L √λ + 5/√λ = 5·(c L √λ + 1/√λ)`.  ✔

Both cases give `C' = 5`.

**Why this is deferred (the real Lean cost).**  The elementary content above
needs three pieces of `Finset` engineering, the middle one being a genuine
sub-obstacle with no mathlib shortcut (see the recon: only the *identity*
predicate has `filter_lt_le_eq_Ioc`):

1.  fibrewise decomposition — available (`Finset.sum_fiberwise_of_maps_to`);
2.  **`G_k` (a monotone-predicate filter of an interval) equals an explicit
    `Finset.Ioc`** — must be built from `StrictMono (g)` by hand; this is a
    C-tier node in its own right and gates the `kusmin_landau` application;
3.  the crossing/window count `#B_k ≤ 2δ/λ + 2` and `K ≤ cλL + 1` from the
    per-step lower bound `g (n+1) - g n ≥ λ`.

`kusmin_landau` (milestone 1) is stated exactly to receive the good windows
`G_k` (single interval `m := k`, `g` increasing), so wiring is mechanical once
(2) lands.  Recorded as the named residual `VK-N2-M2` in `flags.md`.
-/

end Salt.ExpSum

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/


/-!
# van der Corput's second-derivative test (Milestone 2)

This file discharges the `VK-N2-M2` residual: the discrete second-derivative
test built on top of `kusmin_landau` (Milestone 1, `Salt/ExpSum/Kusmin.lean`).

With `g n := f (n+1) - f n` the consecutive differences, if the second
differences satisfy `lam ≤ g (n+1) - g n ≤ c · lam` on the range (`0 < lam`,
`1 ≤ c`), then for `L := (b : ℝ) - a`,
`‖∑ n ∈ Ioc a b, eK (f n)‖ ≤ 8 · (c · L · √lam + 1 / √lam)`.

See the file `Kusmin.lean`'s Milestone-2 docstring for the full paper
arithmetic.  The engine here:

* `step_accum` — accumulate a per-step difference bound `g (n+1) - g n ≤ β`
  into `g q - g p ≤ (q - p) · β`.  Used twice (with `β = c·lam` and, via `-g`,
  with the lower bound `lam`).
* `fibre_is_interval` — **the sub-obstacle**: a `g`-monotone-predicate filter of
  an interval `Ioc a b` is itself a `Finset.Ioc`.  Built by hand from strict
  monotonicity via `min'`/`max'` (no mathlib shortcut exists for a general
  monotone predicate).  This is what lets each good window feed `kusmin_landau`.
* `count_window` — a window of `g`-length `w` holds `≤ w/lam + 1` indices, since
  `g` steps up by `≥ lam`.  Bounds the two bad windows per fibre.

**Constant.**  The recorded arithmetic advertised `C' = 5` using the (in general
false) step `⌊x⌋ - ⌊y⌋ ≤ x - y`; the honest fibre count is `K ≤ c·lam·L + 2`,
which lands the constant at `C' = 8` (explicitly permitted by the task).
-/

namespace Salt.ExpSum

open Real Finset

/-- **Step accumulation.**  If `g (n+1) - g n ≤ β` for every `n` strictly inside
`(a, b)`, then `g q - g p ≤ (q - p) · β` for `a < p ≤ q ≤ b`. -/
lemma step_accum {g : ℕ → ℝ} {a b : ℕ} {β : ℝ}
    (hstep : ∀ n, a < n → n < b → g (n + 1) - g n ≤ β)
    (p : ℕ) (hp : a < p) :
    ∀ q, p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * β := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base => intro _; simp
  | succ q hpq ih =>
      intro hqb
      have h1 := ih (by omega)
      have h2 := hstep q (by omega) (by omega)
      have hexp : ((q + 1 : ℕ) : ℝ) - p = ((q : ℝ) - p) + 1 := by push_cast; ring
      rw [hexp, add_mul, one_mul]
      linarith

/-- **The fibre-is-an-interval lemma (the sub-obstacle).**  For a `g` strictly
monotone on `(a, b]` and reals `u ≤ v` (or any `u v`), the filter of `Ioc a b`
by the monotone predicate `u ≤ g n ∧ g n ≤ v` is a `Finset.Ioc a' b'` with
`a ≤ a'` and `b' ≤ b` (empty when `b' ≤ a'`). -/
lemma fibre_is_interval {g : ℕ → ℝ} {a b : ℕ}
    (hmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q) (u v : ℝ) :
    ∃ a' b' : ℕ, a ≤ a' ∧ b' ≤ b ∧
      (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) = Finset.Ioc a' b' := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · exact ⟨a, 0, le_refl a, Nat.zero_le b, by rw [he, Finset.Ioc_eq_empty (by omega)]⟩
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    refine ⟨n0 - 1, n1, by omega, hb1, ?_⟩
    ext x
    simp only [Finset.mem_Ioc]
    constructor
    · intro hx
      have hx0 : n0 ≤ x := Finset.min'_le T x hx
      have hx1 : x ≤ n1 := Finset.le_max' T x hx
      omega
    · rintro ⟨hlt, hle⟩
      have hx0 : n0 ≤ x := by omega
      have hxa : a < x := by omega
      have hxb : x ≤ b := le_trans hle hb1
      have hgx_lb : u ≤ g x := by
        rcases eq_or_lt_of_le hx0 with h | h
        · rw [← h]; exact hn0lb
        · exact le_trans hn0lb (le_of_lt (hmono n0 x ha0 h hxb))
      have hgx_ub : g x ≤ v := by
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]; exact hn1ub
        · exact le_trans (le_of_lt (hmono x n1 hxa h hb1)) hn1ub
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxa, hxb⟩, hgx_lb, hgx_ub⟩

/-- **Window count.**  If `g` steps up by `≥ lam > 0` (encoded via the lower
accumulation `hacc`), a window `[u, u+w)` of `g`-values holds at most
`w / lam + 1` indices in `Ioc a b`. -/
lemma count_window {g : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hacc : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p)
    (u w : ℝ) (hw : 0 ≤ w) :
    (((Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w)).card : ℝ)
      ≤ w / lam + 1 := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ w / lam := div_nonneg hw (le_of_lt hlam)
    linarith
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    have hn01 : n0 ≤ n1 := T.min'_le_max' hne
    have hsub : T ⊆ Finset.Icc n0 n1 := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hcard : T.card ≤ (Finset.Icc n0 n1).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcardR : (T.card : ℝ) ≤ (n1 : ℝ) - n0 + 1 := by
      calc (T.card : ℝ) ≤ ((n1 + 1 - n0 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (n1 : ℝ) - n0 + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hspread : ((n1 : ℝ) - n0) * lam ≤ g n1 - g n0 := hacc n0 n1 ha0 hn01 hb1
    have hgdiff : g n1 - g n0 < w := by linarith
    have hn1n0 : (n1 : ℝ) - n0 ≤ w / lam := by
      rw [le_div_iff₀ hlam]; linarith
    linarith

/-- **van der Corput's second-derivative test (Milestone 2).**

With `g n := f (n+1) - f n`, if the second differences satisfy
`lam ≤ g (n+1) - g n ≤ c · lam` for all `a < n < b` (`0 < lam`, `1 ≤ c`), then
`‖∑ n ∈ Ioc a b, eK (f n)‖ ≤ 8 · (c · (b - a) · √lam + 1 / √lam)`.

The absolute constant is `C' = 8` (the recorded arithmetic advertised `5` using
a step that is false in general; see the header). -/
theorem vdC_second_derivative {f : ℕ → ℝ} {a b : ℕ} {lam c : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hc : 1 ≤ c)
    (h2nd_lb : ∀ n, a < n → n < b →
        lam ≤ (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n))
    (h2nd_ub : ∀ n, a < n → n < b →
        (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n) ≤ c * lam) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
      ≤ 8 * (c * ((b : ℝ) - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  set g : ℕ → ℝ := fun n => f (n + 1) - f n with hgdef
  set δ := Real.sqrt lam with hδdef
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hlam
  have hne : δ ≠ 0 := ne_of_gt hδpos
  -- step bounds in terms of g
  have hstep_lb : ∀ n, a < n → n < b → lam ≤ g (n + 1) - g n := by
    intro n h1 h2; have := h2nd_lb n h1 h2; simpa only [hgdef] using this
  have hstep_ub : ∀ n, a < n → n < b → g (n + 1) - g n ≤ c * lam := by
    intro n h1 h2; have := h2nd_ub n h1 h2; simpa only [hgdef] using this
  -- accumulations
  have hacc_hi : ∀ p q, a < p → p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * (c * lam) := by
    intro p q hp hpq hqb; exact step_accum hstep_ub p hp q hpq hqb
  have hacc_lo : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p := by
    intro p q hp hpq hqb
    have hstep' : ∀ n, a < n → n < b → (fun m => -g m) (n + 1) - (fun m => -g m) n ≤ -lam := by
      intro n hn1 hn2; dsimp only; linarith [hstep_lb n hn1 hn2]
    have key : -g q - -g p ≤ ((q : ℝ) - p) * (-lam) :=
      step_accum (g := fun m => -g m) hstep' p hp q hpq hqb
    rw [mul_neg] at key; linarith
  have hstrictmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q := by
    intro p q hp hpq hqb
    have h := hacc_lo p q hp (le_of_lt hpq) hqb
    have hpos : (0 : ℝ) < ((q : ℝ) - p) * lam := by
      apply mul_pos _ hlam
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    linarith
  by_cases hsmall : lam ≤ 1 / 4
  · -- ═══ main case: lam ≤ 1/4 (δ ≤ 1/2) ═══
    have hδhalf : δ ≤ 1 / 2 := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hsmall
    have hδsq : lam = δ ^ 2 := by rw [hδdef]; exact (Real.sq_sqrt (le_of_lt hlam)).symm
    have hδlam : δ / lam = 1 / δ := by rw [hδsq, sq]; field_simp
    rcases eq_or_lt_of_le hab with hEq | haltb
    · -- empty: a = b
      have hEq2 : b = a := hEq.symm
      subst hEq2
      rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]
      simp only [sub_self, mul_zero, zero_mul, zero_add]
      positivity
    · -- a < b
      have hLpos : (0 : ℝ) < (b : ℝ) - a := by
        have : (a : ℝ) < b := by exact_mod_cast haltb
        linarith
      have hLnn : (0 : ℝ) ≤ (b : ℝ) - a := le_of_lt hLpos
      set φ : ℕ → ℤ := fun n => ⌊g n⌋ with hφdef
      set K := (Finset.Ioc a b).image φ with hKdef
      have hmaps : ∀ n ∈ Finset.Ioc a b, φ n ∈ K := fun n hn => Finset.mem_image_of_mem φ hn
      -- STEP 1: triangle over fibres
      have hStep1 : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => eK (f n))]
        exact norm_sum_le _ _
      -- PER-FIBRE bound
      have hfibre : ∀ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ ≤ 3 / δ + 2 := by
        intro k _
        set Fk := (Finset.Ioc a b).filter (fun n => φ n = k) with hFkdef
        set Gk := (Finset.Ioc a b).filter
          (fun n => (k : ℝ) + δ ≤ g n ∧ g n ≤ (k : ℝ) + 1 - δ) with hGkdef
        have hGsub : Gk ⊆ Fk := by
          intro n hn
          rw [hGkdef, Finset.mem_filter] at hn
          obtain ⟨hnIoc, hlb, hub⟩ := hn
          rw [hFkdef, Finset.mem_filter]
          refine ⟨hnIoc, ?_⟩
          rw [hφdef]
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        have hsplit : ∑ n ∈ Fk, eK (f n)
            = (∑ n ∈ Fk \ Gk, eK (f n)) + (∑ n ∈ Gk, eK (f n)) :=
          (Finset.sum_sdiff hGsub).symm
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_
        -- good part via kusmin
        have hgood : ‖∑ n ∈ Gk, eK (f n)‖ ≤ 1 / δ := by
          obtain ⟨a', b', ha', hb', hGeq⟩ :=
            fibre_is_interval hstrictmono ((k : ℝ) + δ) ((k : ℝ) + 1 - δ)
          have hGkeq : Gk = Finset.Ioc a' b' := by rw [hGkdef]; exact hGeq
          rw [hGkeq]
          apply kusmin_landau hδpos hδhalf
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.1
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.2
          · intro n hn1 hn2
            exact le_of_lt (hstrictmono n (n + 1) (by omega) (by omega) (by omega))
        -- bad part via count_window
        have hbad : ‖∑ n ∈ Fk \ Gk, eK (f n)‖ ≤ 2 / δ + 2 := by
          have hcardbound : ((Fk \ Gk).card : ℝ) ≤ 2 / δ + 2 := by
            set Left := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) ≤ g n ∧ g n < (k : ℝ) + δ) with hLeftdef
            set Right := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) + 1 - δ ≤ g n ∧ g n < (k : ℝ) + 1 - δ + δ) with hRightdef
            have hsubLR : Fk \ Gk ⊆ Left ∪ Right := by
              intro n hn
              rw [Finset.mem_sdiff] at hn
              obtain ⟨hnFk, hnGk⟩ := hn
              rw [hFkdef, Finset.mem_filter] at hnFk
              obtain ⟨hnIoc, hφk⟩ := hnFk
              rw [hφdef] at hφk
              obtain ⟨hgk1, hgk2⟩ := Int.floor_eq_iff.mp hφk
              rw [hGkdef, Finset.mem_filter, not_and] at hnGk
              have hnotpred := hnGk hnIoc
              rw [not_and_or] at hnotpred
              rw [Finset.mem_union]
              rcases hnotpred with h | h
              · left
                rw [hLeftdef, Finset.mem_filter]
                rw [not_le] at h
                exact ⟨hnIoc, hgk1, h⟩
              · right
                rw [hRightdef, Finset.mem_filter]
                rw [not_le] at h
                refine ⟨hnIoc, le_of_lt h, ?_⟩
                have he : (k : ℝ) + 1 - δ + δ = (k : ℝ) + 1 := by ring
                rw [he]; exact hgk2
            have hcLR : (Fk \ Gk).card ≤ Left.card + Right.card :=
              le_trans (Finset.card_le_card hsubLR) (Finset.card_union_le Left Right)
            have hLeftC : (Left.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo (k : ℝ) δ (le_of_lt hδpos)
            have hRightC : (Right.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo ((k : ℝ) + 1 - δ) δ (le_of_lt hδpos)
            rw [hδlam] at hLeftC hRightC
            have hcast : ((Fk \ Gk).card : ℝ) ≤ (Left.card : ℝ) + (Right.card : ℝ) := by
              exact_mod_cast hcLR
            have hbridge : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
            linarith [hcast, hLeftC, hRightC, hbridge]
          calc ‖∑ n ∈ Fk \ Gk, eK (f n)‖
              ≤ ∑ n ∈ Fk \ Gk, ‖eK (f n)‖ := norm_sum_le _ _
            _ = ∑ n ∈ Fk \ Gk, (1 : ℝ) := by simp [eK_norm]
            _ = ((Fk \ Gk).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 / δ + 2 := hcardbound
        have hbridge : (3 : ℝ) / δ = 2 / δ + 1 / δ := by ring
        linarith [hgood, hbad, hbridge]
      -- STEP 2: sum the fibre bounds
      have hStep2 : ∑ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
          ≤ (K.card : ℝ) * (3 / δ + 2) := by
        calc ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
            ≤ ∑ _k ∈ K, (3 / δ + 2) := Finset.sum_le_sum hfibre
          _ = (K.card : ℝ) * (3 / δ + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      -- fibre count K ≤ c·lam·L + 2
      have hKcard : (K.card : ℝ) ≤ c * lam * ((b : ℝ) - a) + 2 := by
        have hφmono : ∀ n ∈ Finset.Ioc a b, φ (a + 1) ≤ φ n ∧ φ n ≤ φ b := by
          intro n hn
          obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
          simp only [hφdef]
          refine ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hna) with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono (a + 1) n (by omega) h hnb)
          · rcases eq_or_lt_of_le hnb with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono n b hna h (le_refl b))
        have hKsub : K ⊆ Finset.Icc (φ (a + 1)) (φ b) := by
          intro z hz
          rw [hKdef, Finset.mem_image] at hz
          obtain ⟨n, hn, rfl⟩ := hz
          rw [Finset.mem_Icc]
          exact hφmono n hn
        have hmemA : a + 1 ∈ Finset.Ioc a b :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hφab : φ (a + 1) ≤ φ b := (hφmono (a + 1) hmemA).2
        have hcardZ : (K.card : ℤ) ≤ φ b + 1 - φ (a + 1) := by
          have h1 : K.card ≤ (Finset.Icc (φ (a + 1)) (φ b)).card := Finset.card_le_card hKsub
          have h2 : ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) = φ b + 1 - φ (a + 1) := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (show (0 : ℤ) ≤ φ b + 1 - φ (a + 1) by omega)]
          calc (K.card : ℤ) ≤ ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) := by exact_mod_cast h1
            _ = φ b + 1 - φ (a + 1) := h2
        have hKR : (K.card : ℝ) ≤ (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by
          calc (K.card : ℝ) = ((K.card : ℤ) : ℝ) := by push_cast; ring
            _ ≤ ((φ b + 1 - φ (a + 1) : ℤ) : ℝ) := by exact_mod_cast hcardZ
            _ = (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by push_cast; ring
        have hfb : (φ b : ℝ) ≤ g b := by rw [hφdef]; exact Int.floor_le (g b)
        have hfa : g (a + 1) - 1 < (φ (a + 1) : ℝ) := by
          rw [hφdef]; exact Int.sub_one_lt_floor (g (a + 1))
        have hgub := hacc_hi (a + 1) b (by omega) (by omega) (le_refl b)
        have hclam : (0 : ℝ) ≤ c * lam := mul_nonneg (by linarith) (le_of_lt hlam)
        have hgub2 : g b - g (a + 1) ≤ c * lam * ((b : ℝ) - a) := by
          have hstep : ((b : ℝ) - (a + 1)) * (c * lam) ≤ c * lam * ((b : ℝ) - a) := by
            linarith only [hclam]
          push_cast at hgub
          linarith [hgub, hstep]
        linarith [hKR, hfb, hfa, hgub2]
      -- FINAL arithmetic
      have hfinal : (K.card : ℝ) * (3 / δ + 2) ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by
        have hcleared : (c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)
            ≤ 8 * (c * ((b : ℝ) - a) * δ) * δ + 8 := by
          rw [hδsq]
          linarith only
              [hδhalf, mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c) hLnn) (sq_nonneg δ))
              (by linarith : (0 : ℝ) ≤ 5 - 2 * δ)]
        have e1 : (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2)
            = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := by field_simp
        have e2 : 8 * (c * ((b : ℝ) - a) * δ + 1 / δ)
            = (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ := by field_simp
        calc (K.card : ℝ) * (3 / δ + 2)
            ≤ (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2) :=
              mul_le_mul_of_nonneg_right hKcard (by positivity)
          _ = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := e1
          _ ≤ (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ :=
              (div_le_div_iff_of_pos_right hδpos).mpr hcleared
          _ = 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := e2.symm
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := hStep1
        _ ≤ (K.card : ℝ) * (3 / δ + 2) := hStep2
        _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := hfinal
  · -- ═══ trivial case: lam > 1/4 (δ > 1/2) ═══
    have hbig : (1 : ℝ) / 4 < lam := not_le.mp hsmall
    have hδhalf : (1 : ℝ) / 2 < δ := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hbig
    have hL : (0 : ℝ) ≤ (b : ℝ) - a := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    have hnorm : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := by
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ n ∈ Finset.Ioc a b, ‖eK (f n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc a b, (1 : ℝ) := by simp [eK_norm]
        _ = ((Finset.Ioc a b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (b : ℝ) - a := by rw [Nat.card_Ioc, Nat.cast_sub hab]
    have hcδ : (1 : ℝ) / 2 ≤ c * δ := by
      linarith only [hδhalf, mul_nonneg (sub_nonneg.mpr hc) (le_of_lt hδpos)]
    have hbound : (b : ℝ) - a ≤ 8 * (c * ((b : ℝ) - a) * δ) := by
      linarith only [hL, mul_nonneg hL (by linarith [hcδ] : (0 : ℝ) ≤ c * δ - 1 / 2)]
    have h1δ : (0 : ℝ) ≤ 1 / δ := by positivity
    calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := hnorm
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ) := hbound
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by linarith

end Salt.ExpSum


open scoped Topology
open Filter

namespace NT0378

private theorem second_diff_lower_of_convex
    (f : ℝ → ℝ) (lam : ℝ) (a b n : ℕ)
    (hn : a < n) (hnb : n + 2 ≤ b)
    (hconv : ConvexOn ℝ (Set.Icc (a : ℝ) b)
      (fun t => f t - lam * t ^ 2 / 2)) :
    lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) := by
  have hna : (a : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
  have hnbR : (n + 2 : ℝ) ≤ b := by exact_mod_cast hnb
  have hn1 : (n : ℝ) < n + 1 := by norm_num
  have hn2 : (n + 1 : ℝ) < n + 2 := by norm_num
  have hs := hconv.slope_mono_adjacent
    (Set.mem_Icc.mpr ⟨hna, by linarith⟩)
    (Set.mem_Icc.mpr ⟨by linarith, hnbR⟩) hn1 hn2
  push_cast at hs ⊢
  norm_num at hs
  nlinarith

private theorem second_diff_upper_of_convex
    (f : ℝ → ℝ) (lam : ℝ) (a b n : ℕ)
    (hn : a < n) (hnb : n + 2 ≤ b)
    (hconv : ConvexOn ℝ (Set.Icc (a : ℝ) b)
      (fun t => lam * t ^ 2 / 2 - f t)) :
    (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ lam := by
  have h := second_diff_lower_of_convex (fun t => -f t) (-lam) a b n hn hnb
    (by convert hconv using 1; ext t; ring)
  linarith

private theorem second_diff_bounds_of_contDiff
    (f : ℝ → ℝ) (lo hi : ℝ) (a b n : ℕ)
    (hn : a < n) (hnb : n + 2 ≤ b)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) b, ContDiffAt ℝ 2 f t)
    (hlo : ∀ t ∈ Set.Icc (a : ℝ) b,
      lo ≤ iteratedDeriv 2 f t)
    (hhi : ∀ t ∈ Set.Icc (a : ℝ) b,
      iteratedDeriv 2 f t ≤ hi) :
    lo ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ∧
      (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ hi := by
  let D : Set ℝ := Set.Icc (a : ℝ) b
  have hq (c : ℝ) : ∀ t ∈ D,
      iteratedDeriv 2 (fun s => c * s ^ 2 / 2) t = c := by
    intro t ht
    rw [show (fun s : ℝ => c * s ^ 2 / 2) =
      (fun s : ℝ => (c / 2) * s ^ 2) from funext (by intro s; ring)]
    simp [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hconv (g : ℝ → ℝ) (hg : ∀ t ∈ D, ContDiffAt ℝ 2 g t)
      (hgn : ∀ t ∈ D, 0 ≤ iteratedDeriv 2 g t) : ConvexOn ℝ D g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · intro t ht
      exact ((hg t ht).continuousAt).continuousWithinAt
    · intro t ht
      exact ((hg t (interior_subset ht)).differentiableAt (by norm_num)).differentiableWithinAt
    · intro t ht
      have hcd : ContDiffAt ℝ 1 (deriv g) t :=
        (hg t (interior_subset ht)).derivWithin (m := 1) (by norm_num)
      exact (hcd.differentiableAt (by norm_num)).differentiableWithinAt
    · intro t ht
      simpa only [show (2 : ℕ) = 1 + 1 by rfl,
        iteratedDeriv_succ', iteratedDeriv_one,
        Function.iterate_succ_apply'] using hgn t (interior_subset ht)
  have hlow : ConvexOn ℝ D (fun t => f t - lo * t ^ 2 / 2) := by
    apply hconv
    · intro t ht
      exact (hf t ht).sub (by fun_prop)
    · intro t ht
      rw [iteratedDeriv_fun_sub (hf t ht) (by fun_prop), hq lo t ht]
      exact sub_nonneg.mpr (hlo t ht)
  have hupp : ConvexOn ℝ D (fun t => hi * t ^ 2 / 2 - f t) := by
    apply hconv
    · intro t ht
      exact (by fun_prop : ContDiffAt ℝ 2 (fun s : ℝ => hi * s ^ 2 / 2) t).sub (hf t ht)
    · intro t ht
      rw [iteratedDeriv_fun_sub (by fun_prop) (hf t ht), hq hi t ht]
      exact sub_nonneg.mpr (hhi t ht)
  exact ⟨second_diff_lower_of_convex f lo a b n hn hnb hlow,
    second_diff_upper_of_convex f hi a b n hn hnb hupp⟩

private theorem exp_sum_bound_of_contDiff
    (f : ℝ → ℝ) (lo c : ℝ) (a b : ℕ)
    (hab : a ≤ b) (hlo_pos : 0 < lo) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), ContDiffAt ℝ 2 f t)
    (hlo : ∀ t ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
      lo ≤ iteratedDeriv 2 f t)
    (hhi : ∀ t ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ),
      iteratedDeriv 2 f t ≤ c * lo) :
    ‖∑ n ∈ Finset.Ioc a b, Salt.ExpSum.eK (f n)‖ ≤
      8 * (c * ((b : ℝ) - a) * Real.sqrt lo + 1 / Real.sqrt lo) := by
  apply Salt.ExpSum.vdC_second_derivative hab hlo_pos hc
  · intro n han hnb
    have hn2 : n + 2 ≤ b + 1 := by omega
    have h := (second_diff_bounds_of_contDiff f lo (c * lo) a (b + 1)
      n han hn2 hf hlo hhi).1
    simpa only [show n + 1 + 1 = n + 2 by omega,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  · intro n han hnb
    have hn2 : n + 2 ≤ b + 1 := by omega
    have h := (second_diff_bounds_of_contDiff f lo (c * lo) a (b + 1)
      n han hn2 hf hlo hhi).2
    simpa only [show n + 1 + 1 = n + 2 by omega,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h

-- Adapted from the arc derivative calculation in PanPan_P437_Ex4.
private theorem arc_second_deriv (x t : ℝ) (h : 0 < x - t ^ 2) :
    iteratedDeriv 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t =
      -x / Real.sqrt (x - t ^ 2) ^ 3 := by
  have hpoly : HasDerivAt (fun s : ℝ => x - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).pow 2) using 1; simp
  have hroot := hpoly.sqrt (ne_of_gt h)
  have hrootpos : 0 < Real.sqrt (x - t ^ 2) := Real.sqrt_pos.2 h
  have hquot := (hasDerivAt_id t).neg.div hroot (ne_of_gt hrootpos)
  have hevent : (deriv (fun s : ℝ => Real.sqrt (x - s ^ 2))) =ᶠ[𝓝 t]
      (fun s : ℝ => -s / Real.sqrt (x - s ^ 2)) := by
    filter_upwards [IsOpen.eventually_mem (isOpen_lt continuous_const
      (continuous_const.sub (continuous_pow 2))) h] with s hs
    have hpolyS : HasDerivAt (fun z : ℝ => x - z ^ 2) (-2 * s) s := by
      convert (hasDerivAt_const s x).sub ((hasDerivAt_id s).pow 2) using 1; simp
    rw [(hpolyS.sqrt (ne_of_gt hs)).deriv]
    ring
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [hevent.deriv_eq]
  convert hquot.deriv using 1; simp
  have hsqr : Real.sqrt (x - t ^ 2) ^ 2 = x - t ^ 2 := Real.sq_sqrt h.le
  field_simp
  nlinarith [hsqr]

private theorem arc_curvature_bounds (x m t : ℝ) (hx : 0 < x) (hm : 0 < m)
    (ht : 0 ≤ t ∧ t ≤ Real.sqrt (x / 2)) :
    m / Real.sqrt x ≤ iteratedDeriv 2
        (fun s : ℝ => -m * Real.sqrt (x - s ^ 2)) t ∧
      iteratedDeriv 2
        (fun s : ℝ => -m * Real.sqrt (x - s ^ 2)) t ≤ 8 * (m / Real.sqrt x) := by
  have hsq : t ^ 2 ≤ x / 2 := by
    have := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).2 ht.2
    rwa [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
  have hsub : 0 < x - t ^ 2 := by linarith
  have hcd : ContDiffAt ℝ 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t := by
    apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt hsub
  have hderiv : iteratedDeriv 2
      (fun s : ℝ => -m * Real.sqrt (x - s ^ 2)) t =
      m * x / Real.sqrt (x - t ^ 2) ^ 3 := by
    rw [iteratedDeriv_const_mul_field, arc_second_deriv x t hsub]
    ring
  rw [hderiv]
  let s := Real.sqrt (x - t ^ 2)
  let r := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hsub
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hss : s ^ 2 = x - t ^ 2 := Real.sq_sqrt hsub.le
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hsr : s ≤ r := (Real.sqrt_le_sqrt (by nlinarith : x - t ^ 2 ≤ x))
  have hhalf : r / 2 ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs.le).1
    nlinarith [hss, hrr]
  have hcubLo : s ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hsr _
  have hcubHi : (r / 2) ^ 3 ≤ s ^ 3 :=
    pow_le_pow_left₀ (by positivity) hhalf _
  change m / r ≤ m * x / s ^ 3 ∧ m * x / s ^ 3 ≤ 8 * (m / r)
  constructor
  · apply (div_le_div_iff₀ hr (by positivity : 0 < s ^ 3)).2
    calc
      m * s ^ 3 ≤ m * r ^ 3 := mul_le_mul_of_nonneg_left hcubLo hm.le
      _ = m * x * r := by rw [← hrr]; ring
  · calc
      m * x / s ^ 3 ≤ (8 * m) / r := by
        apply (div_le_div_iff₀ (by positivity : 0 < s ^ 3) hr).2
        have hmul := mul_le_mul_of_nonneg_left hcubHi hm.le
        rw [← hrr]
        nlinarith
      _ = 8 * (m / r) := by ring

private theorem arc_exp_sum_bound (x m : ℝ) (a b : ℕ)
    (hx : 0 < x) (hm : 0 < m) (hab : a ≤ b)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (x / 2)) :
    ‖∑ n ∈ Finset.Ioc a b,
      Salt.ExpSum.eK (-m * Real.sqrt (x - (n : ℝ) ^ 2))‖ ≤
      8 * (8 * ((b : ℝ) - a) * Real.sqrt (m / Real.sqrt x) +
        1 / Real.sqrt (m / Real.sqrt x)) := by
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hlam : 0 < m / Real.sqrt x := div_pos hm hr
  apply exp_sum_bound_of_contDiff
    (fun t : ℝ => -m * Real.sqrt (x - t ^ 2))
    (m / Real.sqrt x) 8 a b hab hlam (by norm_num)
  · intro t ht
    have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ a).trans ht.1
    have htt : t ≤ Real.sqrt (x / 2) := ht.2.trans hb
    have hsq : t ^ 2 ≤ x / 2 := by
      have := (sq_le_sq₀ ht0 (Real.sqrt_nonneg _)).2 htt
      rwa [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
    have hroot : ContDiffAt ℝ 2
        (fun s : ℝ => Real.sqrt (x - s ^ 2)) t := by
      apply ContDiffAt.sqrt (by fun_prop)
      exact ne_of_gt (by linarith : 0 < x - t ^ 2)
    exact (by fun_prop : ContDiffAt ℝ 2
      (fun s : ℝ => -m * Real.sqrt (x - s ^ 2)) t)
  · intro t ht
    exact (arc_curvature_bounds x m t hx hm
      ⟨(by positivity : (0 : ℝ) ≤ a).trans ht.1, ht.2.trans hb⟩).1
  · intro t ht
    exact (arc_curvature_bounds x m t hx hm
      ⟨(by positivity : (0 : ℝ) ≤ a).trans ht.1, ht.2.trans hb⟩).2

#print axioms Salt.ExpSum.vdC_second_derivative
#print axioms arc_exp_sum_bound

end NT0378


-- Pinned Salt source: 64d4770765f318fca91bdf686c0fa6e05535bc68.
-- Copyright (c) 2026 Jason Hickey; Apache-2.0; authors Jason Hickey, Claude.

namespace Salt.LS

open scoped BigOperators

/-- **L0.1 carrier.** The additive character `e(x) = exp(2πi·x)` on `ℝ`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- **L0.1 carrier.** The exponential polynomial `∑_{n<N} a n · e(nα)`. -/
noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)

/-- `e` has unit modulus: `‖e x‖ = 1`. -/
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- `e 0 = 1`. -/
@[simp] lemma e_zero : e 0 = 1 := by
  unfold e; simp

/-- Additivity of `e`: `e (x + y) = e x * e y`. -/
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- `e 1 = 1`. -/
@[simp] lemma e_one : e 1 = 1 := by
  have : e 1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

/-- `e` is 1-periodic: `e (x + 1) = e x`. -/
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e_add, e_one, mul_one]

/-- The conjugate identity `conj (e x) = e (−x)`. -/
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- `e` is continuous. Registered with `@[fun_prop]`/`@[continuity]` so
integrability side goals in the track discharge by `fun_prop`. -/
@[continuity, fun_prop]
lemma continuous_e : Continuous e := by
  unfold e; fun_prop
end Salt.LS

namespace Salt.LS

/-- The mod-1 circle distance: the distance from `x - y` to the nearest
integer. -/
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|

@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]

theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _

theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)

theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0

theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2

theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring

theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]

theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _

theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]

end Salt.LS
namespace Salt.MR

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
end Salt.MR

namespace Salt.Weil

open Salt.LS
open scoped BigOperators

/-! ### `e`- and `dist₁`-arithmetic (local re-derivations of the completion kernel's privates) -/

/-- `e (n·x) = (e x)^n` for `n : ℕ`. -/
private lemma e_natMul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      have h : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
      rw [h, e_add, ih, pow_succ]

/-- `dist₁` only sees the difference: `dist₁ x y = dist₁ (x − y) 0`. -/
lemma dist₁_sub_zero (x y : ℝ) : dist₁ x y = dist₁ (x - y) 0 := by
  unfold dist₁; rw [sub_zero]

/-- `dist₁` is negation-symmetric at `0`: `dist₁ (−x) 0 = dist₁ x 0`. -/
lemma dist₁_neg_zero (x : ℝ) : dist₁ (-x) 0 = dist₁ x 0 := by
  have h : dist₁ (-x) 0 = dist₁ 0 x := by unfold dist₁; simp only [sub_zero, zero_sub]
  rw [h, dist₁_comm]

/-! ## S1 — (7.2), the sawtooth Fourier expansion

HB p.221: `ψ(θ) = −∑_{0<|m|≤K} e(mθ)/(2πim) + O(Min(1/(K‖θ‖), 1))`.  The `O(·)` is replaced
here by the explicit constant `5/2`.

**Corpus reuse (the VK-forgetting lesson, `flags.md:21016`).**  The analytic core is already in
the corpus and is *not* re-proved here:

* `Salt.MR.tendsto_sum_sin_div_nat` (`Salt/MR/Sawtooth.lean:358`) — the sawtooth Fourier series
  `∑_{n≥1} sin(2πnx)/n → π(1/2 − x)` on `(0,1)`, the conditionally convergent identity mathlib
  lacks (it was landed for the Hurwitz-zeta `k = 0` case of `LandauOdd`);
* `Salt.MR.abs_sum_sin_le` (`:329`) — `|∑_{n<N} sin(2πnx)| ≤ 1/sin(πx)`;
* `Salt.MR.abs_sum_shift_mul_le_of_bounded` (`:100`) — Abel's inequality in tail form.

What is new here is only the *rate*: the tail `∑_{n>K}` is Abel-summed against `1/n`, giving
`|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹` off the integers, and a direct `|sin| ≤ 2π‖·‖` estimate gives the
uniform arm `|R_K θ| ≤ 1/2 + 2K‖θ‖`.
-/

/-- The sawtooth `ψ θ = θ − ⌊θ⌋ − 1/2` (`Int.fract θ − 1/2`). -/
noncomputable def sawtooth (θ : ℝ) : ℝ := Int.fract θ - 1 / 2

/-- The truncated Fourier sum of (7.2): `−∑_{0<|m|≤K} e(mθ)/(2πim)`. -/
noncomputable def sawtoothFourier (K : ℕ) (θ : ℝ) : ℂ :=
  -∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
      e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))

/-- The (7.2) remainder `R_K`, defined as the exact defect of the truncated series. -/
noncomputable def sawtoothRem (K : ℕ) (θ : ℝ) : ℂ := (sawtooth θ : ℂ) - sawtoothFourier K θ

/-- The (7.2) majorant `Min(1/(K‖θ‖), 1)`, in the §D5 **degenerate-split** form: on the
integers (`dist₁ θ 0 = 0`) the value is the honest `1`, never a junk `⊤` or `0`. -/
noncomputable def sawtoothMajorant (K : ℕ) (θ : ℝ) : ℝ :=
  if dist₁ θ 0 = 0 then 1 else min (((K : ℝ) * dist₁ θ 0)⁻¹) 1

/-- **(7.2), the identity half.**  N7 quotes this as (7.2): the sawtooth *equals* its truncated
Fourier sum plus `R_K`, with no hypotheses at all.  The size of `R_K` is
`norm_sawtoothRem_le`. -/
theorem sawtooth_fourier_expansion (K : ℕ) (θ : ℝ) :
    (sawtooth θ : ℂ) = sawtoothFourier K θ + sawtoothRem K θ := by
  unfold sawtoothRem; ring

/-! ### The complex truncation collapses to a real sine sum -/

/-- `e` in Cartesian form. -/
private lemma e_eq_cos_add_sin (x : ℝ) :
    e x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
        = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The `±m` pair of (7.2) collapses to the real term `sin(2πmθ)/(πm)`. -/
private lemma e_pair (θ : ℝ) {m : ℤ} (hm : m ≠ 0) :
    e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      + e (((-m : ℤ) : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (((-m : ℤ)) : ℂ))
      = ((Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : 2 * Real.pi * ((m : ℝ) * θ) = 2 * Real.pi * θ * (m : ℝ) := by ring
  have h2 : 2 * Real.pi * ((((-m : ℤ)) : ℝ) * θ) = -(2 * Real.pi * θ * (m : ℝ)) := by
    push_cast; ring
  rw [e_eq_cos_add_sin, e_eq_cos_add_sin, h1, h2, Real.cos_neg, Real.sin_neg]
  push_cast
  field_simp
  ring

/-- The `K = 0` .. `K` induction collapsing (7.2)'s two-sided sum to a one-sided sine sum. -/
private lemma icc_erase_succ (K : ℕ) :
    (Finset.Icc (-((K : ℤ) + 1)) ((K : ℤ) + 1)).erase 0
      = insert ((K : ℤ) + 1)
          (insert (-((K : ℤ) + 1)) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0)) := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_pair_eq (K : ℕ) (θ : ℝ) :
    ∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      = ((∑ m ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hcast : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
      have hnm1 : ((K : ℤ) + 1) ∉
          insert (-((K : ℤ) + 1)) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
        omega
      have hnm2 : (-((K : ℤ) + 1)) ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [hcast, icc_erase_succ K, Finset.sum_insert hnm1, Finset.sum_insert hnm2,
        Finset.sum_range_succ]
      have hpair := e_pair θ (m := (K : ℤ) + 1) (by omega)
      push_cast at hpair ⊢
      rw [ih] at *
      push_cast
      rw [← hpair]
      ring

private lemma sawtoothFourier_eq (K : ℕ) (θ : ℝ) :
    sawtoothFourier K θ
      = ((-∑ m ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  unfold sawtoothFourier
  rw [sum_pair_eq]
  push_cast
  ring

/-- The real remainder behind `sawtoothRem`. -/
private noncomputable def remReal (K : ℕ) (θ : ℝ) : ℝ :=
  sawtooth θ + ∑ m ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)

private lemma norm_sawtoothRem_eq (K : ℕ) (θ : ℝ) : ‖sawtoothRem K θ‖ = |remReal K θ| := by
  unfold sawtoothRem remReal
  rw [sawtoothFourier_eq]
  rw [show ((sawtooth θ : ℝ) : ℂ)
        - ((-∑ m ∈ Finset.range (K + 1),
              Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ)
      = ((sawtooth θ + ∑ m ∈ Finset.range (K + 1),
              Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-! ### The uniform arm: `|R_K θ| ≤ 1/2 + 2K‖θ‖` -/

/-- `|sin (2π y)| ≤ 2π·dist₁(y, 0)`: reduce `y` mod `1` and use `|sin t| ≤ |t|`. -/
private lemma abs_sin_le_two_pi_dist (y : ℝ) :
    |Real.sin (2 * Real.pi * y)| ≤ 2 * Real.pi * dist₁ y 0 := by
  have hred : Real.sin (2 * Real.pi * y)
      = Real.sin (2 * Real.pi * (y - (round y : ℝ))) := by
    rw [show 2 * Real.pi * (y - (round y : ℝ))
          = 2 * Real.pi * y + (-(round y) : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  have hd : dist₁ y 0 = |y - (round y : ℝ)| := by unfold dist₁; simp only [sub_zero]
  rw [hred, hd]
  calc |Real.sin (2 * Real.pi * (y - (round y : ℝ)))| ≤ |2 * Real.pi * (y - (round y : ℝ))| :=
        Real.abs_sin_le_abs
    _ = 2 * Real.pi * |y - (round y : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- Subadditivity of `dist₁` along `ℕ`-multiples: `‖nθ‖ ≤ n‖θ‖`. -/
private lemma dist₁_natMul_le (θ : ℝ) : ∀ i : ℕ,
    dist₁ (θ * ((i : ℝ) + 1)) 0 ≤ ((i : ℝ) + 1) * dist₁ θ 0 := by
  intro i
  induction i with
  | zero => simp
  | succ j ihj =>
      have hstep : dist₁ (θ * (((j : ℝ) + 1) + 1)) 0
          ≤ dist₁ (θ * (((j : ℝ) + 1) + 1)) (θ * ((j : ℝ) + 1)) + dist₁ (θ * ((j : ℝ) + 1)) 0 :=
        dist₁_triangle _ _ _
      have heq : dist₁ (θ * (((j : ℝ) + 1) + 1)) (θ * ((j : ℝ) + 1)) = dist₁ θ 0 := by
        rw [dist₁_sub_zero, show θ * (((j : ℝ) + 1) + 1) - θ * ((j : ℝ) + 1) = θ from by ring]
      rw [heq] at hstep
      have hd0 : (0 : ℝ) ≤ dist₁ θ 0 := dist₁_nonneg _ _
      push_cast
      linarith only [hstep, ihj]

/-- Each `m`-term of the truncation is `≤ 2‖θ‖` in modulus (`m ≥ 1`). -/
private lemma abs_term_le (θ : ℝ) (i : ℕ) :
    |Real.sin (2 * Real.pi * θ * ((i : ℝ) + 1)) / (Real.pi * ((i : ℝ) + 1))|
      ≤ 2 * dist₁ θ 0 := by
  have hpos : (0 : ℝ) < Real.pi * ((i : ℝ) + 1) := by positivity
  have hkey : |Real.sin (2 * Real.pi * (θ * ((i : ℝ) + 1)))|
      ≤ 2 * Real.pi * ((i : ℝ) + 1) * dist₁ θ 0 := by
    refine le_trans (abs_sin_le_two_pi_dist (θ * ((i : ℝ) + 1))) ?_
    nlinarith only [hpos, dist₁_natMul_le θ i, (Nat.cast_nonneg _ : 0 ≤ ↑i)]
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    show 2 * Real.pi * θ * ((i : ℝ) + 1) = 2 * Real.pi * (θ * ((i : ℝ) + 1)) by ring]
  linarith only [hkey]

/-- **The uniform arm of (7.2).**  `|R_K θ| ≤ 1/2 + 2K‖θ‖`, valid at every real `θ`
(including the integers, where it reads `|R_K θ| = 1/2`). -/
theorem norm_sawtoothRem_le_linear (K : ℕ) (θ : ℝ) :
    ‖sawtoothRem K θ‖ ≤ 1 / 2 + 2 * (K : ℝ) * dist₁ θ 0 := by
  rw [norm_sawtoothRem_eq]
  unfold remReal
  have hpsi : |sawtooth θ| ≤ 1 / 2 := by
    unfold sawtooth
    rw [abs_le]
    constructor
    · linarith [Int.fract_nonneg θ]
    · linarith [Int.fract_lt_one θ]
  have hsum : |∑ m ∈ Finset.range (K + 1),
      Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)| ≤ 2 * (K : ℝ) * dist₁ θ 0 := by
    rw [Finset.sum_range_succ' (fun m : ℕ => Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)) K]
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, mul_zero, zero_div, add_zero]
    calc |∑ i ∈ Finset.range K,
            Real.sin (2 * Real.pi * θ * ((i : ℕ) + 1 : ℕ)) / (Real.pi * ((i : ℕ) + 1 : ℕ))|
        ≤ ∑ i ∈ Finset.range K,
            |Real.sin (2 * Real.pi * θ * ((i : ℕ) + 1 : ℕ)) / (Real.pi * ((i : ℕ) + 1 : ℕ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range K, 2 * dist₁ θ 0 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := abs_term_le θ i
          push_cast
          exact this
      _ = 2 * (K : ℝ) * dist₁ θ 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc |sawtooth θ + ∑ m ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)|
      ≤ |sawtooth θ| + |∑ m ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)| := abs_add_le _ _
    _ ≤ 1 / 2 + 2 * (K : ℝ) * dist₁ θ 0 := add_le_add hpsi hsum

/-! ### The sharp arm: `|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹` off the integers -/

/-- Jordan's inequality in the form `2‖x‖ ≤ sin(πx)` on `[0,1]`. -/
private lemma two_dist_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * dist₁ x 0 ≤ Real.sin (Real.pi * x) := by
  have hle_x : dist₁ x 0 ≤ x := by
    have := dist₁_le_abs x 0
    rwa [sub_zero, abs_of_nonneg hx0] at this
  have hle_1x : dist₁ x 0 ≤ 1 - x := by
    have h1 : dist₁ x 0 = dist₁ x 1 := by
      have := dist₁_add_int_right x 0 1
      simpa using this.symm
    have h2 := dist₁_le_abs x 1
    rw [← h1] at h2
    rcases le_or_gt x 1 with h | h
    · rwa [abs_of_nonpos (by linarith), neg_sub] at h2
    · linarith [dist₁_nonneg x 0]
  rcases le_or_gt x (1 / 2) with hhalf | hhalf
  · have hj := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith only [hhalf, Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rw [this] at hj
    linarith
  · have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have hj := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith only [hx1, Real.pi_pos])
      (by nlinarith only [hhalf, Real.pi_pos])
    have hcalc : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [hcalc] at hj
    rw [hsym]
    linarith

/-- The tail block of the sine series, in the form Abel's inequality consumes. -/
private lemma sum_tail_eq (x : ℝ) (K M : ℕ) :
    ∑ i ∈ Finset.range M,
        Real.sin (2 * Real.pi * x * ((i + K + 1 : ℕ) : ℝ)) * (1 / (((i + K : ℕ) : ℝ) + 1))
      = (∑ n ∈ Finset.range (K + 1 + M), Real.sin (2 * Real.pi * x * n) / n)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * x * n) / n := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, show K + 1 + (M + 1) = K + 1 + M + 1 from rfl,
        Finset.sum_range_succ (fun n : ℕ => Real.sin (2 * Real.pi * x * n) / n) (K + 1 + M)]
      have h1 : ((M + K + 1 : ℕ) : ℝ) = ((K + 1 + M : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((M + K : ℕ) : ℝ) + 1 = ((K + 1 + M : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2]
      ring

/-- `dist₁` is invariant under passing to the fractional part. -/
private lemma dist₁_fract (θ : ℝ) : dist₁ (Int.fract θ) 0 = dist₁ θ 0 := by
  have h := dist₁_add_int_left θ 0 (-⌊θ⌋)
  have hf := Int.floor_add_fract θ
  have he : θ + (((-⌊θ⌋ : ℤ)) : ℝ) = Int.fract θ := by push_cast; linarith
  rwa [he] at h

/-- `sin` is invariant under passing to the fractional part in `2πθm`. -/
private lemma sin_fract (θ : ℝ) (m : ℕ) :
    Real.sin (2 * Real.pi * Int.fract θ * m) = Real.sin (2 * Real.pi * θ * m) := by
  have hf := Int.floor_add_fract θ
  have hfe : Int.fract θ = θ - (⌊θ⌋ : ℝ) := by linarith
  rw [hfe, show 2 * Real.pi * (θ - (⌊θ⌋ : ℝ)) * (m : ℝ)
        = 2 * Real.pi * θ * (m : ℝ) + ((-(⌊θ⌋ * (m : ℕ))) : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

/-- `a/(π·m) = (1/π)·(a/m)`, unconditionally (also at `m = 0`). -/
private lemma div_pi_mul (a : ℝ) (m : ℕ) : a / (Real.pi * m) = (1 / Real.pi) * (a / m) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The sharp arm of (7.2).**  Off the integers, `|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹`.  This is where
the corpus's `tendsto_sum_sin_div_nat` (the conditionally convergent sawtooth Fourier series)
and Abel's inequality do the work. -/
theorem norm_sawtoothRem_le_dist (K : ℕ) {θ : ℝ} (hθ : dist₁ θ 0 ≠ 0) :
    ‖sawtoothRem K θ‖ ≤ (Real.pi * ((K : ℝ) + 1) * dist₁ θ 0)⁻¹ := by
  have hdx : dist₁ (Int.fract θ) 0 = dist₁ θ 0 := dist₁_fract θ
  have hx0 : 0 < Int.fract θ := by
    rcases lt_or_eq_of_le (Int.fract_nonneg θ) with h | h
    · exact h
    · exact absurd (by rw [← hdx, ← h]; exact dist₁_self 0) hθ
  have hx1 : Int.fract θ < 1 := Int.fract_lt_one θ
  have hxIoo : Int.fract θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hsin : 0 < Real.sin (Real.pi * Int.fract θ) := Salt.MR.sin_pi_mul_pos hxIoo
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdpos : 0 < dist₁ θ 0 := lt_of_le_of_ne (dist₁_nonneg _ _) (Ne.symm hθ)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hpin : Real.pi ≠ 0 := hpi.ne'
  have hsn : Real.sin (Real.pi * Int.fract θ) ≠ 0 := hsin.ne'
  have hkn : ((K : ℝ) + 1) ≠ 0 := hK1.ne'
  have hsin2 : 2 * dist₁ θ 0 ≤ Real.sin (Real.pi * Int.fract θ) := by
    rw [← hdx]; exact two_dist_le_sin (le_of_lt hx0) (le_of_lt hx1)
  -- Abel's inequality on the tail of the (conditionally convergent) sine series
  have hS : ∀ N, |∑ i ∈ Finset.range N,
      Real.sin (2 * Real.pi * Int.fract θ * ((i + 1 : ℕ) : ℝ))|
        ≤ 1 / Real.sin (Real.pi * Int.fract θ) := by
    intro N
    rw [show ∑ i ∈ Finset.range N,
          Real.sin (2 * Real.pi * Int.fract θ * ((i + 1 : ℕ) : ℝ))
        = ∑ n ∈ Finset.range (N + 1), Real.sin (2 * Real.pi * Int.fract θ * n) by
      rw [Finset.sum_range_succ' (fun n : ℕ => Real.sin (2 * Real.pi * Int.fract θ * n)) N]
      simp]
    exact Salt.MR.abs_sum_sin_le hxIoo (N + 1)
  have hb0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by intro n; positivity
  have hbanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    simp only [one_div]
    exact inv_anti₀ (by positivity) hij'
  have hblock : ∀ M, |(∑ n ∈ Finset.range (K + 1 + M),
          Real.sin (2 * Real.pi * Int.fract θ * n) / n)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * Int.fract θ * n) / n|
      ≤ 2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)) := by
    intro M
    have habel := Salt.MR.abs_sum_shift_mul_le_of_bounded hS hb0 hbanti K M
    rwa [sum_tail_eq (Int.fract θ) K M] at habel
  -- pass to the limit with the corpus's sawtooth Fourier series
  have hlim : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
      Real.sin (2 * Real.pi * Int.fract θ * n) / n) Filter.atTop
      (nhds (Real.pi * (1 / 2 - Int.fract θ))) := Salt.MR.tendsto_sum_sin_div_nat hxIoo
  have hshift : Filter.Tendsto (fun M => ∑ n ∈ Finset.range (K + 1 + M),
      Real.sin (2 * Real.pi * Int.fract θ * n) / n) Filter.atTop
      (nhds (Real.pi * (1 / 2 - Int.fract θ))) := by
    have h := hlim.comp (Filter.tendsto_add_atTop_nat (K + 1))
    refine h.congr (fun M => ?_)
    simp only [Function.comp_apply]
    rw [show M + (K + 1) = K + 1 + M from by omega]
  have hfinal : |Real.pi * (1 / 2 - Int.fract θ)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * Int.fract θ * n) / n|
      ≤ 2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)) :=
    le_of_tendsto ((hshift.sub_const _).abs) (Filter.Eventually.of_forall hblock)
  -- assemble
  rw [norm_sawtoothRem_eq]
  have hsum : ∑ m ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)
      = (1 / Real.pi) * ∑ n ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * Int.fract θ * n) / n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← sin_fract θ m, div_pi_mul]
  have hval : remReal K θ
      = (1 / Real.pi) * ((∑ n ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * Int.fract θ * n) / n)
          - Real.pi * (1 / 2 - Int.fract θ)) := by
    unfold remReal sawtooth
    rw [hsum]
    field_simp
    ring
  rw [hval, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi), abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left hfinal (by positivity)) ?_
  have hA : (0 : ℝ) < Real.pi * Real.sin (Real.pi * Int.fract θ) * ((K : ℝ) + 1) :=
    mul_pos (mul_pos hpi hsin) hK1
  have hB : (0 : ℝ) < Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 :=
    mul_pos (mul_pos hpi hK1) hdpos
  rw [inv_eq_one_div,
    show (1 / Real.pi) * (2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)))
      = 2 / (Real.pi * Real.sin (Real.pi * Int.fract θ) * ((K : ℝ) + 1)) by field_simp,
    div_le_div_iff₀ hA hB]
  linarith only [mul_le_mul_of_nonneg_left hsin2 (le_of_lt (mul_pos hpi hK1))]

/-- **(7.2), the majorant half.**  N7 quotes this as (7.2)'s error term: for `K ≥ 1` and every
real `θ`,

`‖R_K θ‖ ≤ (5/2) · Min(1/(K‖θ‖), 1)`

with the majorant in the §D5 degenerate-split form (`sawtoothMajorant`).  The constant `5/2` is
explicit and unconditional; the two arms are `norm_sawtoothRem_le_dist` (which gives the sharper
`(π(K+1)‖θ‖)⁻¹`) and `norm_sawtoothRem_le_linear`. -/
theorem norm_sawtoothRem_le {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) :
    ‖sawtoothRem K θ‖ ≤ (5 / 2) * sawtoothMajorant K θ := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd0 : 0 ≤ dist₁ θ 0 := dist₁_nonneg _ _
  have hdhalf : dist₁ θ 0 ≤ 1 / 2 := dist₁_le_half θ 0
  unfold sawtoothMajorant
  by_cases hz : dist₁ θ 0 = 0
  · rw [if_pos hz, mul_one]
    have h := norm_sawtoothRem_le_linear K θ
    rw [hz] at h
    linarith
  · rw [if_neg hz]
    have hdpos : 0 < dist₁ θ 0 := lt_of_le_of_ne hd0 (Ne.symm hz)
    have hpos : (0 : ℝ) < (K : ℝ) * dist₁ θ 0 := by nlinarith only [hKR, hd0, hdpos]
    have hinv : ((K : ℝ) * dist₁ θ 0)⁻¹ * ((K : ℝ) * dist₁ θ 0) = 1 := inv_mul_cancel₀ hpos.ne'
    have hinvpos : (0 : ℝ) < ((K : ℝ) * dist₁ θ 0)⁻¹ := inv_pos.mpr hpos
    rcases le_or_gt ((K : ℝ) * dist₁ θ 0) 1 with hsmall | hbig
    · -- the `min` is `1`
      have hmin : min (((K : ℝ) * dist₁ θ 0)⁻¹) 1 = 1 := by
        refine min_eq_right ?_
        linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (sub_nonneg.mpr hsmall)]
      rw [hmin, mul_one]
      have h := norm_sawtoothRem_le_linear K θ
      linarith
    · -- the `min` is `(K‖θ‖)⁻¹`
      have hmin : min (((K : ℝ) * dist₁ θ 0)⁻¹) 1 = ((K : ℝ) * dist₁ θ 0)⁻¹ := by
        refine min_eq_left ?_
        linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (le_of_lt (sub_pos.mpr hbig))]
      rw [hmin]
      refine le_trans (norm_sawtoothRem_le_dist K hz) ?_
      have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : ((2 : ℝ) / 5) * (K : ℝ) ≤ Real.pi * ((K : ℝ) + 1) := by nlinarith
      have hgoal : ((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0)
          ≤ Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 := by
        calc ((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0) = (((2 : ℝ) / 5) * (K : ℝ)) * dist₁ θ 0 := by
              ring
          _ ≤ (Real.pi * ((K : ℝ) + 1)) * dist₁ θ 0 := mul_le_mul_of_nonneg_right h1 hd0
          _ = Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 := by ring
      have h25 : (5 / 2 : ℝ) * ((K : ℝ) * dist₁ θ 0)⁻¹
          = (((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0))⁻¹ := by
        simp only [mul_inv]
        rw [show ((2 : ℝ) / 5)⁻¹ = 5 / 2 by norm_num]
      rw [h25]
      exact inv_anti₀ (by linarith only [hbig, hdpos, hdhalf]) hgoal
/-! ## S2 — (7.3)/(7.4), the majorant's own Fourier coefficients  ⚠️ **PARTIAL**

HB p.221: `Min(1/(K‖θ‖),1) = ∑_m a_m e(mθ)` (7.3) with `a_m ≪ Min((log K)/K, K/m²)` (7.4).

**What lands here** is the `(log K)/K` arm, for `a₀` and for every `a_m` alike, off the exact
`L¹` mass of the majorant:

`∫₀¹ Min(1/(K‖θ‖),1) dθ = 2(1 + log(K/2))/K ≤ 2(1 + log K)/K`,   `‖a_m‖ ≤ 2(1 + log K)/K`.

**What does NOT land**: the `K/m²` arm (two integrations by parts across the corner `‖θ‖ = 1/K`)
and hence (7.3) itself (the inversion needs summable coefficients).  Banked in
`docs/blueprints/flags.md`.

The key normal form is `sawtoothMajorant_eq_inv_max`: the §D5 degenerate-split `if` is exactly
`(max (K‖θ‖) 1)⁻¹`, which is **continuous** — that is what makes every integrability side
condition a `ContinuousOn.congr`.
-/

/-- `dist₁ θ 0 = θ` on `[0, 1/2]`. -/
private lemma dist₁_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : dist₁ θ 0 = θ := by
  have hle : dist₁ θ 0 ≤ θ := by
    have h := dist₁_le_abs θ 0
    rwa [sub_zero, abs_of_nonneg h0] at h
  have hge : θ ≤ dist₁ θ 0 := by
    have hd : dist₁ θ 0 = |θ - (round θ : ℝ)| := by unfold dist₁; simp only [sub_zero]
    rw [hd]
    rcases le_or_gt ((round θ : ℤ) : ℝ) 0 with hr | hr
    · rw [abs_of_nonneg (by linarith)]; linarith
    · have hone : (1 : ℝ) ≤ ((round θ : ℤ) : ℝ) := by
        have : (0 : ℤ) < round θ := by exact_mod_cast hr
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  linarith

/-- **The majorant's continuous normal form.**  The §D5 degenerate-split `if` is literally
`(max (K‖θ‖) 1)⁻¹` — no case split, and continuous wherever `dist₁` is. -/
theorem sawtoothMajorant_eq_inv_max {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) :
    sawtoothMajorant K θ = (max ((K : ℝ) * dist₁ θ 0) 1)⁻¹ := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd : 0 ≤ dist₁ θ 0 := dist₁_nonneg _ _
  unfold sawtoothMajorant
  by_cases hz : dist₁ θ 0 = 0
  · rw [if_pos hz, hz, mul_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), inv_one]
  · rw [if_neg hz]
    have hdpos : 0 < dist₁ θ 0 := lt_of_le_of_ne hd (Ne.symm hz)
    have hpos : 0 < (K : ℝ) * dist₁ θ 0 := mul_pos (by linarith) hdpos
    have hinv : ((K : ℝ) * dist₁ θ 0)⁻¹ * ((K : ℝ) * dist₁ θ 0) = 1 := inv_mul_cancel₀ hpos.ne'
    have hinvpos : (0 : ℝ) < ((K : ℝ) * dist₁ θ 0)⁻¹ := inv_pos.mpr hpos
    rcases le_or_gt ((K : ℝ) * dist₁ θ 0) 1 with h | h
    · rw [max_eq_right h, inv_one]
      refine min_eq_right ?_
      linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (sub_nonneg.mpr h)]
    · rw [max_eq_left (le_of_lt h)]
      refine min_eq_left ?_
      linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (le_of_lt (sub_pos.mpr h))]

/-- The majorant is symmetric about `1/2`. -/
private lemma sawtoothMajorant_one_sub (K : ℕ) (θ : ℝ) :
    sawtoothMajorant K (1 - θ) = sawtoothMajorant K θ := by
  have hd : dist₁ (1 - θ) 0 = dist₁ θ 0 := by
    have h := dist₁_add_int_left (-θ) 0 1
    rw [show -θ + ((1 : ℤ) : ℝ) = 1 - θ by push_cast; ring] at h
    rw [h, dist₁_neg_zero]
  simp only [sawtoothMajorant, hd]

/-- The continuous comparison function on the lower half-period. -/
private noncomputable def majPiece (K : ℕ) (θ : ℝ) : ℝ := (max ((K : ℝ) * θ) 1)⁻¹

private lemma continuous_majPiece (K : ℕ) : Continuous (majPiece K) := by
  refine Continuous.inv₀ (by fun_prop) (fun θ => ?_)
  have : (1 : ℝ) ≤ max ((K : ℝ) * θ) 1 := le_max_right _ _
  linarith

private lemma majorant_eqOn_lower {K : ℕ} (hK : 1 ≤ K) :
    Set.EqOn (sawtoothMajorant K) (majPiece K) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro θ hθ
  rw [sawtoothMajorant_eq_inv_max hK, dist₁_eq_self hθ.1 hθ.2]
  rfl

private lemma intervalIntegrable_majorant_lower {K : ℕ} (hK : 1 ≤ K) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1 / 2) (hab : a ≤ b) :
    IntervalIntegrable (sawtoothMajorant K) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.congr ((continuous_majPiece K).continuousOn) ?_
  intro θ hθ
  rw [Set.uIcc_of_le hab] at hθ
  exact majorant_eqOn_lower hK ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩

/-- **The `L¹` mass of the (7.3) majorant, exactly.** -/
theorem integral_sawtoothMajorant_eq {K : ℕ} (hK : 2 ≤ K) :
    ∫ θ in (0 : ℝ)..1, sawtoothMajorant K θ = 2 * (1 + Real.log ((K : ℝ) / 2)) / K := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hinvK : 1 / (K : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have hinvK0 : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  -- the lower half splits at `1/K`
  have hi1 : IntervalIntegrable (sawtoothMajorant K) MeasureTheory.volume 0 (1 / (K : ℝ)) :=
    intervalIntegrable_majorant_lower hK1 le_rfl hinvK (le_of_lt hinvK0)
  have hi2 : IntervalIntegrable (sawtoothMajorant K) MeasureTheory.volume (1 / (K : ℝ)) (1 / 2) :=
    intervalIntegrable_majorant_lower hK1 (le_of_lt hinvK0) le_rfl hinvK
  have h1 : ∫ θ in (0 : ℝ)..(1 / (K : ℝ)), sawtoothMajorant K θ = 1 / (K : ℝ) := by
    rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (1 : ℝ)) ?_]
    · simp
    · intro θ hθ
      rw [Set.uIcc_of_le (le_of_lt hinvK0)] at hθ
      rw [sawtoothMajorant_eq_inv_max hK1,
        dist₁_eq_self hθ.1 (le_trans hθ.2 hinvK)]
      have hle : (K : ℝ) * θ ≤ 1 := by
        have h := hθ.2
        rw [le_div_iff₀ hKpos] at h
        linarith [h, mul_comm (K : ℝ) θ]
      rw [max_eq_right hle, inv_one]
  have h2 : ∫ θ in (1 / (K : ℝ))..(1 / 2), sawtoothMajorant K θ
      = Real.log ((K : ℝ) / 2) / (K : ℝ) := by
    rw [intervalIntegral.integral_congr (g := fun θ : ℝ => (1 / (K : ℝ)) * θ⁻¹) ?_]
    · rw [intervalIntegral.integral_const_mul, integral_inv ?_]
      · rw [show (1 / 2 : ℝ) / (1 / (K : ℝ)) = (K : ℝ) / 2 by field_simp]
        ring
      · rw [Set.uIcc_of_le hinvK]
        intro hmem
        exact absurd hmem.1 (not_le.mpr hinvK0)
    · intro θ hθ
      rw [Set.uIcc_of_le hinvK] at hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hinvK0 hθ.1
      rw [sawtoothMajorant_eq_inv_max hK1, dist₁_eq_self (le_of_lt hθ0) hθ.2]
      have hge : (1 : ℝ) ≤ (K : ℝ) * θ := by
        have h := hθ.1
        rw [div_le_iff₀ hKpos] at h
        linarith [h, mul_comm θ (K : ℝ)]
      rw [max_eq_left hge, mul_inv, one_div]
  -- the two halves are equal
  have hsym : ∫ θ in (1 / 2 : ℝ)..1, sawtoothMajorant K θ
      = ∫ θ in (0 : ℝ)..(1 / 2), sawtoothMajorant K θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2)
      (sawtoothMajorant K) 1
    rw [intervalIntegral.integral_congr
      (g := sawtoothMajorant K) (fun θ _ => sawtoothMajorant_one_sub K θ),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h
    exact h.symm
  have hilo : IntervalIntegrable (sawtoothMajorant K) MeasureTheory.volume 0 (1 / 2) :=
    intervalIntegrable_majorant_lower hK1 le_rfl le_rfl (by norm_num)
  have hihi : IntervalIntegrable (sawtoothMajorant K) MeasureTheory.volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.congr (f := fun θ : ℝ => majPiece K (1 - θ))
      (((continuous_majPiece K).comp (continuous_const.sub continuous_id)).continuousOn) ?_
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hθ
    rw [← sawtoothMajorant_one_sub K θ]
    exact majorant_eqOn_lower hK1 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have htot : (∫ θ in (0 : ℝ)..(1 / 2), sawtoothMajorant K θ)
      + ∫ θ in (1 / 2 : ℝ)..1, sawtoothMajorant K θ = ∫ θ in (0 : ℝ)..1, sawtoothMajorant K θ :=
    intervalIntegral.integral_add_adjacent_intervals hilo hihi
  have hhalf : ∫ θ in (0 : ℝ)..(1 / 2), sawtoothMajorant K θ
      = 1 / (K : ℝ) + Real.log ((K : ℝ) / 2) / (K : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  rw [← htot, hsym, hhalf]
  field_simp
  try ring

/-- **The `(log K)/K` arm of (7.4), for the mass.** -/
theorem integral_sawtoothMajorant_le {K : ℕ} (hK : 2 ≤ K) :
    ∫ θ in (0 : ℝ)..1, sawtoothMajorant K θ ≤ 2 * (1 + Real.log K) / K := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  rw [integral_sawtoothMajorant_eq hK]
  have hlog : Real.log ((K : ℝ) / 2) ≤ Real.log K :=
    Real.log_le_log (by linarith) (by linarith)
  rw [div_le_div_iff₀ hKpos hKpos]
  nlinarith only [hlog, (Nat.cast_nonneg _ : 0 ≤ ↑K)]

/-- The (7.3) Fourier coefficient `a_m = ∫₀¹ Min(1/(K‖θ‖),1)·e(−mθ) dθ` of the majorant. -/
noncomputable def majorantCoeff (K : ℕ) (m : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (sawtoothMajorant K θ : ℂ) * e (-((m : ℝ) * θ))

/-- **(7.4), the `(log K)/K` arm.**  N7 quotes this as the `a₀`-row of (7.4) and as the
uniform half of the `a_m`-row: *every* coefficient (including `m = 0`, per §D5's `a₀`-separate
discipline) obeys `‖a_m‖ ≤ 2(1 + log K)/K`.  The complementary `K/m²` arm is
`norm_majorantCoeff_le_sq`, below. -/
theorem norm_majorantCoeff_le {K : ℕ} (hK : 2 ≤ K) (m : ℤ) :
    ‖majorantCoeff K m‖ ≤ 2 * (1 + Real.log K) / K := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  unfold majorantCoeff
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)) ?_
  have hnorm : ∀ θ : ℝ, ‖(sawtoothMajorant K θ : ℂ) * e (-((m : ℝ) * θ))‖
      = sawtoothMajorant K θ := by
    intro θ
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by
        rw [sawtoothMajorant_eq_inv_max hK1]
        exact inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ _)))]
  rw [intervalIntegral.integral_congr (g := sawtoothMajorant K) (fun θ _ => hnorm θ)]
  exact integral_sawtoothMajorant_le hK

/-! ### The `K/m²` arm of (7.4)

The route (verified numerically before it was formalised): `a_m` is real and even in `m`, so
`a_m = 2∫₀^{1/2} M(θ)cos(2πmθ)dθ`.  Split at the corner `θ = 1/K`.  On `[0, 1/K]` the majorant
is `≡ 1`, so that piece is the closed form `sin(2πm/K)/(πm)` — **no integration by parts**.  One
IBP on `[1/K, 1/2]` produces a boundary term at `θ = 1/K` that **cancels that closed form
exactly**, and the whole coefficient collapses to
`a_m = (πmK)⁻¹ ∫_{1/K}^{1/2} sin(2πmθ)/θ² dθ`.  The `θ = 1/2` boundary term is *exactly* zero by
`Real.sin_int_mul_pi` — bounding it by `1/(πm)` instead would silently revert the estimate to the
very `1/m` this route exists to beat.  A second IBP plus `|sin| ≤ 1`, `|cos| ≤ 1` and
`∫_{1/K}^{1/2} θ⁻³ dθ = (K²−4)/2` gives `|J| ≤ K²/(πm)`, whence `C = 1/π²`.  The `+4` and `−4`
cancel exactly, so there is no triangle-inequality slop. -/

/-- Triangle inequality in the `A − B − C` shape the second IBP produces. -/
private lemma abs_sub_sub_le (A B C : ℝ) : |A - B - C| ≤ |A| + |B| + |C| :=
  abs_le.mpr ⟨by linarith [neg_abs_le A, le_abs_self B, le_abs_self C],
    by linarith [le_abs_self A, neg_abs_le B, neg_abs_le C]⟩

/-- `2sin(wθ)/w` is an antiderivative of `2cos(wθ)`. -/
private lemma hasDerivAt_two_sin {w : ℝ} (hw : w ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.sin (w * t) / w) (2 * Real.cos (w * θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => w * t) w θ := by
    simpa using (hasDerivAt_id θ).const_mul w
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (w * t)) (Real.cos (w * θ) * w) θ :=
    (Real.hasDerivAt_sin (w * θ)).comp θ h1
  exact ((h2.const_mul (2 : ℝ)).div_const w).congr_deriv (by field_simp; try ring)

/-- `−cos(wθ)/w` is an antiderivative of `sin(wθ)`. -/
private lemma hasDerivAt_neg_cos {w : ℝ} (hw : w ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.cos (w * t) / w) (Real.sin (w * θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => w * t) w θ := by
    simpa using (hasDerivAt_id θ).const_mul w
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (w * t)) (-Real.sin (w * θ) * w) θ :=
    (Real.hasDerivAt_cos (w * θ)).comp θ h1
  exact (h2.neg.div_const w).congr_deriv (by field_simp; try ring)

/-- `∫_{1/K}^{1/2} θ⁻³ dθ = (K²−4)/2`.  At `K = 2` the interval degenerates and both sides are
`0` — that is why the `K/m²` arm needs no special case at `K = 2`. -/
private lemma integral_inv_cube {K : ℕ} (hK : 2 ≤ K) :
    (∫ θ in (1 / (K : ℝ))..(1 / 2 : ℝ), (θ ^ 3)⁻¹) = ((K : ℝ) ^ 2 - 4) / 2 := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := hK0.ne'
  have hL0 : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have hL2 : 1 / (K : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
  have hd : ∀ x ∈ Set.uIcc (1 / (K : ℝ)) (1 / 2 : ℝ),
      HasDerivAt (fun t : ℝ => -(2 * t ^ 2)⁻¹) ((x ^ 3)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hL2] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hL0 hx.1)
    have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 2
    exact (h1.inv (by positivity)).neg.congr_deriv (by field_simp; try ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 3)⁻¹) MeasureTheory.volume
      (1 / (K : ℝ)) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hL2]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hL0 hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
-- two integrations by parts with their side conditions in one declaration
/-- **The analytic core of the `K/m²` arm.**  The two explicit pieces of
`2∫₀^{1/2} M(θ)cos(2πmθ)dθ` — `M ≡ 1` on `[0, 1/K]`, `M = 1/(Kθ)` on `[1/K, 1/2]` — obey the
`K/(π²m²)` bound.  This is where the two integrations by parts and the exact cancellation
live. -/
private lemma majorantCoeff_core_bound {K : ℕ} (hK : 2 ≤ K) {m : ℤ} (hm : m ≠ 0) :
    |(∫ θ in (0 : ℝ)..(1 / (K : ℝ)), 2 * Real.cos (2 * Real.pi * (m : ℝ) * θ))
      + (∫ θ in (1 / (K : ℝ))..(1 / 2 : ℝ),
          1 / ((K : ℝ) * θ) * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))|
      ≤ (K : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  have hm0 : ((m : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hKne : (K : ℝ) ≠ 0 := hK0.ne'
  set w : ℝ := 2 * Real.pi * (m : ℝ) with hwdef
  have hw : w ≠ 0 := by rw [hwdef]; exact mul_ne_zero (by positivity) hm0
  have hWpos : (0 : ℝ) < |w| := abs_pos.mpr hw
  set L : ℝ := 1 / (K : ℝ) with hLdef
  have hL0 : (0 : ℝ) < L := by rw [hLdef]; positivity
  have hL2 : L ≤ 1 / 2 := by rw [hLdef, div_le_div_iff₀ hK0 (by norm_num)]; linarith
  have huIcc : Set.uIcc L (1 / 2 : ℝ) = Set.Icc L (1 / 2) := Set.uIcc_of_le hL2
  have hne : ∀ x ∈ Set.Icc L (1 / 2 : ℝ), x ≠ 0 :=
    fun x hx => ne_of_gt (lt_of_lt_of_le hL0 hx.1)
  -- (i) the `[0, 1/K]` piece: closed form, no IBP
  have hI1 : (∫ θ in (0 : ℝ)..L, 2 * Real.cos (w * θ)) = 2 * Real.sin (w * L) / w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_two_sin hw x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  -- the `θ = 1/2` boundary sine is EXACTLY zero (`Real.sin_int_mul_pi`), not merely `≤ 1`
  have hsinhalf : Real.sin (w * (1 / 2 : ℝ)) = 0 := by
    have hx : w * (1 / 2 : ℝ) = ((m : ℤ) : ℝ) * Real.pi := by rw [hwdef]; ring
    rw [hx, Real.sin_int_mul_pi]
  -- (ii) first IBP on `[1/K, 1/2]`; its `θ = 1/K` boundary term cancels (i) exactly
  set J : ℝ := ∫ θ in L..(1 / 2 : ℝ), (θ ^ 2)⁻¹ * Real.sin (w * θ) with hJdef
  have hu : ∀ x ∈ Set.uIcc L (1 / 2 : ℝ),
      HasDerivAt (fun t : ℝ => 1 / ((K : ℝ) * t)) (-(1 / ((K : ℝ) * x ^ 2))) x := by
    intro x hx
    rw [huIcc] at hx
    have hx0 : x ≠ 0 := hne x hx
    have h1 : HasDerivAt (fun t : ℝ => (K : ℝ) * t) (K : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul ((K : ℝ))
    have heq : (fun t : ℝ => 1 / ((K : ℝ) * t)) = fun t : ℝ => ((K : ℝ) * t)⁻¹ := by
      funext t; rw [one_div]
    rw [heq]
    exact (h1.inv (mul_ne_zero hKne hx0)).congr_deriv (by field_simp; try ring)
  have hu' : IntervalIntegrable (fun x : ℝ => -(1 / ((K : ℝ) * x ^ 2)))
      MeasureTheory.volume L (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    exact mul_ne_zero hKne (pow_ne_zero 2 (hne x hx))
  have hv' : IntervalIntegrable (fun x : ℝ => 2 * Real.cos (w * x))
      MeasureTheory.volume L (1 / 2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hIBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun x (_ : x ∈ Set.uIcc L (1 / 2 : ℝ)) => hasDerivAt_two_sin hw x) hu' hv'
  have hJrw : (∫ x in L..(1 / 2 : ℝ),
      -(1 / ((K : ℝ) * x ^ 2)) * (2 * Real.sin (w * x) / w))
      = -(2 / ((K : ℝ) * w)) * J := by
    rw [hJdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [huIcc] at hx
    have hx0 : x ≠ 0 := hne x hx
    simp only
    field_simp
    try ring
  have huL : 1 / ((K : ℝ) * L) = 1 := by rw [hLdef]; field_simp
  have hI2 : (∫ θ in L..(1 / 2 : ℝ), 1 / ((K : ℝ) * θ) * (2 * Real.cos (w * θ)))
      = -(2 * Real.sin (w * L) / w) + 2 / ((K : ℝ) * w) * J := by
    rw [hIBP1, hJrw, hsinhalf, huL]
    ring
  -- (iii) second IBP on `J`
  set P : ℝ := ∫ θ in L..(1 / 2 : ℝ), (θ ^ 3)⁻¹ * Real.cos (w * θ) with hPdef
  have hu2 : ∀ x ∈ Set.uIcc L (1 / 2 : ℝ),
      HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 / x ^ 3)) x := by
    intro x hx
    rw [huIcc] at hx
    have hx0 : x ≠ 0 := hne x hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    exact (h1.inv (pow_ne_zero 2 hx0)).congr_deriv (by field_simp; try ring)
  have hu2' : IntervalIntegrable (fun x : ℝ => -(2 / x ^ 3))
      MeasureTheory.volume L (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    exact pow_ne_zero 3 (hne x hx)
  have hv2' : IntervalIntegrable (fun x : ℝ => Real.sin (w * x))
      MeasureTheory.volume L (1 / 2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hIBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2
    (fun x (_ : x ∈ Set.uIcc L (1 / 2 : ℝ)) => hasDerivAt_neg_cos hw x) hu2' hv2'
  have hPrw : (∫ x in L..(1 / 2 : ℝ), -(2 / x ^ 3) * (-Real.cos (w * x) / w))
      = 2 / w * P := by
    rw [hPdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [huIcc] at hx
    have hx0 : x ≠ 0 := hne x hx
    simp only
    field_simp
    try ring
  have hLsq : ((L : ℝ) ^ 2)⁻¹ = (K : ℝ) ^ 2 := by rw [hLdef]; field_simp
  have hJval : J = 4 * (-Real.cos (w * (1 / 2 : ℝ)) / w)
      - (K : ℝ) ^ 2 * (-Real.cos (w * L) / w) - 2 / w * P := by
    rw [hJdef, hIBP2, hPrw, hLsq]
    norm_num
  -- crude bounds: `|cos| ≤ 1` and `∫_{1/K}^{1/2} θ⁻³ = (K²−4)/2`; the `±4` cancel
  have hK24 : (0 : ℝ) ≤ (K : ℝ) ^ 2 - 4 := by nlinarith only [hKR, (Nat.cast_nonneg _ : 0 ≤ ↑K)]
  have hPbound : |P| ≤ ((K : ℝ) ^ 2 - 4) / 2 := by
    have hint1 : IntervalIntegrable (fun x : ℝ => |(x ^ 3)⁻¹ * Real.cos (w * x)|)
        MeasureTheory.volume L (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [huIcc]
      apply ContinuousOn.abs
      refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_) (by fun_prop)
      intro x hx
      exact pow_ne_zero 3 (hne x hx)
    have hint2 : IntervalIntegrable (fun x : ℝ => (x ^ 3)⁻¹) MeasureTheory.volume L (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [huIcc]
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro x hx
      exact pow_ne_zero 3 (hne x hx)
    have h1 : |P| ≤ ∫ x in L..(1 / 2 : ℝ), |(x ^ 3)⁻¹ * Real.cos (w * x)| := by
      rw [hPdef]
      exact intervalIntegral.abs_integral_le_integral_abs hL2
    have h2 : (∫ x in L..(1 / 2 : ℝ), |(x ^ 3)⁻¹ * Real.cos (w * x)|)
        ≤ ∫ x in L..(1 / 2 : ℝ), (x ^ 3)⁻¹ := by
      refine intervalIntegral.integral_mono_on hL2 hint1 hint2 ?_
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hL0 hx.1
      have hxp : (0 : ℝ) < (x ^ 3)⁻¹ := by positivity
      rw [abs_mul, abs_of_pos hxp]
      nlinarith only [hxp, hL2, hL0, Real.abs_cos_le_one (w * x)]
    have h3 : (∫ x in L..(1 / 2 : ℝ), (x ^ 3)⁻¹) = ((K : ℝ) ^ 2 - 4) / 2 := by
      rw [hLdef]; exact integral_inv_cube hK
    linarith
  have hJbound : |J| ≤ 2 * (K : ℝ) ^ 2 / |w| := by
    have b1 : |4 * (-Real.cos (w * (1 / 2 : ℝ)) / w)| ≤ 4 / |w| := by
      have he : |4 * (-Real.cos (w * (1 / 2 : ℝ)) / w)|
          = 4 * |Real.cos (w * (1 / 2 : ℝ))| / |w| := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ))]
        ring
      rw [he, div_le_div_iff₀ hWpos hWpos]
      nlinarith only [hWpos, Real.abs_cos_le_one (w * (1 / 2 : ℝ))]
    have b2 : |(K : ℝ) ^ 2 * (-Real.cos (w * L) / w)| ≤ (K : ℝ) ^ 2 / |w| := by
      have he : |(K : ℝ) ^ 2 * (-Real.cos (w * L) / w)|
          = (K : ℝ) ^ 2 * |Real.cos (w * L)| / |w| := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)]
        ring
      rw [he, div_le_div_iff₀ hWpos hWpos]
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg ((K : ℝ))) hWpos.le)
          (sub_nonneg.mpr (Real.abs_cos_le_one (w * L)))]
    have b3 : |2 / w * P| ≤ ((K : ℝ) ^ 2 - 4) / |w| := by
      have he : |2 / w * P| = 2 * |P| / |w| := by
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
        ring
      rw [he, div_le_div_iff₀ hWpos hWpos]
      nlinarith only [hWpos, hPbound]
    have htri := abs_sub_sub_le (4 * (-Real.cos (w * (1 / 2 : ℝ)) / w))
      ((K : ℝ) ^ 2 * (-Real.cos (w * L) / w)) (2 / w * P)
    rw [hJval]
    have hsum : 4 / |w| + (K : ℝ) ^ 2 / |w| + ((K : ℝ) ^ 2 - 4) / |w|
        = 2 * (K : ℝ) ^ 2 / |w| := by field_simp; try ring
    linarith
  -- assemble: the closed form and the first boundary term cancel, leaving `2J/(Kw)`
  have htot : (∫ θ in (0 : ℝ)..L, 2 * Real.cos (w * θ))
      + (∫ θ in L..(1 / 2 : ℝ), 1 / ((K : ℝ) * θ) * (2 * Real.cos (w * θ)))
      = 2 / ((K : ℝ) * w) * J := by
    rw [hI1, hI2]; ring
  rw [htot]
  have habs : |2 / ((K : ℝ) * w) * J| = 2 / ((K : ℝ) * |w|) * |J| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)),
      abs_of_nonneg (le_of_lt hK0)]
  rw [habs]
  have hstep : 2 / ((K : ℝ) * |w|) * |J| ≤ 2 / ((K : ℝ) * |w|) * (2 * (K : ℝ) ^ 2 / |w|) :=
    mul_le_mul_of_nonneg_left hJbound (by positivity)
  refine le_trans hstep (le_of_eq ?_)
  have hfold : 2 / ((K : ℝ) * |w|) * (2 * (K : ℝ) ^ 2 / |w|) = 4 * (K : ℝ) / |w| ^ 2 := by
    field_simp; try ring
  have hw2 : |w| ^ 2 = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by rw [sq_abs, hwdef]; ring
  rw [hfold, hw2]
  field_simp
  try ring

/-- `e` kills integers: `e(r) = 1` for `r : ℤ`. -/
private lemma e_intCast (r : ℤ) : e ((r : ℝ)) = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((r : ℝ) : ℂ))
        = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I r

/-- The `±x` pair of characters is the real cosine: `e(x) + e(−x) = 2cos(2πx)`. -/
private lemma e_add_e_neg (x : ℝ) :
    e x + e (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [e_eq_cos_add_sin x, e_eq_cos_add_sin (-x),
    show 2 * Real.pi * (-x) = -(2 * Real.pi * x) by ring, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
-- realification, reflection and the corner split in one declaration
/-- **(7.4), the `K/m²` arm.**  For `m ≠ 0` the majorant's Fourier coefficient obeys
`‖a_m‖ ≤ K/(π²m²)`, the complement of `norm_majorantCoeff_le`'s uniform `(log K)/K` bound: it is
the arm that makes the tail `|m| > K` of `∑_m ‖a_m‖‖S_m‖` converge, so N7 needs both.

`hm : m ≠ 0` is **load-bearing, not cosmetic**: in Lean `K/0² = 0`, while
`majorantCoeff K 0 = 2(1 + log(K/2))/K > 0`, so dropping it makes the row false rather than
vacuous.  `hK : 2 ≤ K` is kept so the row composes with the landed ones; `K = 2` needs no special
case, since then `[1/K, 1/2]` degenerates to a point and the interior integral vanishes.

The constant is `C = 1/π² = 0.1013…`; a dense numerical scan (every integer `m`, `K = 2…512`)
puts the true worst case at `sup |a_m|m²/K = 0.07318` at `(K, m) = (3, 2877)`, so this row has
`1.385×` headroom and the sharper-looking `K/(2π²m²)` is **false**.  Composing this arm with
`norm_majorantCoeff_le` into a `min` is the consumer's business, not this row's. -/
theorem norm_majorantCoeff_le_sq {K : ℕ} (hK : 2 ≤ K) {m : ℤ} (hm : m ≠ 0) :
    ‖majorantCoeff K m‖ ≤ (K : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2) := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hL0 : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have hLhalf : 1 / (K : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
  -- integrability of the complex integrand on the two half-periods
  have hMlo : ContinuousOn (sawtoothMajorant K) (Set.uIcc (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.congr ((continuous_majPiece K).continuousOn) ?_
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
    exact majorant_eqOn_lower hK1 hθ
  have hMhi : ContinuousOn (sawtoothMajorant K) (Set.uIcc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun θ : ℝ => majPiece K (1 - θ))
      (((continuous_majPiece K).comp (continuous_const.sub continuous_id)).continuousOn) ?_
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hθ
    rw [← sawtoothMajorant_one_sub K θ]
    exact majorant_eqOn_lower hK1 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hilo : IntervalIntegrable
      (fun θ : ℝ => ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)))
      MeasureTheory.volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable
      ((Complex.continuous_ofReal.comp_continuousOn hMlo).mul (by fun_prop))
  have hilo2 : IntervalIntegrable
      (fun θ : ℝ => ((sawtoothMajorant K θ : ℝ) : ℂ) * e ((m : ℝ) * θ))
      MeasureTheory.volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable
      ((Complex.continuous_ofReal.comp_continuousOn hMlo).mul (by fun_prop))
  have hihi : IntervalIntegrable
      (fun θ : ℝ => ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)))
      MeasureTheory.volume (1 / 2) 1 :=
    ContinuousOn.intervalIntegrable
      ((Complex.continuous_ofReal.comp_continuousOn hMhi).mul (by fun_prop))
  have hsplit : majorantCoeff K m
      = (∫ θ in (0 : ℝ)..(1 / 2), ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)))
        + (∫ θ in (1 / 2 : ℝ)..1, ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ))) := by
    unfold majorantCoeff
    exact (intervalIntegral.integral_add_adjacent_intervals hilo hihi).symm
  -- the reflection `θ ↦ 1 − θ` turns the upper half into the conjugate character
  have hpt : ∀ θ : ℝ, ((sawtoothMajorant K (1 - θ) : ℝ) : ℂ) * e (-((m : ℝ) * (1 - θ)))
      = ((sawtoothMajorant K θ : ℝ) : ℂ) * e ((m : ℝ) * θ) := by
    intro θ
    rw [sawtoothMajorant_one_sub]
    congr 1
    rw [show -((m : ℝ) * (1 - θ)) = (((-m : ℤ)) : ℝ) + (m : ℝ) * θ by push_cast; ring,
      e_add, e_intCast, one_mul]
  have hrefl : (∫ θ in (1 / 2 : ℝ)..1, ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)))
      = ∫ θ in (0 : ℝ)..(1 / 2), ((sawtoothMajorant K θ : ℝ) : ℂ) * e ((m : ℝ) * θ) := by
    have h1 : (∫ θ in (0 : ℝ)..(1 / 2 : ℝ),
        ((sawtoothMajorant K (1 - θ) : ℝ) : ℂ) * e (-((m : ℝ) * (1 - θ))))
        = ∫ θ in (1 / 2 : ℝ)..1, ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)) := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (fun θ : ℝ => ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ))) 1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h
      exact h
    rw [← h1]
    exact intervalIntegral.integral_congr (fun θ _ => hpt θ)
  -- `e(−x) + e(x) = 2cos(2πx)`: the coefficient is real
  have hcomb : (∫ θ in (0 : ℝ)..(1 / 2), ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ)))
      + (∫ θ in (0 : ℝ)..(1 / 2), ((sawtoothMajorant K θ : ℝ) : ℂ) * e ((m : ℝ) * θ))
      = ∫ θ in (0 : ℝ)..(1 / 2),
          ((sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add hilo hilo2]
    refine intervalIntegral.integral_congr ?_
    intro θ _
    have hE : e (-((m : ℝ) * θ)) + e ((m : ℝ) * θ)
        = ((2 * Real.cos (2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) := by
      rw [add_comm, e_add_e_neg ((m : ℝ) * θ),
        show 2 * Real.pi * ((m : ℝ) * θ) = 2 * Real.pi * (m : ℝ) * θ from by ring]
    change ((sawtoothMajorant K θ : ℝ) : ℂ) * e (-((m : ℝ) * θ))
        + ((sawtoothMajorant K θ : ℝ) : ℂ) * e ((m : ℝ) * θ) = _
    rw [← mul_add, hE, ← Complex.ofReal_mul]
  have hval : majorantCoeff K m
      = ((∫ θ in (0 : ℝ)..(1 / 2),
          sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)) : ℝ) : ℂ) := by
    rw [hsplit, hrefl, hcomb, intervalIntegral.integral_ofReal]
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  -- split the real integral at the corner `1/K` and read off the two explicit pieces
  have hMint : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 / 2 → a ≤ b →
      IntervalIntegrable
        (fun θ : ℝ => sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))
        MeasureTheory.volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.congr ((continuous_majPiece K).continuousOn) ?_
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    exact majorant_eqOn_lower hK1 ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩
  have hsp : (∫ θ in (0 : ℝ)..(1 / 2),
        sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))
      = (∫ θ in (0 : ℝ)..(1 / (K : ℝ)),
          sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))
        + (∫ θ in (1 / (K : ℝ))..(1 / 2 : ℝ),
          sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hMint 0 (1 / (K : ℝ)) le_rfl hLhalf hL0.le)
      (hMint (1 / (K : ℝ)) (1 / 2) hL0.le le_rfl hLhalf)).symm
  have hc1 : (∫ θ in (0 : ℝ)..(1 / (K : ℝ)),
        sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))
      = ∫ θ in (0 : ℝ)..(1 / (K : ℝ)), 2 * Real.cos (2 * Real.pi * (m : ℝ) * θ) := by
    refine intervalIntegral.integral_congr ?_
    intro θ hθ
    rw [Set.uIcc_of_le hL0.le] at hθ
    have hMone : sawtoothMajorant K θ = 1 := by
      rw [sawtoothMajorant_eq_inv_max hK1, dist₁_eq_self hθ.1 (le_trans hθ.2 hLhalf)]
      have hle : (K : ℝ) * θ ≤ 1 := by
        have h := hθ.2
        rw [le_div_iff₀ hK0] at h
        linarith [h, mul_comm (K : ℝ) θ]
      rw [max_eq_right hle, inv_one]
    change sawtoothMajorant K θ * _ = _
    rw [hMone, one_mul]
  have hc2 : (∫ θ in (1 / (K : ℝ))..(1 / 2 : ℝ),
        sawtoothMajorant K θ * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)))
      = ∫ θ in (1 / (K : ℝ))..(1 / 2 : ℝ),
          1 / ((K : ℝ) * θ) * (2 * Real.cos (2 * Real.pi * (m : ℝ) * θ)) := by
    refine intervalIntegral.integral_congr ?_
    intro θ hθ
    rw [Set.uIcc_of_le hLhalf] at hθ
    have hθ0 : (0 : ℝ) < θ := lt_of_lt_of_le hL0 hθ.1
    have hMinv : sawtoothMajorant K θ = 1 / ((K : ℝ) * θ) := by
      rw [sawtoothMajorant_eq_inv_max hK1, dist₁_eq_self hθ0.le hθ.2]
      have hge : (1 : ℝ) ≤ (K : ℝ) * θ := by
        have h := hθ.1
        rw [div_le_iff₀ hK0] at h
        linarith [h, mul_comm θ (K : ℝ)]
      rw [max_eq_left hge, one_div]
    change sawtoothMajorant K θ * _ = _
    rw [hMinv]
  rw [hsp, hc1, hc2]
  exact majorantCoeff_core_bound hK hm
/-! ### The `L¹` row of (7.4): `∑_{m ∈ ℤ} ‖a_m‖ ≪ log K`

The two arms above are complementary, and this is what they were for: the uniform
`(log K)/K` arm carries the `2K+1` terms with `|m| ≤ K`, the `K/m²` arm carries the tail
`|m| > K`, and neither alone gives a finite total.

Architecture: `summable_of_sum_le` and `Real.tsum_le_of_sum_le` take the **same** two inputs
(nonnegativity, and a bound on every finite partial sum), so one finset lemma discharges both
the summability and the bound.

**Measured, so nobody sharpens the wrong thing.**  The true total is *bounded*, not
logarithmic: a dense scan over every integer `K = 2…300` (two independent quadratures agreeing
to `1.7e-15`) puts `sup_K ∑_m ‖a_m‖ = 1.2582` at `K = 5`, with `∑_m ‖a_m‖ → 1.22306` as
`K → ∞`.  The `log K` here is an artefact of the split, not of the object.  It is nevertheless
the right row to prove: N7 consumes `∑_m ‖a_m‖‖S_m‖` and only ever needs `≪ log K` (HB's third
log in `(log Kk)³` comes from the (7.2) truncation's harmonic weights), and the `O(1)` version
is strictly harder — it needs the decay `a_m ≈ (2/K)log(K/2πm)` in `m` rather than a uniform
bound.  **Chasing it would buy the consumer nothing.** -/

/-- Tail of `∑ 1/m²` over any finite set of integers of modulus `> K`, via mathlib's
`sum_Ioo_inv_sq_le` on each sign separately (`Int.natAbs` is injective on each). -/
private lemma sum_inv_sq_of_natAbs_gt {K : ℕ} (v : Finset ℤ) (hv : ∀ m ∈ v, K < m.natAbs) :
    ∑ m ∈ v, ((m : ℝ) ^ 2)⁻¹ ≤ 4 / ((K : ℝ) + 1) := by
  classical
  set N := v.sup (fun m => m.natAbs) + 1 with hN
  have hltN : ∀ m ∈ v, m.natAbs < N := by
    intro m hm
    have hle : m.natAbs ≤ v.sup (fun z : ℤ => z.natAbs) :=
      Finset.le_sup (f := fun z : ℤ => z.natAbs) hm
    simp only [hN]
    omega
  have key : ∀ w : Finset ℤ, (∀ m ∈ w, K < m.natAbs) → (∀ m ∈ w, m.natAbs < N) →
      (∀ x ∈ w, ∀ y ∈ w, x.natAbs = y.natAbs → x = y) →
      ∑ m ∈ w, ((m : ℝ) ^ 2)⁻¹ ≤ 2 / ((K : ℝ) + 1) := by
    intro w h1 h2 hinj
    have heq : ∑ m ∈ w, ((m : ℝ) ^ 2)⁻¹ = ∑ n ∈ w.image Int.natAbs, ((n : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun m _ => by
        simp [Nat.cast_natAbs, Int.cast_abs, sq_abs])
    have hsub : w.image Int.natAbs ⊆ Finset.Ioo K N := by
      intro n hn
      simp only [Finset.mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact Finset.mem_Ioo.mpr ⟨h1 m hm, h2 m hm⟩
    rw [heq]
    calc ∑ n ∈ w.image Int.natAbs, ((n : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.Ioo K N, ((n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / ((K : ℝ) + 1) := sum_Ioo_inv_sq_le K N
  rw [← Finset.sum_filter_add_sum_filter_not v (fun m => 0 < m)]
  have hpos := key (v.filter (fun m => 0 < m))
    (fun m hm => hv m (Finset.mem_filter.mp hm).1)
    (fun m hm => hltN m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega)
  have hneg := key (v.filter (fun m => ¬ 0 < m))
    (fun m hm => hv m (Finset.mem_filter.mp hm).1)
    (fun m hm => hltN m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hx'' := hv x (Finset.mem_filter.mp hx).1
      have hy'' := hv y (Finset.mem_filter.mp hy).1
      omega)
  have hsplit : (2 : ℝ) / ((K : ℝ) + 1) + 2 / ((K : ℝ) + 1) = 4 / ((K : ℝ) + 1) := by ring
  linarith

/-- Every finite partial sum of `‖a_m‖` over `ℤ`, at the raw constant the split produces. -/
private lemma sum_norm_majorantCoeff_finset_le_raw {K : ℕ} (hK : 2 ≤ K) (u : Finset ℤ) :
    ∑ m ∈ u, ‖majorantCoeff K m‖ ≤ 5 * (1 + Real.log K) + 4 / Real.pi ^ 2 := by
  classical
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hlog : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not u (fun m => m.natAbs ≤ K)]
  -- inner block `|m| ≤ K`: at most `2K+1` terms, each at the `(log K)/K` arm
  have h1 : ∑ m ∈ u.filter (fun m => m.natAbs ≤ K), ‖majorantCoeff K m‖
      ≤ (2 * (K : ℝ) + 1) * (2 * (1 + Real.log K) / K) := by
    have hsub : u.filter (fun m => m.natAbs ≤ K) ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro m hm
      have := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr (by omega)
    have hcard : ((u.filter (fun m => m.natAbs ≤ K)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
      have hc := Finset.card_le_card hsub
      have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
        rw [Int.card_Icc]; omega
      rw [hIcc] at hc
      have : ((u.filter (fun m => m.natAbs ≤ K)).card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      push_cast at this
      linarith
    calc ∑ m ∈ u.filter (fun m => m.natAbs ≤ K), ‖majorantCoeff K m‖
        ≤ ∑ _m ∈ u.filter (fun m => m.natAbs ≤ K), (2 * (1 + Real.log K) / K) :=
          Finset.sum_le_sum (fun m _ => norm_majorantCoeff_le hK m)
      _ = ((u.filter (fun m => m.natAbs ≤ K)).card : ℝ) * (2 * (1 + Real.log K) / K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (K : ℝ) + 1) * (2 * (1 + Real.log K) / K) := by
          apply mul_le_mul_of_nonneg_right hcard
          positivity
  -- outer block `|m| > K`: the `K/m²` arm against the `1/m²` tail
  have h2 : ∑ m ∈ u.filter (fun m => ¬ (m.natAbs ≤ K)), ‖majorantCoeff K m‖
      ≤ 4 / Real.pi ^ 2 := by
    have hgt : ∀ m ∈ u.filter (fun m => ¬ (m.natAbs ≤ K)), K < m.natAbs := by
      intro m hm
      have := (Finset.mem_filter.mp hm).2
      omega
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    calc ∑ m ∈ u.filter (fun m => ¬ (m.natAbs ≤ K)), ‖majorantCoeff K m‖
        ≤ ∑ m ∈ u.filter (fun m => ¬ (m.natAbs ≤ K)),
            (K : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun m hm => norm_majorantCoeff_le_sq hK ?_)
          have := hgt m hm
          omega
      _ = ((K : ℝ) / Real.pi ^ 2) *
            ∑ m ∈ u.filter (fun m => ¬ (m.natAbs ≤ K)), ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => by field_simp)
      _ ≤ ((K : ℝ) / Real.pi ^ 2) * (4 / ((K : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_sq_of_natAbs_gt _ hgt)
          positivity
      _ ≤ 4 / Real.pi ^ 2 := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [sq_nonneg Real.pi]
  -- The close.  `(2K+1)·2/K = 4 + 2/K ≤ 5` is an **equality** at `K = 2`, which is exactly why
  -- the round constant `5(1 + log K)` is not provable on this route: the tail's `4/π²` has
  -- nowhere to go.  (The *theorem* at `5` is true — the truth is `≤ 1.26` — so `5` is a
  -- route-break, not a false statement.  Recorded to keep the two apart.)
  have hp1 : (2 * (K : ℝ) + 1) * (2 * (1 + Real.log K) / K) ≤ 5 * (1 + Real.log K) := by
    have hre : (2 * (K : ℝ) + 1) * (2 * (1 + Real.log K) / K)
        = (4 * (K : ℝ) + 2) * (1 + Real.log K) / K := by ring
    rw [hre, div_le_iff₀ hK0]
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log K)
        (by linarith : (0 : ℝ) ≤ (K : ℝ) - 2)]
  linarith

/-- `4/π² < 0.406`, the numeral both closes below spend. -/
private lemma four_div_pi_sq_lt : (4 : ℝ) / Real.pi ^ 2 < 0.406 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [hpi]

private lemma sum_norm_majorantCoeff_finset_le {K : ℕ} (hK : 2 ≤ K) (u : Finset ℤ) :
    ∑ m ∈ u, ‖majorantCoeff K m‖ ≤ 6 * (1 + Real.log K) := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by linarith)
  have := sum_norm_majorantCoeff_finset_le_raw hK u
  have := four_div_pi_sq_lt
  linarith

private lemma sum_norm_majorantCoeff_finset_le_log {K : ℕ} (hK : 2 ≤ K) (u : Finset ℤ) :
    ∑ m ∈ u, ‖majorantCoeff K m‖ ≤ 13 * Real.log K := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogK : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hKR
  have := sum_norm_majorantCoeff_finset_le_raw hK u
  have := four_div_pi_sq_lt
  linarith

/-- **Summability of the majorant's Fourier coefficients.**  This is what makes the `tsum` rows
below statements about a convergent series rather than vacuous ones: in Lean `∑' m, f m = 0` by
definition when `f` is not summable, so without this the bounds would be true and empty —
`hm : m ≠ 0`'s role in `norm_majorantCoeff_le_sq`, one level up.

It is also exactly the hypothesis `AddCircle.hasSum_fourier_series_of_summable` wants for the
majorant's continuous 1-periodic lift, i.e. the last missing input to **(7.3)**.  (7.3) itself
is deliberately **not** assembled here. -/
theorem summable_norm_majorantCoeff {K : ℕ} (hK : 2 ≤ K) :
    Summable (fun m : ℤ => ‖majorantCoeff K m‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_majorantCoeff_finset_le hK)

/-- **The `L¹` row of (7.4).**  `∑_{m ∈ ℤ} ‖a_m‖ ≤ 6(1 + log K)`, the form that composes with
`norm_majorantCoeff_le`'s own `2(1 + log K)/K`. -/
theorem tsum_norm_majorantCoeff_le {K : ℕ} (hK : 2 ≤ K) :
    ∑' m : ℤ, ‖majorantCoeff K m‖ ≤ 6 * (1 + Real.log K) :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (sum_norm_majorantCoeff_finset_le hK)

/-- The same row in the literal `C log K` shape the source asks for (`C = 13`).

**Not** a consequence of `tsum_norm_majorantCoeff_le`: at `K = 2`,
`6(1 + log 2) = 10.16 > 13 log 2 = 9.01`, so the two rows are incomparable and this one is
taken off the raw finset bound directly.  Chaining them in the obvious order does not typecheck,
and that is the point of recording it. -/
theorem tsum_norm_majorantCoeff_le_log {K : ℕ} (hK : 2 ≤ K) :
    ∑' m : ℤ, ‖majorantCoeff K m‖ ≤ 13 * Real.log K :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (sum_norm_majorantCoeff_finset_le_log hK)


/-- mathlib's Fourier API on `AddCircle T` is gated on `Fact (0 < T)`, and `T = 1` here.
Declared `local` on purpose: no statement exported from this file mentions `AddCircle`, so the
instance does not escape. -/
local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-! ### The bridge — `dist₁ · 0` is the `ℝ/ℤ` norm -/

/-- **`dist₁ θ 0` is the circle norm of `θ`.**  Both sides are `|θ − round θ|`.

This is the whole reason the assembly is short: the corpus's `dist₁ · 0` is defined through
`round`, which is *not* continuous, while mathlib's `‖·‖ : ℝ/ℤ → ℝ` is continuous by construction
— and they are the same function. -/
theorem dist₁_zero_eq_norm_unitAddCircle (θ : ℝ) :
    dist₁ θ 0 = ‖(θ : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  unfold dist₁
  rw [sub_zero]

/-! ### The majorant as a continuous function on `ℝ/ℤ` -/

/-- The (7.3) majorant `Min(1/(K‖θ‖),1)` as a **continuous** function on the circle `ℝ/ℤ`,
written in the closed form of `sawtoothMajorant_eq_inv_max`.  Continuity needs no case split and
no `a.e.` plumbing: `max (K‖x‖) 1 ≥ 1 > 0`, so `Continuous.inv₀` applies everywhere. -/
noncomputable def majorantCircle (K : ℕ) : C(UnitAddCircle, ℂ) where
  toFun x := (((max ((K : ℝ) * ‖x‖) 1)⁻¹ : ℝ) : ℂ)
  continuous_toFun := by
    have hc : Continuous fun x : UnitAddCircle => (max ((K : ℝ) * ‖x‖) 1)⁻¹ := by
      refine Continuous.inv₀ ((continuous_const.mul continuous_norm).max continuous_const)
        (fun x => ?_)
      have h1 : (1 : ℝ) ≤ max ((K : ℝ) * ‖x‖) 1 := le_max_right _ _
      exact ne_of_gt (by linarith)
    exact Complex.continuous_ofReal.comp hc

/-- The circle lift agrees with `sawtoothMajorant` on every real point. -/
theorem majorantCircle_coe {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) :
    majorantCircle K (θ : UnitAddCircle) = (sawtoothMajorant K θ : ℂ) := by
  rw [sawtoothMajorant_eq_inv_max hK, dist₁_zero_eq_norm_unitAddCircle]
  rfl

/-- mathlib's Fourier coefficient of the circle lift **is** `majorantCoeff`.  The two differ only
by the order of the two factors and by the `T = 1` normalisation `(1/T) • ·`. -/
theorem fourierCoeff_majorantCircle {K : ℕ} (hK : 1 ≤ K) (m : ℤ) :
    fourierCoeff (⇑(majorantCircle K)) m = majorantCoeff K m := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, one_div_one, one_smul]
  unfold majorantCoeff
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [majorantCircle_coe hK, fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 1
  unfold Salt.LS.e
  congr 1
  push_cast
  ring

/-- Summability of the Fourier coefficients of the circle lift — the last input to (7.3),
transported from `summable_norm_majorantCoeff`. -/
theorem summable_fourierCoeff_majorantCircle {K : ℕ} (hK : 2 ≤ K) :
    Summable (fourierCoeff (⇑(majorantCircle K))) := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  refine Summable.of_norm ?_
  refine (summable_norm_majorantCoeff hK).congr (fun m => ?_)
  rw [fourierCoeff_majorantCircle hK1]

/-! ### (7.3) -/

/-- **(7.3), the convergent form.**  For `K ≥ 2` and every real `θ`, the two-sided Fourier series
`∑_{m ∈ ℤ} a_m e(mθ)` **converges** to the majorant `Min(1/(K‖θ‖),1)`.

This is the row to quote, not the `∑'` restatement below: a Lean `∑'` of a non-summable family is
`0`, so only a `HasSum` carries the convergence assertion HB's `=` intends. -/
theorem hasSum_majorantCoeff {K : ℕ} (hK : 2 ≤ K) (θ : ℝ) :
    HasSum (fun m : ℤ => majorantCoeff K m * e ((m : ℝ) * θ))
      (sawtoothMajorant K θ : ℂ) := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have h := has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_majorantCircle hK) (θ : UnitAddCircle)
  rw [majorantCircle_coe hK1] at h
  have hfun : (fun m : ℤ => majorantCoeff K m * e ((m : ℝ) * θ))
      = fun m : ℤ => fourierCoeff (⇑(majorantCircle K)) m • fourier m (θ : UnitAddCircle) := by
    funext m
    rw [fourierCoeff_majorantCircle hK1, smul_eq_mul, fourier_coe_apply]
    congr 1
    unfold Salt.LS.e
    congr 1
    push_cast
    ring
  rw [hfun]
  exact h

/-- **(7.3), in the source's literal shape** (`hb1983-notes.md:815`):
`Min(1/(K‖θ‖),1) = Σ_{m=−∞}^{∞} a_m e(mθ)` for `K ≥ 2`.

`K ≥ 2` is HB's own hypothesis and is what forces the final choice `K = 2 + k^{1/4}` in Lemma 10
(`n7-prep-dossier-0806.md:55`); it enters here only through `summable_norm_majorantCoeff`. -/
theorem sawtoothMajorant_fourier_expansion {K : ℕ} (hK : 2 ≤ K) (θ : ℝ) :
    (sawtoothMajorant K θ : ℂ) = ∑' m : ℤ, majorantCoeff K m * e ((m : ℝ) * θ) :=
  (hasSum_majorantCoeff hK θ).tsum_eq.symm

/-- The expansion's terms are summable — the non-vacuity certificate a consumer can quote directly
without re-deriving it from `hasSum_majorantCoeff`. -/
theorem summable_majorantCoeff_mul_e {K : ℕ} (hK : 2 ≤ K) (θ : ℝ) :
    Summable (fun m : ℤ => majorantCoeff K m * e ((m : ℝ) * θ)) :=
  (hasSum_majorantCoeff hK θ).summable

end Salt.Weil


namespace NT0378

open Salt.LS Salt.Weil

noncomputable def sumZ (I : Finset ℕ) (f : ℕ → ℝ) (m : ℤ) : ℂ :=
  ∑ n ∈ I, e ((m : ℝ) * f n)

theorem norm_sumZ_le_card (I : Finset ℕ) (f : ℕ → ℝ) (m : ℤ) :
    ‖sumZ I f m‖ ≤ (I.card : ℝ) := by
  unfold sumZ
  calc
    ‖∑ n ∈ I, e ((m : ℝ) * f n)‖ ≤
        ∑ n ∈ I, ‖e ((m : ℝ) * f n)‖ := norm_sum_le _ _
    _ = I.card := by simp

private theorem majorant_nonneg (K : ℕ) (hK : 1 ≤ K) (θ : ℝ) :
    0 ≤ sawtoothMajorant K θ := by
  rw [sawtoothMajorant_eq_inv_max hK]
  have h : (0 : ℝ) < max ((K : ℝ) * dist₁ θ 0) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

private theorem majorant_bracket (I : Finset ℕ) (f : ℕ → ℝ) {K : ℕ}
    (hK : 2 ≤ K) :
    ∑ n ∈ I, sawtoothMajorant K (f n) ≤
      ∑' m : ℤ, ‖majorantCoeff K m‖ * ‖sumZ I f m‖ := by
  have hsummable : Summable
      (fun m : ℤ => ‖majorantCoeff K m‖ * ‖sumZ I f m‖) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((summable_norm_majorantCoeff hK).mul_right (I.card : ℝ))
    exact mul_le_mul_of_nonneg_left (norm_sumZ_le_card I f m) (norm_nonneg _)
  have hHS : HasSum
      (fun m : ℤ => majorantCoeff K m * sumZ I f m)
      (((∑ n ∈ I, sawtoothMajorant K (f n) : ℝ)) : ℂ) := by
    have h := hasSum_sum (s := I)
      (f := fun (n : ℕ) (m : ℤ) => majorantCoeff K m * e ((m : ℝ) * f n))
      (a := fun n : ℕ => ((sawtoothMajorant K (f n) : ℝ) : ℂ))
      (fun n _ => hasSum_majorantCoeff hK (f n))
    have hfun : (fun m : ℤ => ∑ n ∈ I, majorantCoeff K m * e ((m : ℝ) * f n))
        = fun m : ℤ => majorantCoeff K m * sumZ I f m := by
      funext m
      rw [sumZ, Finset.mul_sum]
    rw [hfun] at h
    have hc : ((∑ n ∈ I, sawtoothMajorant K (f n) : ℝ) : ℂ)
        = ∑ n ∈ I, ((sawtoothMajorant K (f n) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]
    exact h
  have hnn : (0 : ℝ) ≤ ∑ n ∈ I, sawtoothMajorant K (f n) :=
    Finset.sum_nonneg (fun n _ => majorant_nonneg K (le_trans (by norm_num) hK) (f n))
  calc
    ∑ n ∈ I, sawtoothMajorant K (f n) =
        ‖(((∑ n ∈ I, sawtoothMajorant K (f n) : ℝ)) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ‖∑' m : ℤ, majorantCoeff K m * sumZ I f m‖ := by rw [hHS.tsum_eq]
    _ ≤ ∑' m : ℤ, ‖majorantCoeff K m * sumZ I f m‖ := by
          refine norm_tsum_le_tsum_norm ?_
          simpa only [norm_mul] using hsummable
    _ = ∑' m : ℤ, ‖majorantCoeff K m‖ * ‖sumZ I f m‖ := by
          simp only [norm_mul]

private theorem fourier_norm (I : Finset ℕ) (f : ℕ → ℝ) (K : ℕ) :
    ‖∑ n ∈ I, sawtoothFourier K (f n)‖ ≤
      ∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        ‖sumZ I f m‖ / (2 * Real.pi * |(m : ℝ)|) := by
  set E := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hd : ∀ m : ℤ,
      ‖(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))‖ =
        2 * Real.pi * |(m : ℝ)| := by
    intro m
    simp [Complex.norm_I, abs_of_nonneg Real.pi_nonneg]
  have hstep : ∑ n ∈ I, sawtoothFourier K (f n) =
      ∑ m ∈ E, (-(sumZ I f m /
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)))) := by
    simp only [sawtoothFourier, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [sumZ, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hstep]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum (fun m _ => ?_)
  rw [norm_neg, norm_div, hd m]

theorem sawtooth_sum_bound (I : Finset ℕ) (f : ℕ → ℝ) {K : ℕ}
    (hK : 2 ≤ K) :
    |∑ n ∈ I, sawtooth (f n)| ≤
      (∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        ‖sumZ I f m‖ / (2 * Real.pi * |(m : ℝ)|)) +
      (5 / 2) * ∑' m : ℤ, ‖majorantCoeff K m‖ * ‖sumZ I f m‖ := by
  have hcast : (((∑ n ∈ I, sawtooth (f n) : ℝ)) : ℂ) =
      (∑ n ∈ I, sawtoothFourier K (f n)) +
        (∑ n ∈ I, sawtoothRem K (f n)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => sawtooth_fourier_expansion K (f n))
  have h1 : |∑ n ∈ I, sawtooth (f n)| ≤
      ‖∑ n ∈ I, sawtoothFourier K (f n)‖ +
        ‖∑ n ∈ I, sawtoothRem K (f n)‖ := by
    have hn : |∑ n ∈ I, sawtooth (f n)| =
        ‖(((∑ n ∈ I, sawtooth (f n) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn, hcast]
    exact norm_add_le _ _
  have hF := fourier_norm I f K
  have hR : ‖∑ n ∈ I, sawtoothRem K (f n)‖ ≤
      (5 / 2) * ∑' m : ℤ,
        ‖majorantCoeff K m‖ * ‖sumZ I f m‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∑ n ∈ I, ‖sawtoothRem K (f n)‖ ≤
        (5 / 2) * ∑ n ∈ I, sawtoothMajorant K (f n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum
        (fun n _ => norm_sawtoothRem_le (le_trans (by norm_num) hK) (f n))
    refine le_trans hstep ?_
    exact mul_le_mul_of_nonneg_left (majorant_bracket I f hK) (by norm_num)
  linarith

#print axioms sawtooth_sum_bound

end NT0378


namespace NT0378

theorem sum_inv_sqrt_le (K : ℕ) :
    (∑ n ∈ Finset.range K, 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0 : ℝ) ≤ k := by positivity
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have ha : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk
    have hb : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (le_of_lt hk1)
    have hbd : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hk1
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    have hab : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hdiff : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hp : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        nlinarith [ha, hb, hcast]
      have hs : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hprod : 1 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hab)
          (sub_nonneg.mpr hs)]
      exact (div_le_iff₀ hbd).2 (by nlinarith)
    nlinarith

private theorem inv_pow_three_half_le_diff (n : ℕ) (hn : 1 ≤ n) :
    1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      2 * (1 / Real.sqrt (n : ℝ) -
        1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hb : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hn1R
  have hab : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have hb2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hn1R.le
  have hcore : Real.sqrt (n : ℝ) *
      (Real.sqrt (n : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      2 * ((n + 1 : ℕ) : ℝ) := by
    nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)),
      mul_nonneg (sub_nonneg.mpr hab) ha.le]
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  have ha2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hgap : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
      (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
    nlinarith [ha2, hb2, hcast]
  field_simp
  nlinarith [hcore, mul_nonneg (sub_nonneg.mpr hab) ha.le]

theorem sum_inv_pow_three_half_le (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    (∑ n ∈ Finset.Ioc K M,
      1 / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      2 / Real.sqrt (K : ℝ) - 2 / Real.sqrt (M : ℝ) := by
  induction M, hKM using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    rw [Finset.sum_Ioc_succ_top hKM]
    have hstep := inv_pow_three_half_le_diff M (le_trans hK hKM)
    have hcast : (((M + 1 : ℕ) : ℝ)) = (M : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hstep ⊢
    simp only [div_eq_mul_inv] at ih hstep ⊢
    linarith

#print axioms sum_inv_sqrt_le
#print axioms sum_inv_pow_three_half_le

end NT0378


namespace NT0378

open Salt.Weil

theorem sum_inv_pow_three_half_natAbs_gt {K : ℕ} (hK : 1 ≤ K)
    (v : Finset ℤ) (hv : ∀ m ∈ v, K < m.natAbs) :
    ∑ m ∈ v, 1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ)) ≤
      4 / Real.sqrt (K : ℝ) := by
  classical
  by_cases hvne : v.Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty] at hvne
    subst v
    simp only [Finset.sum_empty]
    positivity
  set M := v.sup (fun m => m.natAbs) + 1 with hM
  have hKM : K ≤ M := by
    obtain ⟨m, hm⟩ := hvne
    have h1 := hv m hm
    have h2 : m.natAbs ≤ v.sup (fun z : ℤ => z.natAbs) :=
      Finset.le_sup (f := fun z : ℤ => z.natAbs) hm
    simp only [hM]
    omega
  have hltM : ∀ m ∈ v, m.natAbs < M := by
    intro m hm
    have hle : m.natAbs ≤ v.sup (fun z : ℤ => z.natAbs) :=
      Finset.le_sup (f := fun z : ℤ => z.natAbs) hm
    simp only [hM]
    omega
  have key : ∀ w : Finset ℤ, (∀ m ∈ w, K < m.natAbs) →
      (∀ m ∈ w, m.natAbs < M) →
      (∀ x ∈ w, ∀ y ∈ w, x.natAbs = y.natAbs → x = y) →
      ∑ m ∈ w, 1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ)) ≤
        2 / Real.sqrt (K : ℝ) := by
    intro w h1 h2 hinj
    have heq : ∑ m ∈ w, 1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ)) =
        ∑ n ∈ w.image Int.natAbs, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [Finset.sum_image hinj]
    have hsub : w.image Int.natAbs ⊆ Finset.Ioc K M := by
      intro n hn
      simp only [Finset.mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact Finset.mem_Ioc.mpr ⟨h1 m hm, (h2 m hm).le⟩
    rw [heq]
    calc
      ∑ n ∈ w.image Int.natAbs, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          ∑ n ∈ Finset.Ioc K M, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / Real.sqrt (K : ℝ) - 2 / Real.sqrt (M : ℝ) :=
        sum_inv_pow_three_half_le K M hK hKM
      _ ≤ 2 / Real.sqrt (K : ℝ) := by
        have : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
        linarith
  rw [← Finset.sum_filter_add_sum_filter_not v (fun m => 0 < m)]
  have hp := key (v.filter (fun m => 0 < m))
    (fun m hm => hv m (Finset.mem_filter.mp hm).1)
    (fun m hm => hltM m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega)
  have hn := key (v.filter (fun m => ¬ 0 < m))
    (fun m hm => hv m (Finset.mem_filter.mp hm).1)
    (fun m hm => hltM m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hx'' := hv x (Finset.mem_filter.mp hx).1
      have hy'' := hv y (Finset.mem_filter.mp hy).1
      omega)
  simp only [div_eq_mul_inv] at hp hn ⊢
  linarith

theorem majorant_weighted_finset_le {K : ℕ} (hK : 2 ≤ K)
    (S : ℤ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS0 : S 0 ≤ B) (hSnonneg : ∀ m, 0 ≤ S m)
    (hS : ∀ m, m ≠ 0 → S m ≤ A * Real.sqrt (m.natAbs : ℝ))
    (u : Finset ℤ) :
    ∑ m ∈ u, ‖majorantCoeff K m‖ * S m ≤
      10 * A * Real.sqrt (K : ℝ) * (1 + Real.log K) +
        2 * B * (1 + Real.log K) / K := by
  classical
  have hK1 : 1 ≤ K := le_trans (by omega) hK
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by positivity
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not u (fun m => m.natAbs ≤ K)]
  have hinner : ∑ m ∈ u.filter (fun m => m.natAbs ≤ K),
      ‖majorantCoeff K m‖ * S m ≤
      (2 * (1 + Real.log K) / K) *
        (B + (2 * (K : ℝ) + 1) * (A * Real.sqrt (K : ℝ))) := by
    calc
      ∑ m ∈ u.filter (fun m => m.natAbs ≤ K), ‖majorantCoeff K m‖ * S m ≤
          ∑ m ∈ u.filter (fun m => m.natAbs ≤ K),
            (2 * (1 + Real.log K) / K) * S m := by
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_right (norm_majorantCoeff_le hK m) (hSnonneg m)
      _ = (2 * (1 + Real.log K) / K) *
          ∑ m ∈ u.filter (fun m => m.natAbs ≤ K), S m := by rw [Finset.mul_sum]
      _ ≤ (2 * (1 + Real.log K) / K) *
          (B + (2 * (K : ℝ) + 1) * (A * Real.sqrt (K : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : u.filter (fun m => m.natAbs ≤ K) ⊆
            Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          intro m hm
          exact Finset.mem_Icc.mpr (by
            have := (Finset.mem_filter.mp hm).2
            omega)
        have hc := Finset.card_le_card hsub
        have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
          rw [Int.card_Icc]
          omega
        rw [hIcc] at hc
        have hcard : ((u.filter (fun m => m.natAbs ≤ K)).card : ℝ) ≤
            2 * (K : ℝ) + 1 := by
          have hc' : ((u.filter (fun m => m.natAbs ≤ K)).card : ℝ) ≤
              ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          push_cast at hc'
          linarith
        set w := u.filter (fun m => m.natAbs ≤ K)
        rw [← Finset.sum_filter_add_sum_filter_not w (fun m => m = 0)]
        have hz : ∑ m ∈ w.filter (fun m => m = 0), S m ≤ B := by
          have hsub0 : w.filter (fun m => m = 0) ⊆ {0} := by
            intro m hm
            simp only [Finset.mem_filter] at hm
            simpa [hm.2]
          calc
            ∑ m ∈ w.filter (fun m => m = 0), S m ≤ ∑ _m ∈ w.filter (fun m => m = 0), B := by
              apply Finset.sum_le_sum
              intro m hm
              have : m = 0 := (Finset.mem_filter.mp hm).2
              simpa [this] using hS0
            _ = ((w.filter (fun m => m = 0)).card : ℝ) * B := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ B := by
              have hc0 := Finset.card_le_card hsub0
              simp only [Finset.card_singleton] at hc0
              have hc0' : ((w.filter (fun m => m = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc0
              nlinarith
        have hnz : ∑ m ∈ w.filter (fun m => ¬ m = 0), S m ≤
            ((w.filter (fun m => ¬ m = 0)).card : ℝ) *
              (A * Real.sqrt (K : ℝ)) := by
          calc
            ∑ m ∈ w.filter (fun m => ¬ m = 0), S m ≤
                ∑ _m ∈ w.filter (fun m => ¬ m = 0), A * Real.sqrt (K : ℝ) := by
              apply Finset.sum_le_sum
              intro m hm
              have hm0 := (Finset.mem_filter.mp hm).2
              have hmw := (Finset.mem_filter.mp hm).1
              have hmK := (Finset.mem_filter.mp hmw).2
              have hsqrt : Real.sqrt (m.natAbs : ℝ) ≤ Real.sqrt (K : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast hmK)
              exact (hS m hm0).trans (mul_le_mul_of_nonneg_left hsqrt hA)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard' : ((w.filter (fun m => ¬ m = 0)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
          have hc' : (w.filter (fun m => ¬ m = 0)).card ≤ w.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hw : w = u.filter (fun m => m.natAbs ≤ K) := rfl
          rw [hw] at hc'
          exact le_trans (by exact_mod_cast hc') hcard
        have hmul : ((w.filter (fun m => ¬ m = 0)).card : ℝ) *
              (A * Real.sqrt (K : ℝ)) ≤
            (2 * (K : ℝ) + 1) * (A * Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard'
            (mul_nonneg hA (Real.sqrt_nonneg (K : ℝ)))
        linarith
  have houter : ∑ m ∈ u.filter (fun m => ¬ m.natAbs ≤ K),
      ‖majorantCoeff K m‖ * S m ≤ 4 * A * Real.sqrt (K : ℝ) := by
    have hgt : ∀ m ∈ u.filter (fun m => ¬ m.natAbs ≤ K), K < m.natAbs := by
      intro m hm
      have := (Finset.mem_filter.mp hm).2
      omega
    calc
      ∑ m ∈ u.filter (fun m => ¬ m.natAbs ≤ K), ‖majorantCoeff K m‖ * S m ≤
          ∑ m ∈ u.filter (fun m => ¬ m.natAbs ≤ K),
            A * (K : ℝ) * (1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ))) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm0 : m ≠ 0 := by
          have ht := hgt m hm
          exact Int.natAbs_ne_zero.mp (by omega)
        have hmabs : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm0
        have hsqrt : 0 < Real.sqrt (m.natAbs : ℝ) := Real.sqrt_pos.2 hmabs
        have hs := hS m hm0
        have hc := norm_majorantCoeff_le_sq hK hm0
        have hcast : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
          rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [hcast] at hc
        have hsq : Real.sqrt (m.natAbs : ℝ) ^ 2 = (m.natAbs : ℝ) :=
          Real.sq_sqrt hmabs.le
        have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hc' : ‖majorantCoeff K m‖ ≤
            (K : ℝ) / ((m.natAbs : ℝ) ^ 2) := by
          refine hc.trans ?_
          have hnum : (0 : ℝ) ≤ K := by positivity
          have hden : 0 < (m.natAbs : ℝ) ^ 2 := sq_pos_of_pos hmabs
          calc
            (K : ℝ) / (Real.pi ^ 2 * (m.natAbs : ℝ) ^ 2) ≤
                (K : ℝ) / (1 * (m.natAbs : ℝ) ^ 2) := by
              exact div_le_div_of_nonneg_left hnum (by positivity)
                (mul_le_mul_of_nonneg_right hpi hden.le)
            _ = (K : ℝ) / ((m.natAbs : ℝ) ^ 2) := by ring
        calc
          ‖majorantCoeff K m‖ * S m ≤
              ((K : ℝ) / ((m.natAbs : ℝ) ^ 2)) *
                (A * Real.sqrt (m.natAbs : ℝ)) :=
            mul_le_mul hc' hs (hSnonneg m) (by positivity)
          _ ≤ A * (K : ℝ) *
              (1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ))) := by
            rw [div_eq_mul_inv]
            field_simp
            nlinarith [mul_nonneg hA hmabs.le]
      _ = A * (K : ℝ) * ∑ m ∈ u.filter (fun m => ¬ m.natAbs ≤ K),
            1 / ((m.natAbs : ℝ) * Real.sqrt (m.natAbs : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ A * (K : ℝ) * (4 / Real.sqrt (K : ℝ)) := by
          apply mul_le_mul_of_nonneg_left
            (sum_inv_pow_three_half_natAbs_gt hK1 _ hgt)
          positivity
      _ = 4 * A * Real.sqrt (K : ℝ) := by
          have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hK0
          have hsq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt hK0.le
          field_simp
          nlinarith
  have hsqrtK : 1 ≤ Real.sqrt (K : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hclose :
      (2 * (1 + Real.log K) / K) *
          (B + (2 * (K : ℝ) + 1) * (A * Real.sqrt (K : ℝ))) +
          4 * A * Real.sqrt (K : ℝ) ≤
        10 * A * Real.sqrt (K : ℝ) * (1 + Real.log K) +
          2 * B * (1 + Real.log K) / K := by
    have hAK : 0 ≤ A * Real.sqrt (K : ℝ) := mul_nonneg hA (Real.sqrt_nonneg _)
    have hlog1 : 1 ≤ 1 + Real.log K := by linarith
    field_simp
    nlinarith [mul_nonneg hAK hlog, mul_nonneg hAK (sub_nonneg.mpr hKR),
      mul_nonneg hAK (sub_nonneg.mpr hsqrtK)]
  linarith

theorem majorant_weighted_tsum_le {K : ℕ} (hK : 2 ≤ K)
    (S : ℤ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS0 : S 0 ≤ B) (hSnonneg : ∀ m, 0 ≤ S m)
    (hS : ∀ m, m ≠ 0 → S m ≤ A * Real.sqrt (m.natAbs : ℝ)) :
    ∑' m : ℤ, ‖majorantCoeff K m‖ * S m ≤
      10 * A * Real.sqrt (K : ℝ) * (1 + Real.log K) +
        2 * B * (1 + Real.log K) / K := by
  exact Real.tsum_le_of_sum_le (fun m => mul_nonneg (norm_nonneg _) (hSnonneg m))
    (majorant_weighted_finset_le hK S A B hA hB hS0 hSnonneg hS)

theorem sum_inv_sqrt_natAbs_le (K : ℕ) (v : Finset ℤ)
    (hv0 : ∀ m ∈ v, m ≠ 0) (hvK : ∀ m ∈ v, m.natAbs ≤ K) :
    ∑ m ∈ v, 1 / Real.sqrt (m.natAbs : ℝ) ≤ 4 * Real.sqrt (K : ℝ) := by
  classical
  have key : ∀ w : Finset ℤ,
      (∀ m ∈ w, m ≠ 0) → (∀ m ∈ w, m.natAbs ≤ K) →
      (∀ x ∈ w, ∀ y ∈ w, x.natAbs = y.natAbs → x = y) →
      ∑ m ∈ w, 1 / Real.sqrt (m.natAbs : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    intro w hw0 hwK hinj
    have heq : ∑ m ∈ w, 1 / Real.sqrt (m.natAbs : ℝ) =
        ∑ n ∈ w.image Int.natAbs, 1 / Real.sqrt (n : ℝ) := by
      rw [Finset.sum_image hinj]
    have hsub : w.image Int.natAbs ⊆ Finset.Icc 1 K := by
      intro n hn
      simp only [Finset.mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hw0 m hm), hwK m hm⟩
    rw [heq]
    calc
      ∑ n ∈ w.image Int.natAbs, 1 / Real.sqrt (n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 K, 1 / Real.sqrt (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Finset.range K, 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hset : Finset.Icc 1 K = (Finset.range K).image (fun n => n + 1) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hn
            exact ⟨n - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩
            omega
        rw [hset, Finset.sum_image (fun a _ b _ h => by omega)]
      _ ≤ 2 * Real.sqrt (K : ℝ) := sum_inv_sqrt_le K
  rw [← Finset.sum_filter_add_sum_filter_not v (fun m => 0 < m)]
  have hp := key (v.filter (fun m => 0 < m))
    (fun m hm => hv0 m (Finset.mem_filter.mp hm).1)
    (fun m hm => hvK m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega)
  have hn := key (v.filter (fun m => ¬ 0 < m))
    (fun m hm => hv0 m (Finset.mem_filter.mp hm).1)
    (fun m hm => hvK m (Finset.mem_filter.mp hm).1)
    (fun x hx y hy h => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hx'' := hv0 x (Finset.mem_filter.mp hx).1
      have hy'' := hv0 y (Finset.mem_filter.mp hy).1
      omega)
  linarith

theorem fourier_head_weighted_le (K : ℕ) (S : ℤ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hSnonneg : ∀ m, 0 ≤ S m)
    (hS : ∀ m, m ≠ 0 → S m ≤ A * Real.sqrt (m.natAbs : ℝ)) :
    ∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        S m / (2 * Real.pi * |(m : ℝ)|) ≤ 4 * A * Real.sqrt (K : ℝ) := by
  classical
  set v := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hv0 : ∀ m ∈ v, m ≠ 0 := by
    intro m hm
    exact (Finset.mem_erase.mp hm).1
  have hvK : ∀ m ∈ v, m.natAbs ≤ K := by
    intro m hm
    have hi := (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2)
    omega
  calc
    ∑ m ∈ v, S m / (2 * Real.pi * |(m : ℝ)|) ≤
        ∑ m ∈ v, A * (1 / Real.sqrt (m.natAbs : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm0 := hv0 m hm
      have hmabs : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm0
      have hsqrt : 0 < Real.sqrt (m.natAbs : ℝ) := Real.sqrt_pos.2 hmabs
      have hsq : Real.sqrt (m.natAbs : ℝ) ^ 2 = (m.natAbs : ℝ) :=
        Real.sq_sqrt hmabs.le
      have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [habs]
      have hden : 0 < 2 * Real.pi * (m.natAbs : ℝ) := by positivity
      rw [div_le_iff₀ hden]
      have hs := hS m hm0
      have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      field_simp
      nlinarith [mul_nonneg hA hmabs.le, mul_nonneg hA (sub_nonneg.mpr hpi)]
    _ = A * ∑ m ∈ v, 1 / Real.sqrt (m.natAbs : ℝ) := by rw [Finset.mul_sum]
    _ ≤ A * (4 * Real.sqrt (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_sqrt_natAbs_le K v hv0 hvK) hA
    _ = 4 * A * Real.sqrt (K : ℝ) := by ring

#print axioms sum_inv_pow_three_half_natAbs_gt
#print axioms majorant_weighted_tsum_le

end NT0378


namespace NT0378

open Salt.LS

private theorem e_eq_eK (t : ℝ) :
    e t = Salt.ExpSum.eK t := by
  unfold e Salt.ExpSum.eK
  congr 1
  push_cast
  ring

private theorem sumZ_neg (I : Finset ℕ) (f : ℕ → ℝ) (m : ℤ) :
    sumZ I f (-m) = star (sumZ I f m) := by
  rw [sumZ, sumZ, star_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← starRingEnd_apply, Salt.LS.conj_e]
  congr 1
  push_cast
  ring

theorem norm_sumZ_eq_natAbs (I : Finset ℕ) (f : ℕ → ℝ) (m : ℤ) :
    ‖sumZ I f m‖ = ‖sumZ I f (m.natAbs : ℤ)‖ := by
  rcases Int.eq_nat_or_neg m with ⟨k, hk | hk⟩
  · subst m
    simp
  · subst m
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [sumZ_neg, norm_star]

theorem arc_sumZ_bound (x : ℝ) (m b : ℕ)
    (hx : 0 < x) (hm : 0 < m)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (x / 2)) :
    ‖sumZ (Finset.Ioc 0 b)
      (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) (m : ℤ)‖ ≤
      8 * (8 * (b : ℝ) * Real.sqrt ((m : ℝ) / Real.sqrt x) +
        1 / Real.sqrt ((m : ℝ) / Real.sqrt x)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h := arc_exp_sum_bound x (m : ℝ) 0 b hx hmR (Nat.zero_le _) hb
  rw [show sumZ (Finset.Ioc 0 b)
      (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) (m : ℤ) =
      star (∑ n ∈ Finset.Ioc 0 b,
        Salt.ExpSum.eK (-(m : ℝ) * Real.sqrt (x - (n : ℝ) ^ 2))) by
    rw [sumZ, star_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [← e_eq_eK]
    rw [← starRingEnd_apply, Salt.LS.conj_e]
    congr 1
    push_cast
    ring]
  rw [norm_star]
  simpa using h

theorem arc_sumZ_bound_simple (x : ℝ) (m b : ℕ)
    (hx : 0 < x) (hm : 0 < m)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (x / 2)) :
    ‖sumZ (Finset.Ioc 0 b)
      (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) (m : ℤ)‖ ≤
      72 * Real.sqrt (Real.sqrt x) * Real.sqrt (m : ℝ) := by
  have h := arc_sumZ_bound x m b hx hm hb
  have hR : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hq : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 hR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hm
  have hbR : (b : ℝ) ≤ Real.sqrt x := by
    have hsr : Real.sqrt (x / 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by linarith)
    have : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hq2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt hR.le
  have hsm : 0 < Real.sqrt ((m : ℝ) / Real.sqrt x) :=
    Real.sqrt_pos.2 (div_pos hmR hR)
  have hsm2 : Real.sqrt ((m : ℝ) / Real.sqrt x) *
      Real.sqrt (Real.sqrt x) = Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (div_nonneg hmR.le hR.le)]
    congr 1
    field_simp
  have hroot : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  have hbq : (b : ℝ) * Real.sqrt ((m : ℝ) / Real.sqrt x) ≤
      Real.sqrt (Real.sqrt x) * Real.sqrt (m : ℝ) := by
    have hnon : 0 ≤ Real.sqrt ((m : ℝ) / Real.sqrt x) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hbR) hnon, hsm2, hq2]
  have hinv : 1 / Real.sqrt ((m : ℝ) / Real.sqrt x) ≤
      Real.sqrt (Real.sqrt x) * Real.sqrt (m : ℝ) := by
    rw [div_le_iff₀ hsm]
    nlinarith [hsm2, hs]
  linarith

theorem arc_sumZ_bound_int (x : ℝ) (m : ℤ) (b : ℕ)
    (hx : 0 < x) (hm : m ≠ 0)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (x / 2)) :
    ‖sumZ (Finset.Ioc 0 b)
      (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) m‖ ≤
      72 * Real.sqrt (Real.sqrt x) * Real.sqrt (m.natAbs : ℝ) := by
  rw [norm_sumZ_eq_natAbs]
  exact arc_sumZ_bound_simple x m.natAbs b hx (Int.natAbs_pos.mpr hm) hb

theorem arc_sawtooth_bound (x : ℝ) (b K : ℕ)
    (hx : 0 < x) (hK : 2 ≤ K)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (x / 2)) :
    |∑ n ∈ Finset.Ioc 0 b, Salt.Weil.sawtooth
      (Real.sqrt (x - (n : ℝ) ^ 2))| ≤
      288 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) +
      (5 / 2) *
        (720 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
            (1 + Real.log K) +
          2 * (b : ℝ) * (1 + Real.log K) / K) := by
  let I := Finset.Ioc 0 b
  let f : ℕ → ℝ := fun n => Real.sqrt (x - (n : ℝ) ^ 2)
  let S : ℤ → ℝ := fun m => ‖sumZ I f m‖
  have hSnonneg : ∀ m, 0 ≤ S m := fun m => norm_nonneg _
  have hS0 : S 0 ≤ (b : ℝ) := by
    refine (norm_sumZ_le_card I f 0).trans ?_
    simp [I]
  have hS : ∀ m, m ≠ 0 → S m ≤
      (72 * Real.sqrt (Real.sqrt x)) * Real.sqrt (m.natAbs : ℝ) := by
    intro m hm
    simpa [S, I, f, mul_assoc] using arc_sumZ_bound_int x m b hx hm hb
  have hhead := fourier_head_weighted_le K S
    (72 * Real.sqrt (Real.sqrt x)) (by positivity) hSnonneg hS
  have hmaj := majorant_weighted_tsum_le hK S
    (72 * Real.sqrt (Real.sqrt x)) (b : ℝ) (by positivity) (by positivity)
    hS0 hSnonneg hS
  have hall := sawtooth_sum_bound I f hK
  dsimp only [S] at hhead hmaj
  dsimp only [I, f] at hhead hmaj hall
  have hhead' :
      ∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
          ‖sumZ (Finset.Ioc 0 b) (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) m‖ /
            (2 * Real.pi * |(m : ℝ)|) ≤
        288 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) := by
    nlinarith
  have hmaj' :
      ∑' m : ℤ, ‖Salt.Weil.majorantCoeff K m‖ *
          ‖sumZ (Finset.Ioc 0 b) (fun n => Real.sqrt (x - (n : ℝ) ^ 2)) m‖ ≤
        720 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
            (1 + Real.log K) +
          2 * (b : ℝ) * (1 + Real.log K) / K := by
    nlinarith
  nlinarith

#print axioms arc_sumZ_bound

end NT0378


namespace NT0378

theorem full_arc_sawtooth_bound (x : ℝ) (n K : ℕ)
    (hx : 0 < x) (hK : 2 ≤ K)
    (hn : (n : ℝ) ≤ Real.sqrt (x / 2)) :
    |∑ u ∈ Finset.Icc 1 n, Salt.Weil.sawtooth
      (Real.sqrt (x - (u : ℝ) ^ 2))| ≤
      1 + 288 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) +
      (5 / 2) *
        (720 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
            (1 + Real.log K) +
          2 * (n : ℝ) * (1 + Real.log K) / K) := by
  by_cases hn0 : n = 0
  · subst n
    simp
    positivity
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hset : Finset.Icc 1 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert]
  swap
  · simp only [Finset.mem_Ioc]
    omega
  have hb : ((((n - 1) + 1 : ℕ) : ℝ)) ≤ Real.sqrt (x / 2) := by
    have heq : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
    rwa [heq]
  have hs := arc_sawtooth_bound x (n - 1) K hx hK hb
  have hterm : |Salt.Weil.sawtooth (Real.sqrt (x - (n : ℝ) ^ 2))| ≤ 1 := by
    unfold Salt.Weil.sawtooth
    have h0 := Int.fract_nonneg (Real.sqrt (x - (n : ℝ) ^ 2))
    have h1 := (Int.fract_lt_one (Real.sqrt (x - (n : ℝ) ^ 2))).le
    rw [abs_le]
    constructor <;> linarith
  have htri := abs_add_le
    (Salt.Weil.sawtooth (Real.sqrt (x - (n : ℝ) ^ 2)))
    (∑ u ∈ Finset.Ioc 0 (n - 1), Salt.Weil.sawtooth
      (Real.sqrt (x - (u : ℝ) ^ 2)))
  have hnle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hcoef : 0 ≤ 2 * (1 + Real.log K) / K := by
    have : 0 ≤ Real.log K := Real.log_nonneg (by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hK)
      exact this)
    positivity
  have hcoef' : 0 ≤ (5 / 2 : ℝ) * (2 * (1 + Real.log K) / K) := by positivity
  have hmono : (5 / 2 : ℝ) *
        (2 * ((n - 1 : ℕ) : ℝ) * (1 + Real.log K) / K) ≤
      (5 / 2 : ℝ) * (2 * (n : ℝ) * (1 + Real.log K) / K) := by
    have := mul_le_mul_of_nonneg_right hnle hcoef'
    convert this using 1 <;> ring
  linarith

#print axioms full_arc_sawtooth_bound

end NT0378


namespace NT0378

theorem scale_floor_bounds (x : ℝ) (hx : 64 ≤ x) :
    let y := x ^ ((1 : ℝ) / 6)
    let K := ⌊y⌋₊
    2 ≤ K ∧ (K : ℝ) ≤ y ∧ y / 2 ≤ K := by
  dsimp only
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
  have hy6 : (x ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy2 : 2 ≤ x ^ ((1 : ℝ) / 6) := by
    by_contra h
    have hlt : x ^ ((1 : ℝ) / 6) < 2 := lt_of_not_ge h
    have hp := pow_lt_pow_left₀ hlt hy0.le (by norm_num : (6 : ℕ) ≠ 0)
    norm_num [hy6] at hp
    linarith
  have hK2 : 2 ≤ ⌊x ^ ((1 : ℝ) / 6)⌋₊ := by
    rw [Nat.le_floor_iff hy0.le]
    exact hy2
  have hKle : (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 6) :=
    Nat.floor_le hy0.le
  have hlow := Nat.sub_one_lt_floor (x ^ ((1 : ℝ) / 6))
  have hhalf : x ^ ((1 : ℝ) / 6) / 2 ≤ (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) := by
    linarith
  exact ⟨hK2, hKle, hhalf⟩

theorem scale_algebra (x : ℝ) (hx : 64 ≤ x) :
    let y := x ^ ((1 : ℝ) / 6)
    let K := ⌊y⌋₊
    Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) ≤ x ^ ((1 : ℝ) / 3) ∧
      Real.sqrt x / (K : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 3) ∧
      1 + Real.log K ≤ 1 + Real.log x := by
  dsimp only
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hK2, hKle, hKlow⟩ := scale_floor_bounds x hx
  have hK0 : (0 : ℝ) < ⌊x ^ ((1 : ℝ) / 6)⌋₊ := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hK2
  have hy0 : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
  have hrootK : Real.sqrt (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) ≤
      Real.sqrt (x ^ ((1 : ℝ) / 6)) := Real.sqrt_le_sqrt hKle
  have hpow : Real.sqrt (Real.sqrt x) * Real.sqrt (x ^ ((1 : ℝ) / 6)) =
      x ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num
  constructor
  · rw [← hpow]
    exact mul_le_mul_of_nonneg_left hrootK (Real.sqrt_nonneg _)
  constructor
  · have hsqrt : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hratio : Real.sqrt x / x ^ ((1 : ℝ) / 6) = x ^ ((1 : ℝ) / 3) := by
      rw [hsqrt, ← Real.rpow_sub hx0]
      norm_num
    rw [div_le_iff₀ hK0]
    have := mul_le_mul_of_nonneg_left hKlow (Real.sqrt_nonneg x)
    calc
      Real.sqrt x ≤ 2 * (Real.sqrt x / x ^ ((1 : ℝ) / 6)) *
          (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) := by
        field_simp
        nlinarith
      _ = 2 * x ^ ((1 : ℝ) / 3) * (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) := by rw [hratio]
  · have hKx : (⌊x ^ ((1 : ℝ) / 6)⌋₊ : ℝ) ≤ x := by
      refine hKle.trans ?_
      exact Real.rpow_le_self_of_one_le hx1 (by norm_num)
    linarith [Real.log_le_log hK0 hKx]

#print axioms scale_floor_bounds

end NT0378


namespace NT0378

theorem full_arc_sawtooth_big_bound (x : ℝ) (n : ℕ)
    (hx : 64 ≤ x) (hn : (n : ℝ) ≤ Real.sqrt (x / 2)) :
    |∑ u ∈ Finset.Icc 1 n, Salt.Weil.sawtooth
      (Real.sqrt (x - (u : ℝ) ^ 2))| ≤
      5000 * x ^ ((1 : ℝ) / 3) * Real.log x := by
  let K := ⌊x ^ ((1 : ℝ) / 6)⌋₊
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨hK, hKle, hKlow⟩ := scale_floor_bounds x hx
  have hs := full_arc_sawtooth_bound x n K (by linarith) hK hn
  obtain ⟨hscale1, hscale2, hlog⟩ := scale_algebra x hx
  have hnroot : (n : ℝ) ≤ Real.sqrt x := by
    refine hn.trans (Real.sqrt_le_sqrt ?_)
    linarith
  have hscale2' : (n : ℝ) / (K : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 3) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hK)
    exact (div_le_div_of_nonneg_right hnroot hKpos.le).trans hscale2
  have hlogx : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := le_trans (by
      have := Real.exp_one_lt_d9
      linarith) hx
    rw [Real.le_log_iff_exp_le (by positivity)]
    simpa using this
  have hp0 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hlogK0 : 0 ≤ 1 + Real.log K := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by omega : 1 ≤ 2) hK
    linarith [Real.log_nonneg hK1]
  have h1 : Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) ≤
      x ^ ((1 : ℝ) / 3) * Real.log x := by
    exact hscale1.trans (le_mul_of_one_le_right hp0 hlogx)
  have h2 : Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
      (1 + Real.log K) ≤ 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
    have := mul_le_mul hscale1 hlog (by positivity) hp0
    nlinarith [mul_nonneg hp0 (le_trans (by norm_num) hlogx)]
  have h3 : (n : ℝ) * (1 + Real.log K) / (K : ℝ) ≤
      4 * x ^ ((1 : ℝ) / 3) * Real.log x := by
    have := mul_le_mul hscale2' hlog (by positivity) (by positivity)
    rw [div_mul_eq_mul_div] at this
    nlinarith [mul_nonneg hp0 (le_trans (by norm_num) hlogx)]
  have htarget : 1 ≤ x ^ ((1 : ℝ) / 3) * Real.log x := by
    have hp1 : 1 ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow hx1 (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hlogx)]
  have hsum : |∑ u ∈ Finset.Icc 1 n, Salt.Weil.sawtooth
      (Real.sqrt (x - (u : ℝ) ^ 2))| ≤
      1 + 288 * (x ^ ((1 : ℝ) / 3) * Real.log x) +
        (5 / 2) * (720 * (2 * (x ^ ((1 : ℝ) / 3) * Real.log x)) +
          2 * (4 * (x ^ ((1 : ℝ) / 3) * Real.log x))) := by
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 288)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 720)
    have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
    have hin : 720 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
          (1 + Real.log K) + 2 * (n : ℝ) * (1 + Real.log K) / K ≤
        720 * (2 * (x ^ ((1 : ℝ) / 3) * Real.log x)) +
          2 * (4 * (x ^ ((1 : ℝ) / 3) * Real.log x)) := by
      have ha : 720 * Real.sqrt (Real.sqrt x) * Real.sqrt (K : ℝ) *
          (1 + Real.log K) ≤ 720 * (2 * (x ^ ((1 : ℝ) / 3) * Real.log x)) := by
        convert h2' using 1 <;> ring
      have hb : 2 * (n : ℝ) * (1 + Real.log K) / K ≤
          2 * (4 * (x ^ ((1 : ℝ) / 3) * Real.log x)) := by
        convert h3' using 1 <;> ring
      exact add_le_add ha hb
    have hin' := mul_le_mul_of_nonneg_left hin (by norm_num : (0 : ℝ) ≤ 5 / 2)
    linarith
  linarith

#print axioms full_arc_sawtooth_big_bound

end NT0378

namespace PanPan_P437_Ex5

namespace PanPan.FoundationsAnalyticNT

open Filter
open scoped Topology

noncomputable def Acircle (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)

noncomputable def Rcircle (x : ℝ) : ℝ := Acircle x - Real.pi * x

private theorem square_iff_interval (x : ℝ) (hx : 0 ≤ x) (v : ℤ) :
    (v : ℝ) ^ 2 ≤ x ↔ v ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋ := by
  rw [Finset.mem_Icc]
  constructor
  · intro hv
    have habs : |(v : ℝ)| ≤ Real.sqrt x := by
      have h := (sq_le_sq (a := (v : ℝ)) (b := Real.sqrt x)).mp
        (by simpa only [Real.sq_sqrt hx] using hv)
      simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using h
    refine ⟨?_, ?_⟩
    · have hneg : (-(v : ℝ)) ≤ Real.sqrt x := by
        calc
          -(v : ℝ) ≤ |(v : ℝ)| := neg_le_abs _
          _ ≤ Real.sqrt x := habs
      have hfloor : -v ≤ ⌊Real.sqrt x⌋ := Int.le_floor.mpr (by simpa using hneg)
      omega
    · exact Int.le_floor.mpr ((le_abs_self (v : ℝ)).trans habs)
  · rintro ⟨hl, hu⟩
    have hupper : (v : ℝ) ≤ Real.sqrt x := Int.le_floor.mp hu
    have hlower : (-(v : ℝ)) ≤ Real.sqrt x := by
      have : -v ≤ ⌊Real.sqrt x⌋ := by omega
      simpa using (Int.le_floor.mp this)
    have habs : |(v : ℝ)| ≤ Real.sqrt x := abs_le.mpr ⟨by linarith, hupper⟩
    rw [← Real.sq_sqrt hx, sq_le_sq]
    simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using habs

private theorem card_vertical (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {v : ℤ // (v : ℝ) ^ 2 ≤ x} = (2 * ⌊Real.sqrt x⌋ + 1).toNat := by
  let e : {v : ℤ // (v : ℝ) ^ 2 ≤ x} ≃
      {v : ℤ // v ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} :=
    Equiv.subtypeEquivRight (square_iff_interval x hx)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, Int.card_Icc]
  congr 2
  omega

private def circleSigma (x : ℝ) :
    {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} ≃
      (u : {u : ℤ // (u : ℝ) ^ 2 ≤ x}) ×
        {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} where
  toFun p :=
    ⟨⟨p.1.1, by
      have h : (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 ≤ x := p.2
      nlinarith [sq_nonneg (p.1.2 : ℝ)]⟩,
      ⟨p.1.2, by nlinarith [p.2]⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), by nlinarith [q.2.2]⟩
  left_inv p := by cases p with | mk p hp => cases p; rfl
  right_inv q := by cases q with | mk u v => cases u; cases v; rfl

private theorem card_circle_sigma (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      ∑ u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
  let e : {u : ℤ // (u : ℝ) ^ 2 ≤ x} ≃
      {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} :=
    Equiv.subtypeEquivRight (square_iff_interval x hx)
  letI : Finite {u : ℤ // (u : ℝ) ^ 2 ≤ x} :=
    Finite.of_equiv _ e.symm
  letI : Fintype {u : ℤ // (u : ℝ) ^ 2 ≤ x} := Fintype.ofFinite _
  letI (u : {u : ℤ // (u : ℝ) ^ 2 ≤ x}) :
      Finite {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} :=
    Finite.of_equiv _
      (Equiv.subtypeEquivRight
        (square_iff_interval (x - (u.1 : ℝ) ^ 2) (sub_nonneg.mpr u.2))).symm
  calc
    _ = ∑ u : {u : ℤ // (u : ℝ) ^ 2 ≤ x},
          Nat.card {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} := by
      rw [Nat.card_congr (circleSigma x), Nat.card_sigma]
    _ = ∑ u : {u : ℤ // (u : ℝ) ^ 2 ≤ x},
          (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat := by
      apply Finset.sum_congr rfl
      intro u _
      exact card_vertical _ (sub_nonneg.mpr u.2)
    _ = ∑ u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
          (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
      have h := Equiv.sum_comp e
        (fun u : {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} =>
          (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat)
      calc
        _ = ∑ u : {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋},
              (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat := by
          simpa only [show ∀ u, (e u).1 = u.1 from fun _ => rfl] using h
        _ = _ := Finset.sum_coe_sort
          (Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋)
          (fun u : ℤ => (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat)

private theorem even_sum_Icc {M : Type*} [AddCommMonoid M] (r : ℤ) (hr : 0 ≤ r)
    (f : ℤ → M) (hf : ∀ u, f (-u) = f u) :
    ∑ u ∈ Finset.Icc (-r) r, f u = f 0 + 2 • ∑ u ∈ Finset.Icc 1 r, f u := by
  classical
  let t := Finset.Icc 1 r
  let tneg := t.image (fun u : ℤ => -u)
  have hs : Finset.Icc (-r) r = insert 0 (t ∪ tneg) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, t, tneg]
    constructor
    · rintro ⟨hl, hu⟩
      rcases lt_trichotomy u 0 with h | h | h
      · right; right; refine ⟨-u, ?_, by omega⟩; omega
      · left; exact h
      · right; left; omega
    · rintro (rfl | h | h)
      · omega
      · omega
      · obtain ⟨v, hv, rfl⟩ := h
        omega
  have h0 : 0 ∉ t ∪ tneg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image,
      not_or, t, tneg]
    constructor <;> omega
  have hdis : Disjoint t tneg := by
    apply Finset.disjoint_left.mpr
    intro u hu huv
    simp only [Finset.mem_Icc, t] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huv
    simp only [Finset.mem_Icc, t] at hv
    omega
  rw [hs, Finset.sum_insert h0, Finset.sum_union hdis]
  have hnegsum : ∑ u ∈ tneg, f u = ∑ u ∈ t, f u := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u _
      exact hf u
    · intro u hu v hv h
      exact neg_injective h
  rw [hnegsum]
  simp only [t, two_smul]

private theorem card_circle_even (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      (2 * ⌊Real.sqrt x⌋ + 1).toNat +
        2 * ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt x⌋,
          (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
  rw [card_circle_sigma x hx,
    even_sum_Icc ⌊Real.sqrt x⌋
      (Int.floor_nonneg.mpr (Real.sqrt_nonneg x))
      (fun u : ℤ => (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat)
      (by intro u; simp only [Int.cast_neg, Even.neg_pow, even_two])]
  simp only [Int.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  simp only [two_smul, two_mul]

private theorem card_circle_full (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      1 + 4 * r + 4 * ∑ u ∈ Finset.Icc 1 r,
        ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  dsimp only
  let r := ⌊Real.sqrt x⌋₊
  have hr : (r : ℤ) = ⌊Real.sqrt x⌋ := by
    simpa [r, ← Int.floor_toNat] using
      (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.sqrt_nonneg x))).symm
  rw [card_circle_even x hx, ← hr]
  have hzero : (2 * (r : ℤ) + 1).toNat = 2 * r + 1 := by omega
  rw [hzero]
  have hsum : (∑ u ∈ Finset.Icc 1 (r : ℤ),
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat) =
      ∑ u ∈ Finset.Icc 1 r,
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ + 1) := by
    apply Finset.sum_bij (fun u _ => u.toNat)
    · intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      constructor <;> omega
    · intro u hu v hv huv
      have hu0 : 0 ≤ u := by exact (Finset.mem_Icc.mp hu).1.trans' (by norm_num)
      have hv0 : 0 ≤ v := by exact (Finset.mem_Icc.mp hv).1.trans' (by norm_num)
      omega
    · intro v hv
      refine ⟨(v : ℤ), ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hv).1,
          by exact_mod_cast (Finset.mem_Icc.mp hv).2⟩
      · simp
    · intro u hu
      have hu0 : 0 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hsq : (u : ℝ) ^ 2 ≤ x := by
        have hur : (u : ℝ) ≤ Real.sqrt x := by
          exact (Int.le_floor.mp (by have := (Finset.mem_Icc.mp hu).2; omega))
        have hsq' := (sq_le_sq₀ (by exact_mod_cast hu0) (Real.sqrt_nonneg x)).2 hur
        rwa [Real.sq_sqrt hx] at hsq'
      have hnonneg : 0 ≤ ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ :=
        Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
      have hcast : (u.toNat : ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu0
      rw [hcast, ← Int.floor_toNat]
      omega
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel_right, smul_eq_mul, mul_one]
  change _ = 1 + 4 * r + 4 * ∑ u ∈ Finset.Icc 1 r,
    ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊
  omega

private theorem card_filter_product_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((s ×ˢ t).filter (fun p => P p.1 p.2)).card =
      ∑ u ∈ s, (t.filter (P u)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem positive_row_card (x : ℝ) (hx : 0 ≤ x) (u : ℕ)
    (hu : u ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊) :
    ((Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter
      (fun v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x)).card =
      ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  have hu' : (u : ℝ) ≤ Real.sqrt x :=
    (Nat.le_floor_iff (Real.sqrt_nonneg x)).1 (Finset.mem_Icc.mp hu).2
  have hu2 : (u : ℝ) ^ 2 ≤ x := by
    have := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg x)).2 hu'
    rwa [Real.sq_sqrt hx] at this
  have hfilter : (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter
      (fun v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x) =
      Finset.Icc 1 ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hv⟩
      refine ⟨h1, Nat.le_floor ?_⟩
      have hv2 : (v : ℝ) ^ 2 ≤ x - (u : ℝ) ^ 2 := by linarith
      exact (Real.le_sqrt (by positivity) (by linarith)).2 hv2
    · rintro ⟨h1, hv⟩
      have hv' : (v : ℝ) ≤ Real.sqrt (x - (u : ℝ) ^ 2) :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 hv
      have hv2 : (v : ℝ) ^ 2 ≤ x - (u : ℝ) ^ 2 := by
        have := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ v) (Real.sqrt_nonneg _)).2 hv'
        rwa [Real.sq_sqrt (by linarith : 0 ≤ x - (u : ℝ) ^ 2)] at this
      refine ⟨⟨h1, ?_⟩, by linarith⟩
      apply Nat.le_floor
      have : (v : ℝ) ^ 2 ≤ x := by linarith [sq_nonneg (u : ℝ)]
      exact (Real.le_sqrt (by positivity) hx).2 this
  rw [hfilter, Nat.card_Icc]
  omega

private theorem diagonal_floor_sum (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    let n := ⌊Real.sqrt (x / 2)⌋₊
    (∑ u ∈ Finset.Icc 1 r,
      ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊) + n ^ 2 =
      2 * ∑ u ∈ Finset.Icc 1 n,
        ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  dsimp only
  let r := ⌊Real.sqrt x⌋₊
  let n := ⌊Real.sqrt (x / 2)⌋₊
  let S := Finset.Icc 1 r
  let T := Finset.Icc 1 n
  let P : ℕ × ℕ → Prop := fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x
  let Q := (S ×ˢ S).filter P
  let L := (T ×ˢ S).filter P
  let U := (S ×ˢ T).filter P
  have hnr : n ≤ r := Nat.floor_mono (Real.sqrt_le_sqrt (by linarith : x / 2 ≤ x))
  have hTS : T ⊆ S := by
    intro u hu
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
      (Finset.mem_Icc.mp hu).2.trans hnr⟩
  have hnreal : (n : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (Real.sqrt_nonneg _)
  have hnplus : Real.sqrt (x / 2) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsmall (u v : ℕ) (hu : u ∈ T) (hv : v ∈ T) : P (u,v) := by
    have hu' : (u : ℝ) ≤ Real.sqrt (x / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hu).2 : (u : ℝ) ≤ n).trans hnreal
    have hv' : (v : ℝ) ≤ Real.sqrt (x / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hv).2 : (v : ℝ) ≤ n).trans hnreal
    have hu2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg _)).2 hu'
    have hv2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ v) (Real.sqrt_nonneg _)).2 hv'
    rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hu2 hv2
    dsimp [P]
    linarith
  have hcover : Q = L ∪ U := by
    ext p
    simp only [Q, L, U, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨huS, hvS⟩, hp⟩
      by_cases huT : p.1 ∈ T
      · exact Or.inl ⟨⟨huT, hvS⟩, hp⟩
      · have hvT : p.2 ∈ T := by
          by_contra hvT
          have hu : n + 1 ≤ p.1 := by
            have := (Finset.mem_Icc.mp huS).1
            have := (Finset.mem_Icc.mp huS).2
            simp only [T, Finset.mem_Icc, not_and] at huT
            omega
          have hv : n + 1 ≤ p.2 := by
            have := (Finset.mem_Icc.mp hvS).1
            simp only [T, Finset.mem_Icc, not_and] at hvT
            omega
          have hu' : Real.sqrt (x / 2) < (p.1 : ℝ) :=
            hnplus.trans_le (by exact_mod_cast hu)
          have hv' : Real.sqrt (x / 2) < (p.2 : ℝ) :=
            hnplus.trans_le (by exact_mod_cast hv)
          have hs : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
          dsimp [P] at hp
          nlinarith [sq_nonneg ((p.1 : ℝ) - Real.sqrt (x / 2)),
            sq_nonneg ((p.2 : ℝ) - Real.sqrt (x / 2))]
        exact Or.inr ⟨⟨huS, hvT⟩, hp⟩
    · rintro (⟨⟨huT, hvS⟩, hp⟩ | ⟨⟨huS, hvT⟩, hp⟩)
      · exact ⟨⟨hTS huT, hvS⟩, hp⟩
      · exact ⟨⟨huS, hTS hvT⟩, hp⟩
  have hinter : L ∩ U = T ×ˢ T := by
    ext p
    simp only [L, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨huT, _⟩, _⟩, ⟨⟨_, hvT⟩, _⟩⟩
      exact ⟨huT, hvT⟩
    · rintro ⟨huT, hvT⟩
      exact ⟨⟨⟨huT, hTS hvT⟩, hsmall _ _ huT hvT⟩,
        ⟨⟨hTS huT, hvT⟩, hsmall _ _ huT hvT⟩⟩
  have hswap : L.card = U.card := by
    apply Finset.card_bij (fun p _ => (p.2,p.1))
    · intro p hp
      simp only [L, U, Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa only [add_comm] using hp.2⟩
    · intro p hp q hq he
      cases p; cases q; cases he; rfl
    · intro p hp
      refine ⟨(p.2,p.1), ?_, by cases p; rfl⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa only [add_comm] using hp.2⟩
  have hQ : Q.card + n ^ 2 = 2 * L.card := by
    have h := Finset.card_union_add_card_inter L U
    rw [← hcover, hinter, Finset.card_product, Nat.card_Icc] at h
    simp only [Nat.add_sub_cancel_right] at h
    rw [← hswap] at h
    simp only [pow_two]
    omega
  have hrow (A : Finset ℕ) (hA : A ⊆ S) :
      (((A ×ˢ S).filter P).card) =
        ∑ u ∈ A, ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
    change ((A ×ˢ S).filter
      (fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x)).card = _
    have hrows := card_filter_product_rows A S
      (fun u v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x)
    rw [hrows]
    apply Finset.sum_congr rfl
    intro u hu
    exact positive_row_card x hx u (hA hu)
  rw [hrow S (Finset.Subset.refl _)] at hQ
  rw [hrow T hTS] at hQ
  exact hQ

private theorem circle_diagonal_formula (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    let n := ⌊Real.sqrt (x / 2)⌋₊
    (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) =
      1 + 4 * r - 4 * n ^ 2 +
        8 * ∑ u ∈ Finset.Icc 1 n,
          Real.sqrt (x - (u : ℝ) ^ 2) -
        8 * ∑ u ∈ Finset.Icc 1 n,
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)) := by
  dsimp only
  have hc := card_circle_full x hx
  have hd := diagonal_floor_sum x hx
  dsimp only at hc hd
  rw [hc]
  have hfloor : (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ)) =
      ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (Real.sqrt (x - (u : ℝ) ^ 2) -
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))) := by
    apply Finset.sum_congr rfl
    intro u hu
    have huN := (Finset.mem_Icc.mp hu).2
    have hN : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ≤ Real.sqrt (x / 2) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have huCast : (u : ℝ) ≤ (⌊Real.sqrt (x / 2)⌋₊ : ℝ) := by exact_mod_cast huN
    have hu' : (u : ℝ) ≤ Real.sqrt (x / 2) := huCast.trans hN
    have hu2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg _)).2 hu'
    rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hu2
    calc
      (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ) =
          ((⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋.toNat : ℤ) : ℝ) := by
        rw [Int.floor_toNat]
        norm_cast
      _ = (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ : ℝ) := by
        rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.sqrt_nonneg _))]
      _ = _ := by rw [Int.fract]; ring
  have hdR := congrArg (fun k : ℕ => (k : ℝ)) hd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sum] at hdR
  have hsumReal :
      (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        Real.sqrt (x - (u : ℝ) ^ 2)) -
      (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))) =
      ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact hfloor.symm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum]
  linarith [hsumReal]

private theorem arc_contDiffOn (x : ℝ) (hx : 0 < x) :
    ContDiffOn ℝ 2 (fun t : ℝ => Real.sqrt (x - t ^ 2))
      (Set.Icc 0 (Real.sqrt (x / 2))) := by
  apply ContDiffOn.sqrt (by fun_prop)
  intro t ht
  have hsq : t ^ 2 ≤ (Real.sqrt (x / 2)) ^ 2 := by
    exact (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).2 ht.2
  rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hsq
  have : 0 < x - t ^ 2 := by linarith
  exact ne_of_gt this

private theorem arc_deriv (x t : ℝ) (h : 0 < x - t ^ 2) :
    deriv (fun s : ℝ => Real.sqrt (x - s ^ 2)) t =
      -t / Real.sqrt (x - t ^ 2) := by
  have hpoly : HasDerivAt (fun s : ℝ => x - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).pow 2) using 1; simp
  have hroot := hpoly.sqrt (ne_of_gt h)
  rw [hroot.deriv]
  ring

private theorem arc_second_deriv (x t : ℝ) (h : 0 < x - t ^ 2) :
    iteratedDeriv 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t =
      -x / Real.sqrt (x - t ^ 2) ^ 3 := by
  have hpoly : HasDerivAt (fun s : ℝ => x - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).pow 2) using 1; simp
  have hroot := hpoly.sqrt (ne_of_gt h)
  have hrootpos : 0 < Real.sqrt (x - t ^ 2) := Real.sqrt_pos.2 h
  have hquot := (hasDerivAt_id t).neg.div hroot (ne_of_gt hrootpos)
  have hevent : (deriv (fun s : ℝ => Real.sqrt (x - s ^ 2))) =ᶠ[𝓝 t]
      (fun s : ℝ => -s / Real.sqrt (x - s ^ 2)) := by
    filter_upwards [IsOpen.eventually_mem (isOpen_lt continuous_const
      (continuous_const.sub (continuous_pow 2))) h] with s hs
    exact arc_deriv x s hs
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [hevent.deriv_eq]
  convert hquot.deriv using 1; simp
  have hsqr : Real.sqrt (x - t ^ 2) ^ 2 = x - t ^ 2 := Real.sq_sqrt h.le
  field_simp
  nlinarith [hsqr]

private theorem arc_second_bound (x t b : ℝ) (hx : 0 < x)
    (hb : 0 < b ∧ b ≤ Real.sqrt (x / 2))
    (ht : t ∈ Set.Icc 0 b) :
    |iteratedDerivWithin 2 (fun s : ℝ => Real.sqrt (x - s ^ 2))
      (Set.Icc 0 b) t| ≤ 8 / Real.sqrt x := by
  let a := Real.sqrt (x / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hsq : t ^ 2 ≤ x / 2 := by
    have ht' : t ≤ a := ht.2.trans hb.2
    have := (sq_le_sq₀ ht.1 ha.le).2 ht'
    change t ^ 2 ≤ a ^ 2 at this
    rw [show a ^ 2 = x / 2 by
      dsimp [a]; exact Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
    exact this
  have hsub : 0 < x - t ^ 2 := by linarith
  have hcd : ContDiffAt ℝ 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t := by
    apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt hsub
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hb.1) hcd ht,
    arc_second_deriv x t hsub]
  let s := Real.sqrt (x - t ^ 2)
  let r := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hsub
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hss : s ^ 2 = x - t ^ 2 := Real.sq_sqrt hsub.le
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hhalf : r / 2 ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs.le).1
    nlinarith [hss, hrr]
  have hcub : (r / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by positivity) hhalf _
  have hmain : x * r ≤ 8 * s ^ 3 := by nlinarith [hrr, hcub]
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le)
    (by positivity : 0 ≤ s ^ 3)), neg_div, neg_neg]
  apply (div_le_div_iff₀ (by positivity : 0 < s ^ 3) hr).2
  nlinarith [hmain]

private theorem arc_trapezoid_error (x : ℝ) (hx : 2 < x) :
    let N := ⌊Real.sqrt (x / 2)⌋₊
    |trapezoidal_error (fun t : ℝ => Real.sqrt (x - t ^ 2)) N 0 N| ≤ 2 := by
  dsimp only
  let N := ⌊Real.sqrt (x / 2)⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (by
    have : 1 < x / 2 := by linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith))
  have hNr : (N : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (Real.sqrt_nonneg _)
  have hC : ContDiffOn ℝ 2 (fun t : ℝ => Real.sqrt (x - t ^ 2))
      (Set.uIcc 0 (N : ℝ)) := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ N)]
    apply ContDiffOn.sqrt (by fun_prop)
    intro t ht
    have hsq : t ^ 2 ≤ x / 2 := by
      have := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).2 (ht.2.trans hNr)
      rwa [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
    exact ne_of_gt (by linarith)
  have hbound : ∀ t : ℝ,
      |iteratedDerivWithin 2 (fun s : ℝ => Real.sqrt (x - s ^ 2))
        (Set.uIcc 0 (N : ℝ)) t| ≤ 8 / Real.sqrt x := by
    intro t
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ N)]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) N
    · exact arc_second_bound x t N (by linarith)
        ⟨by exact_mod_cast hN, hNr⟩ ht
    · have hnot : ¬ UniqueDiffWithinAt ℝ (Set.Icc 0 (N : ℝ)) t := by
        intro h
        have hm := h.mem_closure
        rw [isClosed_Icc.closure_eq] at hm
        exact ht hm
      have hzero : iteratedDerivWithin 2
          (fun s : ℝ => Real.sqrt (x - s ^ 2)) (Set.Icc 0 (N : ℝ)) t = 0 := by
        conv_lhs => rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ]
        exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot
      rw [hzero, abs_zero]
      positivity
  have he := trapezoidal_error_le_of_c2 hC hbound hN
  simp only [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ))] at he
  have hNx : (N : ℝ) ≤ Real.sqrt x :=
    hNr.trans (Real.sqrt_le_sqrt (by linarith : x / 2 ≤ x))
  have hrx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hxroot : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  calc
    |trapezoidal_error (fun t : ℝ => Real.sqrt (x - t ^ 2)) N 0 N| ≤
        (N : ℝ) ^ 3 * (8 / Real.sqrt x) / (12 * (N : ℝ) ^ 2) := he
    _ = 2 * (N : ℝ) / (3 * Real.sqrt x) := by field_simp; ring
    _ ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * Real.sqrt x)).2
      nlinarith

private theorem arc_integral_diag (x : ℝ) (hx : 0 < x) :
    (∫ t in (0 : ℝ)..Real.sqrt (x / 2), Real.sqrt (x - t ^ 2)) =
      Real.pi * x / 8 + x / 4 := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  have hdiag : r * Real.sin (Real.pi / 4) = Real.sqrt (x / 2) := by
    rw [Real.sin_pi_div_four]
    rw [Real.sqrt_div hx.le]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 4)
    (f := fun θ : ℝ => r * Real.sin θ)
    (f' := fun θ : ℝ => r * Real.cos θ)
    (g := fun t : ℝ => Real.sqrt (x - t ^ 2))
    (by intro θ hθ; convert (Real.hasDerivAt_sin θ).const_mul r using 1)
    (by fun_prop) (by fun_prop)
  simp only [Real.sin_zero, mul_zero, hdiag] at hsub
  have hcos : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      Real.sqrt (x - (r * Real.sin θ) ^ 2) = r * Real.cos θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hθ
    rcases hθ with ⟨hθ0, hθ1⟩
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      (by constructor <;> linarith [Real.pi_pos])
    apply (Real.sqrt_eq_iff_eq_sq (by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)])
      (mul_nonneg hr.le hc)).2
    nlinarith [Real.sin_sq_add_cos_sq θ, hr2]
  have hint : (∫ θ in (0 : ℝ)..Real.pi / 4,
        Real.sqrt (x - (r * Real.sin θ) ^ 2) * (r * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, x * Real.cos θ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp
    rw [hcos θ hθ]
    nlinarith [hr2]
  rw [← hsub]
  change (∫ θ in (0 : ℝ)..Real.pi / 4,
        Real.sqrt (x - (r * Real.sin θ) ^ 2) * (r * Real.cos θ)) = _
  rw [hint]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem trapezoid_sum_identity (f : ℝ → ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ u ∈ Finset.Icc 1 N, f u) =
      (∫ t in (0 : ℝ)..N, f t) +
        (f N - f 0) / 2 + trapezoidal_error f N 0 N := by
  have hshift : (∑ k ∈ Finset.range (N - 1), f (k + 1)) =
      ∑ k ∈ Finset.Ico 1 N, f k := by
    rw [← Nat.Ico_zero_eq_range]
    convert Finset.sum_Ico_add' (fun k : ℕ => f k) 0 (N - 1) 1 using 1
    · apply Finset.sum_congr rfl
      intro k hk
      norm_cast
  have hIcc : (∑ k ∈ Finset.Icc 1 N, f k) =
      f N + ∑ k ∈ Finset.Ico 1 N, f k := by
    rw [← Finset.Ico_insert_right (Nat.one_le_iff_ne_zero.mpr hN.ne')]
    rw [Finset.sum_insert (Finset.right_notMem_Ico)]
  rw [hIcc, ← hshift]
  unfold trapezoidal_error trapezoidal_integral
  have hcast : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
  simp only [sub_zero, zero_add]
  have hquot : (N : ℝ) / N = 1 := div_self hcast
  simp only [hquot, one_mul]
  have hterm : ∀ k : ℕ, (k + 1 : ℝ) * (N : ℝ) / N = k + 1 := by
    intro k
    rw [mul_div_cancel_right₀ _ hcast]
  simp_rw [hterm]
  ring

private theorem arc_tail_bounds (x : ℝ) (hx : 2 < x) :
    let a := Real.sqrt (x / 2)
    let n := ⌊a⌋₊
    let d := a - (n : ℝ)
    let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
    0 ≤ d ∧ d < 1 ∧
      a ≤ f n ∧ f n ≤ a + d ∧
      a * d ≤ (∫ t in (n : ℝ)..a, f t) ∧
      (∫ t in (n : ℝ)..a, f t) ≤ (a + d) * d := by
  dsimp only
  let a := Real.sqrt (x / 2)
  let n := ⌊a⌋₊
  let d := a - (n : ℝ)
  let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
  have hn : (n : ℝ) ≤ a := Nat.floor_le ha.le
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d < 1 := by
    dsimp [d]
    linarith [Nat.lt_floor_add_one a]
  have hn2 : (n : ℝ) ^ 2 ≤ x / 2 := by nlinarith
  have hfn2 : f n ^ 2 = x - (n : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
  have hfa : a ≤ f n := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).1
    dsimp [f] at hfn2 ⊢
    nlinarith
  have hfupper : f n ≤ a + d := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).1
    dsimp [f] at hfn2 ⊢
    nlinarith [sq_nonneg d]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (n : ℝ) a) :
      a ≤ f t ∧ f t ≤ f n := by
    have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (n : ℝ)).trans ht.1
    have ht2 : t ^ 2 ≤ a ^ 2 := (sq_le_sq₀ ht0 ha.le).2 ht.2
    have hnt2 : (n : ℝ) ^ 2 ≤ t ^ 2 :=
      (sq_le_sq₀ (by positivity) ht0).2 ht.1
    have hft2 : f t ^ 2 = x - t ^ 2 := Real.sq_sqrt (by nlinarith)
    constructor
    · apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).1
      nlinarith
    · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
      nlinarith
  have hcont : IntervalIntegrable f MeasureTheory.volume (n : ℝ) a := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hlow := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := a)
    (f := fun _ => a) (g := f) hn
    (continuous_const.intervalIntegrable _ _) hcont (fun t ht => (hpoint t ht).1)
  have hupp := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := a)
    (f := f) (g := fun _ => f n) hn
    hcont (continuous_const.intervalIntegrable _ _) (fun t ht => (hpoint t ht).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
  change 0 ≤ d ∧ d < 1 ∧ a ≤ f n ∧ f n ≤ a + d ∧
    a * d ≤ (∫ t in (n : ℝ)..a, f t) ∧
    (∫ t in (n : ℝ)..a, f t) ≤ (a + d) * d
  refine ⟨hd0, hd1, hfa, hfupper, ?_, ?_⟩
  · dsimp [d]; nlinarith [hlow]
  · calc
      (∫ t in (n : ℝ)..a, f t) ≤ (a - n) * f n := hupp
      _ = f n * d := by dsimp [d]; ring
      _ ≤ (a + d) * d := mul_le_mul_of_nonneg_right hfupper hd0

set_option maxHeartbeats 1000000 in
private theorem circle_discrepancy_bound (x : ℝ) (hx : 2 < x) :
    let A := (Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)
    let n := ⌊Real.sqrt (x / 2)⌋₊
    |A - Real.pi * x -
      (2 * Real.sqrt 2 * Real.sqrt x -
        8 * ∑ u ∈ Finset.Icc 1 n,
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)))| ≤ 40 := by
  dsimp only
  let a := Real.sqrt (x / 2)
  let n := ⌊a⌋₊
  let d := a - (n : ℝ)
  let r := Real.sqrt x
  let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
  let E := trapezoidal_error f n 0 n
  let I := ∫ t in (n : ℝ)..a, f t
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = x := Real.sq_sqrt (by linarith)
  have hd := arc_tail_bounds x hx
  dsimp only at hd
  change 0 ≤ d ∧ d < 1 ∧ a ≤ f n ∧ f n ≤ a + d ∧
    a * d ≤ I ∧ I ≤ (a + d) * d at hd
  rcases hd with ⟨hd0, hd1, hfa, hfup, hIlow, hIup⟩
  have hN : 0 < n := Nat.floor_pos.mpr (by
    have : 1 < x / 2 := by linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith))
  have hA := circle_diagonal_formula x (by linarith : 0 ≤ x)
  dsimp only at hA
  have htrap := trapezoid_sum_identity f n hN
  have hE : |E| ≤ 2 := arc_trapezoid_error x hx
  have hInt := arc_integral_diag x (by linarith : 0 < x)
  have hnle : (n : ℝ) ≤ a := Nat.floor_le ha.le
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hI0n : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) n :=
    hcont.intervalIntegrable _ _
  have hIna : IntervalIntegrable f MeasureTheory.volume (n : ℝ) a :=
    hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI0n hIna
  have hroot : 2 * Real.sqrt 2 * r = 4 * a := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hroot' : a = r / Real.sqrt 2 := by
      dsimp [a, r]
      exact Real.sqrt_div (by linarith : 0 ≤ x) 2
    rw [hroot']
    have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp
    nlinarith
  have hk : -1 ≤ (⌊r⌋₊ : ℝ) - r ∧ (⌊r⌋₊ : ℝ) - r ≤ 0 := by
    constructor
    · linarith [Nat.lt_floor_add_one r]
    · linarith [Nat.floor_le hr.le]
  have hfa' : 0 ≤ f n - a ∧ f n - a ≤ d := by constructor <;> linarith
  have hI' : -d ^ 2 ≤ a * d - I ∧ a * d - I ≤ 0 := by
    constructor <;> nlinarith [hIlow, hIup]
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hE' : -2 ≤ E ∧ E ≤ 2 := (abs_le.mp hE)
  have hformula :
      (Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
      (2 * Real.sqrt 2 * r -
        8 * ∑ u ∈ Finset.Icc 1 n, Int.fract (f u)) =
      1 + 4 * ((⌊r⌋₊ : ℝ) - r) + 4 * (f n - a) - 4 * d ^ 2 +
        8 * (a * d - I) + 8 * E := by
    have hfr : f 0 = r := by simp [f, r]
    change (∫ t in (0 : ℝ)..a, f t) = _ at hInt
    change (∑ u ∈ Finset.Icc 1 n, f u) =
      (∫ t in (0 : ℝ)..n, f t) + (f n - f 0) / 2 + E at htrap
    change (∫ t in (0 : ℝ)..n, f t) + I =
      (∫ t in (0 : ℝ)..a, f t) at hsplit
    change (Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) =
      1 + 4 * ⌊r⌋₊ - 4 * n ^ 2 +
        8 * ∑ u ∈ Finset.Icc 1 n, f u -
        8 * ∑ u ∈ Finset.Icc 1 n, Int.fract (f u) at hA
    have hJ : (∫ t in (0 : ℝ)..n, f t) =
        Real.pi * x / 8 + x / 4 - I := by
      calc
        (∫ t in (0 : ℝ)..n, f t) = (∫ t in (0 : ℝ)..a, f t) - I :=
          eq_sub_of_add_eq hsplit
        _ = _ := by rw [hInt]
    rw [hA, hroot, htrap, hfr, hJ]
    have hx2 : x = 2 * a ^ 2 := by
      calc
        x = 2 * (x / 2) := by ring
        _ = 2 * a ^ 2 := by rw [ha2]
    rw [hx2]
    dsimp [d]
    ring
  rw [hformula]
  apply abs_le.mpr
  constructor <;> nlinarith [hk.1, hk.2, hfa'.1, hfa'.2,
    hI'.1, hI'.2, hd2, hE'.1, hE'.2]

end PanPan.FoundationsAnalyticNT

namespace PanPan.FoundationsAnalyticNT

open Filter
open scoped Topology

private theorem circle_sharp_bound (x : ℝ) (hx : 64 ≤ x) :
    |(Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x| ≤
      40050 * x ^ ((1 : ℝ) / 3) * Real.log x := by
  let n := ⌊Real.sqrt (x / 2)⌋₊
  let S := ∑ u ∈ Finset.Icc 1 n, Salt.Weil.sawtooth
    (Real.sqrt (x - (u : ℝ) ^ 2))
  let F := ∑ u ∈ Finset.Icc 1 n,
    Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))
  have hx2 : 2 < x := by linarith
  have hbase := circle_discrepancy_bound x hx2
  dsimp only at hbase
  change |(Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
      (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)| ≤ 40 at hbase
  have hn : (n : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (by positivity)
  have hS := NT0378.full_arc_sawtooth_big_bound x n hx hn
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  have hFS : F = S + (n : ℝ) / 2 := by
    dsimp only [F, S]
    rw [show (∑ u ∈ Finset.Icc 1 n, Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))) =
        ∑ u ∈ Finset.Icc 1 n,
          (Salt.Weil.sawtooth (Real.sqrt (x - (u : ℝ) ^ 2)) + 1 / 2) by
      apply Finset.sum_congr rfl
      intro u hu
      unfold Salt.Weil.sawtooth
      ring, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hroot : 2 * Real.sqrt 2 * Real.sqrt x = 4 * Real.sqrt (x / 2) := by
    rw [Real.sqrt_div (by linarith : 0 ≤ x) 2]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have hdelta : |Real.sqrt (x / 2) - (n : ℝ)| ≤ 1 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ Real.sqrt (x / 2))
    have hfu := Nat.lt_floor_add_one (Real.sqrt (x / 2))
    rw [abs_le]
    constructor <;> linarith
  have hmain : |2 * Real.sqrt 2 * Real.sqrt x - 8 * F| ≤
      4 + 8 * |S| := by
    rw [hFS, hroot]
    have ht := abs_add_le (4 * (Real.sqrt (x / 2) - (n : ℝ))) (-8 * S)
    have ht' : |4 * (Real.sqrt (x / 2) - (n : ℝ)) + -8 * S| ≤
        4 * |Real.sqrt (x / 2) - (n : ℝ)| + 8 * |S| := by
      calc
        _ ≤ |4 * (Real.sqrt (x / 2) - (n : ℝ))| + |-8 * S| := ht
        _ = _ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          have : |-8 * S| = 8 * |S| := by
            rw [show (-8 : ℝ) * S = -(8 * S) by ring, abs_neg, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
          rw [this]
    have ht'' := ht'.trans (add_le_add
      (mul_le_mul_of_nonneg_left hdelta (by norm_num)) le_rfl)
    convert ht'' using 1 <;> ring
  have hp0 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (by have := Real.exp_one_lt_d9; linarith) hx
  have htarget : 1 ≤ x ^ ((1 : ℝ) / 3) * Real.log x := by
    have hp1 : 1 ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hlog)]
  have htri := abs_add_le
    ((Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) -
      Real.pi * x - (2 * Real.sqrt 2 * Real.sqrt x - 8 * F))
    (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)
  have hS8 := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 8)
  change 8 * |S| ≤ 8 * (5000 * x ^ ((1 : ℝ) / 3) * Real.log x) at hS8
  have htri' : |(Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x| ≤
      |(Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
        (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)| +
      |2 * Real.sqrt 2 * Real.sqrt x - 8 * F| := by
    convert htri using 1 <;> ring
  nlinarith

theorem circle_sharp_bigO :
    (fun x : ℝ => (Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x) =O[atTop]
      (fun x : ℝ => x ^ ((1 : ℝ) / 3) * Real.log x) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨40050, (eventually_ge_atTop (64 : ℝ)).mono ?_⟩
  intro x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h := circle_sharp_bound x hx
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.log_nonneg (by linarith)))]
  simpa only [mul_assoc] using h

#print axioms circle_sharp_bigO

end PanPan.FoundationsAnalyticNT

namespace PanPan.FoundationsAnalyticNT.P437_Ex5

theorem statement :
    (fun x : ℝ => Rcircle x) =O[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 3) * Real.log x) := by
  simpa only [Rcircle, Acircle] using circle_sharp_bigO

#print axioms statement

end PanPan.FoundationsAnalyticNT.P437_Ex5
end PanPan_P437_Ex5
