/- @problem
id:          NT-0056
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch13_Ex8.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/65
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.8 -/
namespace Apostol_Ch13_Ex8

private lemma logDeriv_LFunction_eq_neg_LSeries {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun z => DirichletCharacter.LFunction χ z) s =
      - LSeries ((fun n : ℕ => χ n) *
        (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  change deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s = _
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  calc
    deriv (LSeries (fun n : ℕ => χ n)) s / LSeries (fun n : ℕ => χ n) s =
        -(-deriv (LSeries (fun n : ℕ => χ n)) s /
          LSeries (fun n : ℕ => χ n) s) := by ring
    _ = -LSeries ((fun n : ℕ => χ n) *
        (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
      rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

private lemma term_twist_formula {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (σ : ℝ) (v : ℂ) {n : ℕ} (hn : 0 < n) :
    LSeries.term ((fun m : ℕ => χ m) *
        (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)))
        ((σ : ℂ) + v) n =
      ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) *
        (χ n * (n : ℂ) ^ (-v)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have harg : ((-σ : ℝ) : ℂ) = -(σ : ℂ) := by push_cast; ring
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
    show -((σ : ℂ) + v) = (-σ : ℂ) + -v by ring,
    Complex.cpow_add (-σ : ℂ) (-v) hnC,
    hcast, ← harg,
    ← Complex.ofReal_cpow (show 0 ≤ (n : ℝ) by positivity) (-σ)]
  push_cast
  simp only [Pi.mul_apply]
  ring_nf

private lemma norm_cpow_imag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_log (by positivity : 0 ≤ (n : ℝ))]
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.norm_exp]
  have hre : (Complex.log (n : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := by
    rw [hlog]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [hre, Real.exp_zero]

private lemma poly_re_nonneg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ (3 + 4 * z + z ^ 2).re := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    rw [hz] at h
    nlinarith
  have hpoly : (3 + 4 * z + z ^ 2).re = 3 + 4 * z.re + z.re ^ 2 - z.im ^ 2 := by
    simp [Complex.add_re, Complex.mul_re, pow_two]
    ring
  rw [hpoly]
  nlinarith [sq_nonneg (z.re + 1)]

/-- Exercise 8.  Let `χ` be any Dirichlet character mod `k` with principal
character `χ₁`, and set
`F(σ,t) = 3 (L'/L)(σ,χ₁) + 4 (L'/L)(σ+it,χ) + (L'/L)(σ+2it,χ²)`.
For `σ > 1`, `F(σ,t)` has real part
`-∑_{n≥1} (Λ(n)/n^σ) Re{3 χ₁(n) + 4 χ(n) n^{-it} + χ²(n) n^{-2it}}`,
and one deduces `Re F(σ,t) ≤ 0`.

In LaTeX: for `σ>1`,
`\operatorname{Re}F(\sigma,t)
=-\sum_{n=1}^{\infty}\frac{\Lambda(n)}{n^{\sigma}}
\operatorname{Re}\{3\chi_1(n)+4\chi(n)n^{-it}+\chi^2(n)n^{-2it}\}\le 0.`

We formalize the deduced conclusion `Re F(σ,t) ≤ 0`, with `L'/L` the
logarithmic derivative `logDeriv` of the Dirichlet `L`-function.

(Apostol Ch.13, Ex. 8) -/
theorem statement (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (σ t : ℝ)
    (hσ : 1 < σ) :
    (3 * logDeriv (fun s => DirichletCharacter.LFunction (1 : DirichletCharacter ℂ k) s) σ
        + 4 * logDeriv (fun s => DirichletCharacter.LFunction χ s) (σ + t * Complex.I)
        + logDeriv (fun s => DirichletCharacter.LFunction (χ ^ 2) s) (σ + 2 * t * Complex.I)).re
      ≤ 0 := by
  let χ₁ : DirichletCharacter ℂ k := 1
  let s₀ : ℂ := σ
  let s₁ : ℂ := σ + t * Complex.I
  let s₂ : ℂ := σ + 2 * t * Complex.I
  have hs₀ : 1 < s₀.re := by simpa [s₀] using hσ
  have hs₁ : 1 < s₁.re := by simpa [s₁] using hσ
  have hs₂ : 1 < s₂.re := by simpa [s₂] using hσ
  have hL₀ := logDeriv_LFunction_eq_neg_LSeries χ₁ hs₀
  have hL₁ := logDeriv_LFunction_eq_neg_LSeries χ hs₁
  have hL₂ := logDeriv_LFunction_eq_neg_LSeries (χ ^ 2) hs₂
  let f₀ : ℕ → ℂ := fun n => LSeries.term
    ((fun m : ℕ => χ₁ m) * (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))) s₀ n
  let f₁ : ℕ → ℂ := fun n => LSeries.term
    ((fun m : ℕ => χ m) * (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))) s₁ n
  let f₂ : ℕ → ℂ := fun n => LSeries.term
    ((fun m : ℕ => (χ ^ 2) m) * (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))) s₂ n
  have hs₀' : Summable f₀ := by
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs₀
  have hs₁' : Summable f₁ := by
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs₁
  have hs₂' : Summable f₂ := by
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs₂
  let g : ℕ → ℂ := fun n => 3 * f₀ n + 4 * f₁ n + f₂ n
  have hg : Summable g := by
    dsimp [g]
    exact ((hs₀'.mul_left 3).add (hs₁'.mul_left 4)).add hs₂'
  have hlinear : 3 * LSeries
        ((fun n : ℕ => χ₁ n) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) s₀ +
      4 * LSeries
        ((fun n : ℕ => χ n) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) s₁ +
      LSeries
        ((fun n : ℕ => (χ ^ 2) n) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) s₂ =
      ∑' n : ℕ, g n := by
    dsimp [LSeries, f₀, f₁, f₂, g]
    rw [← tsum_mul_left, ← tsum_mul_left]
    rw [(((hs₀'.mul_left 3).add (hs₁'.mul_left 4)).tsum_add hs₂')]
    rw [((hs₀'.mul_left 3).tsum_add (hs₁'.mul_left 4))]
  have hF :
      (3 * logDeriv (fun s => DirichletCharacter.LFunction χ₁ s) σ +
        4 * logDeriv (fun s => DirichletCharacter.LFunction χ s) (σ + t * Complex.I) +
        logDeriv (fun s => DirichletCharacter.LFunction (χ ^ 2) s)
          (σ + 2 * t * Complex.I)) = -∑' n : ℕ, g n := by
    rw [hL₀, hL₁, hL₂]
    dsimp [s₀, s₁, s₂]
    rw [← hlinear]
    ring
  have hcoef : ∀ n : ℕ, 0 ≤ (g n).re := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      simp [g, f₀, f₁, f₂, LSeries.term_def]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hcharunit : IsUnit (n : ZMod k) ∨ ¬ IsUnit (n : ZMod k) := em _
      have hwt : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) *
          (n : ℝ) ^ (-σ) := by
        apply mul_nonneg
        · exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
        · exact le_of_lt (Real.rpow_pos_of_pos (by exact_mod_cast hn) (-σ))
      have hpow2 : (n : ℂ) ^ (-(2 * (t : ℂ) * Complex.I)) =
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ 2 := by
        rw [show -(2 * (t : ℂ) * Complex.I) =
          (-(t : ℂ) * Complex.I) + (-(t : ℂ) * Complex.I) by ring,
          Complex.cpow_add (-(t : ℂ) * Complex.I) (-(t : ℂ) * Complex.I)
            (by exact_mod_cast hn.ne')]
        ring
      by_cases hu : IsUnit (n : ZMod k)
      · let u : ℂ := (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        let z : ℂ := χ (n : ZMod k) * u
        have hχnorm : ‖χ (n : ZMod k)‖ = 1 := by
          simpa using χ.unit_norm_eq_one hu.unit
        have hunorm : ‖u‖ = 1 := by
          simpa [u] using norm_cpow_imag hn t
        have hznorm : ‖z‖ = 1 := by simp [z, hχnorm, hunorm]
        have hprincipal : χ₁ (n : ZMod k) = 1 := by
          simp [χ₁, MulChar.one_apply hu]
        have hχsq : (χ ^ 2) (n : ZMod k) = χ (n : ZMod k) ^ 2 := by
          rw [pow_two]
          simp [MulChar.coeToFun_mul, Pi.mul_apply, pow_two]
        have hfactor : g n =
            (((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (3 + 4 * z + z ^ 2) := by
          dsimp [g, f₀, f₁, f₂, s₀, s₁, s₂]
          have hterm0 := term_twist_formula χ₁ σ (0 : ℂ) hn
          have hterm0' : LSeries.term
              ((fun m : ℕ => χ₁ m) *
                (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))) (σ : ℂ) n =
                ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) *
                  χ₁ n := by simpa using hterm0
          rw [hterm0',
            term_twist_formula χ σ ((t : ℂ) * Complex.I) hn,
            term_twist_formula (χ ^ 2) σ (2 * (t : ℂ) * Complex.I) hn]
          rw [hprincipal, hχsq, hpow2]
          simp only [mul_one]
          dsimp [u, z]
          ring
        rw [hfactor]
        rw [Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg hwt (poly_re_nonneg_of_norm_one hznorm)
      · have hχzero : χ (n : ZMod k) = 0 := χ.map_nonunit hu
        have hχsqzero : (χ ^ 2) (n : ZMod k) = 0 :=
          MulChar.map_nonunit (χ ^ 2) hu
        have hχ₁zero : χ₁ (n : ZMod k) = 0 := by
          simp [χ₁, MulChar.map_nonunit, hu]
        have hfactor : g n = 0 := by
          dsimp [g, f₀, f₁, f₂, s₀, s₁, s₂]
          have hterm0 := term_twist_formula χ₁ σ (0 : ℂ) hn
          have hterm0' : LSeries.term
              ((fun m : ℕ => χ₁ m) *
                (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))) (σ : ℂ) n =
                ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) *
                  χ₁ n := by simpa using hterm0
          rw [hterm0',
            term_twist_formula χ σ ((t : ℂ) * Complex.I) hn,
            term_twist_formula (χ ^ 2) σ (2 * (t : ℂ) * Complex.I) hn]
          rw [hχzero, hχ₁zero, hχsqzero]
          simp
        rw [hfactor]
        simp
  have hsum_nonneg : 0 ≤ ∑' n : ℕ, (g n).re := tsum_nonneg hcoef
  have hsumre : (∑' n : ℕ, g n).re = ∑' n : ℕ, (g n).re :=
    Complex.re_tsum hg
  rw [hF]
  rw [Complex.neg_re, hsumre]
  linarith

end Apostol_Ch13_Ex8
