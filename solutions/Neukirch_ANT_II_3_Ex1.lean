/- @problem
id:          NT-0332
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 3.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_3_Ex1.lean
status:      staging
targets:     statement_formula, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/341
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- ═══════════════ II.§3 Exercise 1 — |z|=√(z z̄) is the unique valuation of ℂ extending |·| on ℝ ═══════════════ -/

namespace II_3_ex1

open Complex

/-- The complex modulus is given by the book's formula
`|z| = (z·z̄)^(1/2) = √(N_{ℂ|ℝ}(z))`: the Mathlib norm `‖z‖` equals the
nonnegative real square root of `N_{ℂ|ℝ}(z) = Algebra.norm ℝ z`, and the
quantity under the root equals `z · z̄`. -/
theorem statement_formula (z : ℂ) :
    ‖z‖ = Real.sqrt ((Algebra.norm ℝ) z) ∧
      ((Algebra.norm ℝ) z : ℂ) = z * (starRingEnd ℂ) z := by
  constructor
  · calc
      ‖z‖ = Real.sqrt (Complex.normSq z) := Complex.norm_def z
      _ = Real.sqrt ((Algebra.norm ℝ) z) := congrArg Real.sqrt (Algebra.norm_complex_apply z).symm
  · calc
      ((Algebra.norm ℝ) z : ℂ) = (Complex.normSq z : ℂ) := congrArg (↑· : ℝ → ℂ) (Algebra.norm_complex_apply z)
      _ = z * (starRingEnd ℂ) z := (Complex.mul_conj z).symm

lemma value_I_eq_one (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ r : ℝ, v (r : ℂ) = |r|) : v I = 1 := by
  have hneg : v (-1 : ℂ) = 1 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, hv]
    norm_num
  have hsq : v I * v I = 1 := by
    rw [← v.map_mul, show I * I = (-1 : ℂ) by norm_num, hneg]
  have hnonneg := v.nonneg I
  nlinarith

lemma value_le_coords (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ r : ℝ, v (r : ℂ) = |r|) (hI : v I = 1) (z : ℂ) :
    v z ≤ |z.re| + |z.im| := by
  calc
    v z = v ((z.re : ℂ) + (z.im : ℂ) * I) := congrArg v (Complex.re_add_im z).symm
    _ ≤ v (z.re : ℂ) + v ((z.im : ℂ) * I) := v.add_le _ _
    _ = |z.re| + |z.im| := by rw [hv, map_mul, hv, hI, mul_one]

lemma value_pow_le_two (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ r : ℝ, v (r : ℂ) = |r|) (hI : v I = 1)
    (u : ℂ) (hu : ‖u‖ = 1) (n : ℕ) : v (u ^ n) ≤ 2 := by
  have hcoord := value_le_coords v hv hI (u ^ n)
  have hr : |(u ^ n).re| ≤ 1 := by
    calc
      |(u ^ n).re| ≤ ‖u ^ n‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [norm_pow, hu, one_pow]
  have hi : |(u ^ n).im| ≤ 1 := by
    calc
      |(u ^ n).im| ≤ ‖u ^ n‖ := Complex.abs_im_le_norm _
      _ = 1 := by rw [norm_pow, hu, one_pow]
  calc
    v (u ^ n) ≤ |(u ^ n).re| + |(u ^ n).im| := hcoord
    _ ≤ 2 := by linarith

lemma unit_value_eq_one (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ r : ℝ, v (r : ℂ) = |r|) (u : ℂ) (hu : ‖u‖ = 1) : v u = 1 := by
  have hI := value_I_eq_one v hv
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    norm_num at hu
  have hpos : 0 < v u := v.pos hu0
  have hb (n : ℕ) : (v u) ^ n ≤ 2 := by
    rw [← map_pow]
    exact value_pow_le_two v hv hI u hu n
  have hbinv (n : ℕ) : (v u)⁻¹ ^ n ≤ 2 := by
    have hinv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
    have h := value_pow_le_two v hv hI u⁻¹ hinv n
    calc
      (v u)⁻¹ ^ n = v (u⁻¹ ^ n) := by rw [map_pow, map_inv₀]
      _ ≤ 2 := h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt' : 1 < (v u)⁻¹ := (one_lt_inv₀ hpos).2 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hgt'
    have : (v u)⁻¹ ^ n ≤ 2 := hbinv n
    linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hgt
    have : (v u) ^ n ≤ 2 := hb n
    linarith

/-- §3 Exercise 1: `|z| = (z·z̄)^(1/2) = √(N_{ℂ|ℝ}(z))` is the only valuation
of `ℂ` (an `AbsoluteValue ℂ ℝ`, i.e. a function satisfying (3.1): nonneg+definite,
multiplicative, triangle inequality) which extends the usual absolute value `|·|`
of `ℝ`.

Faithful encoding of "the only valuation which extends": a conjunction of
EXISTENCE and UNIQUENESS.

* EXISTENCE (`∀ r : ℝ, ‖(r : ℂ)‖ = |r|`): the complex modulus `‖·‖` — which by
  `statement_formula` is exactly `√(N_{ℂ|ℝ}(z)) = (z·z̄)^(1/2)` — really does
  restrict to the standard archimedean absolute value `|·|` on the subfield `ℝ`,
  i.e. it IS a valuation of `ℂ` extending `|·|`.

* UNIQUENESS ("the only"): for every absolute value `v` on `ℂ` whose restriction
  to `ℝ` is the standard absolute value `|·|`, we have `v = ‖·‖` pointwise. The
  trivial valuation is automatically excluded by the restriction hypothesis (it
  would force `v 2 = 2 ≠ 1`), so the `∀`-over-`v` ranges only over genuine
  extensions, as the book intends. -/
theorem statement :
    (∀ r : ℝ, ‖(r : ℂ)‖ = |r|) ∧
      ∀ v : AbsoluteValue ℂ ℝ, (∀ r : ℝ, v (r : ℂ) = |r|) → ∀ z : ℂ, v z = ‖z‖ := by
  constructor
  · intro r
    simp only [Complex.norm_real, Real.norm_eq_abs]
  · intro v hv z
    by_cases hz : z = 0
    · simp [hz, (v.eq_zero).2]
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        div_self (ne_of_gt hr)]
    have hvu : v u = 1 := unit_value_eq_one v hv u hu
    have hzrepr : z = (‖z‖ : ℂ) * u := by
      dsimp [u]
      field_simp [ne_of_gt hr]
    calc
      v z = v ((‖z‖ : ℂ) * u) := congrArg v hzrepr
      _ = v (‖z‖ : ℂ) * v u := v.map_mul _ _
      _ = ‖z‖ := by rw [hv (‖z‖), abs_of_pos hr, hvu, mul_one]

end II_3_ex1
