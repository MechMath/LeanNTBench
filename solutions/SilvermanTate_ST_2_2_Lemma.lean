/- @problem
id:          NT-0412
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.2.Lemma
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_2_Lemma.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/412
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P47] Lemma 2.2 — P and 2P integral ⟹ y = 0 or y ∣ D ═══════════════ -/

namespace ST_2_2_Lemma

open WeierstrassCurve

/-- The curve `y² = x³ + ax² + bx + c` (integer coefficients) over `ℚ`. -/
def W (a b c : ℤ) : WeierstrassCurve ℚ := ⟨0, a, 0, b, c⟩

/-- The discriminant `D = -4a³c + a²b² + 18abc - 4b³ - 27c²` of `f`. -/
def D (a b c : ℤ) : ℤ :=
  -4 * a ^ 3 * c + a ^ 2 * b ^ 2 + 18 * a * b * c - 4 * b ^ 3 - 27 * c ^ 2

/-- [P47] Lemma 2.2: let `P = (x, y)` be a rational point on the nonsingular cubic
`y² = f(x) = x³ + ax² + bx + c` with `f ∈ ℤ[x]`, such that both `P` and `2P` have
integer coordinates, and let `D` be the discriminant of `f`. Then `y = 0` or `y ∣ D`.

FIDELITY:
* nonsingularity (the running hypothesis on "our cubic curve" in Chapter 2) is
  `D ≠ 0`;
* "`P` has integer coordinates" is `x.den = 1 ∧ y.den = 1`;
* "`2P` has integer coordinates" is read inclusively: whenever `2P` is an affine
  point `(x', y')`, both `x'` and `y'` are integers (if `2P = O` the conclusion
  holds anyway, since then `y = 0`);
* "`y ∣ D`" for the integral rational `y` is `y.num ∣ D`. -/
theorem statement (a b c : ℤ) (hns : D a b c ≠ 0) (x y : ℚ)
    (h : (W a b c).toAffine.Nonsingular x y)
    (hP : x.den = 1 ∧ y.den = 1)
    (h2P : ∀ (x' y' : ℚ) (h' : (W a b c).toAffine.Nonsingular x' y'),
      (2 : ℤ) • (Affine.Point.some x y h) = Affine.Point.some x' y' h' →
        x'.den = 1 ∧ y'.den = 1) :
    y = 0 ∨ y.num ∣ D a b c := by
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · let X : ℤ := x.num
    let Y : ℤ := y.num
    have hx : (X : ℚ) = x := by
      dsimp [X]
      rw [← Rat.num_div_den x, hP.1]
      norm_num
    have hy : (Y : ℚ) = y := by
      dsimp [Y]
      rw [← Rat.num_div_den y, hP.2]
      norm_num
    have hcurveQ : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ) := by
      have heq := (Affine.equation_iff x y).mp h.1
      simpa [W] using heq
    have hcurve : Y ^ 2 = X ^ 3 + a * X ^ 2 + b * X + c := by
      have hq : (Y : ℚ) ^ 2 = (X : ℚ) ^ 3 + (a : ℚ) * (X : ℚ) ^ 2 +
          (b : ℚ) * (X : ℚ) + (c : ℚ) := by rw [hx, hy]; exact hcurveQ
      exact_mod_cast hq
    have hneg : y ≠ (W a b c).toAffine.negY x y := by
      have hn : y ≠ -y := by
        intro heq
        apply hy0
        linarith
      simpa [W, Affine.negY] using hn
    let s : ℚ := (W a b c).toAffine.slope x x y y
    have hs : s = (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y) := by
      dsimp [s]
      rw [Affine.slope_of_Y_ne rfl hneg]
      simp [W, Affine.negY]
      ring
    let x₂ : ℚ := (W a b c).toAffine.addX x x s
    let y₂ : ℚ := (W a b c).toAffine.addY x x y s
    let h₂ : (W a b c).toAffine.Nonsingular x₂ y₂ := by
      simpa [x₂, y₂] using
        (Affine.nonsingular_add h h (fun hxy : x = x ∧ y = (W a b c).toAffine.negY x y =>
          hneg hxy.2))
    have hdouble : (2 : ℤ) • Affine.Point.some x y h = Affine.Point.some x₂ y₂ h₂ := by
      rw [two_zsmul]
      dsimp [x₂, y₂, h₂]
      exact Affine.Point.add_self_of_Y_ne hneg
    have hcoords := h2P x₂ y₂ h₂ hdouble
    have hx₂q : (x₂.num : ℚ) = x₂ := by
      rw [← Rat.num_div_den x₂, hcoords.1]
      norm_num
    let N : ℤ := 3 * X ^ 2 + 2 * a * X + b
    have hsInt : s = (N : ℚ) / (2 * (Y : ℚ)) := by
      rw [hs, ← hx, ← hy]
      dsimp [N]
      push_cast
      ring
    have hx₂formula : x₂ = s ^ 2 - (a : ℚ) - 2 * x := by
      dsimp [x₂]
      simp [W]
      ring
    have hdoubleQ : (N : ℚ) ^ 2 = (2 * (Y : ℚ)) ^ 2 *
        ((x₂.num : ℚ) + (a : ℚ) + 2 * (X : ℚ)) := by
      have hq := hx₂formula
      rw [hsInt, ← hx] at hq
      rw [← hx₂q] at hq
      have hyne : (2 * (Y : ℚ)) ≠ 0 := by
        apply mul_ne_zero (by norm_num)
        intro hY
        apply hy0
        rw [← hy]
        exact_mod_cast hY
      have hYne : (Y : ℚ) ≠ 0 := by
        intro hY
        apply hy0
        rw [← hy]
        exact_mod_cast hY
      field_simp [hyne, hYne] at hq
      nlinarith [hq]
    have hdoubleZ : N ^ 2 = (2 * Y) ^ 2 * (x₂.num + a + 2 * X) := by
      exact_mod_cast hdoubleQ
    have hNsq : Y ^ 2 ∣ N ^ 2 := by
      refine ⟨4 * (x₂.num + a + 2 * X), ?_⟩
      rw [hdoubleZ]
      ring
    have hN : Y ∣ N := by
      exact (IsIntegrallyClosed.pow_dvd_pow_iff (R := ℤ) (by decide : 2 ≠ 0)).mp hNsq
    let F : ℤ := X ^ 3 + a * X ^ 2 + b * X + c
    let G : ℤ := 3 * X ^ 2 + 2 * a * X + b
    have hF : Y ∣ F := by
      refine ⟨Y, ?_⟩
      dsimp [F]
      rw [← hcurve]
      ring
    have hG : Y ∣ G := by
      simpa [N, G] using hN
    let A : ℤ := (-6 * a ^ 2 + 18 * b) * X + (-4 * a ^ 3 + 15 * a * b - 27 * c)
    let B : ℤ := (2 * a ^ 2 - 6 * b) * X ^ 2 + (2 * a ^ 3 - 7 * a * b + 9 * c) * X +
      (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)
    have hbez : A * F + B * G = D a b c := by
      dsimp [A, B, F, G, D]
      ring
    rcases hF with ⟨q, hq⟩
    rcases hG with ⟨r, hr⟩
    apply Or.inr
    change Y ∣ D a b c
    refine ⟨A * q + B * r, ?_⟩
    calc
      D a b c = A * F + B * G := hbez.symm
      _ = A * (Y * q) + B * (Y * r) := by rw [hq, hr]
      _ = Y * (A * q + B * r) := by ring

end ST_2_2_Lemma
