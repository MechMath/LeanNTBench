/- @problem
id:          NT-0412
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.2.Lemma
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_2_Lemma.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/412
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_2_Lemma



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
  sorry

end ST_2_2_Lemma

end SilvermanTate_ST_2_2_Lemma
