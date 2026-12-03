/- @problem
id:          NT-0415
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_11.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/415
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_ex2_11



/- ═══════════════ [P62] Ex 2.11 — F·f + Φ·φ = D, and the strong Nagell–Lutz theorem: 2P = O or y² ∣ D ═══════════════ -/

namespace ST_2_ex2_11

open WeierstrassCurve Polynomial

/-- The curve `y² = x³ + ax² + bx + c` (integer coefficients) over `ℚ`. -/
def W (a b c : ℤ) : WeierstrassCurve ℚ := ⟨0, a, 0, b, c⟩

/-- The discriminant `D = -4a³c + a²b² + 18abc - 4b³ - 27c²`. -/
def D (a b c : ℤ) : ℤ :=
  -4 * a ^ 3 * c + a ^ 2 * b ^ 2 + 18 * a * b * c - 4 * b ^ 3 - 27 * c ^ 2

/-- The cubic `f(X) = X³ + aX² + bX + c ∈ ℤ[X]`. -/
noncomputable def fPoly (a b c : ℤ) : Polynomial ℤ :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The quartic `φ(X) = X⁴ - 2bX² - 8cX + b² - 4ac ∈ ℤ[X]`, the numerator of the
duplication formula `x(2P) = φ(x) / (4f(x))`. -/
noncomputable def φPoly (a b c : ℤ) : Polynomial ℤ :=
  X ^ 4 - C (2 * b) * X ^ 2 - C (8 * c) * X + C (b ^ 2 - 4 * a * c)

/-- [P62] Ex 2.11(a): with `D` the discriminant of `f`, there exist polynomials
`F(X)` and `Φ(X)` with integer coefficients, of degrees `3` and `2` respectively,
such that `F(X)f(X) + Φ(X)φ(X) = D`. -/
theorem statement_a (a b c : ℤ) (hns : D a b c ≠ 0) :
    ∃ F Φ : Polynomial ℤ, F.natDegree = 3 ∧ Φ.natDegree = 2 ∧
      F * fPoly a b c + Φ * φPoly a b c = C (D a b c) := by
  sorry

/-- [P62] Ex 2.11(b) (strong form of the Nagell–Lutz theorem): if `P = (x, y)` is
a rational point of finite order on the nonsingular cubic
`y² = x³ + ax² + bx + c` (integer coefficients), then `2P = O` or `y² ∣ D`.

FIDELITY: nonsingularity is `D ≠ 0`; by Nagell–Lutz `y` is an integer, and
"`y² ∣ D`" is encoded as `y.num ^ 2 ∣ D`. -/
theorem statement_b (a b c : ℤ) (hns : D a b c ≠ 0) (x y : ℚ)
    (h : (W a b c).toAffine.Nonsingular x y)
    (hfin : IsOfFinAddOrder (Affine.Point.some x y h)) :
    (2 : ℤ) • (Affine.Point.some x y h) = 0 ∨ y.num ^ 2 ∣ D a b c := by
  sorry

end ST_2_ex2_11

end SilvermanTate_ST_2_ex2_11
