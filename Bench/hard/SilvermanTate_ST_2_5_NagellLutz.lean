/- @problem
id:          NT-0429
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.5.NagellLutz
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_ST_2_5_NagellLutz.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/429
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_5_NagellLutz



/- ═══════════════ [P56] Theorem 2.5 — Nagell–Lutz: torsion points are integral with y = 0 or y ∣ D ═══════════════ -/

namespace ST_2_5_NagellLutz

open WeierstrassCurve

/-- The curve `y² = x³ + ax² + bx + c` (integer coefficients) over `ℚ`. -/
def W (a b c : ℤ) : WeierstrassCurve ℚ := ⟨0, a, 0, b, c⟩

/-- The discriminant `D = -4a³c + a²b² + 18abc - 4b³ - 27c²`. -/
def D (a b c : ℤ) : ℤ :=
  -4 * a ^ 3 * c + a ^ 2 * b ^ 2 + 18 * a * b * c - 4 * b ^ 3 - 27 * c ^ 2

/-- [P56] Theorem 2.5 (Nagell–Lutz): let `y² = f(x) = x³ + ax² + bx + c` be a
nonsingular cubic curve with integer coefficients `a, b, c`, and let `D` be the
discriminant of `f`. If `P = (x, y)` is a rational point of finite order, then `x`
and `y` are integers, and either `y = 0`, in which case `P` has order two, or else
`y` divides `D`.

FIDELITY: nonsingularity is `D ≠ 0`; "`x`, `y` are integers" is
`x.den = 1 ∧ y.den = 1`; "`y ∣ D`" for the (integral) rational `y` is `y.num ∣ D`. -/
theorem statement (a b c : ℤ) (hns : D a b c ≠ 0) (x y : ℚ)
    (h : (W a b c).toAffine.Nonsingular x y)
    (hfin : IsOfFinAddOrder (Affine.Point.some x y h)) :
    x.den = 1 ∧ y.den = 1 ∧
      ((y = 0 ∧ addOrderOf (Affine.Point.some x y h) = 2) ∨ y.num ∣ D a b c) := by
  sorry

end ST_2_5_NagellLutz

end SilvermanTate_ST_2_5_NagellLutz
