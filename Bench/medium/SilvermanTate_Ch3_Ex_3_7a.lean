/- @problem
id:          NT-0392
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.7a
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_7a.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/392
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_7a


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.7(a).
Shared "height shell" (outer namespace setup) is carried verbatim as a dependency.
-/

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

/-- The cubic curve `C : y² = x³ + a x² + b x + c` with integer coefficients
`a, b, c`, as a Weierstrass curve over `ℚ` (`a₁ = a₃ = 0`, `a₂ = a`, `a₄ = b`,
`a₆ = c`). -/
def cubic (a b c : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (a : ℚ)
  a₃ := 0
  a₄ := (b : ℚ)
  a₆ := (c : ℚ)

/-- `C(ℚ)`: the group of rational points of `C` (nonsingular affine points and
the point at infinity `O = 0`). -/
abbrev Point (a b c : ℤ) : Type := (cubic a b c).toAffine.Point

namespace Ex_3_7a
/-- (P112, Exercise 3.7(a)).  *Let `C` be the non-singular cubic
`y² = x³ + ax² + bx` with `a, b ∈ ℤ` (the curve `cubic a b 0`), and let
`P = (x, y) ∈ C(ℚ)` be a point of finite order with `y ≠ 0`.  Then `x` divides
`b`, and the quantity `x + a + b/x` is a perfect square.*

FIDELITY:
* "`x` divides `b`" presupposes `x ∈ ℤ` (which holds for torsion points by the
  Nagell–Lutz theorem of Chapter 2); we encode the conclusion as
  `∃ n : ℤ, x = n ∧ n ∣ b`, which carries both the integrality and the
  divisibility.
* "perfect square" is encoded as the square of a rational
  (`∃ r : ℚ, x + a + b/x = r²`); since `x ∣ b` makes `x + a + b/x` an integer,
  this is equivalent to being the square of an integer.
* `y ≠ 0` forces `x ≠ 0` (the only point with `x = 0` is `(0,0)`), so the
  division `b / x` is genuine. -/
theorem statement (a b : ℤ) [(cubic a b 0).IsElliptic]
    (x y : ℚ) (h : (cubic a b 0).toAffine.Nonsingular x y)
    (hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h))
    (hy : y ≠ 0) :
    (∃ n : ℤ, x = (n : ℚ) ∧ n ∣ b) ∧
    (∃ r : ℚ, x + (a : ℚ) + (b : ℚ) / x = r ^ 2) := by
  sorry

end Ex_3_7a

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_7a
