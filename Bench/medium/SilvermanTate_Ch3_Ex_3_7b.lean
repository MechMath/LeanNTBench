/- @problem
id:          NT-0393
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.7b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_7b.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/393
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_7b


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.7(b).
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

namespace Ex_3_7b
/-- (P112, Exercise 3.7(b)).  *Let `p` be a prime.  The only points of finite
order on the curve `C : y² = x³ + px` are `O` and `T = (0, 0)`.*

FIDELITY: stated as an `↔` (the points of finite order ARE exactly `O` and `T`;
the reverse direction, that `O` and the 2-torsion point `T` have finite order,
is part of the book's "are").  The point `T = (0,0)` is presented as
`Affine.Point.some 0 0 h` for a (provable, since `p ≠ 0`) nonsingularity
witness `h`, quantified existentially so the statement needs no auxiliary
lemma.  The curve `y² = x³ + px` is automatically non-singular
(`Δ = −64p³ ≠ 0`), so no `IsElliptic` hypothesis is carried. -/
theorem statement (p : ℕ) (hp : p.Prime) (P : Point 0 (p : ℤ) 0) :
    IsOfFinAddOrder P ↔
      P = 0 ∨ ∃ h : (cubic 0 (p : ℤ) 0).toAffine.Nonsingular 0 0,
        P = WeierstrassCurve.Affine.Point.some 0 0 h := by
  sorry

end Ex_3_7b

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_7b
