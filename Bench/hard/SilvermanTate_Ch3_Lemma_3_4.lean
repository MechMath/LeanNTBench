/- @problem
id:          NT-0419
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Lemma.3.4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Ch3_Lemma_3_4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/419
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Lemma_3_4


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Lemma 3.4.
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

namespace Lemma_3_4
/-- (P67, Lemma 3.4, the "weak Mordell–Weil" step).  *Let `C` be a non-singular
cubic curve with integer coefficients, and let `C(ℚ)` be the group of rational
points.  The index `(C(ℚ) : 2C(ℚ))` is finite*, where `2C(ℚ)` is the subgroup
of points that are twice other points.

FIDELITY: `2C(ℚ)` is the range of multiplication by `2` on `C(ℚ)`
(`zsmulAddGroupHom 2`), and finiteness of the index is finiteness of the
quotient group `C(ℚ) ⧸ 2C(ℚ)`. -/
theorem statement (a b c : ℤ) [(cubic a b c).IsElliptic] :
    Finite (Point a b c ⧸ (zsmulAddGroupHom (α := Point a b c) 2).range) := by
  sorry

end Lemma_3_4

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Lemma_3_4
