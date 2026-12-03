/- @problem
id:          NT-0394
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.7c
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_7c.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/394
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_7c


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.7(c).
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

namespace Ex_3_7c
/-- (P112, Exercise 3.7(c)).  *Let `D ≠ 0` be an integer.  The points of finite
order on the curve `y² = x³ + Dx` form the group:*

* `ℤ/4ℤ`         *if `D = 4d⁴` for some (integer) `d`;*
* `ℤ/2ℤ ⊕ ℤ/2ℤ`  *if `D = −d²` for some (integer) `d`;*
* `ℤ/2ℤ`         *otherwise.*

EDITORIAL CORRECTION (2026-10-11): the printed negative-fourth-power branch
is false at D = -4. We use a negative square, as in the same book, Exercise
4.9(b), pp. 160–161, after removing fourth-power factors. This is an explicit
benchmark revision, not a verbatim transcription or an author-issued erratum.
The task remains the full torsion classification for every nonzero integer D.

FIDELITY:
* the torsion subgroup is `AddCommGroup.torsion (Point 0 D 0)` (the subgroup of
  points of finite order), and "`≅`" is `Nonempty (· ≃+ ·)`;
* per the book's convention the case split is on whether `D` has the stated
  form *for some integer `d`*; "otherwise" means `D` is of neither form (the
  first two cases are mutually exclusive since `D ≠ 0`);
* the curve is automatically non-singular (`Δ = −64D³ ≠ 0` as `D ≠ 0`), so no
  `IsElliptic` hypothesis is carried. -/
theorem statement (D : ℤ) (hD : D ≠ 0) :
    ((∃ d : ℤ, D = 4 * d ^ 4) →
      Nonempty (AddCommGroup.torsion (Point 0 D 0) ≃+ ZMod 4)) ∧
    ((∃ d : ℤ, D = -d ^ 2) →
      Nonempty (AddCommGroup.torsion (Point 0 D 0) ≃+ (ZMod 2 × ZMod 2))) ∧
    ((¬ ∃ d : ℤ, D = 4 * d ^ 4) → (¬ ∃ d : ℤ, D = -d ^ 2) →
      Nonempty (AddCommGroup.torsion (Point 0 D 0) ≃+ ZMod 2)) := by
  sorry

end Ex_3_7c

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_7c
