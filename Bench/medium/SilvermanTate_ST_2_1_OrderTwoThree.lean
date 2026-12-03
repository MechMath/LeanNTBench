/- @problem
id:          NT-0411
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.1.OrderTwoThree
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_1_OrderTwoThree.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/411
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_1_OrderTwoThree



/- ═══════════════ [P37] Theorem 2.1 — points of order two and three on y² = x³ + ax² + bx + c ═══════════════ -/

namespace ST_2_1_OrderTwoThree

open scoped Classical
open WeierstrassCurve Polynomial

/-!
The nonsingular cubic `C : y² = f(x) = x³ + ax² + bx + c` over `ℂ`.

NOTE (per the source): parts (b) and (d) count COMPLEX points, so the whole item
is stated over `ℂ`. Nonsingularity is encoded literally as the book's
parenthetical definition: `f` does not have a double (complex) root, i.e.
`Squarefree f`.

FIDELITY: the group of points is Mathlib's `W.toAffine.Point` (affine nonsingular
points plus the point at infinity `O = 0`); "order" is `addOrderOf`; "points of
order dividing `m`" form the kernel of multiplication by `m`, encoded as the
additive subgroup `(zsmulAddGroupHom m).ker`.
-/

/-- The curve `y² = x³ + ax² + bx + c` as a Weierstrass curve over `ℂ`. -/
noncomputable def W (a b c : ℂ) : WeierstrassCurve ℂ := ⟨0, a, 0, b, c⟩

/-- The cubic `f(x) = x³ + ax² + bx + c`. -/
noncomputable def f (a b c : ℂ) : Polynomial ℂ :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The polynomial `ψ₃(x) = 3x⁴ + 4ax³ + 6bx² + 12cx + (4ac - b²)`. -/
noncomputable def ψ₃ (a b c : ℂ) : Polynomial ℂ :=
  3 * X ^ 4 + 4 * C a * X ^ 3 + 6 * C b * X ^ 2 + 12 * C c * X + C (4 * a * c - b ^ 2)

/-- The subgroup of points `P` of `C` with `m • P = O`, i.e. of order dividing `m`. -/
noncomputable def divisionPoints (a b c : ℂ) (m : ℤ) :
    AddSubgroup (W a b c).toAffine.Point :=
  (zsmulAddGroupHom m).ker

/-- [P37] Theorem 2.1(a): a point `P = (x, y) ≠ O` on `C` has order two if and
only if `y = 0`. -/
theorem statement_a (a b c : ℂ) (hns : Squarefree (f a b c)) (x y : ℂ)
    (h : (W a b c).toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some x y h) = 2 ↔ y = 0 := by
  sorry

/-- [P37] Theorem 2.1(b): `C` has exactly four points of order dividing two, and
these four points form a group that is a product of two cyclic groups of order two. -/
theorem statement_b (a b c : ℂ) (hns : Squarefree (f a b c)) :
    Nat.card (divisionPoints a b c 2) = 4 ∧
      Nonempty (divisionPoints a b c 2 ≃+ ZMod 2 × ZMod 2) := by
  sorry

/-- [P37] Theorem 2.1(c): a point `P = (x, y) ≠ O` on `C` has order three if and
only if `x` is a root of `ψ₃(x) = 3x⁴ + 4ax³ + 6bx² + 12cx + 4ac - b²`. -/
theorem statement_c (a b c : ℂ) (hns : Squarefree (f a b c)) (x y : ℂ)
    (h : (W a b c).toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some x y h) = 3 ↔ (ψ₃ a b c).IsRoot x := by
  sorry

/-- [P37] Theorem 2.1(d): `C` has exactly nine points of order dividing three, and
these nine points form a group that is a product of two cyclic groups of order three. -/
theorem statement_d (a b c : ℂ) (hns : Squarefree (f a b c)) :
    Nat.card (divisionPoints a b c 3) = 9 ∧
      Nonempty (divisionPoints a b c 3 ≃+ ZMod 3 × ZMod 3) := by
  sorry

end ST_2_1_OrderTwoThree

end SilvermanTate_ST_2_1_OrderTwoThree
