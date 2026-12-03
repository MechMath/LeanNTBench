/- @problem
id:          NT-0418
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Ch3_Ex_3_8.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/418
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_8


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.8.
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

/-- The rank of `C(ℚ)`: the free rank of the (finitely generated, by
Mordell–Weil) abelian group `C(ℚ)`, encoded as `dim_ℚ (ℚ ⊗_ℤ C(ℚ))` —
tensoring with `ℚ` kills the torsion and leaves the free rank. -/
noncomputable def curveRank (a b c : ℤ) : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Point a b c))

/- ═══════════════ P112, Ex 3.8 — rank of C_p : y² = x³ + px ═══════════════ -/

namespace Ex_3_8

/-!
FIDELITY (rank statements): the rank of `C_p(ℚ)` is `curveRank 0 p 0 =
dim_ℚ (ℚ ⊗_ℤ C_p(ℚ))`.  Each part carries the hypothesis
`hfg : AddGroup.FG (C_p(ℚ))` — the Mordell–Weil theorem, proved in this very
chapter of the book and tacitly presupposed by the notion of "rank".  With it,
`ℚ ⊗_ℤ C_p(ℚ)` is finite-dimensional and `Module.finrank` is the genuine free
rank (without it, `finrank`'s junk value `0` could trivialize the inequalities).
The curve `y² = x³ + px` is automatically non-singular, so no `IsElliptic`
hypothesis is carried.
-/

/-- (P112, Exercise 3.8(a)).  *For a prime `p`, the rank of
`C_p : y² = x³ + px` is either `0`, `1`, or `2`* — i.e. `rank C_p ≤ 2`. -/
theorem statement_a (p : ℕ) (hp : p.Prime)
    (hfg : AddGroup.FG (Point 0 (p : ℤ) 0)) :
    curveRank 0 (p : ℤ) 0 ≤ 2 := by
  sorry

/-- (P112, Exercise 3.8(b)).  *If `p ≡ 7 (mod 16)`, then `C_p : y² = x³ + px`
has rank `0`.* -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hp16 : p ≡ 7 [MOD 16])
    (hfg : AddGroup.FG (Point 0 (p : ℤ) 0)) :
    curveRank 0 (p : ℤ) 0 = 0 := by
  sorry

/-- (P112, Exercise 3.8(c)).  *If `p ≡ 3 (mod 16)`, then `C_p : y² = x³ + px`
has rank either `0` or `1`* — i.e. `rank C_p ≤ 1`. -/
theorem statement_c (p : ℕ) (hp : p.Prime) (hp16 : p ≡ 3 [MOD 16])
    (hfg : AddGroup.FG (Point 0 (p : ℤ) 0)) :
    curveRank 0 (p : ℤ) 0 ≤ 1 := by
  sorry

end Ex_3_8

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_8
