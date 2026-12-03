/- @problem
id:          NT-0410
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.1.ex1.9b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_1_ex1_9b.lean
status:      in-review
targets:     statement_nine_points, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/410
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_1_ex1_9b



/- ═══════════════ [P29] Ex 1.9b — every cubic through the eight points P₁,…,P₈ of C₁ ∩ C₂ also passes through (0,0) ═══════════════ -/

namespace ST_1_ex1_9b

open MvPolynomial

/-!
The two cubics
  `C₁ : x³ + 2y³ - x - 2y = 0`,  `C₂ : 2x³ - y³ - 2x + y = 0`
meet in nine points `{(0,0), P₁, …, P₈}` (in fact the nine points `{-1,0,1}²`, all
rational). A "cubic curve" through `P₁, …, P₈` is encoded as a NONZERO polynomial
`g` in two variables of total degree at most `3` vanishing at every common zero of
`C₁` and `C₂` other than the origin; the claim is that `g` also vanishes at `(0,0)`.

FIDELITY:
* we work over `ℝ` (the book's plane curves are real/complex; the intersection
  points are in fact rational, and the statement over `ℝ` subsumes the statement
  for rational cubics);
* "cubic curve" is parametrized as a nonzero polynomial of total degree `≤ 3`
  (allowing degenerate cubics only strengthens the statement);
* the eight points `P₁, …, P₈` are described as the common zeros of `C₁`, `C₂`
  other than `(0,0)`; the companion `statement_nine_points` records that this
  intersection consists of exactly nine points including the origin, as asserted
  in the source.

Variables: `X 0 = x`, `X 1 = y`.
-/

/-- `C₁ : x³ + 2y³ - x - 2y`. -/
noncomputable def C1 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 3 + 2 * X 1 ^ 3 - X 0 - 2 * X 1

/-- `C₂ : 2x³ - y³ - 2x + y`. -/
noncomputable def C2 : MvPolynomial (Fin 2) ℝ :=
  2 * X 0 ^ 3 - X 1 ^ 3 - 2 * X 0 + X 1

/-- The intersection `C₁ ∩ C₂` in the affine plane. -/
def intersectionSet : Set (ℝ × ℝ) :=
  {P | eval ![P.1, P.2] C1 = 0 ∧ eval ![P.1, P.2] C2 = 0}

/-- The setup of Ex 1.9b: `C₁` and `C₂` meet in exactly nine points, among them
`(0,0)` (so the other eight are the `P₁, …, P₈` of the source). -/
theorem statement_nine_points :
    ((0, 0) : ℝ × ℝ) ∈ intersectionSet ∧ intersectionSet.ncard = 9 := by
  sorry

/-- [P29] Ex 1.9b: if a cubic curve `g = 0` (a nonzero polynomial of total degree
`≤ 3`) passes through the eight intersection points `P₁, …, P₈` of `C₁` and `C₂`
other than the origin, then it must also pass through the ninth point `(0,0)`. -/
theorem statement (g : MvPolynomial (Fin 2) ℝ) (hg : g ≠ 0)
    (hdeg : g.totalDegree ≤ 3)
    (hvanish : ∀ P ∈ intersectionSet, P ≠ (0, 0) → eval ![P.1, P.2] g = 0) :
    eval ![(0 : ℝ), 0] g = 0 := by
  sorry

end ST_1_ex1_9b

end SilvermanTate_ST_1_ex1_9b
