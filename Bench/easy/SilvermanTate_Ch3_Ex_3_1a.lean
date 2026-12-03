/- @problem
id:          NT-0389
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.1a
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/SilvermanTate_Ch3_Ex_3_1a.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/389
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_1a


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.1(a).
Shared "height shell" (outer namespace setup) is carried verbatim as a dependency.
-/

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

/-- The naive height of a rational number: `H(p/q) = max(|p|, |q|)` for `p/q`
in lowest terms (`Rat.num`, `Rat.den` are reduced with `den > 0`). -/
def H (x : ℚ) : ℕ := max x.num.natAbs x.den

namespace Ex_3_1a
/-- (P111, Exercise 3.1(a)).  *The set of rational numbers `x` with height
`H(x) ≤ κ` contains at most `2κ² + κ` elements.*

FIDELITY: the source text reads "height `H(x)` less than `κ`"; following the
benchmark convention we state it with `H(x) ≤ κ` (the sharper reading, under
which the bound `2κ² + κ` is the natural count `κ·(2κ+1)`; the strict-inequality
version is an immediate consequence).  Both finiteness and the cardinality bound
are asserted, so that `Set.ncard` carries its genuine meaning (no junk-value
vacuity). -/
theorem statement (κ : ℕ) :
    {x : ℚ | H x ≤ κ}.Finite ∧ {x : ℚ | H x ≤ κ}.ncard ≤ 2 * κ ^ 2 + κ := by
  sorry

end Ex_3_1a

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_1a
