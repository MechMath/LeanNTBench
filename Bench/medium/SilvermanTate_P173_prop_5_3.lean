/- @problem
id:          NT-0402
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P173.prop.5.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P173_prop_5_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/402
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P173_prop_5_3



/- ═══════════════ P173, Proposition 5.3 — for every N there is m with ≥ N integer points on x³+y³ = m ═══════════════ -/

namespace P173_prop_5_3

/-- **Silverman–Tate, Proposition 5.3.** For every integer `N ≥ 1` there is an integer `m ≥ 1`
such that the cubic curve `x³ + y³ = m` has at least `N` points with integer coordinates.

FIDELITY: "has at least `N` integer points" is encoded as the existence of a `Finset` of `N` or
more distinct integer pairs, each solving the equation; this is equivalent to the solution set
having at least `N` elements and avoids `Set.ncard` degeneracies. -/
theorem statement (N : ℕ) (hN : 1 ≤ N) :
    ∃ m : ℤ, 1 ≤ m ∧ ∃ S : Finset (ℤ × ℤ),
      N ≤ S.card ∧ ∀ P ∈ S, P.1 ^ 3 + P.2 ^ 3 = m := by
  sorry

end P173_prop_5_3

end SilvermanTate_P173_prop_5_3
