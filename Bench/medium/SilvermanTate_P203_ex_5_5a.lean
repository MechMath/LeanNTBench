/- @problem
id:          NT-0405
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P203.ex.5.5a
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P203_ex_5_5a.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/405
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P203_ex_5_5a



/- ═══════════════ P203, Exercise 5.5(a) — x³+y³ = p solvable in ℤ ⟺ p = 3u²+3u+1 ═══════════════ -/

namespace P203_ex_5_5a

/-- **Silverman–Tate, Exercise 5.5(a).** Let `p` be an odd prime. Then the equation `x³ + y³ = p`
has a solution in integers if and only if `p = 3u² + 3u + 1` for some integer `u`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, x ^ 3 + y ^ 3 = (p : ℤ)) ↔ ∃ u : ℤ, (p : ℤ) = 3 * u ^ 2 + 3 * u + 1 := by
  sorry

end P203_ex_5_5a

end SilvermanTate_P203_ex_5_5a
