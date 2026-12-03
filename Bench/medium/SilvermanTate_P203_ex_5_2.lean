/- @problem
id:          NT-0403
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P203.ex.5.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P203_ex_5_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/403
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P203_ex_5_2



/- ═══════════════ P203, Exercise 5.2 — solutions of ax³+bxy² = c satisfy max(|ax²|,|by²|) ≤ 1 + max(|a|,|b|)c² ═══════════════ -/

namespace P203_ex_5_2

/-- **Silverman–Tate, Exercise 5.2.** Let `a, b, c` be non-zero integers, and suppose that
`(x, y)` is a solution in integers to the equation `ax³ + bxy² = c`. Then
`max {|ax²|, |by²|} ≤ 1 + max {|a|, |b|} · c²`. -/
theorem statement (a b c x y : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * x ^ 3 + b * x * y ^ 2 = c) :
    max |a * x ^ 2| |b * y ^ 2| ≤ 1 + max |a| |b| * c ^ 2 := by
  sorry

end P203_ex_5_2

end SilvermanTate_P203_ex_5_2
