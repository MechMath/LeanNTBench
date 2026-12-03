/- @problem
id:          NT-0401
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P172.prop.5.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P172_prop_5_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/401
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P172_prop_5_2



/- ═══════════════ P172, Proposition 5.2 — integer solutions of x³+y³ = m satisfy max(|x|,|y|) ≤ 2√(m/3) ═══════════════ -/

namespace P172_prop_5_2

/-- **Silverman–Tate, Proposition 5.2.** Let `m ≥ 1` be an integer. Then every solution to the
equation `x³ + y³ = m` in integers `x, y ∈ ℤ` satisfies `max {|x|, |y|} ≤ 2√(m/3)`. -/
theorem statement (m : ℤ) (hm : 1 ≤ m) (x y : ℤ) (hxy : x ^ 3 + y ^ 3 = m) :
    ((max |x| |y| : ℤ) : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / 3) := by
  sorry

end P172_prop_5_2

end SilvermanTate_P172_prop_5_2
