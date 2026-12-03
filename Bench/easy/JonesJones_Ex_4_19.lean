/- @problem
id:          NT-0233
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.19
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_4_19.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/243
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_4_19



open scoped BigOperators


/-! ### Exercise 4.19 -/
namespace ENT_4_ex19

/-- (J&J, Ex 4.19)
"Find all the roots of $x^{18} + 4x^{14} + 3x + 10 \equiv 0$ mod $(21)$."

Canonical answer: the roots mod $21$ are exactly the classes of
$5, 10, 17, 19$ (via mod 3: $x \equiv 1, 2$; mod 7: $x \equiv 3, 5$; CRT). -/
theorem statement (x : ZMod 21) :
    x ^ 18 + 4 * x ^ 14 + 3 * x + 10 = 0 ↔
      x ∈ ({5, 10, 17, 19} : Finset (ZMod 21)) := by
  sorry

end ENT_4_ex19

end JonesJones_Ex_4_19
