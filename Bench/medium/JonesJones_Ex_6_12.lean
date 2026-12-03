/- @problem
id:          NT-0258
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_6_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/268
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_12



open scoped BigOperators


/-! ### Exercise 6.12 -/
namespace ENT_6_ex12

/-- (J&J Ex 6.12)
"Show that in $U_{2^e}$ ($e \ge 3$), the elements of order $2$ are
$2^{e-1} \pm 1$ and $-1$." -/
theorem statement (e : ℕ) (he : 3 ≤ e) (u : (ZMod (2 ^ e))ˣ) :
    orderOf u = 2 ↔
      (u : ZMod (2 ^ e)) = 2 ^ (e - 1) + 1 ∨
      (u : ZMod (2 ^ e)) = 2 ^ (e - 1) - 1 ∨
      (u : ZMod (2 ^ e)) = -1 := by
  sorry

end ENT_6_ex12

end JonesJones_Ex_6_12
