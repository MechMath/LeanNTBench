/- @problem
id:          NT-0238
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.11
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/248
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_11



open scoped BigOperators


/-! ### Exercise 7.11 -/
namespace ENT_7_ex11

instance : Fact (Nat.Prime 383) := ⟨by norm_num⟩

/-- (J&J Ex 7.11)
"Is $219$ a quadratic residue mod $(383)$?"
Answer: yes — the Legendre symbol $(219/383) = 1$. -/
theorem statement : legendreSym 383 219 = 1 := by
  sorry

end ENT_7_ex11

end JonesJones_Ex_7_11
