/- @problem
id:          NT-0264
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/274
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_10



open scoped BigOperators


/-! ### Exercise 6.10 -/
namespace ENT_6_ex10

/-- (J&J Ex 6.10)
"Find an integer which is a primitive root mod $(7^e)$ for all $e \ge 1$."
Answer: `3` works (it is a primitive root mod 7 and mod 49, hence mod every
$7^e$). -/
theorem statement :
    ∀ e : ℕ, 1 ≤ e → orderOf (3 : ZMod (7 ^ e)) = Nat.totient (7 ^ e) := by
  sorry

end ENT_6_ex10

end JonesJones_Ex_6_10
