/- @problem
id:          NT-0230
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 2.9
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_2_9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/240
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_2_9



open scoped BigOperators


/-! ### Exercise 2.9 -/
namespace ENT_2_ex9

/-- (J&J, Ex 2.9)
"Show that if $a \ge 2$ and $a^m + 1$ is prime (for instance $37 = 6^2 + 1$),
then $a$ is even and $m$ is a power of $2$."

The book does not explicitly quantify `m`; the intended reading (consistent
with the example $37 = 6^2+1$ and the Fermat-number context of J&J §2.4) is
`m ≥ 1`, which we take as a hypothesis (for `m = 0` the statement would be
false: $3^0 + 1 = 2$ is prime but $3$ is odd). -/
theorem statement (a m : ℕ) (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hprime : Nat.Prime (a ^ m + 1)) :
    2 ∣ a ∧ ∃ j : ℕ, m = 2 ^ j := by
  sorry

end ENT_2_ex9

end JonesJones_Ex_2_9
