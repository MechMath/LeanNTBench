/- @problem
id:          NT-0237
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_6_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/247
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_2



open scoped BigOperators


/-! ### Exercise 6.2 -/
namespace ENT_6_ex2

/-- (J&J Ex 6.2)
"Show that if $l$ and $m$ are positive integers with highest common factor
$h$, then $\gcd(2^l - 1, 2^m - 1)$ divides $2^h - 1$."
(Here `h = Nat.gcd l m`; ℕ-subtraction is exact since `2^i ≥ 1`.) -/
theorem statement (l m : ℕ) (hl : 0 < l) (hm : 0 < m) :
    Nat.gcd (2 ^ l - 1) (2 ^ m - 1) ∣ 2 ^ Nat.gcd l m - 1 := by
  sorry

end ENT_6_ex2

end JonesJones_Ex_6_2
