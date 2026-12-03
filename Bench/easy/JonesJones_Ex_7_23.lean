/- @problem
id:          NT-0240
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_23.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/250
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_23



open scoped BigOperators


/-! ### Exercise 7.23 -/
namespace ENT_7_ex23

/-- (J&J Ex 7.23)
"Show that if $n > 2$ then a quadratic residue mod $(n)$ cannot also be a
primitive root mod $(n)$."
(A quadratic residue mod `n` is a unit that is a square; a primitive root is
an element of order φ(n).) -/
theorem statement (n : ℕ) (hn : 2 < n) (a : ZMod n) (ha : IsUnit a)
    (hsq : IsSquare a) : orderOf a ≠ Nat.totient n := by
  sorry

end ENT_7_ex23

end JonesJones_Ex_7_23
