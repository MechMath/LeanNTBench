/- @problem
id:          NT-0259
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_6_9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/269
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_9



open scoped BigOperators


/-! ### Exercise 6.9 -/
namespace ENT_6_ex9

/-- (J&J Ex 6.9)
"Show that $2$ is a primitive root mod $(3^e)$ for all $e \ge 1$."
A primitive root mod `n` is an element of multiplicative order φ(n). -/
theorem statement (e : ℕ) (he : 1 ≤ e) :
    orderOf (2 : ZMod (3 ^ e)) = Nat.totient (3 ^ e) := by
  sorry

end ENT_6_ex9

end JonesJones_Ex_6_9
