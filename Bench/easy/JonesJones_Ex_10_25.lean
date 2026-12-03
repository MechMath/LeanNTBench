/- @problem
id:          NT-0223
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.25
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_10_25.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/233
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_10_25



open scoped BigOperators

open Filter Topology


/-! ### Exercise 10.25 -/
namespace ENT_10_ex25

/-- **J&J Exercise 10.25.** "Show that a prime `p` can be written in the form
`x² + xy + y²` if and only if `p = 3` or `p ≡ 1 mod (3)`." -/
theorem statement (p : ℕ) (hp : p.Prime) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + y ^ 2) ↔ (p = 3 ∨ p % 3 = 1) := by
  sorry

end ENT_10_ex25

end JonesJones_Ex_10_25
