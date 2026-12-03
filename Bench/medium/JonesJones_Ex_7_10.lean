/- @problem
id:          NT-0260
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.10
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_7_10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/270
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_10



open scoped BigOperators


/-! ### Exercise 7.10 -/
namespace ENT_7_ex10

/-- (J&J Ex 7.10)
"For which primes $p$ is $-2 \in Q_p$?"
Answer: for the odd primes with $p \equiv 1$ or $3 \pmod 8$.
(For odd `p`, `-2` is a unit mod `p`, so membership in `Q_p` is exactly
`IsSquare (-2 : ZMod p)`.) -/
theorem statement (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  sorry

end ENT_7_ex10

end JonesJones_Ex_7_10
