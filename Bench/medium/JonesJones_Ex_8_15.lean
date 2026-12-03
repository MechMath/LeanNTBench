/- @problem
id:          NT-0261
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_8_15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/271
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_15



open scoped BigOperators


/-! ### Exercise 8.15 -/
namespace ENT_8_ex15

/-- (J&J Ex 8.15)
"Find a simple formula for $\sum_{d \mid n} |\mu(d)|$."
Answer: $2^{\omega(n)}$, where $\omega(n)$ is the number of distinct prime
factors of `n`. -/
theorem statement (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d).natAbs
      = 2 ^ n.primeFactors.card := by
  sorry

end ENT_8_ex15

end JonesJones_Ex_8_15
