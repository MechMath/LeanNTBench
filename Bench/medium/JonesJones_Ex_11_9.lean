/- @problem
id:          NT-0253
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_11_9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/263
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_11_9



open scoped BigOperators

open Filter Topology


/-! ### Exercise 11.9 -/
namespace ENT_11_ex9

/-- **J&J Exercise 11.9.** "Prove that there are no positive integer solutions
of the Diophantine equation $x^{4} - y^{4} = z^{2}$."

Stated over `ℤ` with positivity hypotheses (avoiding truncated `ℕ`
subtraction). -/
theorem statement :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 - y ^ 4 = z ^ 2 := by
  sorry

end ENT_11_ex9

end JonesJones_Ex_11_9
