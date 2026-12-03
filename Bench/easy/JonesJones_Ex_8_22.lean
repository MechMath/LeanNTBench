/- @problem
id:          NT-0245
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.22
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_22.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/255
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_22



open scoped BigOperators


/-! ### Exercise 8.22 -/
namespace ENT_8_ex22

/-- (J&J Ex 8.22)
"Show that $\mu(n)$ is the sum of the primitive complex $n$-th roots of $1$."
(`primitiveRoots n ℂ` is the finset of `z ∈ ℂ` with `z^n = 1` and `z^m ≠ 1`
for `1 ≤ m < n`.) -/
theorem statement (n : ℕ) (hn : 1 ≤ n) :
    ∑ z ∈ primitiveRoots n ℂ, z = (ArithmeticFunction.moebius n : ℂ) := by
  sorry

end ENT_8_ex22

end JonesJones_Ex_8_22
