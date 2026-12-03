/- @problem
id:          NT-0262
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.10
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_9_10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/272
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_10



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.10 -/
namespace ENT_9_ex10

/-- **J&J Exercise 9.10.** "[Here `τ(n)` denotes the number of (positive) divisors
of `n`.]  Show that $\sum_{n=1}^{\infty}\tau(n)/n^{s}=\zeta(s)^{2}$ for all
`s > 1`."

`τ = σ₀` is `ArithmeticFunction.sigma 0` in Mathlib. -/
theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.sigma 0 n : ℂ)) s
      = riemannZeta s ^ 2 := by
  sorry

end ENT_9_ex10

end JonesJones_Ex_9_10
