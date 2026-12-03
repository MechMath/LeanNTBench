/- @problem
id:          NT-0024
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/33
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 3 -/
namespace Apostol_Ch3_Ex3

open ArithmeticFunction

/-- `d(n) = σ₀(n)`, the number-of-divisors function. -/
local notation "d" => ArithmeticFunction.sigma 0

/-- (Apostol Ch.3, Ex. 3)
If $x \ge 2$ and $\alpha > 0$, $\alpha \ne 1$, then
\[ \sum_{n\le x}\frac{d(n)}{n^{\alpha}}
   = \frac{x^{1-\alpha}\log x}{1-\alpha} + \zeta(\alpha)^2 + O\!\left(x^{1-\alpha}\right). \] -/
theorem statement (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((d n : ℝ) / (n : ℝ) ^ α))
        - (x ^ (1 - α) * Real.log x) / (1 - α) - ((riemannZeta α).re) ^ 2)
      =O[atTop] (fun x : ℝ => x ^ (1 - α)) := by
  sorry

end Apostol_Ch3_Ex3
