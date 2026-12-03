/- @problem
id:          NT-0021
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/30
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 2 -/
namespace Apostol_Ch3_Ex2

open ArithmeticFunction

/-- `d(n) = σ₀(n)`, the number-of-divisors function. -/
local notation "d" => ArithmeticFunction.sigma 0
/-- Euler's constant `C` (Euler–Mascheroni). -/
noncomputable def eulerC : ℝ := Real.eulerMascheroniConstant

/-- (Apostol Ch.3, Ex. 2)
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{d(n)}{n} = \tfrac12\log^2 x + 2C\log x + O(1), \]
where $C$ is Euler's constant. -/
theorem statement :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((d n : ℝ) / n))
        - (1 / 2) * (Real.log x) ^ 2 - 2 * eulerC * Real.log x)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  sorry

end Apostol_Ch3_Ex2
