/- @problem
id:          NT-0025
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex4.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/34
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 4 -/
namespace Apostol_Ch3_Ex4

open ArithmeticFunction

/-- The Möbius function `μ`. -/
local notation "μ" => ArithmeticFunction.moebius

/-- (Apostol Ch.3, Ex. 4(a))
If $x \ge 2$ then
\[ \sum_{n\le x}\mu(n)\left[\frac{x}{n}\right]^2 = \frac{x^2}{\zeta(2)} + O(x\log x). \] -/
theorem statement_a :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * (⌊x / n⌋₊ : ℝ) ^ 2)
        - x ^ 2 / (riemannZeta 2).re)
      =O[atTop] (fun x : ℝ => x * Real.log x) := by
  sorry

/-- (Apostol Ch.3, Ex. 4(b))
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{\mu(n)}{n}\left[\frac{x}{n}\right] = \frac{x}{\zeta(2)} + O(\log x). \] -/
theorem statement_b :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℝ) / n) * (⌊x / n⌋₊ : ℝ))
        - x / (riemannZeta 2).re)
      =O[atTop] (fun x : ℝ => Real.log x) := by
  sorry

end Apostol_Ch3_Ex4
