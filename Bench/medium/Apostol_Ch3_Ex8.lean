/- @problem
id:          NT-0027
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/36
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 8 -/
namespace Apostol_Ch3_Ex8

/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient

/-- (Apostol Ch.3, Ex. 8)
If $\alpha \le 1$ and $x \ge 2$ then
\[ \sum_{n\le x}\frac{\varphi(n)}{n^{\alpha}}
   = \frac{x^{2-\alpha}}{2-\alpha}\cdot\frac{1}{\zeta(2)} + O\!\left(x^{1-\alpha}\log x\right). \] -/
theorem statement (α : ℝ) (hα : α ≤ 1) :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((φ n : ℝ) / (n : ℝ) ^ α))
        - (x ^ (2 - α) / (2 - α)) * (1 / (riemannZeta 2).re))
      =O[atTop] (fun x : ℝ => x ^ (1 - α) * Real.log x) := by
  sorry

end Apostol_Ch3_Ex8
