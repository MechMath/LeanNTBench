/- @problem
id:          NT-0019
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex10
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/28
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 10 -/
namespace Apostol_Ch3_Ex10

/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient

/-- (Apostol Ch.3, Ex. 10)
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{1}{\varphi(n)} = O(\log x). \] -/
theorem statement :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (φ n : ℝ)))
      =O[atTop] (fun x : ℝ => Real.log x) := by
  sorry

end Apostol_Ch3_Ex10
