/- @problem
id:          NT-0022
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex24
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex24.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/31
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 24 -/
namespace Apostol_Ch3_Ex24

/-- (Apostol Ch.3, Ex. 24)
For $x \ge 1$,
\[ \sum_{n\le x}\left[\sqrt{\tfrac{x}{n}}\right] = \sum_{n\le \sqrt{x}}\left[\tfrac{x}{n^2}\right]. \] -/
theorem statement (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ⌊Real.sqrt (x / n)⌋₊)
      = ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ⌊x / (n : ℝ) ^ 2⌋₊ := by
  sorry

end Apostol_Ch3_Ex24
