/- @problem
id:          NT-0001
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex25
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Apostol_Ch3_Ex25.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/10
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 25 -/
namespace Apostol_Ch3_Ex25

/-- (Apostol Ch.3, Ex. 25)
For every $n$,
\[ \sum_{k=1}^{n}\left[\tfrac{k}{2}\right] = \left[\tfrac{n^2}{4}\right]
   \quad\text{and}\quad
   \sum_{k=1}^{n}\left[\tfrac{k}{3}\right] = \left[\tfrac{n(n-1)}{6}\right]. \] -/
theorem statement (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k / 2) = (n ^ 2) / 4)
      ∧ (∑ k ∈ Finset.Icc 1 n, (k / 3) = (n * (n - 1)) / 6) := by
  sorry

end Apostol_Ch3_Ex25
