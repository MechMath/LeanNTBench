/- @problem
id:          NT-0023
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex26
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex26.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/32
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 26 -/
namespace Apostol_Ch3_Ex26

/-- (Apostol Ch.3, Ex. 26)
For each $a \in \{1,2,\dots,7\}$ there exists an integer $b$ (depending on $a$) such that,
for all $n$,
\[ \sum_{k=1}^{n}\left[\tfrac{k}{a}\right] = \left[\tfrac{(2n+b)^2}{8a}\right]. \] -/
theorem statement (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 7) :
    ∃ b : ℤ, ∀ n : ℕ,
      ((∑ k ∈ Finset.Icc 1 n, ((k : ℤ) / a))
        = ⌊(((2 * (n : ℤ) + b) ^ 2 : ℤ) : ℝ) / (8 * a)⌋) := by
  sorry

end Apostol_Ch3_Ex26
