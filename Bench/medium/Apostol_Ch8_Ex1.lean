/- @problem
id:          NT-0039
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/48
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped Real
open Complex

/-! ### Exercise 8.1 -/
namespace Apostol_Ch8_Ex1

/-- Exercise 8.1.  Let `x = e^{2πi/n}` (with `n ≥ 2`, so that `x ≠ 1`).  Then
`∑_{k=1}^{n-1} k · x^k = n / (x - 1)`.

In LaTeX: with `x = e^{2\pi i/n}`,
`\sum_{k=1}^{n-1} k x^{k} = \dfrac{n}{x-1}`.

(Apostol Ch.8, Ex. 1) -/
theorem statement (n : ℕ) (hn : 2 ≤ n) (x : ℂ)
    (hx : x = Complex.exp (2 * π * I / (n : ℂ))) :
    (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * x ^ k) = (n : ℂ) / (x - 1) := by
  sorry

end Apostol_Ch8_Ex1
