/- @problem
id:          NT-0011
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex3.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/20
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.3 -/
namespace Apostol_Ch11_Ex3

/-- Exercise 3.
* (a) The series `∑ n^{-1-it}` has bounded partial sums if `t ≠ 0`. (When `t = 0`
  the partial sums are unbounded — the harmonic series — which is the negation of
  boundedness; we record the substantive `t ≠ 0` claim.)
* (b) The series `∑ n^{-1-it}` diverges for all real `t`; i.e. the Dirichlet
  series for `ζ(s)` diverges everywhere on the line `σ = 1`.

Here `∑ n^{-1-it}` is the Dirichlet series with all coefficients `1` evaluated at
`s = 1 + it`; "diverges" is failure of summability of the terms
`n ↦ n^{-(1+it)}`.

In LaTeX:
(a) `t\neq 0 \implies \exists M,\ \forall N,\ \bigl|\sum_{n=1}^{N} n^{-1-it}\bigr|\le M`;
(b) `\forall t,\ \sum n^{-1-it}` diverges.

(Apostol Ch.11, Ex. 3) -/
theorem statement_a {t : ℝ} (ht : t ≠ 0) :
    ∃ M : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + t * Complex.I))‖ ≤ M := by
  sorry

theorem statement_b (t : ℝ) :
    ¬ Summable
        (fun n : ℕ => LSeries.term (fun _ => (1 : ℂ)) (1 + t * Complex.I) n) := by
  sorry

end Apostol_Ch11_Ex3
