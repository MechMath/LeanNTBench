/- @problem
id:          NT-0030
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex14
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/39
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch5_Ex14

/-- **Exercise 14** (Apostol Ch.5, Ex. 14).
Let `a`, `b`, and `x₀` be positive integers and define `xₙ = a·xₙ₋₁ + b`
for `n = 1, 2, …`.  Prove that not all the `xₙ` can be primes.

Formalization: the sequence `x : ℕ → ℕ` has `x 0 = x₀` and obeys the recurrence
`x n = a · x (n-1) + b` for every `n ≥ 1`; the conclusion is that some term
`x n` fails to be prime. -/
theorem statement (a b x₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x₀)
    (x : ℕ → ℕ) (hx0 : x 0 = x₀)
    (hrec : ∀ n, 1 ≤ n → x n = a * x (n - 1) + b) :
    ∃ n, ¬ (x n).Prime := by
  sorry

end Apostol_Ch5_Ex14
