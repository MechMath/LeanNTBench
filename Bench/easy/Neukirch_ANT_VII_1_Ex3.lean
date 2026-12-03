/- @problem
id:          NT-0362
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 1.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_VII_1_Ex3.lean
status:      in-review
targets:     exercise_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/371
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_1_Ex3




namespace Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

/-- Exercise 3.  `Bₖ(x+1) − Bₖ(x) = k·x^{k−1}` (the forward-difference identity
for the Bernoulli polynomials; verified at `k = 0, 1, 2`). -/
theorem exercise_1_3 (k : ℕ) (x : ℚ) :
    (Polynomial.bernoulli k).eval (x + 1) - (Polynomial.bernoulli k).eval x =
      (k : ℚ) * x ^ (k - 1) := by
  sorry

end Neukirch.Chapter7.Section1

end Neukirch_ANT_VII_1_Ex3
