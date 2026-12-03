/- @problem
id:          NT-0060
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/69
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 15 (Apostol Ch.4, Ex. 15) -/

namespace Apostol_Ch4_Ex15

/-- Every interval `[a, b]` with `0 < a < b` contains a rational number of the form
`p/q`, where `p` and `q` are primes.  (Apostol Ch.4, Ex. 15)

We state: there exist primes `p, q` with `a ≤ p/q ≤ b`. -/
theorem statement (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a ≤ (p : ℝ) / q ∧ (p : ℝ) / q ≤ b := by
  sorry

end Apostol_Ch4_Ex15
