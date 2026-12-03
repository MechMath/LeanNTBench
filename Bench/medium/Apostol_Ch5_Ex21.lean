/- @problem
id:          NT-0032
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex21
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/41
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 21 -/

namespace Apostol_Ch5_Ex21

/-- **Exercise 21** (Apostol Ch.5, Ex. 21).
Let `n` be a positive integer which is not a square.  Prove that for every integer
`a` relatively prime to `n` there exist integers `x` and `y` satisfying
`a·x ≡ y (mod n)` with `0 < x < √n` and `0 < |y| < √n`. -/
theorem statement (n : ℕ) (hn : 0 < n) (hns : ¬ ∃ m, n = m ^ 2) (a : ℤ)
    (ha : Int.gcd a (n : ℤ) = 1) :
    ∃ x y : ℤ, a * x ≡ y [ZMOD (n : ℤ)] ∧
      0 < x ∧ (x : ℝ) < Real.sqrt n ∧ 0 < |y| ∧ (|y| : ℝ) < Real.sqrt n := by
  sorry

end Apostol_Ch5_Ex21
