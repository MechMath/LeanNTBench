/- @problem
id:          NT-0046
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/55
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 6 -/

namespace Apostol_Ch9_Ex6

/-- **Exercise 6** (Apostol Ch.9, Ex. 6).
Use Exercise 5 to show that for every prime `p` there exist integers `x` and `y`
such that `x² + y² + 1 ≡ 0 (mod p)`. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ, (x ^ 2 + y ^ 2 + 1) ≡ 0 [ZMOD (p : ℤ)] := by
  sorry

end Apostol_Ch9_Ex6
