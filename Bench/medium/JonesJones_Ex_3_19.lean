/- @problem
id:          NT-0254
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 3.19
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_3_19.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/264
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_3_19



open scoped BigOperators


/-! ### Exercise 3.19 -/
namespace ENT_3_ex19

/-- (J&J, Ex 3.19)
"An integer is square-free if it is a product of distinct primes. Show that
for each integer $k \ge 1$ there is a set of $k$ consecutive integers, none of
which is square-free."

Mathlib's `Squarefree` on `ℕ` agrees with the book's notion for positive
integers.  The condition `1 ≤ m` rules out the degenerate witness `m = 0`
(Mathlib counts `0` as not squarefree, but `0` is not "a product of primes
each occurring twice" in the book's intended sense). -/
theorem statement (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i < k, ¬ Squarefree (m + i) := by
  sorry

end ENT_3_ex19

end JonesJones_Ex_3_19
