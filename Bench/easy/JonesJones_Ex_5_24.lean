/- @problem
id:          NT-0235
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 5.24
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_5_24.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/245
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_5_24



open scoped BigOperators


/-! ### Exercise 5.24 -/
namespace ENT_5_ex24

/-- (J&J, Ex 5.24(a))
"Find all $n$ such that $\phi(n) = n/2$."

Canonical answer: $n = 2^k$ with $k \ge 1$.  The equation is stated
multiplicatively as `2 * φ(n) = n` (exact rational equality $\phi(n) = n/2$),
avoiding `ℕ`-division junk values; `n` ranges over positive integers. -/
theorem statement_a (n : ℕ) (hn : 1 ≤ n) :
    2 * Nat.totient n = n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  sorry

/-- (J&J, Ex 5.24(b))
"Find all $n$ such that $\phi(n) = n/3$."

Canonical answer: $n = 2^a 3^b$ with $a, b \ge 1$.  Stated as `3 * φ(n) = n`. -/
theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    3 * Nat.totient n = n ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = 2 ^ a * 3 ^ b := by
  sorry

end ENT_5_ex24

end JonesJones_Ex_5_24
