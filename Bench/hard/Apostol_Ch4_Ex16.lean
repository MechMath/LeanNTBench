/- @problem
id:          NT-0061
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex16
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex16.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/70
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 16 (Apostol Ch.4, Ex. 16) -/

namespace Apostol_Ch4_Ex16

/-- (a) Given a positive integer `n` there exists a positive integer `k` and a prime `p`
such that `10ᵏ n < p < 10ᵏ (n+1)`.  (Apostol Ch.4, Ex. 16(a)) -/
theorem statement_a (n : ℕ) (hn : 0 < n) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧
      (10 : ℕ) ^ k * n < p ∧ p < (10 : ℕ) ^ k * (n + 1) := by
  sorry

/-- (b) Given `m` integers `a₁, …, a_m` with `0 ≤ aᵢ ≤ 9`, there exists a prime `p` whose
decimal expansion has `a₁, …, a_m` for its first `m` digits.  (Apostol Ch.4, Ex. 16(b))

We encode "the first `m` decimal digits of `p` are `a₁ … a_m`" by: letting
`N = ∑ aᵢ · 10^{m-1-i}` be the integer formed by those digits, there is an exponent `e`
with `N · 10^e ≤ p < (N+1) · 10^e`. -/
theorem statement_b (m : ℕ) (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, a i ≤ 9) :
    ∃ p e : ℕ, p.Prime ∧
      (∑ i : Fin m, a i * 10 ^ (m - 1 - (i : ℕ))) * 10 ^ e ≤ p ∧
      p < ((∑ i : Fin m, a i * 10 ^ (m - 1 - (i : ℕ))) + 1) * 10 ^ e := by
  sorry

end Apostol_Ch4_Ex16
