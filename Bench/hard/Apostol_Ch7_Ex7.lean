/- @problem
id:          NT-0067
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch7_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/76
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics

namespace Apostol_Ch7_Ex7

/-- **Apostol Ch. 7, Ex. 7.**
Construct an infinite set `S` of primes with the following property: if `p ∈ S`
and `q ∈ S` then
`(½(p−1), ½(q−1)) = (p, q−1) = (p−1, q) = 1`.

Each prime in `S` is odd (so `p − 1` and `q − 1` are even), and Apostol's first
gcd is the gcd of the *halves* `½(p−1)` and `½(q−1)`, formalized as `(p−1)/2`
and `(q−1)/2`.  The three gcd conditions are required for distinct primes `p ≠ q`
(for `p = q` they would force `p = 3`, contradicting infinitude). -/
theorem statement :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, p.Prime) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = 1 ∧
        Nat.gcd p (q - 1) = 1 ∧
        Nat.gcd (p - 1) q = 1) := by
  sorry

end Apostol_Ch7_Ex7
