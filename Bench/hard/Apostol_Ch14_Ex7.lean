/- @problem
id:          NT-0059
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex7.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/68
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.7 -/
namespace Apostol_Ch14_Ex7

/-- Exercise 7(a).  For `|x| < 1` (a consequence of Jacobi's triple product):
`∏_{n=1}^∞ (1 - x^{5n})(1 - x^{5n-1})(1 - x^{5n-4})
   = ∑_{m=-∞}^∞ (-1)ᵐ x^{m(5m+3)/2}`.

In LaTeX:
`\prod_{n=1}^{\infty}(1-x^{5n})(1-x^{5n-1})(1-x^{5n-4})
   = \sum_{m=-\infty}^{\infty}(-1)^{m}x^{m(5m+3)/2}`.

(The product index `n ≥ 1` is encoded as `n+1` for `n : ℕ`; the bilateral sum is
indexed by `m : ℤ`, with the integer exponent `m(5m+3)/2 ≥ 0` written via
`Int.toNat`, and `(-1)ᵐ` via `m.natAbs`.)

(Apostol Ch.14, Ex. 7a) -/
theorem statement_a (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - 1)) * (1 - x ^ (5 * (n + 1) - 4))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ ((m * (5 * m + 3) / 2).toNat) := by
  sorry

/-- Exercise 7(b).  For `|x| < 1` (a consequence of Jacobi's triple product):
`∏_{n=1}^∞ (1 - x^{5n})(1 - x^{5n-2})(1 - x^{5n-3})
   = ∑_{m=-∞}^∞ (-1)ᵐ x^{m(5m+1)/2}`.

In LaTeX:
`\prod_{n=1}^{\infty}(1-x^{5n})(1-x^{5n-2})(1-x^{5n-3})
   = \sum_{m=-\infty}^{\infty}(-1)^{m}x^{m(5m+1)/2}`.

(Same encoding conventions as part (a).)

(Apostol Ch.14, Ex. 7b) -/
theorem statement_b (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - 2)) * (1 - x ^ (5 * (n + 1) - 3))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ ((m * (5 * m + 1) / 2).toNat) := by
  sorry

end Apostol_Ch14_Ex7
