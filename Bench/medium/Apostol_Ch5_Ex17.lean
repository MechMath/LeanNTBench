/- @problem
id:          NT-0031
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex17.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/40
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 17 -/

namespace Apostol_Ch5_Ex17

open scoped BigOperators

/-- **Exercise 17** (Apostol Ch.5, Ex. 17).
Let `f` be an integer-valued arithmetical function such that
`f(m + n) ≡ f(n) (mod m)` for all `m ≥ 1`, `n ≥ 1`.  Let `g(n)` be the number of
values (including repetitions) of `f(1), f(2), …, f(n)` divisible by `n`, and let
`h(n)` be the number of these values relatively prime to `n`.  Prove that
`h(n) = n ∑_{d ∣ n} μ(d) g(d)/d`.

Formalization: `g n` and `h n` are recorded as `ℤ`-valued counting functions
(`g n = #{k ∈ [1,n] : n ∣ f k}`, `h n = #{k ∈ [1,n] : gcd(f k, n) = 1}`); the
quotient `g(d)/d` is RATIONAL division and the identity is stated over `ℚ` (the
individual terms `g(d)/d` need not be integers, even though the whole sum is). -/
theorem statement (f : ℕ → ℤ)
    (hf : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m + n) ≡ f n [ZMOD (m : ℤ)])
    (g h : ℕ → ℤ)
    (hg : ∀ n, g n = ({k ∈ Finset.Icc 1 n | (n : ℤ) ∣ f k}.card : ℤ))
    (hh : ∀ n, h n = ({k ∈ Finset.Icc 1 n | Int.gcd (f k) (n : ℤ) = 1}.card : ℤ)) :
    ∀ n, 1 ≤ n →
      (h n : ℚ) = (n : ℚ) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℚ) * ((g d : ℚ) / (d : ℚ)) := by
  sorry

end Apostol_Ch5_Ex17
