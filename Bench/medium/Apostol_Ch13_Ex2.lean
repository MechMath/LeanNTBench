/- @problem
id:          NT-0014
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/23
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.2 -/
namespace Apostol_Ch13_Ex2

/-- The arithmetical function `a(n)` of Exercise 2: `a(n) = 0` unless `n = p^k`
is a prime power, in which case `a(p^k) = 1/k` (with `k` the exponent of the
unique prime `p = minFac n` dividing the prime power `n`). -/
noncomputable def a (n : ℕ) : ℝ :=
  if IsPrimePow n then (1 : ℝ) / (Nat.factorization n (n.minFac)) else 0

/-- The summatory function `A(x) = ∑_{n ≤ x} a(n)`. -/
noncomputable def A (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

/-- Exercise 2.  Let `A(x) = ∑_{n ≤ x} a(n)`, where `a(n) = 0` if `n` is not a
prime power and `a(p^k) = 1/k` if `n = p^k`.  Then
`A(x) = π(x) + O(√x · log log x)`.

In LaTeX: with `a(n)=\tfrac1k` for `n=p^k` and `a(n)=0` otherwise,
`A(x)=\sum_{n\le x}a(n)=\pi(x)+O(\sqrt{x}\,\log\log x)` as `x\to\infty`.

(Apostol Ch.13, Ex. 2) -/
theorem statement :
    (fun x : ℝ => A x - (Nat.primeCounting ⌊x⌋₊ : ℝ))
      =O[atTop] fun x : ℝ => Real.sqrt x * Real.log (Real.log x) := by
  sorry

end Apostol_Ch13_Ex2
