/- @problem
id:          NT-0007
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/16
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.11 -/
namespace Apostol_Ch11_Ex11

/-- `κ(n) = a₁ ⋯ a_k`, the product of the exponents in the prime factorization of
`n` (with `κ(1) = 1`, the empty product). -/
def kappa (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p

/-- Exercise 11. Express the sum of the series `∑ 3^{ν(n)} κ(n) λ(n) n^{-s}`
(valid for `σ > 1`) in terms of the Riemann zeta function, where `ν(n)` is the
number of distinct prime factors of `n`, `κ(n)` is the product of the exponents
in the prime factorization of `n`, and `λ` is Liouville's function.

The arithmetical function `g(n) = 3^{ν(n)} κ(n) λ(n)` is multiplicative with
`g(p^a) = 3 a (-1)^a`, so its Euler factor at a prime `p` (writing `x = p^{-s}`)
is `1 + ∑_{a≥1} 3a(-x)^a = (1 - x + x²)/(1 + x)²`. Hence, for `σ > 1`, the series
equals the absolutely convergent Euler product
`∏_p (1 - p^{-s} + p^{-2s})/(1 + p^{-s})²`.

NOTE: the answer does not collapse to a single ζ-quotient, so we state the
faithful Euler-product identity (which is what "express in terms of ζ" amounts
to) via `HasProd`.

In LaTeX, for `\sigma>1`:
`\sum_{n=1}^{\infty}\dfrac{3^{\nu(n)}\kappa(n)\lambda(n)}{n^{s}}
   =\prod_{p}\dfrac{1-p^{-s}+p^{-2s}}{(1+p^{-s})^{2}}`.

(Apostol Ch.11, Ex. 11) -/
theorem statement {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        (1 - (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(2 * s))) / (1 + (p : ℂ) ^ (-s)) ^ 2)
      (LSeries (fun n =>
        (3 : ℂ) ^ (ArithmeticFunction.cardDistinctFactors n) * (kappa n : ℂ)
          * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors n))) s) := by
  sorry

end Apostol_Ch11_Ex11
