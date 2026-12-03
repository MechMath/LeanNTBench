/- @problem
id:          NT-0010
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex17.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/19
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.17 -/
namespace Apostol_Ch11_Ex17

/-- Exercise 17. Let `λ_a(n) = ∑_{d|n} d^a λ(d)`, where `λ` is Liouville's
function. Then for `σ > max{1, Re(a) + 1}`:
* `∑ λ_a(n) n^{-s} = ζ(s) ζ(2s - 2a) / ζ(s - a)`, and
* `∑ λ(n) λ_a(n) n^{-s} = ζ(2s) ζ(s - a) / ζ(s)`.

Here `λ(d) = (-1)^Ω(d) = (-1)^(cardFactors d)`, and `λ_a(n)` is inlined as
`∑ d ∈ n.divisors, d^a · (-1)^(cardFactors d)`.

In LaTeX, with `\lambda_a(n)=\sum_{d\mid n}d^{a}\lambda(d)` and
`\sigma>\max\{1,\operatorname{Re}(a)+1\}`:
`\sum_{n=1}^{\infty}\dfrac{\lambda_a(n)}{n^{s}}=\dfrac{\zeta(s)\zeta(2s-2a)}{\zeta(s-a)}`,
`\sum_{n=1}^{\infty}\dfrac{\lambda(n)\lambda_a(n)}{n^{s}}=\dfrac{\zeta(2s)\zeta(s-a)}{\zeta(s)}`.

(Apostol Ch.11, Ex. 17) -/
theorem statement (a : ℂ) {s : ℂ} (hs : max 1 (a.re + 1) < s.re) :
    (LSeries (fun n => ∑ d ∈ n.divisors,
        (d : ℂ) ^ a * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors d))) s
      = riemannZeta s * riemannZeta (2 * s - 2 * a) / riemannZeta (s - a)) ∧
    (LSeries (fun n => ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors n))
        * ∑ d ∈ n.divisors,
            (d : ℂ) ^ a * ((-1 : ℂ) ^ (ArithmeticFunction.cardFactors d))) s
      = riemannZeta (2 * s) * riemannZeta (s - a) / riemannZeta s) := by
  sorry

end Apostol_Ch11_Ex17
