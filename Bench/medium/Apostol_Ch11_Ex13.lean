/- @problem
id:          NT-0008
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/17
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.13 -/
namespace Apostol_Ch11_Ex13

/-- Exercise 13. Let `f` be a multiplicative function such that `f(p) = f(p)²` for
each prime `p`. If the series `∑ μ(n) f(n) n^{-s}` converges absolutely for
`σ > σ_a` and has sum `F(s)`, then whenever `F(s) ≠ 0` we have, for `σ > σ_a`,
`∑ f(n) |μ(n)| n^{-s} = F(2s)/F(s)`.

Here `F(s) = ∑ μ(n) f(n) n^{-s}`; absolute convergence for `σ > σ_a` is
`LSeries.abscissaOfAbsConv (fun n => μ(n) * f n) < (s.re : EReal)`.

In LaTeX: for multiplicative `f` with `f(p)=f(p)^2`, with
`F(s)=\sum \mu(n)f(n)n^{-s}` absolutely convergent for `\sigma>\sigma_a`,
`F(s)\neq 0 \implies \sum_{n=1}^{\infty}\dfrac{f(n)|\mu(n)|}{n^{s}}
   =\dfrac{F(2s)}{F(s)}` for `\sigma>\sigma_a`.

(Apostol Ch.11, Ex. 13) -/
theorem statement (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hsq : ∀ p : ℕ, p.Prime → f p = f p ^ 2)
    {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv
            (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) < (s.re : EReal))
    (hF : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) s ≠ 0) :
    LSeries (fun n => f n * ((|ArithmeticFunction.moebius n| : ℤ) : ℂ)) s
      = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) (2 * s)
        / LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * f n) s := by
  sorry

end Apostol_Ch11_Ex13
