/- @problem
id:          NT-0012
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/21
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.4 -/
namespace Apostol_Ch11_Ex4

/-- Exercise 4. Let `F(s) = ∑ f(n) n^{-s}` where `f` is completely multiplicative
and the series converges absolutely for `σ > σ_a`. Then for `σ > σ_a`,
`F'(s)/F(s) = -∑ f(n) Λ(n) n^{-s}`.

`f` completely multiplicative is `f 1 = 1` together with `f(mn) = f(m) f(n)` for
all `m, n`. Absolute convergence for `σ > σ_a` is
`LSeries.abscissaOfAbsConv (fun n => f n) < (s.re : EReal)`.

In LaTeX: for completely multiplicative `f` and `\sigma>\sigma_a`,
`\dfrac{F'(s)}{F(s)}=-\sum_{n=1}^{\infty}\dfrac{f(n)\Lambda(n)}{n^{s}}`.

(Apostol Ch.11, Ex. 4) -/
theorem statement (f : ArithmeticFunction ℂ)
    (hf1 : f 1 = 1) (hcm : ∀ m n, f (m * n) = f m * f n)
    {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv (fun n => f n) < (s.re : EReal)) :
    deriv (LSeries (fun n => f n)) s / LSeries (fun n => f n) s
      = -LSeries (fun n => f n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  sorry

end Apostol_Ch11_Ex4
