/- @problem
id:          NT-0055
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch13_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/64
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.7 -/
namespace Apostol_Ch13_Ex7

/-- The principal-value vertical contour integral, as in Exercise 6. -/
noncomputable def verticalIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ t : ℝ, f (c + t * Complex.I) * Complex.I

/-- Exercise 7.  Express
`(1/2πi) ∫_{2-i∞}^{2+i∞} (x^s/s²)(-ζ'(s)/ζ(s)) ds`
as a finite sum involving `Λ(n)`; the value is `∑_{n ≤ x} Λ(n) log(x/n)`.

In LaTeX: for `x\ge 1`,
`\frac{1}{2\pi i}\int_{2-i\infty}^{2+i\infty}\frac{x^{s}}{s^{2}}
\left(-\frac{\zeta'(s)}{\zeta(s)}\right)ds=\sum_{n\le x}\Lambda(n)\log\frac{x}{n}.`
Here `-ζ'/ζ = -logDeriv riemannZeta`.

(Apostol Ch.13, Ex. 7) -/
theorem statement (x : ℝ) (hx : 1 ≤ x) :
    verticalIntegral
        (fun s => (x : ℂ) ^ s / s ^ 2 * (-logDeriv riemannZeta s)) 2
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.log (x / n) : ℂ) := by
  sorry

end Apostol_Ch13_Ex7
