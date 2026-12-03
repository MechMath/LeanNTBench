/- @problem
id:          NT-0054
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch13_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/63
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.6 -/
namespace Apostol_Ch13_Ex6

/-- The principal-value vertical contour integral
`(1/2πi) ∫_{c-i∞}^{c+i∞} f(s) ds`.  Using `s = c + it`, `ds = i dt`, this is
`(1/2πi) ∫_{t∈ℝ} f(c + it) · i dt`. -/
noncomputable def verticalIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ t : ℝ, f (c + t * Complex.I) * Complex.I

/-- Exercise 6.  Prove that
`(1/2πi) ∫_{2-i∞}^{2+i∞} y^s / s² ds = 0` if `0 < y < 1`, and (the value asked
for) equals `log y` if `y ≥ 1`.

In LaTeX: for `y>0`,
`\frac{1}{2\pi i}\int_{2-i\infty}^{2+i\infty}\frac{y^{s}}{s^{2}}\,ds
=\begin{cases}0 & 0<y<1,\\ \log y & y\ge 1.\end{cases}`

(Apostol Ch.13, Ex. 6) -/
theorem statement (y : ℝ) (hy : 0 < y) :
    verticalIntegral (fun s => (y : ℂ) ^ s / s ^ 2) 2
      = if y < 1 then 0 else (Real.log y : ℂ) := by
  sorry

end Apostol_Ch13_Ex6
