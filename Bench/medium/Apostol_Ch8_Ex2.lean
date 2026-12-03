/- @problem
id:          NT-0042
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/51
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.2 -/
namespace Apostol_Ch8_Ex2

open Classical in
/-- The "sawtooth" function `((x)) = x - [x] - 1/2` if `x` is not an integer, and
`((x)) = 0` otherwise.  It is periodic with period `1`. -/
noncomputable def saw (x : ℝ) : ℝ :=
  if (∃ z : ℤ, (z : ℝ) = x) then 0 else x - ⌊x⌋ - 1 / 2

/-- Exercise 8.2.  For integers `k` and `n` with `n > 0`,
`((k/n)) = -(1/(2n)) ∑_{m=1}^{n-1} cot(π m / n) · sin(2π k m / n)`.

In LaTeX:
`\left(\!\left(\dfrac{k}{n}\right)\!\right)
   = -\dfrac{1}{2n}\sum_{m=1}^{n-1}\cot\dfrac{\pi m}{n}\,\sin\dfrac{2\pi k m}{n}`.

(Apostol Ch.8, Ex. 2) -/
theorem statement (k : ℤ) (n : ℕ) (hn : 0 < n) :
    saw ((k : ℝ) / (n : ℝ))
      = -(1 / (2 * (n : ℝ))) *
          ∑ m ∈ Finset.Icc 1 (n - 1),
            (Real.cos (π * m / n) / Real.sin (π * m / n)) *
              Real.sin (2 * π * (k : ℝ) * m / n) := by
  sorry

end Apostol_Ch8_Ex2
