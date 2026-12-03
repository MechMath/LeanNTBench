/- @problem
id:          NT-0018
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch14_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/27
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.4 -/
namespace Apostol_Ch14_Ex4

/-- Exercise 4.  If `|x| < 1` and `|z| < 1` then
`∏_{m=0}^∞ (1 - xᵐ z)⁻¹ = ∑_{n=0}^∞ zⁿ / Pₙ(x)`,
where `Pₙ(x) = ∏_{r=1}^n (1 - xʳ)` (so `P₀(x) = 1`).

In LaTeX:
`\prod_{m=0}^{\infty}(1-x^{m}z)^{-1}
   = \sum_{n=0}^{\infty}\frac{z^{n}}{P_{n}(x)},\qquad
   P_{n}(x)=\prod_{r=1}^{n}(1-x^{r})`.

(The product index is `m : ℕ`, starting at zero; `Pₙ(x)` is the
finite product over `r ∈ Icc 1 n`.)

EDITORIAL CORRECTION (2026-10-11): the printed lower limit 1 makes the identity
false already at x = 0, z = 1/2. Starting the product at 0 restores the
q-binomial identity. This benchmark explicitly uses that corrected version.

(Apostol Ch.14, Ex. 4) -/
theorem statement (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    (∏' m : ℕ, (1 - x ^ m * z)⁻¹) =
      ∑' n : ℕ, z ^ n / (∏ r ∈ Finset.Icc 1 n, (1 - x ^ r)) := by
  sorry

end Apostol_Ch14_Ex4
