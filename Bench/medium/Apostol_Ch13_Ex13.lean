/- @problem
id:          NT-0013
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/22
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.13 -/
namespace Apostol_Ch13_Ex13

/-- The divisor power-sum `σ_α(n) = ∑_{d ∣ n} d^α`. -/
noncomputable def sigmaAlpha (α : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors n, (d : ℝ) ^ α

/-- Exercise 13.  If `α ≥ 0` and `σ_α(n) = ∑_{d ∣ n} d^α`, then for every `δ > 0`,
`σ_α(n) = o(n^{α+δ})` as `n → ∞`.

In LaTeX: for `\alpha\ge 0` and every `\delta>0`,
`\sigma_{\alpha}(n)=\sum_{d\mid n}d^{\alpha}=o\!\left(n^{\alpha+\delta}\right)
\quad(n\to\infty).`

(Apostol Ch.13, Ex. 13) -/
theorem statement (α : ℝ) (hα : 0 ≤ α) (δ : ℝ) (hδ : 0 < δ) :
    (fun n : ℕ => sigmaAlpha α n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α + δ) := by
  sorry

end Apostol_Ch13_Ex13
