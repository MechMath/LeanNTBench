/- @problem
id:          NT-0009
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/18
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.15 -/
namespace Apostol_Ch11_Ex15

/-- Exercise 15. `∑_{(m,n)=1} 1/(m²n²) = ζ²(2)/ζ(4)`, where the doubly-indexed
sum is over coprime pairs `(m, n)` of positive integers.

NOTE: Apostol also states the general multiple sum
`∑_{(m₁,…,m_r)=1} m₁^{-s₁} ⋯ m_r^{-s_r}` (with each `Re(s_i) > 1`), but only asks
for the explicit value in the displayed `r = 2`, `s₁ = s₂ = 2` case, which we
state. Since `ζ(2)` and `ζ(4)` are real, we take real parts on the right.

In LaTeX:
`\sum_{\substack{m,n\ge 1\\(m,n)=1}}\dfrac{1}{m^{2}n^{2}}=\dfrac{\zeta(2)^{2}}{\zeta(4)}`.

(Apostol Ch.11, Ex. 15) -/
theorem statement :
    ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 : ℝ) / ((p : ℕ × ℕ).1 ^ 2 * (p : ℕ × ℕ).2 ^ 2)
      = (riemannZeta 2).re ^ 2 / (riemannZeta 4).re := by
  sorry

end Apostol_Ch11_Ex15
