/- @problem
id:          NT-0026
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/35
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 6 -/
namespace Apostol_Ch3_Ex6

open ArithmeticFunction

/-- The Möbius function `μ`. -/
local notation "μ" => ArithmeticFunction.moebius
/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient
/-- Euler's constant `C` (Euler–Mascheroni). -/
noncomputable def eulerC : ℝ := Real.eulerMascheroniConstant

/-- (Apostol Ch.3, Ex. 6)
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{\varphi(n)}{n^2}
   = \frac{1}{\zeta(2)}\log x + \frac{C}{\zeta(2)} - A + O\!\left(\frac{\log x}{x}\right), \]
where $C$ is Euler's constant and $A = \sum_{n=1}^{\infty}\frac{\mu(n)\log n}{n^2}$. -/
theorem statement :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((φ n : ℝ) / (n : ℝ) ^ 2))
        - (1 / (riemannZeta 2).re) * Real.log x
        - eulerC / (riemannZeta 2).re
        + (∑' n : ℕ, ((μ n : ℝ) * Real.log n / (n : ℝ) ^ 2)))
      =O[atTop] (fun x : ℝ => Real.log x / x) := by
  sorry

end Apostol_Ch3_Ex6
