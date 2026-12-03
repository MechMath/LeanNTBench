/- @problem
id:          NT-0056
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch13_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/65
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.8 -/
namespace Apostol_Ch13_Ex8

/-- Exercise 8.  Let `χ` be any Dirichlet character mod `k` with principal
character `χ₁`, and set
`F(σ,t) = 3 (L'/L)(σ,χ₁) + 4 (L'/L)(σ+it,χ) + (L'/L)(σ+2it,χ²)`.
For `σ > 1`, `F(σ,t)` has real part
`-∑_{n≥1} (Λ(n)/n^σ) Re{3 χ₁(n) + 4 χ(n) n^{-it} + χ²(n) n^{-2it}}`,
and one deduces `Re F(σ,t) ≤ 0`.

In LaTeX: for `σ>1`,
`\operatorname{Re}F(\sigma,t)
=-\sum_{n=1}^{\infty}\frac{\Lambda(n)}{n^{\sigma}}
\operatorname{Re}\{3\chi_1(n)+4\chi(n)n^{-it}+\chi^2(n)n^{-2it}\}\le 0.`

We formalize the deduced conclusion `Re F(σ,t) ≤ 0`, with `L'/L` the
logarithmic derivative `logDeriv` of the Dirichlet `L`-function.

(Apostol Ch.13, Ex. 8) -/
theorem statement (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (σ t : ℝ)
    (hσ : 1 < σ) :
    (3 * logDeriv (fun s => DirichletCharacter.LFunction (1 : DirichletCharacter ℂ k) s) σ
        + 4 * logDeriv (fun s => DirichletCharacter.LFunction χ s) (σ + t * Complex.I)
        + logDeriv (fun s => DirichletCharacter.LFunction (χ ^ 2) s) (σ + 2 * t * Complex.I)).re
      ≤ 0 := by
  sorry

end Apostol_Ch13_Ex8
