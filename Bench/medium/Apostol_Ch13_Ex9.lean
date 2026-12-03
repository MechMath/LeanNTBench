/- @problem
id:          NT-0015
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch13_Ex9.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/24
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped ArithmeticFunction BigOperators

/-! ### Exercise 13.9 -/
namespace Apostol_Ch13_Ex9

/-- Exercise 9 (a).  Assume `L(s,χ)` has a zero of order `m ≥ 1` at `s = 1 + it`.
Then for this `t`,
`(L'/L)(σ+it,χ) = m/(σ-1) + O(1)` as `σ → 1+`.

In LaTeX:
`\frac{L'}{L}(\sigma+it,\chi)=\frac{m}{\sigma-1}+O(1)\quad(\sigma\to 1^{+}).`

The `O(1)` remainder is encoded by the existence of a uniform bound `C` on the
difference, valid eventually as `σ → 1+` (i.e. on `nhdsWithin 1 (Ioi 1)`).

(Apostol Ch.13, Ex. 9(a)) -/
theorem statement_a (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (t : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hz : analyticOrderAt (fun s => DirichletCharacter.LFunction χ s)
            (1 + t * Complex.I) = (m : ℕ∞)) :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
      ‖logDeriv (fun s => DirichletCharacter.LFunction χ s) (σ + t * Complex.I)
          - (m : ℂ) / ((σ : ℂ) - 1)‖ ≤ C := by
  sorry

/-- Exercise 9 (b).  Under the hypotheses of Exercise 9, there exists an integer
`r ≥ 0` such that
`(L'/L)(σ+2it,χ²) = r/(σ-1) + O(1)` as `σ → 1+`,
except when `χ² = χ₁` and `t = 0`.

In LaTeX:
`\frac{L'}{L}(\sigma+2it,\chi^{2})=\frac{r}{\sigma-1}+O(1)\quad(\sigma\to 1^{+}),`
for some integer `r\ge 0`, provided not (`\chi^{2}=\chi_{1}` and `t=0`).

The exceptional case is excluded by the hypothesis `hexc : ¬ (χ ^ 2 = 1 ∧ t = 0)`
(`χ ^ 2 = 1` is `χ² = χ₁`, the principal character mod `k`).  The `O(1)`
remainder is encoded by the existence of a uniform bound `C` valid eventually as
`σ → 1+`.

(Apostol Ch.13, Ex. 9(b)) -/
theorem statement_b (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (t : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hz : analyticOrderAt (fun s => DirichletCharacter.LFunction χ s)
            (1 + t * Complex.I) = (m : ℕ∞))
    (hexc : ¬ (χ ^ 2 = 1 ∧ t = 0)) :
    ∃ r : ℕ, ∃ C : ℝ, ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
      ‖logDeriv (fun s => DirichletCharacter.LFunction (χ ^ 2) s)
            (σ + 2 * t * Complex.I)
          - (r : ℂ) / ((σ : ℂ) - 1)‖ ≤ C := by
  sorry

end Apostol_Ch13_Ex9
