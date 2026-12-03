/- @problem
id:          NT-0069
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex14
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch8_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/78
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.14 -/
namespace Apostol_Ch8_Ex14

open DirichletCharacter

/-- Exercise 8.14. An improvement of Pólya's inequality: for a primitive character
`χ` mod `k > 1` and every `N`, `|∑_{n ≤ N} χ(n)| < √k + (2/π) √k · log k`.

In LaTeX: for a primitive `\chi \bmod k`,
`\left|\sum_{n\le N}\chi(n)\right| < \sqrt{k} + \dfrac{2}{\pi}\sqrt{k}\,\log k`.

(Apostol Ch.8, Ex. 14) -/
theorem statement (k : ℕ) (hk : 1 < k) (χ : DirichletCharacter ℂ k)
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod k)‖
      < Real.sqrt k + (2 / π) * Real.sqrt k * Real.log k := by
  sorry

end Apostol_Ch8_Ex14
