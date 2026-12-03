/- @problem
id:          NT-0068
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch8_Ex13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/77
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.13 -/
namespace Apostol_Ch8_Ex13

open DirichletCharacter

/-- Exercise 8.13. Let `χ` be a primitive character mod `k > 1`. If `N < M` then
`|∑_{m=N+1}^{M} χ(m)/m| < (2/(N+1)) · √k · log k`.

In LaTeX: for a primitive `\chi \bmod k` and `N < M`,
`\left|\sum_{m=N+1}^{M}\dfrac{\chi(m)}{m}\right|
   < \dfrac{2}{N+1}\sqrt{k}\,\log k`.

(Apostol Ch.8, Ex. 13) -/
theorem statement (k : ℕ) (hk : 1 < k) (χ : DirichletCharacter ℂ k)
    (hχ : χ.IsPrimitive) (N M : ℕ) (hNM : N < M) :
    ‖∑ m ∈ Finset.Icc (N + 1) M, χ (m : ZMod k) / (m : ℂ)‖
      < (2 / ((N : ℝ) + 1)) * Real.sqrt k * Real.log k := by
  sorry

end Apostol_Ch8_Ex13
