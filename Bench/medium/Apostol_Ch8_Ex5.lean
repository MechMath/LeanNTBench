/- @problem
id:          NT-0044
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/53
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.5 -/
namespace Apostol_Ch8_Ex5

open DirichletCharacter

/-- A Dirichlet character `χ` is *real* (real-valued) if `(χ a).im = 0` for all `a`. -/
def IsReal {k : ℕ} (χ : DirichletCharacter ℂ k) : Prop := ∀ a : ZMod k, (χ a).im = 0

/-- Exercise 8.5.  There exists no real primitive character `χ` mod `k` if `k = 2m`
with `m` odd.

In LaTeX: there is no real primitive Dirichlet character `\chi \bmod k` when
`k = 2m` with `m` odd.

(Apostol Ch.8, Ex. 5) -/
theorem statement (m : ℕ) (hm : Odd m) (hm1 : 1 ≤ m) :
    ¬ ∃ χ : DirichletCharacter ℂ (2 * m), χ.IsPrimitive ∧ IsReal χ := by
  sorry

end Apostol_Ch8_Ex5
