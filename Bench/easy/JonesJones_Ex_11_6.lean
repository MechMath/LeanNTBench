/- @problem
id:          NT-0225
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_11_6.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/235
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_11_6



open scoped BigOperators

open Filter Topology


/-! ### Exercise 11.6 -/
namespace ENT_11_ex6

/-- **J&J Exercise 11.6 (first part).** "Use Fermat's method of descent to show
that there is no Pythagorean triple `(a, b, c)` in which `c = 2b`."

(A Pythagorean triple is a triple of positive integers with `a² + b² = c²`.
The proof method — descent — is not formal content.) -/
theorem statement_a :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ 2 + b ^ 2 = c ^ 2 ∧ c = 2 * b := by
  sorry

/-- **J&J Exercise 11.6 (second part).** "… and deduce that `√3` is irrational."

The remaining instruction, "Draw the sequence of Pythagorean triangles which
play the role of Figure 11.2 in this situation", is a drawing task with no
formal mathematical content beyond the descent itself; it is skipped (recorded
here and in the report). -/
theorem statement_b : Irrational (Real.sqrt 3) := by
  sorry

end ENT_11_ex6

end JonesJones_Ex_11_6
