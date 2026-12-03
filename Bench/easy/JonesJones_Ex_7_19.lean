/- @problem
id:          NT-0239
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.19
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_19.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/249
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_19



open scoped BigOperators


/-! ### Exercise 7.19 -/
namespace ENT_7_ex19

/-- (J&J Ex 7.19, first claim)
"Show that the polynomial $g(x) = (x^2-5)(x^2-41)(x^2-205)$ has no integer
roots …" -/
theorem statement_a (x : ℤ) :
    (x ^ 2 - 5) * (x ^ 2 - 41) * (x ^ 2 - 205) ≠ 0 := by
  sorry

/-- (J&J Ex 7.19, second claim)
"… but the congruence $g(x) \equiv 0$ has a solution mod $(n)$ for every
integer $n \ge 1$." -/
theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : ZMod n, (x ^ 2 - 5) * (x ^ 2 - 41) * (x ^ 2 - 205) = 0 := by
  sorry

end ENT_7_ex19

end JonesJones_Ex_7_19
