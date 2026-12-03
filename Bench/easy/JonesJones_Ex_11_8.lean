/- @problem
id:          NT-0226
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.8
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_11_8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/236
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_11_8



open scoped BigOperators

open Filter Topology


/-! ### Exercise 11.8 -/
namespace ENT_11_ex8

/-- **J&J Exercise 11.8.** "Show that if `u` and `v` are coprime, then `uv` and
`u² + v²` are also coprime."

Stated for natural numbers `u, v`, the ambient setting of Chapter 11 (the
`u, v` parametrizing primitive Pythagorean triples). -/
theorem statement (u v : ℕ) (h : Nat.Coprime u v) :
    Nat.Coprime (u * v) (u ^ 2 + v ^ 2) := by
  sorry

end ENT_11_ex8

end JonesJones_Ex_11_8
