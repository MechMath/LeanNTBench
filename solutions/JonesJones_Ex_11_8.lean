/- @problem
id:          NT-0226
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.8
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_11_8.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/236
upstream:
reviewed_by:
defects:
-/
import Mathlib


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
  have hu : Nat.Coprime u (u ^ 2 + v ^ 2) := by
    simpa [pow_two] using
      (Nat.coprime_mul_left_add_right u (v ^ 2) u).2 (h.pow_right 2)
  have hv : Nat.Coprime v (u ^ 2 + v ^ 2) := by
    simpa [pow_two, add_comm] using
      (Nat.coprime_mul_left_add_right v (u ^ 2) v).2 (h.symm.pow_right 2)
  exact hu.mul_left hv

end ENT_11_ex8
