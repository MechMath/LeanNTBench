/- @problem
id:          NT-9013
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.5.3
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_5_3.lean
status:      accepted
targets:     algNTex_2_5_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/77 https://github.com/ahhwuhu/LeanANT/pull/197
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_5_3

abbrev algNTex_2_5_3_solution : Set (ℤ × ℤ) :=
  {(4, 3), (-4, 3), (58, 15), (-58, 15)}

/-- Find all integer solutions to the equation $x^{2}+11=y^{3}$. -/
theorem algNTex_2_5_3 (x y : ℤ) :
  (x, y) ∈ algNTex_2_5_3_solution ↔ x^2 + 11 = y^3 := by
  sorry

end AlgNTex_2_5_3
