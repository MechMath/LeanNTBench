/- @problem
id:          NT-9008
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.4.7
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_4_7.lean
status:      accepted
targets:     algNTex_1_4_7
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/68 https://github.com/ahhwuhu/LeanANT/pull/156
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_4_7
/-- Show that there are no integer solutions to the equation $x^{4}-y^{4}= 2z^{2}$. -/
theorem algNTex_1_4_7 (x y z : ℤ) :
  x^4 - y^4 = 2 * z^2 → z = 0 := by
  sorry

end AlgNTex_1_4_7
