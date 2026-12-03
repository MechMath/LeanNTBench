/- @problem
id:          NT-9018
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 3.4.1
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_3_4_1.lean
status:      accepted
targets:     algNTex_3_4_1
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/83 https://github.com/ahhwuhu/LeanANT/pull/192
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_3_4_1

/-- Show that $\sum_{n=0}^{\infty}\frac{1}{a^{n!}}$ is transcendental for
    $a\in\mathbb{Z}$, $a\ge2.$ -/
theorem algNTex_3_4_1 (a : ℤ) (ha : 2 ≤ a) :
    Transcendental ℚ (∑' n : ℕ, (1 : ℝ) / (a : ℝ) ^ n.factorial) := by
  sorry

end AlgNTex_3_4_1
