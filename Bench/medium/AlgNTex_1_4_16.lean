/- @problem
id:          NT-9007
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.4.16
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_4_16.lean
status:      accepted
targets:     algNTex_1_4_16
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/69 https://github.com/ahhwuhu/LeanANT/pull/157
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_4_16

/-- (Sophie Germain's Trick) Let p be a prime such that $2p+ 1=q>3$ is also prime.
 Show that $x^{p}+y^{p}+z^{p}=0$ has no integral solutions with $p \nmid xyz$. -/
theorem algNTex_1_4_16 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h_rel : q = 2 * p + 1) :
  ∀ (x y z : ℤ), x^p + y^p + z^p = 0 → (p:ℤ) ∣ x * y * z := by
  sorry

end AlgNTex_1_4_16
