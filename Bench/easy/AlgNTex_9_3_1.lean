/- @problem
id:          NT-9044
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 9.3.1
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_9_3_1.lean
status:      accepted
targets:     algNTex_9_3_1
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/54 https://github.com/ahhwuhu/LeanANT/pull/178
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_9_3_1

/-- Show that there are infinitely many primes $p$ such that $\left(\frac{2}{p}\right) = -1$. -/
theorem algNTex_9_3_1 : {p : ℕ | p.Prime ∧ jacobiSym 2 p = -1}.Infinite := by sorry

end AlgNTex_9_3_1
