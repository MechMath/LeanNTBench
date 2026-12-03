/- @problem
id:          NT-9003
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 10.5.4
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_10_5_4.lean
status:      accepted
targets:     algNTex_10_5_4
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/93 https://github.com/ahhwuhu/LeanANT/pull/164
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_10_5_4

/-- Let $p$ be prime. Let $\chi$ be a nontrivial character modulo $p$.
Show that there is an $a \le p^{1/2}(1 + \log p)$ such that $\chi(a) \neq 1$. -/
theorem algNTex_10_5_4 (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∃ a : ℕ, a ≤ Real.sqrt p * (1 + Real.log p) ∧ χ a ≠ 1 := by sorry

end AlgNTex_10_5_4
