/- @problem
id:          NT-9017
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 3.3.7
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_3_3_7.lean
status:      accepted
targets:     algNTex_3_3_7
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/82 https://github.com/ahhwuhu/LeanANT/pull/194
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_3_3_7

/-- Let $\alpha$ be an algebraic number.
    Show that there exists $m\in\mathbb{Z}$ and $m ≠ 0$ such that $m\alpha$ is an algebraic integer. -/
theorem algNTex_3_3_7 (α : ℂ) (ha : IsAlgebraic ℚ α) :
    ∃ m : ℤ , (m ≠ 0) ∧ IsIntegral ℤ ((m : ℂ) * α):= by
  sorry

end AlgNTex_3_3_7
