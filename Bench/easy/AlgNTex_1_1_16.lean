/- @problem
id:          NT-9004
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.1.16
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_1_16.lean (proof moved to solutions/)
status:      accepted
targets:     algNTex_1_1_16
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/61 https://github.com/ahhwuhu/LeanANT/pull/124
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_1_16

/-- Show that $n\nmid 2^{n}-1$ for any natural number $n>1$. -/
theorem algNTex_1_1_16 (n : ℕ) (hn : 1 < n) : ¬ (n ∣ 2 ^ n - 1) := sorry
