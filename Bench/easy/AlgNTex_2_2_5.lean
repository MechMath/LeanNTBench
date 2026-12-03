/- @problem
id:          NT-9009
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.2.5
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_2_5.lean
status:      accepted
targets:     algNTex_2_2_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/72 https://github.com/ahhwuhu/LeanANT/pull/169
reviewed_by: @ahhwuhu @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_2_5

/-- A positive integer $a$ is the sum of two squares if and only if
 $a=b^{2}c$ where $c$ is not divisible by any positive prime $p\equiv3$ (mod 4). -/
theorem algNTex_2_2_5 (a : ℤ) (ha : 0 < a) :
    (∃ x y : ℤ, a = x^2 + y^2) ↔
    (∃ b c : ℤ, a = b^2 * c ∧ ∀ p : ℕ, p.Prime → p ≡ 3 [MOD 4] → ¬((p:ℤ) ∣ c)) := by
  sorry

end AlgNTex_2_2_5
