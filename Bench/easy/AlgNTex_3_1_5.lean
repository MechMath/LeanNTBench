/- @problem
id:          NT-9015
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 3.1.5
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_3_1_5.lean
status:      accepted
targets:     algNTex_3_1_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/79 https://github.com/ahhwuhu/LeanANT/pull/193
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_3_1_5

/-- Show that the set of algebraic numbers is countable and the set of
    transcendental numbers is uncountable. -/
theorem algNTex_3_1_5 :
    Set.Countable {x : ℂ | IsAlgebraic ℚ x} ∧ ¬ Set.Countable {x : ℂ | Transcendental ℚ x} := by
  sorry

end AlgNTex_3_1_5
