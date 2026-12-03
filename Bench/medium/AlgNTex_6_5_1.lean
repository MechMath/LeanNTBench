/- @problem
id:          NT-9029
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.1
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_1.lean
status:      accepted
targets:     instance#1, algNTex_6_5_1
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/13 https://github.com/ahhwuhu/LeanANT/pull/132
reviewed_by: @Multramate @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_6_5_1

open NumberField Polynomial

instance : Fact (Irreducible (X ^ 2 + C (19 : ℚ))) := sorry

/-- Show that the class number of $K = \mathbb{Q}(\sqrt{-19})$ is 1.. -/
theorem algNTex_6_5_1 : classNumber (AdjoinRoot (X ^ 2 + C (19 : ℚ))) = 1 := by
  sorry

end AlgNTex_6_5_1
