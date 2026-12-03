/- @problem
id:          NT-9031
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.16
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_16.lean
status:      accepted
targets:     instance#1, algNTex_6_5_16
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/17 https://github.com/ahhwuhu/LeanANT/pull/133
reviewed_by: @Multramate @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_6_5_16

open NumberField Polynomial

instance : Fact (Irreducible (X ^ 2 + C (5 : ℚ))) := sorry

/-- Show that the class number of $K = \mathbb{Q}(\sqrt{-5})$ is 2.. -/
theorem algNTex_6_5_16 : classNumber (AdjoinRoot (X ^ 2 + C (5 : ℚ))) = 2 := by
  sorry

end AlgNTex_6_5_16
