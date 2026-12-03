/- @problem
id:          NT-9036
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.6.24
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_6_24.lean
status:      accepted
targets:     instance#1, algNTex_7_6_24
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/39 https://github.com/ahhwuhu/LeanANT/pull/142
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_7_6_24

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-11}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 15

/-- The polynomial f is irreducible. -/
instance : Fact (Irreducible f) where
  out := sorry

/-- Show that $\mathbb{Q}(\sqrt{-15})$ has class number 2. -/
theorem algNTex_7_6_24 : classNumber (AdjoinRoot f) = 2 := by sorry

end AlgNTex_7_6_24
