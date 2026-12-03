/- @problem
id:          NT-9035
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.6.23
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_6_23.lean
status:      accepted
targets:     instance#1, algNTex_7_6_23
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/38 https://github.com/ahhwuhu/LeanANT/pull/141
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_7_6_23

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-11}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 11

/-- The polynomial f is irreducible. -/
instance : Fact (Irreducible f) where
  out := sorry

/-- Show that $\mathbb{Q}(\sqrt{-11})$ has class number 1. -/
theorem algNTex_7_6_23 : classNumber (AdjoinRoot f) = 1 := by sorry

end AlgNTex_7_6_23
