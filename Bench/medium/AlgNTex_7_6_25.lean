/- @problem
id:          NT-9037
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.6.25
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_6_25.lean
status:      accepted
targets:     instance#1, algNTex_7_6_25
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/40 https://github.com/ahhwuhu/LeanANT/pull/143
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_7_6_25

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-31}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 31

/-- The polynomial f is irreducible. -/
instance : Fact (Irreducible f) where
  out := sorry

/-- Show that $\mathbb{Q}(\sqrt{-31})$ has class number 3. -/
theorem algNTex_7_6_25 : classNumber (AdjoinRoot f) = 3 := by sorry

end AlgNTex_7_6_25
