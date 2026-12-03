/- @problem
id:          NT-9019
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.1.3
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_1_3.lean
status:      accepted
targets:     instance#1, algNTex_4_1_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/4 https://github.com/ahhwuhu/LeanANT/pull/111
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_1_3

open Polynomial

/-- The minimal polynomial of $\sqrt{-5}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 5

instance : Fact (Irreducible f) where
  out := sorry

/-- The field of $\mathbb{Q} (\sqrt{-5})$, consturcted by adjoining a root of $f$. -/
noncomputable abbrev K := AdjoinRoot f

/-- Determine the algebraic integers of $K=\mathbb{Q} (\sqrt{-5})$. -/
theorem algNTex_4_1_3 : integralClosure ℤ K = (Algebra.adjoin ℤ {AdjoinRoot.root f}) := by
  sorry

end AlgNTex_4_1_3
