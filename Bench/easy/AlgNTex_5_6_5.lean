/- @problem
id:          NT-9026
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 5.6.5
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_5_6_5.lean
status:      accepted
targets:     instance#1, root_integral, algNTex_5_6_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/22 https://github.com/ahhwuhu/LeanANT/pull/117
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_5_6_5

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-3}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 3

instance : Fact (Irreducible f) where
  out := sorry

/-- The field of $\mathbb{Q} (\sqrt{-3})$, consturcted by adjoining a root of $f$. -/
noncomputable abbrev K := AdjoinRoot f

/-- Any root of $f$ is in the ring of integers $\mathcal{O}_{K}$. -/
lemma root_integral : IsIntegral ℤ (AdjoinRoot.root f) := by sorry

/--
Compute the different $\mathcal{D}$ of $K=\mathbb{Q}(\sqrt{-3})$.
The answer is $(√{-3})$.
-/
theorem algNTex_5_6_5 :
    differentIdeal ℤ (𝓞 K) = Ideal.span {⟨AdjoinRoot.root f, root_integral⟩} := by sorry

end AlgNTex_5_6_5
