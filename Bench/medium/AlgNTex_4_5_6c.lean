/- @problem
id:          NT-9023
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 4.5.6c
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_4_5_6c.lean
status:      accepted
targets:     instance#1, θ_integral, β_integral, algNTex_4_5_6c
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/6 https://github.com/ahhwuhu/LeanANT/pull/106
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_4_5_6c

open NumberField Polynomial

/-- The polynomial we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 3 - X ^ 2 - 2 * X - 8

/-- The polynomial is irreducible. -/
instance : Fact (Irreducible f) where
  out := sorry

/-- The field of adjoining an arbitrary root of $f$. -/
noncomputable abbrev K := AdjoinRoot f

/-- An arbitrary root of $f$. -/
noncomputable abbrev θ := AdjoinRoot.root f

/-- $\theta$ is in $\mathcal{O}_K$. -/
lemma θ_integral : IsIntegral ℤ θ := by sorry

/-- Define $\beta$ to be $\frac{\theta^2 + \theta}{2}$. -/
noncomputable abbrev β := (θ ^ 2 + θ) / 2

/-- $\beta$ is in $\mathcal{O}_K$. -/
lemma β_integral : IsIntegral ℤ β := by sorry

/-- The discriminant of an element $a \in K$ over $\mathbb{Q}$.
It is defined as the discriminant of $\{1, a, \dots, a^{n-1}\}$. -/
noncomputable def discrElem {K : Type*} [Field K] [NumberField K] (a : K) :=
  Algebra.discr ℚ (IntermediateField.adjoin.powerBasis <|
  Algebra.IsIntegral.isIntegral (R := ℚ) a).basis

/-- Let $K=\mathbb{Q}(\theta)$, where $\theta^{3}-\theta^{2}-2\theta-8=0$. Consider
$\beta=(\theta^{2}+\theta)/2$. Show that $d_{K/\mathbb{Q}}(\theta)=-4(503)$,
and $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$.
  Deduce that $1, \theta, \beta$ is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$. -/
structure ProblemStatement where
  /-- $d_{K/\mathbb{Q}}(\theta)=-4(503)$ -/
  discr_θ : discrElem θ = -4 * 503
  /-- $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$ -/
  discr_basis : Algebra.discr ℚ ![1, θ, β] = -503
  /-- ${1, \theta, \beta} is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$ -/
  is_basis : Function.Bijective <|
    Finsupp.linearCombination ℤ ![(1 : 𝓞 K), ⟨θ, θ_integral⟩, ⟨β, β_integral⟩]

/-- Let $K=\mathbb{Q}(\theta)$, where $\theta^{3}-\theta^{2}-2\theta-8=0$. Consider
$\beta=(\theta^{2}+\theta)/2$. Show that $d_{K/\mathbb{Q}}(\theta)=-4(503)$,
and $d_{K / \mathbb{Q}}(1,\theta,\beta)=-503$.
  Deduce that $1, \theta, \beta$ is a $\mathbb{Z}$-basis of $\mathcal{O}_{K}$. -/
theorem algNTex_4_5_6c : ProblemStatement := by sorry

end AlgNTex_4_5_6c
