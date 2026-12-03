/- @problem
id:          NT-9012
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.3.5
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_3_5.lean
status:      accepted
targets:     algNTex_2_3_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/75 https://github.com/ahhwuhu/LeanANT/pull/184
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_3_5
open Complex

-- ρ = (-1 + √-3)/2
noncomputable abbrev ρ : ℂ := (-1 + I * Real.sqrt 3) / 2

-- EisensteinRing Z[ρ]
abbrev EisensteinRing : Subring ℂ := Subring.closure {ρ}

-- λ = 1 - ρ
noncomputable abbrev lambda : EisensteinRing :=
  1 - ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩

/-- Let $\rho = \frac{-1 + \sqrt{-3}}2, \lambda = 1 -\rho$.
 Deduce that if $\alpha$, $\beta$, $\gamma$ are coprime to $\lambda$ in $\mathbb{Z}[\rho]$,
  then the equation $\alpha^{3}+\beta^{3}+\gamma^{3}=0$ has no solutions. -/
theorem algNTex_2_3_5 (α β γ : EisensteinRing)
    (hα : IsCoprime α lambda)
    (hβ : IsCoprime β lambda)
    (hγ : IsCoprime γ lambda) :
    α^3 + β^3 + γ^3 = 0 → False := by
  sorry

end AlgNTex_2_3_5
