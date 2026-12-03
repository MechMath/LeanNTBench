/- @problem
id:          NT-9011
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.3.4
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_3_4.lean
status:      accepted
targets:     algNTex_2_3_4
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/74 https://github.com/ahhwuhu/LeanANT/pull/183
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_3_4
open Complex

/-- ρ = (-1 + √-3)/2 -/
noncomputable abbrev ρ : ℂ := (-1 + I * Real.sqrt 3) / 2

/--  Z[ρ] -/
abbrev EisensteinRing : Subring ℂ := Subring.closure {ρ}

/-- λ = 1 - ρ -/
noncomputable abbrev lambda : EisensteinRing :=
  1 - ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩

/-- Show that $\mathbb{Z}[\rho]/(\lambda)$ has order 3,
where $\rho = \frac{-1 + \sqrt{-3}}2, \lambda = 1 -\rho$. -/
theorem algNTex_2_3_4 :
    Nat.card (EisensteinRing ⧸ Ideal.span {lambda}) = 3 := by
  sorry

end AlgNTex_2_3_4
