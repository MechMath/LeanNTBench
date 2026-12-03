/- @problem
id:          NT-9010
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 2.3.2b
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_2_3_2b.lean
status:      accepted
targets:     algNTex_2_3_2b
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/73 https://github.com/ahhwuhu/LeanANT/pull/182
reviewed_by: @ahhwuhu @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_2_3_2b

noncomputable abbrev ρ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

abbrev EisensteinRing : Subring ℂ := Subring.closure {ρ}

/-- Show that the only units in $\mathbb{Z}[\rho]$ are $\pm1$,
 $\pm\rho,$ and $\pm\rho^{2}$, where $\rho = \frac{-1+\sqrt{-3}}2$. -/
theorem algNTex_2_3_2b (x : EisensteinRing) :
    IsUnit x ↔ (x : ℂ) ∈ ({1, -1, ρ, -ρ, ρ^2, -ρ^2} : Set ℂ) := by
  sorry

end AlgNTex_2_3_2b
