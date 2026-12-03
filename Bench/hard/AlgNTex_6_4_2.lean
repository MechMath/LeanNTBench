/- @problem
id:          NT-9028
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.4.2
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_4_2.lean
status:      accepted
targets:     instIrreducible, algNTex_6_4_2
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/24 https://github.com/ahhwuhu/LeanANT/pull/136
reviewed_by: @Multramate @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_6_4_2

open NumberField Polynomial

variable (d : ℕ) [NeZero d]

instance instIrreducible (d : ℕ) [NeZero d] : Fact (Irreducible (X ^ 2 + C (d : ℚ))) where
  out := sorry

/-- Let $g$ be odd and greater than $1$. If $d = 3^g - x^2$ is squarefree with $x$ odd
and satisfying $x^2 < 3^g/2$, show that the ideal class group of $\mathbb{Q}(\sqrt{-d})$
has an element of order $g$. -/
theorem algNTex_6_4_2 (g : ℕ) (hg_odd : Odd g) (hg_gt1 : 1 < g) (x : ℤ) (hx_odd : Odd x)
  (hd_eq : d = 3 ^ g - x ^ 2) (hx_bound : 2 * x ^ 2 < 3 ^ g) (hd_sqfree : Squarefree d) :
    ∃ y : (ClassGroup <| 𝓞 <| AdjoinRoot <| X ^ 2 + C (d : ℚ)), orderOf y = g := by sorry

end AlgNTex_6_4_2
