/- @problem
id:          NT-9041
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 8.3.17
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_8_3_17.lean
status:      accepted
targets:     instance#1, algNTex_8_3_17
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/49 https://github.com/ahhwuhu/LeanANT/pull/173
reviewed_by: @Multramate @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_8_3_17

open NumberField Polynomial

variable (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]

instance (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)] : Fact (Irreducible (X ^ 2 - C (d : ℚ))) where
  out := sorry

/-- Suppose that $n$ is odd, $n \ge 5$, and that $n^{2g} + 1 = d$ is squarefree.
Show that the class group of $\mathbb{Q}(\sqrt{d})$ has an element of order $2g$. -/
theorem algNTex_8_3_17 (n : ℕ) (hn_ge5 : 5 ≤ n) (hn_odd : Odd n) (g : ℕ) (hg_pos : 0 < g)
    (heq : n ^ (2 * g) + 1 = d) : ∃ x : ClassGroup <| 𝓞 <| AdjoinRoot (X ^ 2 - C (d : ℚ)),
    orderOf x = 2 * g := by sorry

end AlgNTex_8_3_17
