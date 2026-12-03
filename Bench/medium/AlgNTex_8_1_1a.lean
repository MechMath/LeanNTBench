/- @problem
id:          NT-9039
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 8.1.1a
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_8_1_1a.lean
status:      accepted
targets:     instance#1, algNTex_8_1_1a
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/42 https://github.com/ahhwuhu/LeanANT/pull/146
reviewed_by: @Multramate @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_8_1_1a

open NumberField Polynomial

variable (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]

instance (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)] : Fact (Irreducible (X ^ 2 - C (d : ℚ))) where
  out := sorry

/-- Show that, for any real quadratic field $K = \mathbb{Q}(\sqrt{d})$, where
$d$ is a positive squarefree integer, its fundamental unit group
$U_K \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$. That is,
there is a fundamental unit $\varepsilon \in U_K$ such that
$U\_K = \\{\varepsilon^k : k \in \mathbb{Z}\\}$.
Conclude that the equation $x^2 - dy^2 = 1$  has infinitely many integer solutions
for $d \equiv 2, 3 \pmod{4}$ and that the equation $x^2 - dy^2 = 4$ has
infinitely many integer solutions for $d \equiv 1 \pmod{4}$. -/

-- `Multiplicative` gives the additive product its intended group law for `≃*`.
theorem algNTex_8_1_1a (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)] :
    (Nonempty <| (𝓞 <| AdjoinRoot <| X ^ 2 - C (d : ℚ))ˣ ≃*
      Multiplicative (ZMod 2 × ℤ)) ∧
    (d % 4 = 2 ∨ d % 4 = 3 → Set.Infinite {xy : ℤ × ℤ | xy.1 ^ 2 - (d : ℤ) * xy.2 ^ 2 = 1}) ∧
    (d % 4 = 1 → Set.Infinite {xy : ℤ × ℤ | xy.1 ^ 2 - (d : ℤ) * xy.2 ^ 2 = 4}):= by sorry

end AlgNTex_8_1_1a
