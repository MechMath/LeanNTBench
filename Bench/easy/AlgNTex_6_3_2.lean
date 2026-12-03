/- @problem
id:          NT-9027
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.3.2
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_3_2.lean
status:      accepted
targets:     instance#1, algNTex_6_3_2
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/11 https://github.com/ahhwuhu/LeanANT/pull/119
reviewed_by: @Multramate @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_6_3_2

open NumberField Polynomial

variable (k : ℕ) [NeZero k]

instance (k : ℕ) [NeZero k] : Fact (Irreducible (X ^ 2 + C (k : ℚ))) := sorry

/-- Let $k > 0$ be a squarefree positive integer. Suppose that $k \equiv 1, 2 \pmod{4}$,
and $k$ does not have the form $k = 3a^2 \pm 1$ for an integer $a$. Consider the equation
\begin{equation}
x^2 + k = y^3.
\end{equation}
Show that if $3$ does not divide the class number of $\mathbb{Q}(\sqrt{-k})$,
then this equation has no integral solution.
-/
theorem algNTex_6_3_2
  (hk_squarefree : Squarefree k)
  (hk_mod4 : k % 4 = 1 ∨ k % 4 = 2)
  (hk_not_form : ¬∃ a : ℤ, (k : ℤ) = 3 * a ^ 2 + 1 ∨ (k : ℤ) = 3 * a ^ 2 - 1)
  (h_class_number : ¬(3 ∣ (classNumber <| AdjoinRoot (X ^ 2 + C (k : ℚ)) ))) :
  ¬∃ x y : ℤ, x ^ 2 + (k : ℤ) = y ^ 3 := by sorry

end AlgNTex_6_3_2
