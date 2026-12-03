/- @problem
id:          NT-9002
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 10.5.3
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_10_5_3.lean
status:      accepted
targets:     algNTex_10_5_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/92 https://github.com/ahhwuhu/LeanANT/pull/163
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_10_5_3

/-- (Pólya-Vinogradov inequality) Show that
$$\left| \sum_{n \le x} \chi(n) \right| \le \frac{1}{2}m^{1/2}(1 + \log m)$$
for any nontrivial character $\chi \pmod{m}$. -/
theorem algNTex_10_5_3 (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤ (Real.sqrt m) * (1 + Real.log m) / 2 := by
  sorry

end AlgNTex_10_5_3
