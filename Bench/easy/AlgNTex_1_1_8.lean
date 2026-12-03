/- @problem
id:          NT-9005
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.1.8
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_1_8.lean
status:      accepted
targets:     algNTex_1_1_8
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/63 https://github.com/ahhwuhu/LeanANT/pull/126
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_1_8

/-- Let $a_{1},...,a_{n}$ for $n\ge2$ be nonzero integers.
Suppose there is a prime $p$ and positive integer $h$
such that $p^{h}|a_{i}$ for some $i$ and $p^{h}$ does not divide $a_{j}$ for all $j\ne i.$
Then show that $S=\frac{1}{a_{1}}+\cdot\cdot\cdot+\frac{1}{a_{n}}$ is not an integer. -/
theorem algNTex_1_1_8
  (n : ℕ) (hn : n ≥ 2)
  (a : Fin n → ℤ) (ha_nz : ∀ k, a k ≠ 0)
  (p : ℕ) (hp : p.Prime)
  (h : ℕ) (hh : h > 0)
  (i : Fin n)
  (hi_dvd : (p ^ h : ℤ) ∣ a i)
  (hi_ndvd : ∀ j, j ≠ i → ¬((p ^ h : ℤ) ∣ a j)) :
  ¬ (∃ (z : ℤ), (∑ k : Fin n, (1 / (a k : ℚ))) = z) := by
  sorry

end AlgNTex_1_1_8
