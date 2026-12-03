/- @problem
id:          NT-9034
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.3.2b
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_3_2b.lean
status:      accepted
targets:     algNTex_7_3_2b
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/41 https://github.com/ahhwuhu/LeanANT/pull/144
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_7_3_2b

/-- Let $p$ and $q$ be odd primes. Prove that if $q\equiv3 \pmod 4$,
then $q$ is a quadratic residue mod $p$ if and only if $p\equiv \pm b^{2} \pmod{4q}$,
where $b$ is an odd integer prime to $q$. -/
theorem algNTex_7_3_2b (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q % 4 = 3) :
    legendreSym p q = 1 ↔
      ∃ b : ℕ, (Odd b ∧ ¬ q ∣ b) ∧ (p ≡ b ^ 2 [ZMOD (4 * q)] ∨ p ≡ -b ^ 2 [ZMOD (4 * q)]) := by
  sorry

end AlgNTex_7_3_2b
