/- @problem
id:          NT-9033
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.3.2a
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_3_2a.lean
status:      accepted
targets:     algNTex_7_3_2a
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/34 https://github.com/ahhwuhu/LeanANT/pull/131
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_7_3_2a

/-- Let $p$ and $q$ be odd primes. Prove that if $q\equiv1 \pmod 4$,
then $q$ is a quadratic residue mod $p$ if and only if
$p\equiv r \pmod q$, where $r$ is a quadratic residue mod $q$. -/
theorem algNTex_7_3_2a (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q % 4 = 1) :
    legendreSym p q = 1 ↔ ∃ r : ℕ, legendreSym q r = 1 ∧ p ≡ r [ZMOD q] := by sorry

end AlgNTex_7_3_2a
