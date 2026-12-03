/- @problem
id:          NT-9006
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 1.2.5
difficulty:  easy
origin:      LeanANT@043bb01:LeanANT/AlgNTex_1_2_5.lean
status:      accepted
targets:     algNTex_1_2_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/64 https://github.com/ahhwuhu/LeanANT/pull/128
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_1_2_5

open Polynomial

/-- Given a non-constant polynomial $f(x)\in\mathbb{Z}[x]$,
show that $f(x)\equiv0$ (mod p) is solvable for infinitely many primes p. -/
theorem algNTex_1_2_5 (f : ℤ[X]) (h_nonconst : 0 < f.natDegree) :
  {p : ℕ | p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ f.eval x}.Infinite := by
  sorry

end AlgNTex_1_2_5
