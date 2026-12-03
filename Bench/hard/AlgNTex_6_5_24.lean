/- @problem
id:          NT-9032
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.24 (corrected using Baker, Algebraic Number Theory, Exercise 5)
difficulty:  hard
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_24.lean
status:      in-review
targets:     instance#1, algNTex_6_5_24
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/19 https://github.com/ahhwuhu/LeanANT/pull/134
reviewed_by:
defects:
-/
import Mathlib

namespace AlgNTex_6_5_24

open NumberField Polynomial

variable {p : ℕ} [Fact p.Prime]

instance {p : ℕ} [Fact p.Prime] : Fact (Irreducible (X ^ 2 + C (p : ℚ))) where
  out := sorry

/-- Corrected version of Murty and Esmonde, Exercise 6.5.24: let `p` be a prime
congruent to `5` modulo `12`. If `p > 3^n`, the ideal class group of
`ℚ(√(-p))` has an element of order greater than `n`. Baker's later exercise
states this congruence and hints at factoring `(3)`; the published `11` is false
for `p = 11`, `n = 1`. -/
theorem algNTex_6_5_24 (hp : p % 12 = 5) {n : ℕ} (hpn : 3 ^ n < p) :
    ∃ g : ClassGroup <| 𝓞 <| AdjoinRoot <| X ^ 2 + C (p : ℚ), n < orderOf g := by sorry

end AlgNTex_6_5_24
