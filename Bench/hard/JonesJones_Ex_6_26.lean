/- @problem
id:          NT-0267
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.26
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_26.lean
status:      in-review
targets:     statement_a1, statement_a2, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/277
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_26



open scoped BigOperators


/-! ### Exercise 6.26 -/
namespace ENT_6_ex26

/-- `g : ℤ` is a primitive root mod `n`: its class has multiplicative order
φ(n) in `ZMod n`. -/
def IsPrimitiveRootMod (g : ℤ) (n : ℕ) : Prop :=
  orderOf (g : ZMod n) = Nat.totient n

/-- (J&J Ex 6.26(a), first claim)
"Show that if $p$ is an odd prime, and $g$ is a primitive root mod $(p)$ but
not mod $(p^2)$, then $g + rp$ is a primitive root mod $(p^2)$ for
$r = 1, 2, \ldots, p-1$." -/
theorem statement_a1 (p : ℕ) (hp : p.Prime) (hodd : Odd p) (g : ℤ)
    (hg : IsPrimitiveRootMod g p) (hg2 : ¬ IsPrimitiveRootMod g (p ^ 2)) :
    ∀ r : ℕ, 1 ≤ r → r < p → IsPrimitiveRootMod (g + (r : ℤ) * (p : ℤ)) (p ^ 2) := by
  sorry

/-- (J&J Ex 6.26(a), second claim)
"By counting primitive roots, deduce that if $g$ is a primitive root mod $(p)$
then exactly one of $g, g+p, g+2p, \ldots, g+(p-1)p$ is not a primitive root
mod $(p^2)$." -/
theorem statement_a2 (p : ℕ) (hp : p.Prime) (hodd : Odd p) (g : ℤ)
    (hg : IsPrimitiveRootMod g p) :
    ∃! r : ℕ, r < p ∧ ¬ IsPrimitiveRootMod (g + (r : ℤ) * (p : ℤ)) (p ^ 2) := by
  sorry

/-- (J&J Ex 6.26(b))
"Find elements of $U_{25}$ congruent to $2, 3$ mod $(5)$ respectively, which
are not primitive roots mod $(25)$."
Answer: `7` (≡ 2 mod 5, order 4 in U₂₅) and `18` (≡ 3 mod 5, order 4). -/
theorem statement_b :
    (IsUnit (7 : ZMod 25) ∧ (7 : ZMod 5) = 2 ∧ ¬ IsPrimitiveRootMod 7 25) ∧
    (IsUnit (18 : ZMod 25) ∧ (18 : ZMod 5) = 3 ∧ ¬ IsPrimitiveRootMod 18 25) := by
  sorry

end ENT_6_ex26

end JonesJones_Ex_6_26
