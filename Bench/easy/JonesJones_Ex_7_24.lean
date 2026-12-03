/- @problem
id:          NT-0241
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.24
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_24.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/251
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_24



open scoped BigOperators


/-! ### Exercise 7.24 -/
namespace ENT_7_ex24

/-- The property in Ex 7.24: every element of `U_p` is either a primitive
root or a quadratic residue mod `p`, but not both. -/
def xorProperty (p : ℕ) : Prop :=
  ∀ a : ZMod p, IsUnit a → Xor' (orderOf a = Nat.totient p) (IsSquare a)

/-- (J&J Ex 7.24, first claim)
"Show that if $p$ is a Fermat prime $F_n$ [i.e. a prime of the form
$F_n = 2^{2^n} + 1$], then each element of $U_p$ is either a primitive root
or a quadratic residue, but not both." -/
theorem statement_a (n : ℕ) (hF : (2 ^ 2 ^ n + 1).Prime) :
    xorProperty (2 ^ 2 ^ n + 1) := by
  sorry

/-- (J&J Ex 7.24, second claim)
"Show that the Fermat primes are the only primes with this property." -/
theorem statement_b (p : ℕ) (hp : p.Prime) (h : xorProperty p) :
    ∃ n : ℕ, p = 2 ^ 2 ^ n + 1 := by
  sorry

end ENT_7_ex24

end JonesJones_Ex_7_24
