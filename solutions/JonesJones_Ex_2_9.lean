/- @problem
id:          NT-0230
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 2.9
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_2_9.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/240
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 2.9 -/
namespace ENT_2_ex9

/-- (J&J, Ex 2.9)
"Show that if $a \ge 2$ and $a^m + 1$ is prime (for instance $37 = 6^2 + 1$),
then $a$ is even and $m$ is a power of $2$."

The book does not explicitly quantify `m`; the intended reading (consistent
with the example $37 = 6^2+1$ and the Fermat-number context of J&J §2.4) is
`m ≥ 1`, which we take as a hypothesis (for `m = 0` the statement would be
false: $3^0 + 1 = 2$ is prime but $3$ is odd). -/
theorem statement (a m : ℕ) (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hprime : Nat.Prime (a ^ m + 1)) :
    2 ∣ a ∧ ∃ j : ℕ, m = 2 ^ j := by
  have hexp : ∃ j : ℕ, m = 2 ^ j :=
    Nat.pow_of_pow_add_prime (by omega) (by omega) hprime
  refine ⟨?_, hexp⟩
  by_contra hnot
  have hmodne : a % 2 ≠ 0 := by
    intro hmod
    apply hnot
    exact Nat.dvd_iff_mod_eq_zero.mpr hmod
  have haodd : Odd a := Nat.odd_iff.mpr (by omega)
  have heven : Even (a ^ m + 1) := (haodd.pow (n := m)).add_one
  rcases hprime.eq_two_or_odd with htwo | hodd
  · have hpow : 1 < a ^ m := Nat.one_lt_pow (by omega) (by omega)
    omega
  · have hmod := Nat.even_iff.mp heven
    omega

end ENT_2_ex9
