/- @problem
id:          NT-0268
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.20
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_7_20.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/278
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 7.20 -/
namespace ENT_7_ex20

/-- (J&J Ex 7.20)
"Show that, for each $r \ge 1$, there are infinitely many primes
$p \equiv 1 \bmod (2^r)$." -/
theorem statement (r : ℕ) (hr : 1 ≤ r) :
    {p : ℕ | p.Prime ∧ p % 2 ^ r = 1}.Infinite := by
  have hpow : 2 ^ r ≠ 0 := by positivity
  have h := Nat.infinite_setOf_prime_modEq_one hpow
  have hlt : 1 < 2 ^ r := by
    cases r with
    | zero => omega
    | succ k =>
      have hp : 0 < 2 ^ k := by positivity
      simp only [pow_succ]
      omega
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h

end ENT_7_ex20
