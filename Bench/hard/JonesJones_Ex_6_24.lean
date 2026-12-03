/- @problem
id:          NT-0266
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.24
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_24.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/276
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_6_24



open scoped BigOperators


/-! ### Exercise 6.24 -/
namespace ENT_6_ex24

/-- The Fermat numbers `F n = 2^(2^n) + 1` (`n ≥ 0`). -/
def F (n : ℕ) : ℕ := 2 ^ 2 ^ n + 1

/-- The Mersenne numbers `M p = 2^p - 1` (`p` prime). -/
def M (p : ℕ) : ℕ := 2 ^ p - 1

/-- (J&J Ex 6.24, Fermat part)
"For which Fermat primes … is $2$ a primitive root?"
Answer: exactly for $F_0 = 3$ and $F_1 = 5$. -/
theorem statement_a (n : ℕ) (hF : (F n).Prime) :
    orderOf (2 : ZMod (F n)) = Nat.totient (F n) ↔ n = 0 ∨ n = 1 := by
  sorry

/-- (J&J Ex 6.24, Mersenne part)
"… and Mersenne primes is $2$ a primitive root?"
Answer: exactly for $M_2 = 3$. -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hM : (M p).Prime) :
    orderOf (2 : ZMod (M p)) = Nat.totient (M p) ↔ p = 2 := by
  sorry

end ENT_6_ex24

end JonesJones_Ex_6_24
