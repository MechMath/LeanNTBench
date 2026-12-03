/- @problem
id:          NT-0229
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 2.7
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_2_7.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/239
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 2.7 -/
namespace ENT_2_ex7

/-- (J&J, Ex 2.7, first part)
"Find five consecutive composite integers."

Canonical answer: `24, 25, 26, 27, 28` is the first run of five consecutive
composite integers ("composite" = greater than 1 and not prime). -/
theorem statement_a :
    ∀ i < 5, 1 < 24 + i ∧ ¬ Nat.Prime (24 + i) := by
  intro i hi
  interval_cases i <;> norm_num

/-- (J&J, Ex 2.7, second part)
"Show that for each integer $k \ge 1$, there is a sequence of $k$ consecutive
composite integers." -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, ∀ i < k, 1 < m + i ∧ ¬ Nat.Prime (m + i) := by
  refine ⟨(k + 1).factorial + 2, ?_⟩
  intro i hi
  have hdiv : i + 2 ∣ (k + 1).factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hpos := Nat.factorial_pos (k + 1)
  constructor
  · omega
  · have hsum : (k + 1).factorial + 2 + i = (k + 1).factorial + (i + 2) := by omega
    rw [hsum]
    exact Nat.not_prime_of_dvd_of_lt (dvd_add hdiv (dvd_refl _)) (by omega) (by omega)

end ENT_2_ex7
