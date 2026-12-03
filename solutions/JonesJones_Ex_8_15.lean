/- @problem
id:          NT-0261
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_8_15.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/271
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 8.15 -/
namespace ENT_8_ex15

/-- (J&J Ex 8.15)
"Find a simple formula for $\sum_{d \mid n} |\mu(d)|$."
Answer: $2^{\omega(n)}$, where $\omega(n)$ is the number of distinct prime
factors of `n`. -/
theorem statement (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d).natAbs
      = 2 ^ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by omega
  have hterm (d : ℕ) :
      (ArithmeticFunction.moebius d).natAbs = if Squarefree d then 1 else 0 := by
    rw [← Int.natAbs_abs, ArithmeticFunction.abs_moebius]
    split_ifs <;> norm_num
  calc
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d).natAbs
        = ∑ d ∈ n.divisors with Squarefree d, (1 : ℕ) := by
            simp_rw [hterm]
            rw [Finset.sum_filter]
    _ = ∑ s ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset.powerset,
          (1 : ℕ) := by
            exact Nat.sum_divisors_filter_squarefree hn0
    _ = 2 ^ (UniqueFactorizationMonoid.normalizedFactors n).toFinset.card := by
          simp [Finset.sum_const, Finset.card_powerset]
    _ = 2 ^ n.primeFactors.card := by
          congr 1
          change (UniqueFactorizationMonoid.normalizedFactors n).toFinset.card =
            (n.primeFactorsList.toFinset).card
          rw [Nat.factors_eq]
          simp

end ENT_8_ex15
