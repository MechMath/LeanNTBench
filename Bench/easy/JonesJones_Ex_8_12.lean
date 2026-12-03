/- @problem
id:          NT-0243
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.12
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_12.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/253
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_12



open scoped BigOperators


/-! ### Exercise 8.12 -/
namespace ENT_8_ex12

open ArithmeticFunction

/-- `τ(n)`, the number of divisors of `n`. -/
local notation "τ" => ArithmeticFunction.sigma 0
/-- `σ(n)`, the sum of the divisors of `n`. -/
local notation "σ" => ArithmeticFunction.sigma 1
/-- `μ`, the Möbius function. -/
local notation "μ" => ArithmeticFunction.moebius

/-- (J&J Ex 8.12, τ identities)
"Prove that $\sum_{d \mid n} \tau(d)\mu(n/d) = \sum_{d \mid n} \mu(d)\tau(n/d)
= 1$ … for all $n \ge 1$." -/
theorem statement_a (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (τ d : ℤ) * μ (n / d)) = 1 ∧
    (∑ d ∈ n.divisors, μ d * (τ (n / d) : ℤ)) = 1 := by
  sorry

/-- (J&J Ex 8.12, σ identities)
"… and $\sum_{d \mid n} \sigma(d)\mu(n/d) = \sum_{d \mid n} \mu(d)\sigma(n/d)
= n$ for all $n \ge 1$." -/
theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (σ d : ℤ) * μ (n / d)) = (n : ℤ) ∧
    (∑ d ∈ n.divisors, μ d * (σ (n / d) : ℤ)) = (n : ℤ) := by
  sorry

/-- (J&J Ex 8.12, verification)
"Verify these equations for $n = 12$." -/
theorem statement_c :
    (∑ d ∈ (12 : ℕ).divisors, (τ d : ℤ) * μ (12 / d)) = 1 ∧
    (∑ d ∈ (12 : ℕ).divisors, μ d * (τ (12 / d) : ℤ)) = 1 ∧
    (∑ d ∈ (12 : ℕ).divisors, (σ d : ℤ) * μ (12 / d)) = 12 ∧
    (∑ d ∈ (12 : ℕ).divisors, μ d * (σ (12 / d) : ℤ)) = 12 := by
  sorry

end ENT_8_ex12

end JonesJones_Ex_8_12
