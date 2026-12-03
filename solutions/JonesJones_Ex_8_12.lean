/- @problem
id:          NT-0243
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.12
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_12.lean
status:      staging
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/253
upstream:
reviewed_by:
defects:
-/
import Mathlib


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
private lemma conv_sum (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (∑ d ∈ n.divisors, f d * g (n / d)) = (f * g) n := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  rfl

private lemma sigma_cast (k : ℕ) : (ArithmeticFunction.sigma k : ArithmeticFunction ℤ) =
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.zeta_mul_pow_eq_sigma]

private lemma tau_moebius_conv : ((τ : ArithmeticFunction ℤ) * μ) =
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  rw [sigma_cast, ArithmeticFunction.pow_zero_eq_zeta]
  simp [mul_assoc]

private lemma sigma_moebius_conv : ((σ : ArithmeticFunction ℤ) * μ) =
    (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
  rw [sigma_cast]
  calc
    ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℤ)) * μ =
        (ArithmeticFunction.pow 1 : ArithmeticFunction ℤ) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * μ) := by ac_rfl
    _ = ArithmeticFunction.id := by simp [ArithmeticFunction.pow_one_eq_id]

theorem statement_a (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (τ d : ℤ) * μ (n / d)) = 1 ∧
    (∑ d ∈ n.divisors, μ d * (τ (n / d) : ℤ)) = 1 := by
  have hs1 : (∑ d ∈ n.divisors, (τ d : ℤ) * μ (n / d)) = ((τ : ArithmeticFunction ℤ) * μ) n := by
    simpa only [ArithmeticFunction.natCoe_apply] using conv_sum (τ : ArithmeticFunction ℤ) μ n
  have hs2 : (∑ d ∈ n.divisors, μ d * (τ (n / d) : ℤ)) = (μ * (τ : ArithmeticFunction ℤ)) n := by
    simpa only [ArithmeticFunction.natCoe_apply] using conv_sum μ (τ : ArithmeticFunction ℤ) n
  constructor
  · rw [hs1, tau_moebius_conv]
    simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hn)]
  · rw [hs2, mul_comm, tau_moebius_conv]
    simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hn)]

/-- (J&J Ex 8.12, σ identities)
"… and $\sum_{d \mid n} \sigma(d)\mu(n/d) = \sum_{d \mid n} \mu(d)\sigma(n/d)
= n$ for all $n \ge 1$." -/
theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (σ d : ℤ) * μ (n / d)) = (n : ℤ) ∧
    (∑ d ∈ n.divisors, μ d * (σ (n / d) : ℤ)) = (n : ℤ) := by
  have hs1 : (∑ d ∈ n.divisors, (σ d : ℤ) * μ (n / d)) = ((σ : ArithmeticFunction ℤ) * μ) n := by
    simpa only [ArithmeticFunction.natCoe_apply] using conv_sum (σ : ArithmeticFunction ℤ) μ n
  have hs2 : (∑ d ∈ n.divisors, μ d * (σ (n / d) : ℤ)) = (μ * (σ : ArithmeticFunction ℤ)) n := by
    simpa only [ArithmeticFunction.natCoe_apply] using conv_sum μ (σ : ArithmeticFunction ℤ) n
  constructor
  · rw [hs1, sigma_moebius_conv]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
  · rw [hs2, mul_comm, sigma_moebius_conv]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]

/-- (J&J Ex 8.12, verification)
"Verify these equations for $n = 12$." -/
theorem statement_c :
    (∑ d ∈ (12 : ℕ).divisors, (τ d : ℤ) * μ (12 / d)) = 1 ∧
    (∑ d ∈ (12 : ℕ).divisors, μ d * (τ (12 / d) : ℤ)) = 1 ∧
    (∑ d ∈ (12 : ℕ).divisors, (σ d : ℤ) * μ (12 / d)) = 12 ∧
    (∑ d ∈ (12 : ℕ).divisors, μ d * (σ (12 / d) : ℤ)) = 12 := by
  have h₁ := statement_a 12 (by norm_num)
  have h₂ := statement_b 12 (by norm_num)
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

end ENT_8_ex12
