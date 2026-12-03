/- @problem
id:          NT-0057
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex13.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/66
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.13 -/
namespace Apostol_Ch14_Ex13

/-- The unrestricted partition function `p(n) = #(Nat.Partition n)`. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Exercise 13(a).  Using Euler's pentagonal number theorem, `φ(x) = ∏(1-xⁿ)`
is a sum of three power series `φ = I₀ + I₁ + I₂`, where `Iₖ` is of *type `k`
mod `5`* (only exponents `≡ k (mod 5)` carry nonzero coefficients).

We state the existence of such coefficient sequences `I₀, I₁, I₂` whose support
lies in the respective residue classes mod `5` and whose pointwise sum is the
coefficient sequence of `φ(x) = ∏_{n=1}^∞ (1 - xⁿ)`.

In LaTeX:
`\varphi(x)=\prod_{n=1}^{\infty}(1-x^{n}) = I_{0}+I_{1}+I_{2}`,
with `I_{k}` of type `k` mod `5`.

(Apostol Ch.14, Ex. 13a) -/
theorem statement_a :
    ∃ I₀ I₁ I₂ : ℕ → ℂ,
      (∀ n, n % 5 ≠ 0 → I₀ n = 0) ∧
      (∀ n, n % 5 ≠ 1 → I₁ n = 0) ∧
      (∀ n, n % 5 ≠ 2 → I₂ n = 0) ∧
      (∀ x : ℂ, ‖x‖ < 1 →
        (∏' n : ℕ, (1 - x ^ (n + 1))) =
          ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) := by
  sorry

/-- Exercise 13(b).  Let `α = e^{2πi/5}`.  Then
`∏_{h=1}^4 ∏_{n=1}^∞ (1 - xⁿ α^{nh}) = ∏_{h=1}^4 (I₀ + I₁ αʰ + I₂ α^{2h})`,
where `I₀, I₁, I₂` are the type-`k`-mod-`5` series of part (a) (so `∑ Iₖ n xⁿ`
is the `k`-component of `φ(x)`).

In LaTeX (with `α = e^{2πi/5}`):
`\prod_{h=1}^{4}\prod_{n=1}^{\infty}(1-x^{n}\alpha^{nh})
   = \prod_{h=1}^{4}(I_{0}+I_{1}\alpha^{h}+I_{2}\alpha^{2h})`,

read as the identity of analytic functions of `x` (`|x|<1`), where on the right
each `Iₖ` denotes the power series `∑_{n} Iₖ(n) xⁿ`.

(Apostol Ch.14, Ex. 13b) -/
theorem statement_b (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) :
    ∀ x : ℂ, ‖x‖ < 1 →
      (∏ h ∈ Finset.Icc 1 4,
          ∏' n : ℕ, (1 - x ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I / 5) ^ ((n + 1) * h))) =
        ∏ h ∈ Finset.Icc 1 4,
          ((∑' n : ℕ, I₀ n * x ^ n) +
            (∑' n : ℕ, I₁ n * x ^ n) * Complex.exp (2 * Real.pi * Complex.I / 5) ^ h +
            (∑' n : ℕ, I₂ n * x ^ n) * Complex.exp (2 * Real.pi * Complex.I / 5) ^ (2 * h)) := by
  sorry

/-- The formal power series product on the right side of part (b). -/
noncomputable def componentProduct (I₀ I₁ I₂ : ℕ → ℂ) : PowerSeries ℂ :=
  ∏ h ∈ Finset.Icc 1 4,
    (PowerSeries.mk I₀ +
      PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I / 5) ^ h) * PowerSeries.mk I₁ +
      PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I / 5) ^ (2 * h)) * PowerSeries.mk I₂)

/-- The type-4 component of precisely the product in part (b). -/
noncomputable def V4 (I₀ I₁ I₂ : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n % 5 = 4 then PowerSeries.coeff n (componentProduct I₀ I₁ I₂) else 0

/-- Exercise 13(c), Apostol p.328. The generating function of p(5m+4)
is V₄(x) φ(x²⁵)/φ(x⁵)⁶, with V₄ the type-4 component of the product from (b).
The input series are exactly an Euler-product decomposition from (a), and V₄
is constructed from their actual formal-series product, not freely chosen. -/
theorem statement_c (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) :
    (∀ n, n % 5 ≠ 4 → V4 I₀ I₁ I₂ n = 0) ∧
    (∀ x : ℂ, ‖x‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        (∑' n : ℕ, V4 I₀ I₁ I₂ n * x ^ n) *
          ((∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) /
            (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6)) := by
  sorry

end Apostol_Ch14_Ex13
