/- @problem
id:          NT-0062
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex27
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex27.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/71
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 27 (Apostol Ch.4, Ex. 27)

Standing hypotheses for Exercises 27–30 (Apostol (51), (52)):
  (51)  `a(n) ≥ 0` for all `n ≥ 1`;
  (52)  `∑_{n ≤ x} A(x/n) = ∑_{n ≤ x} a(n) [x/n] = a x log x + b x + o(x/log x)`,
        where `A(x) = ∑_{n ≤ x} a(n)`.
-/

namespace Apostol_Ch4_Ex27

/-- `ψ(x) = ∑_{n ≤ x} Λ(n)` (Chebyshev's psi-function). -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- (a) Under hypotheses (51)–(52),
`∑_{n ≤ x} A(x/n) Λ(n) = ∑_{n ≤ √x} A(x/n) Λ(n) + ∑_{n ≤ √x} ψ(x/n) a(n) + O(x)`.
(Apostol Ch.4, Ex. 27(a)) -/
theorem statement_a (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n)
          - ((∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
              + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
      =O[atTop] (fun x : ℝ => x) := by
  sorry

/-- (b) Under hypotheses (51)–(52),
`A(x)/x + (1/(x log x)) ∑_{n ≤ √x} A(x/n) Λ(n)
    + (1/(x log x)) ∑_{n ≤ √x} ψ(x/n) a(n) = 2a + o(1)` as `x → ∞`.
(Apostol Ch.4, Ex. 27(b)) -/
theorem statement_b (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (A x / x
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
          - 2 * acoef)
      =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  sorry

end Apostol_Ch4_Ex27
