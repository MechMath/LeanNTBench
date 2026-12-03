/- @problem
id:          NT-0065
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex30
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex30.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/74
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 30 (Apostol Ch.4, Ex. 30) -/

namespace Apostol_Ch4_Ex30

/-- `ψ(x) = ∑_{n ≤ x} Λ(n)` (Chebyshev's psi-function). -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- Suppose that, in Exercise 28, we do not assume the prime number theorem; instead let
`γ = liminf ψ(x)/x`, `δ = limsup ψ(x)/x`, and `α = liminf A(x)/x`, `β = limsup A(x)/x`.
(a) The argument of Exercise 28 leads to
`α + β/2 + aδ/2 ≥ 2a` and `β + α/2 + aγ/2 ≤ 2a`.
(b) Consequently `a γ ≤ α ≤ β ≤ a δ`.  Hence the widest limits of indetermination of
`A(x)/x` occur when `a(n) = a Λ(n)`.  (Apostol Ch.4, Ex. 30)

We state both the part (a) inequalities and the part (b) chain. -/
theorem statement (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    let γ := Filter.liminf (fun x : ℝ => psi x / x) atTop
    let δ := Filter.limsup (fun x : ℝ => psi x / x) atTop
    let α := Filter.liminf (fun x : ℝ => A x / x) atTop
    let β := Filter.limsup (fun x : ℝ => A x / x) atTop
    (α + β / 2 + acoef * δ / 2 ≥ 2 * acoef)
      ∧ (β + α / 2 + acoef * γ / 2 ≤ 2 * acoef)
      ∧ (acoef * γ ≤ α ∧ α ≤ β ∧ β ≤ acoef * δ) := by
  sorry

end Apostol_Ch4_Ex30
