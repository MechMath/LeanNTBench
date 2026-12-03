/- @problem
id:          NT-0028
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex20
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch4_Ex20.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/37
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 20 (Apostol Ch.4, Ex. 20) -/

namespace Apostol_Ch4_Ex20

/-- Sum of `f(p) log p` over primes `p ≤ x`. -/
noncomputable def sumPrimeFlogP (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * Real.log p

/-- Sum of `f(p)` over primes `p ≤ x`. -/
noncomputable def sumPrimeF (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p

/-- Let `f` be an arithmetical function such that
`∑_{p ≤ x} f(p) log p = (a x + b) log x + c x + O(1)` for `x ≥ 2`.
Then there is a constant `A` (depending on `f`) such that, for `x ≥ 2`,
`∑_{p ≤ x} f(p) = a x + (a + c)(x/log x + ∫₂ˣ dt/log²t) + b log(log x) + A + O(1/log x)`.
(Apostol Ch.4, Ex. 20) -/
theorem statement (f : ℕ → ℝ) (a b c : ℝ)
    (hf : (fun x : ℝ => sumPrimeFlogP f x - ((a * x + b) * Real.log x + c * x))
      =O[atTop] (fun _ : ℝ => (1 : ℝ))) :
    ∃ A : ℝ, (fun x : ℝ =>
        sumPrimeF f x
          - (a * x
              + (a + c) * (x / Real.log x + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
              + b * Real.log (Real.log x) + A))
      =O[atTop] (fun x : ℝ => 1 / Real.log x) := by
  sorry

end Apostol_Ch4_Ex20
