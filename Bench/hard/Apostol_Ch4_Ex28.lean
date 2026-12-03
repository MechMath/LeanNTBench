/- @problem
id:          NT-0063
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex28
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex28.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/72
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 28 (Apostol Ch.4, Ex. 28) -/

namespace Apostol_Ch4_Ex28

/-- `ψ(x) = ∑_{n ≤ x} Λ(n)` (Chebyshev's psi-function). -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- With `α = liminf A(x)/x`, `β = limsup A(x)/x`, under hypotheses (51)–(52) and the
prime number theorem `ψ(x) ∼ x`, one deduces the two inequalities
`α + β/2 + a/2 ≥ 2a` and `β + α/2 + a/2 ≤ 2a`, and hence `α = β = a`, i.e.
`A(x)/x → a` as `x → ∞`.  (Apostol Ch.4, Ex. 28)

We state all three conclusions: the two indeterminacy inequalities (parts (a), (b))
and the explicitly stated equality `α = β = a`, with its ratio-limit form.
The source's subsequent shorthand `A(x) ∼ a x` agrees with the ratio limit
when `a ≠ 0`. At `a = 0`, Mathlib's asymptotic equivalence to the zero
function would instead require eventual vanishing, which is not asserted by
the preceding limit argument. No positivity assumption on `a` is added. -/
theorem statement (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x))
    (pnt : (psi) ~[atTop] (fun x : ℝ => x)) :
    let α := Filter.liminf (fun x : ℝ => A x / x) atTop
    let β := Filter.limsup (fun x : ℝ => A x / x) atTop
    (α + β / 2 + acoef / 2 ≥ 2 * acoef)
      ∧ (β + α / 2 + acoef / 2 ≤ 2 * acoef)
      ∧ α = acoef ∧ β = acoef
      ∧ Tendsto (fun x : ℝ => A x / x) atTop (nhds acoef) := by
  sorry

end Apostol_Ch4_Ex28
