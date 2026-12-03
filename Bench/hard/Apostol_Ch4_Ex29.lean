/- @problem
id:          NT-0064
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex29
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch4_Ex29.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/73
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 29 (Apostol Ch.4, Ex. 29) -/

namespace Apostol_Ch4_Ex29

/-- `a(n) = 1 + μ(n)`. -/
noncomputable def a (n : ℕ) : ℝ := 1 + (ArithmeticFunction.moebius n : ℝ)

/-- `M(x) = ∑_{n ≤ x} μ(n)` (Mertens function). -/
noncomputable def mertensM (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)

/-- Take `a(n) = 1 + μ(n)`.  Then `a(n) ≥ 0`, the standing hypothesis (52) of Exercises
27–30 holds with `a = 1` and `b = 2C − 1` (`C` Euler's constant), and the result of
Exercise 28 yields `lim_{x→∞} (1/x) ∑_{n ≤ x} μ(n) = 0`, an alternate proof of
Theorem 4.14.  (Apostol Ch.4, Ex. 29)

We state the full content: nonnegativity, that hypothesis (52) holds with the indicated
constants, and the resulting Mertens limit. -/
theorem statement :
    (∀ n, 0 ≤ a n)
      ∧ ((fun x : ℝ =>
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
              - ((1 : ℝ) * x * Real.log x
                  + (2 * Real.eulerMascheroniConstant - 1) * x))
          =o[atTop] (fun x : ℝ => x / Real.log x))
      ∧ Tendsto (fun x : ℝ => (1 / x) * mertensM x) atTop (nhds 0) := by
  sorry

end Apostol_Ch4_Ex29
