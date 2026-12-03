/- @problem
id:          NT-0363
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 1.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_1_Ex1.lean
status:      in-review
targets:     exercise_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/372
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_1_Ex1




namespace Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

/-- Neukirch's **Mellin transform** of a function `f : ℝ → ℂ`:
`L(f,s) = ∫₀^∞ (f(y) − f(∞)) yˢ dy/y`, where `f(∞) = lim_{y→∞} f(y)` and
`dy/y` is the multiplicative Haar measure on `ℝ₊`.  We take the limit value
`L∞ : ℂ` as an explicit parameter (the assumed `f(∞)`), so the definition is
honest and total. -/
noncomputable def mellinTransform (f : ℝ → ℂ) (Linf : ℂ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), (f y - Linf) * (y : ℂ) ^ s / (y : ℂ)

/-- Exercise 1.  Let `a, b` be positive real numbers, and let `g(y) = f(a·yᵇ)`.
Then the Mellin transforms satisfy `L(f, s/b) = b·a^{s/b}·L(g, s)`.
(Limit values `L∞` are carried through unchanged: if `f → L∞` then `g → L∞`.) -/
theorem exercise_1_1
    {f : ℝ → ℂ} {Linf : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    mellinTransform f Linf (s / b) =
      (b : ℂ) * (a : ℂ) ^ (s / b) *
        mellinTransform (fun y => f (a * y ^ b)) Linf s := by
  sorry

end Neukirch.Chapter7.Section1

end Neukirch_ANT_VII_1_Ex1
