/- @problem
id:          NT-0425
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P203.ex.5.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_P203_ex_5_6.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/425
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P203_ex_5_6



/- ═══════════════ P203, Exercise 5.6 — integer points on C_d : y² = x³ + d ═══════════════ -/

namespace P203_ex_5_6

/-- The set of integer points `C_d(ℤ) = {(x, y) : x, y ∈ ℤ and y² = x³ + d}` on the curve
`C_d : y² = x³ + d`. -/
def intPoints (d : ℤ) : Set (ℤ × ℤ) := {P : ℤ × ℤ | P.2 ^ 2 = P.1 ^ 3 + d}

/-- **Silverman–Tate, Exercise 5.6(a).** For every integer `N ≥ 1` there is an integer `d ≥ 1`
so that `C_d(ℤ)` contains at least `N` points.

FIDELITY: "contains at least `N` points" is encoded as the existence of a `Finset` of `N` or
more distinct integer points contained in `C_d(ℤ)`. -/
theorem statement_a (N : ℕ) (hN : 1 ≤ N) :
    ∃ d : ℤ, 1 ≤ d ∧ ∃ S : Finset (ℤ × ℤ), N ≤ S.card ∧ ↑S ⊆ intPoints d := by
  sorry

/-- **Silverman–Tate, Exercise 5.6(b).** There is a constant `κ > 0` and infinitely many integers
`d ≥ 1` such that `#C_d(ℤ) > κ · log log d`.

FIDELITY: per the source footnote, the increasing sequence `1 ≤ d₁ < d₂ < ⋯` is encoded as
"there exist infinitely many `d ≥ 1`" (`Set.Infinite`); `#C_d(ℤ) > κ·log log d` is encoded as
the existence of a finite subset of `C_d(ℤ)` of cardinality exceeding `κ·log log d`, which is
exactly the assertion that `C_d(ℤ)` has more than `κ·log log d` elements. -/
theorem statement_b :
    ∃ κ : ℝ, 0 < κ ∧
      {d : ℤ | 1 ≤ d ∧ ∃ S : Finset (ℤ × ℤ), ↑S ⊆ intPoints d ∧
        κ * Real.log (Real.log (d : ℝ)) < (S.card : ℝ)}.Infinite := by
  sorry

end P203_ex_5_6

end SilvermanTate_P203_ex_5_6
