/- @problem
id:          NT-0404
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P203.ex.5.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P203_ex_5_4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/404
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P203_ex_5_4



/- ═══════════════ P203, Exercise 5.4 — x³+y³ = m has at most d(m) solutions with x ≤ y ═══════════════ -/

namespace P203_ex_5_4

/-- **Silverman–Tate, Exercise 5.4.** Let `m ≥ 2` be an integer, and let `d(m)` denote the number
of distinct positive divisors of `m`. Then the equation `x³ + y³ = m` has no more than `d(m)`
solutions in pairs of integers `(x, y)` with `x ≤ y`.

FIDELITY: `d(m)` is `m.divisors.card` (`Nat.divisors`); "at most `d(m)` solutions" is encoded as:
every `Finset` of distinct solution pairs with `x ≤ y` has cardinality `≤ d(m)`. This is
equivalent to the solution set being finite with at most `d(m)` elements. -/
theorem statement (m : ℕ) (hm : 2 ≤ m) (S : Finset (ℤ × ℤ))
    (hS : ∀ P ∈ S, P.1 ^ 3 + P.2 ^ 3 = (m : ℤ) ∧ P.1 ≤ P.2) :
    S.card ≤ m.divisors.card := by
  sorry

end P203_ex_5_4

end SilvermanTate_P203_ex_5_4
