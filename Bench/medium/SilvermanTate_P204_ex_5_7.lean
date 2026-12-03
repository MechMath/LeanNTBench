/- @problem
id:          NT-0406
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P204.ex.5.7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P204_ex_5_7.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/406
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P204_ex_5_7



/- ═══════════════ P204, Exercise 5.7 — Dirichlet-type approximation ═══════════════ -/

namespace P204_ex_5_7

/-- **Silverman–Tate, Exercise 5.7(a).** Let `β ∈ ℝ`. For every integer `q ≥ 1` there is an
integer `p` so that the rational number `p/q` satisfies `|p/q − β| ≤ 1/(2q)`. -/
theorem statement_a (β : ℝ) (q : ℤ) (hq : 1 ≤ q) :
    ∃ p : ℤ, |(p : ℝ) / (q : ℝ) - β| ≤ 1 / (2 * (q : ℝ)) := by
  sorry

/-- **Silverman–Tate, Exercise 5.7(b).** Let `β ∈ ℝ` with `β ∉ ℚ`. Then there are infinitely many
rational numbers `p/q` satisfying `|p/q − β| < 1/q²`.

FIDELITY: "infinitely many rational numbers `p/q`" is encoded as the infinitude of the set of
rationals `r` with `|r − β| < 1/r.den²`, i.e. `q` is the denominator of `r = p/q` in lowest
terms (the standard convention for such statements). -/
theorem statement_b (β : ℝ) (hβ : Irrational β) :
    {r : ℚ | |(r : ℝ) - β| < 1 / (r.den : ℝ) ^ 2}.Infinite := by
  sorry

end P204_ex_5_7

end SilvermanTate_P204_ex_5_7
