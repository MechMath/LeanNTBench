/- @problem
id:          NT-0426
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P204.ex.5.9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_P204_ex_5_9.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/426
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P204_ex_5_9



/- ═══════════════ P204, Exercise 5.9 — approximation to ᵈ√b and finiteness of ax^d + by^d = c ═══════════════ -/

namespace P204_ex_5_9

/-- **Silverman–Tate, Exercise 5.9(a).** Let `d ≥ 3` be an integer, and let `b` be an integer
that is not a perfect `d`-th power. Let `C` be a constant. Then there are only finitely many
rational numbers `p/q` satisfying the inequality `|p/q − ᵈ√b| ≤ C/q^((d+3)/2)`.

FIDELITY: the real `d`-th root `ᵈ√b` is encoded as a real number `β` with `β ^ d = b` (this
avoids `Real.rpow` sign issues for negative `b` with odd `d`, and is exactly a real `d`-th root
of `b`); the fraction `p/q` is in lowest terms, `q = r.den`; the exponent `(d+3)/2` is real
division, via `Real.rpow`. -/
theorem statement_a (d : ℕ) (hd : 3 ≤ d) (b : ℤ) (hb : ¬∃ a : ℤ, a ^ d = b)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (C : ℝ) :
    {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}.Finite := by
  sorry

/-- **Silverman–Tate, Exercise 5.9(b).** Let `d ≥ 3` be an integer, let `b` be an integer that is
not a perfect `d`-th power, and let `a, b, c` be non-zero integers. Then the equation
`ax^d + by^d = c` has only finitely many solutions `x, y ∈ ℤ`.

FIDELITY: `b` carries both hypotheses from the exercise: it is non-zero and not a perfect `d`-th
power (the latter is part of the exercise's standing assumptions and is what part (a) needs). -/
theorem statement_b (d : ℕ) (hd : 3 ≤ d) (a b c : ℤ) (ha : a ≠ 0) (hb0 : b ≠ 0) (hc : c ≠ 0)
    (hb : ¬∃ k : ℤ, k ^ d = b) :
    {P : ℤ × ℤ | a * P.1 ^ d + b * P.2 ^ d = c}.Finite := by
  sorry

end P204_ex_5_9

end SilvermanTate_P204_ex_5_9
