/- @problem
id:          NT-0424
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P197.thm.5.12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_P197_thm_5_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/424
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P197_thm_5_12



/- ═══════════════ P197, Theorem 5.12 (Thue) — only finitely many p/q with |p/q − ∛b| ≤ C/q³ ═══════════════ -/

namespace P197_thm_5_12

/-- **Silverman–Tate, Theorem 5.12 (Diophantine Approximation Theorem, Thue).** Let `b` be a
positive integer that is not a perfect cube, and let `β = ∛b`. Let `C` be a fixed positive
constant. Then there are only finitely many pairs of integers `(p, q)` with `q > 0` that satisfy
the inequality `|p/q − β| ≤ C/q³`.

FIDELITY: the real cube root `∛b` is encoded as `(b : ℝ) ^ ((1 : ℝ)/3)` (`Real.rpow`), which is
the genuine positive cube root since `b > 0`. -/
theorem statement (b : ℤ) (hb : 0 < b) (hcube : ¬∃ a : ℤ, a ^ 3 = b) (C : ℝ) (hC : 0 < C) :
    {pq : ℤ × ℤ | 0 < pq.2 ∧
      |(pq.1 : ℝ) / (pq.2 : ℝ) - (b : ℝ) ^ ((1 : ℝ) / 3)| ≤ C / (pq.2 : ℝ) ^ 3}.Finite := by
  sorry

end P197_thm_5_12

end SilvermanTate_P197_thm_5_12
