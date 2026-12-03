/- @problem
id:          NT-0407
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P204.ex.5.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P204_ex_5_8.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/407
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P204_ex_5_8



/- ═══════════════ P204, Exercise 5.8 — gap principle for |p/q − β| ≤ 1/q³ ═══════════════ -/

namespace P204_ex_5_8

/-- A rational number `r = p/q` (in lowest terms, `q = r.den ≥ 1`) is a *solution* for `β` if it
satisfies the inequality `|p/q − β| ≤ 1/q³`.

FIDELITY: as in Exercise 5.7, the fraction `p/q` is taken in lowest terms, so `q = r.den`. -/
def IsSolution (β : ℝ) (r : ℚ) : Prop := |(r : ℝ) - β| ≤ 1 / (r.den : ℝ) ^ 3

/-- **Silverman–Tate, Exercise 5.8(a).** Suppose that `p/q` and `p′/q′` are distinct solutions of
`|p/q − β| ≤ 1/q³` with `q′ ≥ q`. Then `q′ ≥ q²/2`.

FIDELITY: `q′ ≥ q²/2` is encoded in ℕ as `q² ≤ 2·q′`, which is equivalent. -/
theorem statement_a (β : ℝ) (r r' : ℚ) (hr : IsSolution β r) (hr' : IsSolution β r')
    (hne : r ≠ r') (hden : r.den ≤ r'.den) :
    r.den ^ 2 ≤ 2 * r'.den := by
  sorry

/-- **Silverman–Tate, Exercise 5.8(b).** Suppose that `p₀/q₀, p₁/q₁, …, p_r/q_r` is a list of
distinct solutions of `|p/q − β| ≤ 1/q³` with `4 ≤ q₀ ≤ q₁ ≤ ⋯ ≤ q_r`. Then `q_r ≥ 2^(2^r)`.

FIDELITY: the list is encoded as an injective function `s : Fin (N+1) → ℚ` (so the rationals are
pairwise distinct) whose denominators are monotone with `(s 0).den ≥ 4`; the book's index `r` is
`N` here. -/
theorem statement_b (β : ℝ) (N : ℕ) (s : Fin (N + 1) → ℚ)
    (hsol : ∀ i, IsSolution β (s i)) (hinj : Function.Injective s)
    (hmono : Monotone fun i => (s i).den) (h4 : 4 ≤ (s 0).den) :
    2 ^ 2 ^ N ≤ (s (Fin.last N)).den := by
  sorry

end P204_ex_5_8

end SilvermanTate_P204_ex_5_8
