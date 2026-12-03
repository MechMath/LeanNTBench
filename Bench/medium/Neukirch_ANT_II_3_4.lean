/- @problem
id:          NT-0331
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 3.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_3_4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/340
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_3_4


/- ═══════════════ II.(3.4) Approximation Theorem — pairwise-inequivalent valuations, simultaneous approximation ═══════════════ -/

namespace II_3_4

/-- Neukirch II.(3.4), Approximation Theorem.

We model a valuation in the sense of (3.1) as a real-valued `AbsoluteValue K ℝ`
(nonnegativity with `|x| = 0 ↔ x = 0`, multiplicativity, and the triangle
inequality are exactly the `AbsoluteValue` axioms).

Neukirch's standing convention in Chapter II §3 tacitly excludes the *trivial*
valuation; we record this faithfully via `(v i).IsNontrivial` for each `i`
(`IsNontrivial v ↔ v ≠ AbsoluteValue.trivial`). This is not an extra strengthening
hypothesis: under Neukirch's conventions all the `| |ᵢ` are nontrivial, and indeed
without it the statement is false (a trivial `| |ᵢ` forces `x = aᵢ` exactly).

'Pairwise inequivalent' (3.2)/(3.3) is encoded as `¬ (v i).IsEquiv (v j)` for `i ≠ j`;
by `AbsoluteValue.isEquiv_iff_lt_one_iff` this `IsEquiv` is exactly Neukirch's
characterization `|x|ᵢ < 1 ↔ |x|ⱼ < 1`. The finite family of valuations is indexed
by a `Fintype ι` (corresponding to `i = 1, … , n`).

The conclusion asserts a single `x : K` with `|x − aᵢ|ᵢ < ε` for all `i`. -/
theorem statement {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ)
    (h_ineq : ∀ i j : ι, i ≠ j → ¬ (v i).IsEquiv (v j))
    (h_nontriv : ∀ i : ι, (v i).IsNontrivial)
    (a : ι → K) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : K, ∀ i : ι, (v i) (x - a i) < ε := by
  sorry

end II_3_4

end Neukirch_ANT_II_3_4
