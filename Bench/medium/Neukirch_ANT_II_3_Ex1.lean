/- @problem
id:          NT-0332
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 3.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_3_Ex1.lean
status:      in-review
targets:     statement_formula, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/341
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_3_Ex1


/- ═══════════════ II.§3 Exercise 1 — |z|=√(z z̄) is the unique valuation of ℂ extending |·| on ℝ ═══════════════ -/

namespace II_3_ex1

open Complex

/-- The complex modulus is given by the book's formula
`|z| = (z·z̄)^(1/2) = √(N_{ℂ|ℝ}(z))`: the Mathlib norm `‖z‖` equals the
nonnegative real square root of `N_{ℂ|ℝ}(z) = Algebra.norm ℝ z`, and the
quantity under the root equals `z · z̄`. -/
theorem statement_formula (z : ℂ) :
    ‖z‖ = Real.sqrt ((Algebra.norm ℝ) z) ∧
      ((Algebra.norm ℝ) z : ℂ) = z * (starRingEnd ℂ) z := by
  sorry

/-- §3 Exercise 1: `|z| = (z·z̄)^(1/2) = √(N_{ℂ|ℝ}(z))` is the only valuation
of `ℂ` (an `AbsoluteValue ℂ ℝ`, i.e. a function satisfying (3.1): nonneg+definite,
multiplicative, triangle inequality) which extends the usual absolute value `|·|`
of `ℝ`.

Faithful encoding of "the only valuation which extends": a conjunction of
EXISTENCE and UNIQUENESS.

* EXISTENCE (`∀ r : ℝ, ‖(r : ℂ)‖ = |r|`): the complex modulus `‖·‖` — which by
  `statement_formula` is exactly `√(N_{ℂ|ℝ}(z)) = (z·z̄)^(1/2)` — really does
  restrict to the standard archimedean absolute value `|·|` on the subfield `ℝ`,
  i.e. it IS a valuation of `ℂ` extending `|·|`.

* UNIQUENESS ("the only"): for every absolute value `v` on `ℂ` whose restriction
  to `ℝ` is the standard absolute value `|·|`, we have `v = ‖·‖` pointwise. The
  trivial valuation is automatically excluded by the restriction hypothesis (it
  would force `v 2 = 2 ≠ 1`), so the `∀`-over-`v` ranges only over genuine
  extensions, as the book intends. -/
theorem statement :
    (∀ r : ℝ, ‖(r : ℂ)‖ = |r|) ∧
      ∀ v : AbsoluteValue ℂ ℝ, (∀ r : ℝ, v (r : ℂ) = |r|) → ∀ z : ℂ, v z = ‖z‖ := by
  sorry

end II_3_ex1

end Neukirch_ANT_II_3_Ex1
