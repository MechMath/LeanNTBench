/- @problem
id:          NT-0250
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.20
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_9_20.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/260
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_20



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.20 -/
namespace ENT_9_ex20

/-- `q(x)`: the number of square-free integers `m ≤ x` (positive `m`). -/
noncomputable def q (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => Squarefree m)).card

/-- `π(x)`: the number of primes `p ≤ x`. -/
noncomputable def primePi (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊

/-- **J&J Exercise 9.20 (first part).** "Recall that `π(x)` denotes the number
of primes `p ≤ x`.  Show that if `q(x)` denotes the number of square-free
integers `m ≤ x`, then $2^{\pi(x)} \ge q(x) \ge x\,(2 - \pi^{2}/6)$."

Stated for `x ≥ 1` (the range in which the counting functions are nontrivial and
the book's derivation lives; for `0 < x < 1` the lower bound fails since
`q(x) = 0` while `x (2 - π²/6) > 0`). -/
theorem statement_a (x : ℝ) (hx : 1 ≤ x) :
    (q x : ℝ) ≤ 2 ^ primePi x ∧ x * (2 - Real.pi ^ 2 / 6) ≤ (q x : ℝ) := by
  sorry

/-- **J&J Exercise 9.20 (second part).** "… and hence that
$\pi(x)\ge\log_{2}x+\log_{2}(2-\pi^{2}/6)=\ln x/\ln 2+\log_{2}(2-\pi^{2}/6)$."

`Real.logb 2` is the base-2 logarithm, definitionally `ln x / ln 2`, so the
book's two displayed forms coincide.  (The book's parenthetical remark that this
bound is very weak — `π(10⁹) ≥ 28` versus the true `≈ 5·10⁷` — is commentary,
not formal content.)  Stated for `x ≥ 1` as in the first part. -/
theorem statement_b (x : ℝ) (hx : 1 ≤ x) :
    Real.logb 2 x + Real.logb 2 (2 - Real.pi ^ 2 / 6) ≤ (primePi x : ℝ) := by
  sorry

end ENT_9_ex20

end JonesJones_Ex_9_20
