/- @problem
id:          NT-0251
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.24
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_10_24.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/261
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_10_24



open scoped BigOperators

open Filter Topology


/-! ### Exercise 10.24 -/
namespace ENT_10_ex24

/-- **J&J Exercise 10.24.** "[Here `Q_p` denotes the set of quadratic residues
mod `(p)`.]  Show that an odd prime `p` can be written in the form `2x² + y²`
if and only if `-2 ∈ Q_p`, or equivalently `p ≡ 1` or `3 mod (8)`.  (Hint: apply
Minkowski's Theorem, with `X` the interior of an ellipse.)"

For an odd prime `p`, `-2` is a nonzero residue, so membership in `Q_p` is
`IsSquare (-2 : ZMod p)`.  Both stated equivalences are recorded (the hint is
not formal content). -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ((∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) ↔ IsSquare (-2 : ZMod p)) ∧
    ((∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) ↔ (p % 8 = 1 ∨ p % 8 = 3)) := by
  sorry

end ENT_10_ex24

end JonesJones_Ex_10_24
