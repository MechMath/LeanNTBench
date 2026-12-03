/- @problem
id:          NT-0430
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.7.MazurConverse
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_ST_2_7_MazurConverse.lean
status:      in-review
targets:     statement_order, statement_torsion
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/430
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_7_MazurConverse



/- ═══════════════ [P58] Theorem 2.7 — converse of Mazur's theorem: all admissible torsion structures occur ═══════════════ -/

namespace ST_2_7_MazurConverse

open WeierstrassCurve

/-!
FIDELITY: "non-singular rational cubic curve" is encoded as an elliptic
Weierstrass curve over `ℚ` (`W : WeierstrassCurve ℚ` with `W.IsElliptic`); every
nonsingular rational cubic possessing a rational point is birationally equivalent
over `ℚ` to such a model, with isomorphic group of rational points, and the curves
the theorem produces have rational points. The set of points of finite order in
`C(ℚ)` is the torsion subgroup `AddCommGroup.torsion W.toAffine.Point`.
-/

/-- [P58] Theorem 2.7 (converse of Mazur's theorem), first part: for every integer
`m` with `1 ≤ m ≤ 10` or `m = 12`, there exists a nonsingular rational cubic curve
`C` such that `C(ℚ)` contains a point of (exact) finite order `m`. -/
theorem statement_order (m : ℕ) (hm : (1 ≤ m ∧ m ≤ 10) ∨ m = 12) :
    ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧
      ∃ P : W.toAffine.Point, addOrderOf P = m := by
  sorry

/-- [P58] Theorem 2.7 (converse of Mazur's theorem), precise form: if a group `G`
has one of the forms
(i) cyclic of order `N` with `1 ≤ N ≤ 10` or `N = 12`, or
(ii) the product of a cyclic group of order two and a cyclic group of order `2N`
with `1 ≤ N ≤ 4`,
then there exists a nonsingular rational cubic curve `C` such that the set of
points of finite order in `C(ℚ)` forms a subgroup isomorphic to `G`. -/
theorem statement_torsion (G : Type*) [AddCommGroup G]
    (hG : (∃ N : ℕ, ((1 ≤ N ∧ N ≤ 10) ∨ N = 12) ∧ Nonempty (G ≃+ ZMod N)) ∨
          (∃ N : ℕ, 1 ≤ N ∧ N ≤ 4 ∧ Nonempty (G ≃+ ZMod 2 × ZMod (2 * N)))) :
    ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧
      Nonempty (AddCommGroup.torsion W.toAffine.Point ≃+ G) := by
  sorry

end ST_2_7_MazurConverse

end SilvermanTate_ST_2_7_MazurConverse
