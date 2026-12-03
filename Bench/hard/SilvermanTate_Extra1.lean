/- @problem
id:          NT-0422
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Extra1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Extra1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/422
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Extra 1 — y² = x³ − p²x has rank 0 for p ≡ 3 (mod 8) ═══════════════ -/

namespace SilvermanTate_Extra1

/-- The rank of a (finitely generated) additive commutative group `G`, computed
as the `ℚ`-dimension of `ℚ ⊗[ℤ] G` (tensoring with `ℚ` kills torsion and leaves
the free rank); additive analogue of the Neukirch exemplar's `I_12_12.grpRank`. -/
noncomputable def grpRank (G : Type*) [AddCommGroup G] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ G)

/-- The elliptic curve `y² = x³ − p²x` over `ℚ`. -/
def W (p : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩

/-- Extra 1: if `p` is a prime with `p ≡ 3 (mod 8)`, then the group of rational
points of `y² = x³ − p²x` has rank `0`.

FIDELITY: the rank is encoded as `grpRank C(ℚ) = Module.finrank ℚ (ℚ ⊗[ℤ] C(ℚ))`;
the finite generation hypothesis `hFG` is the Mordell–Weil theorem for this
curve (true, hence harmless), included so that `grpRank = 0` is genuinely
equivalent to "rank 0", i.e. to `C(ℚ)` being finite (`finrank` of an
infinite-dimensional space is `0` by convention, so without `hFG` the
statement could be satisfied vacuously by an infinite-rank group). -/
theorem statement (p : ℕ) (hp : p.Prime) (hp8 : p ≡ 3 [MOD 8])
    (hFG : AddGroup.FG (W p).toAffine.Point) :
    grpRank (W p).toAffine.Point = 0 := by
  sorry

end SilvermanTate_Extra1
