/- @problem
id:          NT-0423
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Extra2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Extra2.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/423
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Extra 2 — y² = x³ − n²x has rank 1 in three cases ═══════════════ -/

namespace SilvermanTate_Extra2

/-- The rank of a (finitely generated) additive commutative group `G`, computed
as the `ℚ`-dimension of `ℚ ⊗[ℤ] G` (same encoding as
`SilvermanTate_Extra1.grpRank`). -/
noncomputable def grpRank (G : Type*) [AddCommGroup G] : ℕ :=
  Module.finrank ℤ G

/-- The elliptic curve `y² = x³ − n²x` over `ℚ`. -/
def W (n : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩

/-- Extra 2(a): if `n` is a prime with `n ≡ 5 (mod 8)`, then `y² = x³ − n²x`
has rank `1` over `ℚ`. (Rank encoding and the Mordell–Weil hypothesis `hFG` as
in `SilvermanTate_Extra1.statement`.) -/
theorem statement_a (n : ℕ) (hn : n.Prime) (hn8 : n ≡ 5 [MOD 8]) :
    grpRank (W n).toAffine.Point = 1 := by
  sorry

/-- Extra 2(b): if `n` is a prime with `n ≡ 7 (mod 8)`, then `y² = x³ − n²x`
has rank `1` over `ℚ`. -/
theorem statement_b (n : ℕ) (hn : n.Prime) (hn8 : n ≡ 7 [MOD 8]) :
    grpRank (W n).toAffine.Point = 1 := by
  sorry

/-- Extra 2(c): if `n` is twice a prime and `n ≡ 6 (mod 8)`, then
`y² = x³ − n²x` has rank `1` over `ℚ`.

FIDELITY: transcribed exactly as in the source tex ("`n` is twice a prime with
`n ≡ 6 (mod 8)`"): `n = 2q` for a prime `q`, together with `n ≡ 6 (mod 8)`
(equivalently `q ≡ 3 (mod 4)`). -/
theorem statement_c (n : ℕ) (hn : ∃ q : ℕ, q.Prime ∧ n = 2 * q)
    (hn8 : n ≡ 6 [MOD 8]) :
    grpRank (W n).toAffine.Point = 1 := by
  sorry

end SilvermanTate_Extra2
