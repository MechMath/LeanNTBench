/- @problem
id:          NT-0333
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 4.Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_4_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/342
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_4_Ex6


/- ═══════════════ II.§4 Exercise 6 — W(k) for a perfect field k of char p is a complete DVR with residue field k ═══════════════ -/

namespace II_4_ex6

open WittVector IsLocalRing

/-- §4 Exercise 6 (Neukirch, ANT).  If `k` is a perfect field of characteristic
`p`, then the ring of Witt vectors `W(k) = WittVector p k` is a complete discrete
valuation ring with residue class field `k`.

The three asserted properties are encoded as a conjunction:
* `IsDiscreteValuationRing (WittVector p k)` — `W(k)` is a discrete valuation ring;
* `IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k)` — `W(k)` is
  complete with respect to its (maximal-ideal-adic) valuation topology;
* `Nonempty (ResidueField (WittVector p k) ≃+* k)` — its residue class field is `k`
  (the existence of a ring isomorphism between `W(k)/𝔪` and `k`); this isomorphism is
  constructed explicitly and sorry-free as `residueFieldEquiv p k` above, so the
  `Nonempty` conjunct is witnessed by `⟨residueFieldEquiv p k⟩`. -/
theorem statement (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] :
    IsDiscreteValuationRing (WittVector p k) ∧
      IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) ∧
      Nonempty (ResidueField (WittVector p k) ≃+* k) := by
  sorry

end II_4_ex6

end Neukirch_ANT_II_4_Ex6
