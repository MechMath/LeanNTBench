/- @problem
id:          NT-0323
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 5.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_II_5_1.lean
status:      in-review
targets:     statement_i, statement_ii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/333
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_5_1


/- ═══════════════ II.(5.1) Proposition — a local field is locally compact; its valuation ring is compact ═══════════════ -/

namespace II_5_1

open scoped Valued

/-!
Neukirch, Algebraic Number Theory, II.(5.1) (Proposition).

A *local field* `K` (in the sense of §5) is a field that is complete with respect
to a discrete valuation and has a finite residue class field.  We model this with
Mathlib's `Valued K Γ₀` structure (so the topology/uniformity on `K` is the one
induced by the valuation), together with:
* `[(Valued.v).RankOne]`            — the valuation is nontrivial of rank one
                                       (nonarchimedean, value group of rank one);
* `[IsDiscreteValuationRing 𝒪[K]]`  — the valuation is *discrete*
                                       (its valuation ring is a DVR);
* `[CompleteSpace K]`               — `K` is complete;
* `[Finite 𝓀[K]]`                   — the residue class field `𝒪/𝔭` is finite.

Here `𝒪[K]` is the valuation ring `𝒪` and `𝓀[K] = 𝒪/𝔭` is the residue field.

The proposition asserts two things:
  (i)  `K` is locally compact;
  (ii) its valuation ring `𝒪` is compact.
-/

variable (K : Type*) {Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] [(Valued.v : Valuation K Γ₀).RankOne]
  [IsDiscreteValuationRing 𝒪[K]] [CompleteSpace K] [Finite 𝓀[K]]

/-- (5.1)(i): a local field `K` is locally compact. -/
theorem statement_i : LocallyCompactSpace K := by
  sorry

/-- (5.1)(ii): the valuation ring `𝒪` of a local field `K` is compact. -/
theorem statement_ii : IsCompact ((𝒪[K] : Subring K) : Set K) := by
  sorry

end II_5_1

end Neukirch_ANT_II_5_1
