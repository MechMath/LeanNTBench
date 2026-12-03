/- @problem
id:          NT-0323
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 5.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_II_5_1.lean
status:      staging
targets:     statement_i, statement_ii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/333
upstream:
reviewed_by:
defects:
-/
import Mathlib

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
  haveI : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  infer_instance

/-- (5.1)(ii): the valuation ring `𝒪` of a local field `K` is compact. -/
theorem statement_ii : IsCompact ((𝒪[K] : Subring K) : Set K) := by
  haveI : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  haveI : CompactSpace 𝒪[K] :=
    Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  exact isCompact_iff_compactSpace.mpr inferInstance

end II_5_1
