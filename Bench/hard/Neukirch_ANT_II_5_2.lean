/- @problem
id:          NT-0340
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 5.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_5_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/349
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_II_5_2


/- ═══════════════ II.(5.2) Proposition — local fields are precisely the finite extensions of ℚ_p and 𝔽_p((t)) ═══════════════ -/

namespace II_5_2

open scoped Classical

/-- A *local field* in the sense of Neukirch §5 (book p.134): a field `K` that
is **complete** with respect to a **discrete** (nonarchimedean) valuation and
has a **finite residue class field**.

We encode this as a predicate on the bare field `K` by asserting the existence
of a valuation subring `𝒪 ⊆ K` such that
* `𝒪` is a discrete valuation ring (the valuation is discrete),
* its residue class field `𝒪/𝔭` is finite, and
* there is a `Valued` topology on `K` whose underlying valuation is the
  canonical valuation of `𝒪`, for which `K` is complete.

This matches the project model of `IsLocalField` and is faithful to the book's
definition (a complete discretely-valued field with finite residue field). -/
def IsLocalField (K : Type*) [Field K] : Prop :=
  ∃ (𝒪 : ValuationSubring K),
    IsDiscreteValuationRing 𝒪 ∧
    Finite (IsLocalRing.ResidueField 𝒪) ∧
    ∃ (_uK : Valued K 𝒪.ValueGroup),
      Valued.v = 𝒪.valuation ∧ CompleteSpace K

/-- (5.2) Proposition. *The local fields are precisely the finite extensions of
the fields `ℚ_p` and `𝔽_p((t))`.*

This is the characterization (a biconditional): a field `K` is a local field
iff it is a finite extension of some `ℚ_p` **or** a finite extension of some
`𝔽_p((t))`.

* `ℚ_p` is `Padic p` (`= ℚ_[p]`), the field of `p`-adic numbers.
* `𝔽_p((t))` is `LaurentSeries (ZMod p)`, the field of formal Laurent series in
  `t` over the finite field `𝔽_p = ZMod p`.
* "finite extension `K | k`" is encoded as: `K` carries a `k`-algebra structure
  making it a field and `Module.Finite k K` (finite-dimensional, i.e. finite
  degree). We quantify existentially over the algebra/field structure to range
  over **all** finite extensions of `k` up to the data carried; faithfulness of
  the conclusion requires only that some such structure makes `K` a finite
  extension of one of the two prototypes.

The union "of `ℚ_p` **and** `𝔽_p((t))`" is the disjunction of the two families
(a local field is a finite extension of *one* of them). -/
theorem statement (K : Type*) [Field K] :
    IsLocalField K ↔
      (∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (Padic p) K),
          Module.Finite (Padic p) K) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (LaurentSeries (ZMod p)) K),
          Module.Finite (LaurentSeries (ZMod p)) K) := by
  sorry

end II_5_2

end Neukirch_ANT_II_5_2
