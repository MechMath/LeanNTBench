/- @problem
id:          NT-0302
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 5.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_5_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/312
upstream:
reviewed_by:
defects:     corrected-source-completion-and-norm-weight
-/
import Common.ClassField.Microprime

/-! The source norm square is corrected by the residue-degree power. The
microprime map takes values in the canonical finite-norm completion, avoiding
the unproved surjectivity of the raw quotient into that completion. See
metadata/NT-0302-source-audit.md. -/

namespace Neukirch_ANT_IV_5_Ex3
namespace Sec5.IV_5_ex3

open LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The map on microprimes induces the reciprocity isomorphism at every
finite Galois level. Passing to the actual abelianization is necessary:
the norm quotient is commutative even for a nonabelian extension. -/
def InducesReciprocity (d : G →* Multiplicative (ZP Set.univ))
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal),
    letI := hN
    let S : Finset (NormLevels H) := {⟨L, hLH⟩}
    ∃ e : Abelianization (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ≃*
      FiniteNormQuotient (A := A) H S,
      ∀ (P : Microprime d H) (s : H), IsPrimitiveFrobenius d H s →
        P.val = conjugacyClassIn H s →
        e (Abelianization.of (QuotientGroup.mk s)) = (r H P).coord S

variable
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (hmodule : IsDiscreteModule (G := G) (A := A))
    (hproc : ClosedAbelianSubgroupsProcyclic G)
    (v : BasePValuation (A := A) Set.univ d)
    (hcohomology : UnitCohomologyVanishes d (v.toPValuation hd_surj))

include hd_cont hmodule hproc hcohomology

/-- Neukirch IV.5 Exercise 3, p. 299, first part: construct the canonical
microprime mapping and prove the residue-degree-weighted norm/restriction
square commutes.

The map is uniquely specified by formula (5.2) at all finite Galois levels.
All norms are coset products and all relative valuations come from the
single Henselian base valuation. In particular, existence of this map is
a conclusion, not supplied by a free function or by reciprocity axioms.
The spectrum uses the setting of IV.4 Exercise 1, p. 290. The codomain is
the inverse limit of actual finite norm quotients. -/
theorem statement_a :
    ∃! r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H,
      IsMicroprimeReciprocity d v hd_surj r ∧ MicroprimeNormCompatible d r := by
  sorry

/-- The map just constructed induces the reciprocity isomorphism for every
finite Galois extension. The defining finite-level formula is the only
property of the proposed map used as input; neither an isomorphism nor
functoriality is assumed. -/
theorem statement_b
    (hraw : RawCyclicClassFieldAxiom (G := G) (A := A))
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H)
    (hr : IsMicroprimeReciprocity d v hd_surj r) :
    InducesReciprocity d r := by
  sorry

/-- Both parts of Neukirch IV.5 Exercise 3: a unique canonical microprime
map, its norm functoriality, and the induced finite reciprocity isomorphisms.
The source's inverse-limit hint is a possible proof method, not an assumed
solution packaged into the common definitions. -/
theorem statement
    (hraw : RawCyclicClassFieldAxiom (G := G) (A := A)) :
    ∃! r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H,
      IsMicroprimeReciprocity d v hd_surj r ∧ MicroprimeNormCompatible d r ∧
        InducesReciprocity d r := by
  sorry

end Sec5.IV_5_ex3
end Neukirch_ANT_IV_5_Ex3
