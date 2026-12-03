/- @problem
id:          NT-0311
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/321
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.ProfiniteModulation

namespace Neukirch_ANT_IV_6_Ex12.Sec6B.IV_6_ex12

open CategoryTheory LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20
universe u

/-- Neukirch IV.6 Exercise 12 (p. 308). The stabilizer abelianizations extend
to a modulation valued in profinite abelian groups. On connected objects,
pull is actual transfer, push is induced by inclusion, and changing the
base point acts by actual conjugation. All identifications preserve topology.

Existence of the modulation, its profinite topologies, and these compatible
identifications is the conclusion; no modulation laws are hypotheses. -/
theorem statement
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] :
    ∃ (B : GModulation G) (T : ProfiniteModulationTopology B),
      letI := T.topology
      ∃ (ι : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
          B.obj X ≃ₜ+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))),
        IsPiAbModulation G B (fun X hX x => (ι X hX x).toAddEquiv) := by
  sorry

end Neukirch_ANT_IV_6_Ex12.Sec6B.IV_6_ex12
