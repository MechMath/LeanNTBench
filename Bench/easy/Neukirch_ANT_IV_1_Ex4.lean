/- @problem
id:          NT-0275
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/285
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_1_Ex4




namespace Sec1

namespace IV_1_ex4

/-- **Neukirch IV.§1, Exercise 4** (p. 265).

"Every quotient `G/H` of a profinite group `G` by a closed normal subgroup `H`
is a profinite group."

"Profinite" is rendered by the characterization established in Neukirch IV.§1
(and used to define Mathlib's `ProfiniteGrp`): a compact, Hausdorff, totally
disconnected topological group. The quotient `G ⧸ H` carries the quotient
topology (and is a topological group, by the Mathlib instance for quotients by
normal subgroups); the conclusion is that it is again compact, Hausdorff and
totally disconnected. -/
theorem statement (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    CompactSpace (G ⧸ H) ∧ T2Space (G ⧸ H) ∧ TotallyDisconnectedSpace (G ⧸ H) := by
  sorry

end IV_1_ex4

end Sec1

end Neukirch_ANT_IV_1_Ex4
