/- @problem
id:          NT-0274
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/284
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_1_Ex3




namespace Sec1

namespace IV_1_ex3

open Topology

/-- **Neukirch IV.§1, Exercise 3** (p. 265).

"A compact Hausdorff group is totally disconnected if and only if its neutral
element admits a basis of neighbourhoods consisting only of normal subgroups."

The basis condition is rendered: every neighbourhood `U` of `1` contains a normal
subgroup `N` which is itself a neighbourhood of `1` (such a subgroup is
automatically open). -/
theorem statement (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] :
    TotallyDisconnectedSpace G ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧
        (N : Set G) ∈ 𝓝 (1 : G) ∧ (N : Set G) ⊆ U := by
  sorry

end IV_1_ex3

end Sec1

end Neukirch_ANT_IV_1_Ex3
