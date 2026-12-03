import Common.ClassField.Modulation

/-! Topology data needed to state a modulation valued in pro-abelian groups.
This module supplies no topology for a particular modulation and proves no
exercise conclusion: existence of the topology belongs to the benchmark goal. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_common

open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A modulation with profinite abelian object groups and continuous pull/push.
Together with compactness and the Hausdorff property, the algebraic disjoint-
union isomorphism in `GModulation` is then an isomorphism of topological groups. -/
structure ProfiniteModulationTopology (M : GModulation G) where
  [topology : ∀ X : BSet G, TopologicalSpace (M.obj X)]
  [topologicalAddGroup : ∀ X : BSet G, IsTopologicalAddGroup (M.obj X)]
  [compact : ∀ X : BSet G, CompactSpace (M.obj X)]
  [hausdorff : ∀ X : BSet G, T2Space (M.obj X)]
  [totallyDisconnected : ∀ X : BSet G, TotallyDisconnectedSpace (M.obj X)]
  continuous_pull : ∀ {X Y : BSet G} (f : X ⟶ Y), Continuous (M.pull f)
  continuous_push : ∀ {X Y : BSet G} (f : X ⟶ Y), Continuous (M.push f)

end LeanNTBench.ClassField.Sec6B.IV_6_common
