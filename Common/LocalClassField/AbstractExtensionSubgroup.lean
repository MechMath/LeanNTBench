/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from GaloisCohomology/Cyclic/NormKernelVanishing.lean.
-/
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

namespace CyclicCohomology

universe u

/-- The closed subgroup of an upper field, viewed inside the subgroup
representing its base field. -/
abbrev extensionSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (_hLK : L.toSubgroup ≤ K.toSubgroup) :
    Subgroup K.toSubgroup :=
  L.toSubgroup.subgroupOf K.toSubgroup

@[simp]
theorem mem_extensionSubgroup_iff {G : Type u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (g : K.toSubgroup) :
    g ∈ extensionSubgroup K L hLK ↔ (g : G) ∈ L := Iff.rfl

theorem extensionSubgroup_isClosed {G : Type u} [Group G]
    [TopologicalSpace G] (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IsClosed (extensionSubgroup K L hLK : Set K.toSubgroup) := by
  change IsClosed ((fun x : K.toSubgroup => (x : G)) ⁻¹' (L : Set G))
  exact L.isClosed'.preimage continuous_subtype_val

end CyclicCohomology
