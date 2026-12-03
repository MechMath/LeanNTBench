import Mathlib

namespace Sec1
namespace IV_1_ex5

open scoped commutatorElement

theorem statement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (f : G →* A) (hf : Continuous f) :
    ∃ g : TopologicalAbelianization G →* A, Continuous g ∧
      g.comp (QuotientGroup.mk' ((commutator G).topologicalClosure)) = f := by
  let N : Subgroup G := (commutator G).topologicalClosure
  have hcomm : commutator G ≤ f.ker := by
    rw [_root_.commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change f ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact (commutatorElement_eq_one_iff_commute).2 (Commute.all _ _)
  have hclosed : IsClosed (f.ker : Set G) := by
    change IsClosed (f ⁻¹' ({1} : Set A))
    exact isClosed_singleton.preimage hf
  have hN : N ≤ f.ker := by
    exact Subgroup.topologicalClosure_minimal (commutator G) hcomm hclosed
  let g : G ⧸ N →* A := QuotientGroup.lift N f hN
  have hgcont : Continuous g := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    convert hf using 1
  refine ⟨g, hgcont, ?_⟩
  exact QuotientGroup.lift_comp_mk' N f hN

end IV_1_ex5
end Sec1
