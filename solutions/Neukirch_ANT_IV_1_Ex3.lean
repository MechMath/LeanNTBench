import Mathlib

namespace Sec1

namespace IV_1_ex3

open Topology

theorem statement (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] :
    TotallyDisconnectedSpace G ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧
        (N : Set G) ∈ 𝓝 (1 : G) ∧ (N : Set G) ⊆ U := by
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hVopen, h1V⟩ := mem_nhds_iff.mp hU
    obtain ⟨N, hNV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVopen h1V
    exact ⟨N.toSubgroup, inferInstance, N.isOpen.mem_nhds (one_mem N.toSubgroup), hNV.trans hVU⟩
  · intro h
    rw [totallyDisconnectedSpace_iff_connectedComponent_one]
    ext g
    constructor
    · intro hg
      by_contra hg1
      let U : Set G := ({g} : Set G)ᶜ
      have hgneq : g ≠ (1 : G) := by simpa using hg1
      have h1U : (1 : G) ∈ U := by simpa [U] using Ne.symm hgneq
      have hU : U ∈ 𝓝 (1 : G) := isOpen_compl_singleton.mem_nhds h1U
      obtain ⟨N, _, hNnhds, hNU⟩ := h U hU
      have hNopen : IsOpen (N : Set G) := Subgroup.isOpen_of_mem_nhds N hNnhds
      have hNclopen : IsClopen (N : Set G) := ⟨Subgroup.isClosed_of_isOpen N hNopen, hNopen⟩
      have hgN : g ∈ (N : Set G) :=
        hNclopen.connectedComponent_subset (one_mem N) hg
      have hbad := hNU hgN
      simpa [U] using hbad
    · intro hg
      have hg1 : g = 1 := Set.mem_singleton_iff.mp hg
      simpa [hg1] using (mem_connectedComponent (x := (1 : G)))

end IV_1_ex3

end Sec1
