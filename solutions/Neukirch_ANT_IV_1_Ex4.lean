/- @problem
id:          NT-0275
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex4.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/285
upstream:
reviewed_by:
defects:
-/
import Mathlib



namespace Sec1

namespace IV_1_ex4

open scoped Pointwise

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
  refine ⟨inferInstance, inferInstance, ?_⟩
  letI : TotallySeparatedSpace (G ⧸ H) := by
    refine ⟨?_⟩
    intro x _ y _ hxy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have hab : a⁻¹ * b ∉ H := by
      intro hab
      apply hxy
      apply (QuotientGroup.mk'_eq_mk' (N := H)).2
      refine ⟨a⁻¹ * b, hab, ?_⟩
      group
    have hclosed : (H : Subgroup G) =
        sInf {N : Subgroup G | IsOpen (N : Set G) ∧ H ≤ N} :=
      ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, hH⟩
    have hex : ∃ N : Subgroup G, ∃ (_ : IsOpen (N : Set G) ∧ H ≤ N), a⁻¹ * b ∉ N := by
      rw [hclosed] at hab
      simpa only [Subgroup.mem_sInf, Set.mem_setOf_eq, not_forall, Classical.not_imp] using hab
    obtain ⟨N, ⟨hNopen, hHN⟩, hban⟩ := hex
    let mk : G → G ⧸ H := QuotientGroup.mk
    let A : Set (G ⧸ H) := mk '' (a • (N : Set G))
    have hpre : mk ⁻¹' A = a • (N : Set G) := by
      change (QuotientGroup.mk : G → G ⧸ H) ⁻¹' A = a • (N : Set G)
      rw [QuotientGroup.preimage_image_mk_eq_mul]
      ext z
      simp only [Set.mem_mul, Set.mem_smul_set]
      constructor
      · rintro ⟨u, ⟨v, hv, rfl⟩, w, hw, rfl⟩
        exact ⟨v * w, N.mul_mem hv (hHN hw), by simp [smul_eq_mul, mul_assoc]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨a * v, ⟨v, hv, rfl⟩, 1, H.one_mem, by simp⟩
    have hAopen : IsOpen A := by
      apply (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.mp
      change IsOpen (mk ⁻¹' A)
      rw [hpre]
      exact hNopen.leftCoset a
    have hAclosed : IsClosed A := by
      apply (QuotientGroup.isQuotientMap_mk H).isClosed_preimage.mp
      change IsClosed (mk ⁻¹' A)
      rw [hpre]
      exact (Subgroup.isClosed_of_isOpen N hNopen).leftCoset a
    have haA : mk a ∈ A := by
      change mk a ∈ mk '' (a • (N : Set G))
      refine ⟨a, ?_, rfl⟩
      exact Set.mem_smul_set.mpr ⟨1, N.one_mem, by simp⟩
    have hbA : mk b ∉ A := by
      intro hb
      have hbpre : b ∈ a • (N : Set G) := by
        rw [← hpre]
        exact hb
      rcases (Set.mem_smul_set.mp hbpre) with ⟨n, hn, hbn⟩
      have : a⁻¹ * b ∈ N := by
        change a * n = b at hbn
        have heq : a⁻¹ * b = n := by
          calc
            a⁻¹ * b = a⁻¹ * (a * n) := by rw [← hbn]
            _ = n := by group
        rw [heq]
        exact hn
      exact hban this
    refine ⟨A, Aᶜ, hAopen, hAclosed.isOpen_compl, haA, hbA, ?_, disjoint_compl_right⟩
    intro z
    simp
  exact inferInstance

end IV_1_ex4

end Sec1
