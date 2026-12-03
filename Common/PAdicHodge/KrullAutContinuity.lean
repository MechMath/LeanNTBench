import Mathlib

/-! A continuity criterion for the concrete automorphism identifications
used in constructing the unramified Cohen Galois presentation. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped Topology

/-- A homomorphism to a Krull automorphism group is continuous when the
preimage of each point stabilizer is open. -/
theorem continuous_galoisHom_of_open_fixed_sets
    {G K L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [Field L] [Algebra K L]
    (f : G →* (L ≃ₐ[K] L))
    (hf : ∀ x : L, IsOpen {g : G | f g x = x}) : Continuous f := by
  classical
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def]
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨M, hM, hMs⟩ := hs
  letI : FiniteDimensional K M := hM
  let b := Module.Free.chooseBasis K M
  let H : Set G := ⋂ i, {g : G | f g (b i : L) = (b i : L)}
  have hH : IsOpen H := isOpen_iInter_of_finite (fun i => hf (b i))
  have hOne : (1 : G) ∈ H := by simp [H]
  apply Filter.mem_of_superset (hH.mem_nhds hOne)
  intro g hg
  apply hMs
  apply (IntermediateField.mem_fixingSubgroup_iff M (f g)).mpr
  intro x hx
  have he : (f g).toLinearMap.comp M.val.toLinearMap = M.val.toLinearMap := by
    apply b.ext
    intro i
    exact Set.mem_iInter.mp hg i
  exact LinearMap.congr_fun he ⟨x, hx⟩

end
end LeanNTBench.PAdicHodge
