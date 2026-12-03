import solutions.ProofSupport.NT0133DeRhamNondegenerate
import Common.PAdicHodge.GeneralDeRhamGeneratorFiltration

/-! The general-base generator filtration has the expected degree-zero term. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
variable [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem generalGeneratorFiltrationK_zero_eq_plusSpan :
    generalGeneratorFiltrationK K p 0 =
      Submodule.span K (Set.range (toGeneralGeneratorDeRham K p)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, b, rfl⟩
    apply Submodule.subset_span
    refine ⟨b, ?_⟩
    simp
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    apply Submodule.subset_span
    let a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
      a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p} :=
      ⟨ValuedFontaine.explicitThetaQKernelElement (Completed K) p,
        ValuedFontaine.explicitThetaQKernelElement_mem_generators (Completed K) p⟩
    refine ⟨a, b, ?_⟩
    simp

theorem one_mem_generalGeneratorFiltrationK_zero :
    (1 : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) ∈
      generalGeneratorFiltrationK K p 0 := by
  rw [generalGeneratorFiltrationK_zero_eq_plusSpan K p]
  apply Submodule.subset_span
  exact ⟨1, map_one _⟩

theorem generalGeneratorFiltrationK_zero_ne_bot :
    generalGeneratorFiltrationK K p 0 ≠ ⊥ := by
  letI : Nontrivial (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) :=
    ValuedFontaine.deRhamGeneratorLocalization_nontrivial (Completed K) p
  intro hbot
  have hmem := one_mem_generalGeneratorFiltrationK_zero K p
  rw [hbot] at hmem
  exact (one_ne_zero :
    (1 : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) ≠ 0)
      (by simpa using hmem)

end
end LeanNTBench.PAdicHodge.GeneralBase
