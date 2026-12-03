/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteSelectedResidueClosed
import Common.LocalClassField.ResidueDatum

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

namespace LocalClassFieldTheory

open ClassFormation ValuationTheory RamificationTheory LocalFieldTheory
open HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

noncomputable section

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private noncomputable def localSelectedResidueLift
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    localSeparableValuationSubring K :=
  Classical.choose (IsLocalRing.residue_surjective x)

@[simp]
private theorem localSelectedResidueLift_residue
    (x : selectedResidueField (localSeparableValuationSubring K)) :
    IsLocalRing.residue (localSeparableValuationSubring K)
        (localSelectedResidueLift K x) = x :=
  Classical.choose_spec (IsLocalRing.residue_surjective x)

private theorem localSeparableResidueAlgAction_continuous :
    Continuous
      (residueAlgActionOfEqTop K
        (localSeparableValuationSubring K)
        (localSeparableDecompositionGroup_eq_top K)) := by
  classical
  let A := localSeparableValuationSubring K
  let k : Type := decompositionResidueField K A
  let Omega : Type := selectedResidueField A
  let hA := localSeparableDecompositionGroup_eq_top K
  let rho := residueAlgActionOfEqTop K A hA
  refine continuous_of_continuousAt_one rho ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff k Omega s).1 hs with
    ⟨E, hE, hEs⟩
  let : Algebra k E := E.algebra
  let : FiniteDimensional k E := hE
  let : Finite E := Module.finite_of_finite
    (decompositionResidueField K (localSeparableValuationSubring K))
  let : Fintype E := Fintype.ofFinite E
  let lifts : Finset (SeparableClosure K) :=
    Finset.univ.image (fun x : E =>
      ((localSelectedResidueLift K (x : Omega) : A) : SeparableClosure K))
  let F : IntermediateField K (SeparableClosure K) :=
    IntermediateField.adjoin K (lifts : Set (SeparableClosure K))
  let : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin (fun x _hx =>
      Algebra.IsIntegral.isIntegral x)
  refine (krullTopology_mem_nhds_one_iff K (SeparableClosure K)
    (rho ⁻¹' s)).2 ?_
  refine ⟨F, inferInstance, ?_⟩
  intro sigma hsigma
  apply hEs
  change rho sigma ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : E := ⟨x, hx⟩
  let a : A := localSelectedResidueLift K (y : Omega)
  have ha_lifts : (a : SeparableClosure K) ∈ lifts := by
    apply Finset.mem_image.mpr
    exact ⟨y, Finset.mem_univ y, rfl⟩
  have haF : (a : SeparableClosure K) ∈ F :=
    IntermediateField.subset_adjoin (F := K)
      (S := (lifts : Set (SeparableClosure K))) ha_lifts
  have hfix : sigma (a : SeparableClosure K) = (a : SeparableClosure K) :=
    (IntermediateField.mem_fixingSubgroup_iff F sigma).mp hsigma
      (a : SeparableClosure K) haF
  change rho sigma (y : Omega) = (y : Omega)
  rw [← localSelectedResidueLift_residue K (y : Omega)]
  change IsLocalRing.residue A
      ((toDecompositionGroupOfEqTop
        K A hA sigma) • a) = IsLocalRing.residue A a
  congr 1
  apply Subtype.ext
  exact hfix

noncomputable def localSeparableResidueAlgAction :
    Gal(SeparableClosure K / K) →ₜ*
      (selectedResidueField (localSeparableValuationSubring K) ≃ₐ[
        decompositionResidueField K (localSeparableValuationSubring K)]
          selectedResidueField (localSeparableValuationSubring K)) where
  toMonoidHom :=
    residueAlgActionOfEqTop K
      (localSeparableValuationSubring K)
      (localSeparableDecompositionGroup_eq_top K)
  continuous_toFun := localSeparableResidueAlgAction_continuous K

theorem localSeparableResidueAlgAction_surjective :
    Function.Surjective (localSeparableResidueAlgAction K) := by
  exact residueAlgActionOfEqTop_surjective K
    (localSeparableValuationSubring K)
    (localSeparableDecompositionGroup_eq_top K)

noncomputable def localResidueDegree :
    Gal(SeparableClosure K / K) →ₜ* ZHatMul where
  toMonoidHom :=
    (residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K))).toMonoidHom.comp
        (localSeparableResidueAlgAction K).toMonoidHom
  continuous_toFun :=
    (residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField
        (localSeparableValuationSubring K))).continuous_toFun.comp
      (localSeparableResidueAlgAction K).continuous_toFun

theorem localResidueDegree_surjective :
    Function.Surjective (localResidueDegree K) := by
  intro z
  obtain ⟨tau, htau⟩ :=
    (residueDatumIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField
        (localSeparableValuationSubring K))).degree_surjective z
  obtain ⟨sigma, hsigma⟩ :=
    localSeparableResidueAlgAction_surjective K tau
  refine ⟨sigma, ?_⟩
  change residueAbsoluteDegreeIn
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K))
        (localSeparableResidueAlgAction K sigma) = z
  rw [hsigma]
  simpa [residueDatumIn] using htau

noncomputable def localResidueDatum :
    DegreeData (Gal(SeparableClosure K / K)) where
  degree := localResidueDegree K
  degree_surjective := localResidueDegree_surjective K

end
end LocalClassFieldTheory
