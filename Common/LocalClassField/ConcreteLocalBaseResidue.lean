/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteResidueActionIndex
import Common.LocalClassField.ResidueAlgebraicallyClosed

set_option autoImplicit false

namespace LocalClassFieldTheory

open ValuationTheory RamificationTheory LocalFieldTheory
open HilbertRamification.ValuationSubring
open scoped ValuativeRel

noncomputable section

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private noncomputable def localBaseValuationSubringEquivDecompositionField :
    (localCompleteDVF K).valuationSubring ≃+*
      decompositionFieldValuationSubring K
        (localSeparableValuationSubring K) := by
  let A := localSeparableValuationSubring K
  let Z := decompositionField K A
  have hZ : Z = ⊥ := by
    change IntermediateField.fixedField (decompositionGroup K A) = ⊥
    rw [localSeparableDecompositionGroup_eq_top K]
    simpa using
      (InfiniteGalois.fixedField_fixingSubgroup
        (⊥ : IntermediateField K (SeparableClosure K)))
  let eKZ : K ≃ₐ[K] Z :=
    (IntermediateField.botEquiv K (SeparableClosure K)).symm.trans
      (IntermediateField.equivOfEq hZ.symm)
  refine
    { toFun := fun x => ⟨eKZ (x : K), ?_⟩
      invFun := fun z => ⟨eKZ.symm (z : Z), ?_⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact eKZ.symm_apply_apply (x : K)
      right_inv := fun z => by
        apply Subtype.ext
        exact eKZ.apply_symm_apply (z : Z)
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add eKZ (x : K) (y : K)
      map_mul' := fun x y => by
        apply Subtype.ext
        exact map_mul eKZ (x : K) (y : K) }
  · change ((eKZ x : Z) : SeparableClosure K) ∈ A
    have he : ((eKZ x : Z) : SeparableClosure K) =
        algebraMap K (SeparableClosure K) (x : K) := by
      rfl
    rw [he]
    exact (localSeparableValuationSubring_pullback K (x : K)).2 x.property
  · change eKZ.symm (z : Z) ∈
      (localCompleteDVF K).valuation.valuationSubring
    apply (localSeparableValuationSubring_pullback K (eKZ.symm (z : Z))).1
    have he : algebraMap K (SeparableClosure K) (eKZ.symm (z : Z)) =
        ((z : Z) : SeparableClosure K) := by
      exact congrArg Subtype.val (eKZ.apply_symm_apply (z : Z))
    rw [he]
    exact z.property

noncomputable def localBaseResidueEquivDecompositionResidue :
    (localCompleteDVF K).residueField ≃+*
      decompositionResidueField K (localSeparableValuationSubring K) :=
  (IsLocalRing.ResidueField.mapEquiv
      (localBaseValuationSubringEquivDecompositionField K)).trans
    (decompositionFieldResidueEquiv (K := K)
      (localSeparableValuationSubring K))

theorem localBaseResidueEquivDecompositionResidue_algebraMap
    (x : (localCompleteDVF K).valuationSubring) :
    algebraMap
        (decompositionResidueField K (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K))
        (localBaseResidueEquivDecompositionResidue K
          (IsLocalRing.residue (localCompleteDVF K).valuationSubring x)) =
      IsLocalRing.residue (localSeparableValuationSubring K)
        (⟨algebraMap K (SeparableClosure K) (x : K),
          (localSeparableValuationSubring_pullback K (x : K)).2
            x.property⟩ : localSeparableValuationSubring K) := by
  rfl

noncomputable instance localDecompositionResidueFinite :
    Finite (decompositionResidueField K
      (localSeparableValuationSubring K)) := by
  have : Finite (localCompleteDVF K).residueField := by
    change Finite 𝓀[K]
    infer_instance
  exact Finite.of_equiv (localCompleteDVF K).residueField
    (localBaseResidueEquivDecompositionResidue K).toEquiv

noncomputable instance localDecompositionResidueFintype :
    Fintype (decompositionResidueField K
      (localSeparableValuationSubring K)) :=
  Fintype.ofFinite _

end
end LocalClassFieldTheory
