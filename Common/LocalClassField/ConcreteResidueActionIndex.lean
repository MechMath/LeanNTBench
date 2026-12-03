/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteLocalUniqueValuation
import Common.LocalClassField.ResidueDatum

set_option autoImplicit false

namespace LocalClassFieldTheory

open RamificationTheory ClassFormation
open HilbertRamification.ValuationSubring

noncomputable section

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
  [IsGalois K L]

noncomputable def toDecompositionGroupOfEqTop
    (A : _root_.ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    (L ≃ₐ[K] L) →* decompositionGroup K A where
  toFun sigma := ⟨sigma, by rw [hA]; exact Subgroup.mem_top sigma⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

omit [IsGalois K L] in
@[simp] theorem toDecompositionGroupOfEqTop_coe
    (A : _root_.ValuationSubring L)
    (hA : decompositionGroup K A = ⊤)
    (sigma : L ≃ₐ[K] L) :
    (toDecompositionGroupOfEqTop K A hA sigma : L ≃ₐ[K] L) = sigma := rfl

noncomputable def residueAlgActionOfEqTop
    (A : _root_.ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    (L ≃ₐ[K] L) →*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (decompositionGroupResidueAction (K := K) A).comp
    (toDecompositionGroupOfEqTop K A hA)

theorem residueAlgActionOfEqTop_surjective
    (A : _root_.ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    Function.Surjective (residueAlgActionOfEqTop K A hA) := by
  intro tau
  obtain ⟨sigma, hsigma⟩ :=
    decompositionGroupResidueAction_surjective (K := K) A tau
  refine ⟨(sigma : L ≃ₐ[K] L), ?_⟩
  simpa [residueAlgActionOfEqTop] using hsigma

section FiniteImageIndex

variable (k Omega : Type)
  [Field k] [Fintype k] [Field Omega] [Algebra k Omega]
  [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega]

/-- The residue degree image of a subgroup fixing a finite residue field
has index equal to that field's degree. -/
theorem residueDegreeImage_index_eq_finrank_of_map_eq_fixingSubgroup
    {G : Type*} [Group G]
    (rho : G →* (Omega ≃ₐ[k] Omega))
    (H : Subgroup G)
    (E : FiniteGaloisIntermediateField k Omega)
    (himage : H.map rho = E.toIntermediateField.fixingSubgroup) :
    (H.map ((residueAbsoluteDegreeIn k Omega).toMonoidHom.comp rho)).index =
      Module.finrank k E := by
  rw [← Subgroup.map_map, himage]
  have h :=
    Internal.residueDatumIn_fieldImage_index_closedFixingSubgroup k Omega E
  rw [(residueDatumIn k Omega).fieldImage_eq_map] at h
  simpa [residueDatumIn, closedFixingSubgroup] using h

end FiniteImageIndex

end
end LocalClassFieldTheory
