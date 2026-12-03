/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteFixedUnits
import Common.LocalClassField.AbstractExtensionSubgroup

/-! The actual restriction quotient of the absolute Galois group to a
finite Galois intermediate field. Adapted from
`GaloisExtensionQuotient.lean` in the n-yamaguchi ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section
open CyclicCohomology

variable (K : Type) [Field K]
variable (L : IntermediateField K (SeparableClosure K)) [IsGalois K L]

omit [IsGalois K L] in
theorem concreteClosedFixingSubgroup_le_base :
    (concreteClosedFixingSubgroup K L).toSubgroup ≤
      (concreteAbsoluteBase K).toSubgroup :=
  IntermediateField.fixingSubgroup_le bot_le

instance concreteClosedFixingSubgroup_normal :
    (concreteClosedFixingSubgroup K L).toSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois L).2 inferInstance

instance concreteExtensionSubgroup_normal :
    (extensionSubgroup (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K L)
      (concreteClosedFixingSubgroup_le_base K L)).Normal := by
  change ((concreteClosedFixingSubgroup K L).toSubgroup.subgroupOf
    (concreteAbsoluteBase K).toSubgroup).Normal
  infer_instance

/-- Restriction through the base fixing subgroup and reduction modulo the
subgroup fixing `L`. -/
def concreteBaseToGaloisQuotient :
    (concreteAbsoluteBase K).toSubgroup →*
      concreteAbsoluteGalois K ⧸
        (concreteClosedFixingSubgroup K L).toSubgroup :=
  (QuotientGroup.mk' (concreteClosedFixingSubgroup K L).toSubgroup).comp
    (concreteAbsoluteBase K).toSubgroup.subtype

theorem concreteBaseToGaloisQuotient_ker :
    (concreteBaseToGaloisQuotient K L).ker =
      extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K L)
        (concreteClosedFixingSubgroup_le_base K L) := by
  ext x
  change (QuotientGroup.mk' (concreteClosedFixingSubgroup K L).toSubgroup x.1 = 1) ↔
    x.1 ∈ (concreteClosedFixingSubgroup K L).toSubgroup
  exact QuotientGroup.eq_one_iff x.1

theorem concreteBaseToGaloisQuotient_surjective :
    Function.Surjective (concreteBaseToGaloisQuotient K L) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro σ
  have hσ : σ ∈ (concreteAbsoluteBase K).toSubgroup := by
    change σ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  exact ⟨⟨σ, hσ⟩, rfl⟩

/-- The abstract finite quotient is the actual Galois group of the
intermediate field. -/
def concreteBaseQuotientEquivGalois :
    ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K L)
        (concreteClosedFixingSubgroup_le_base K L)) ≃*
      (L ≃ₐ[K] L) := by
  let H : ClosedSubgroup (concreteAbsoluteGalois K) :=
    concreteClosedFixingSubgroup K L
  letI : H.toSubgroup.Normal := concreteClosedFixingSubgroup_normal K L
  exact (QuotientGroup.quotientMulEquivOfEq
    (concreteBaseToGaloisQuotient_ker K L).symm).trans
      ((QuotientGroup.quotientKerEquivOfSurjective
        (concreteBaseToGaloisQuotient K L)
        (concreteBaseToGaloisQuotient_surjective K L)).trans
        ((InfiniteGalois.normalAutEquivQuotient H).trans
          (AlgEquiv.autCongr
            (IntermediateField.equivOfEq
              (InfiniteGalois.fixedField_fixingSubgroup L)))))

end

end ClassFormation
