/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteValuedAdicComplete
import Common.LocalClassField.ConcreteDVFChevalleyExtension
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Algebra.Order.Hom.Units

/-! Canonical complete DVF attached to an actual nonarchimedean local field,
and its valuation extension to the chosen separable closure. -/

set_option autoImplicit false

namespace LocalFieldTheory

noncomputable section
open ValuationTheory.DiscreteValuationField
open scoped ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

noncomputable def localCompleteDVF : CompleteDVF.{_, _} K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let v : Valuation K (ValuativeRel.ValueGroupWithZero K) := Valued.v
  let e :=
    (OrderMonoidIso.unitsCongr
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).trans
      OrderMonoidIso.unitsWithZero
  letI : IsCyclic (ValuativeRel.ValueGroupWithZero K)ˣ :=
    e.toMulEquiv.isCyclic.mpr inferInstance
  letI : v.IsNontrivial :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).mp inferInstance
  letI : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
    Subgroup.isCyclic_of_le
      (show MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ ⊤ from le_top)
  letI : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  exact ValuationTheory.Valuations.completeDVFOfCompleteValuedField

/-- A Chevalley extension of the local valuation to the chosen algebraic
closure. -/
noncomputable def localAbsoluteValuationSubring :
    ValuationSubring (AlgebraicClosure K) :=
  Classical.choose
    (ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := AlgebraicClosure K) (localCompleteDVF K).valuation)

theorem localAbsoluteValuationSubring_pullback (x : K) :
    algebraMap K (AlgebraicClosure K) x ∈ localAbsoluteValuationSubring K ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring := by
  rcases Classical.choose_spec
      (ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
        (L := AlgebraicClosure K) (localCompleteDVF K).valuation) with
    ⟨_hmap, _hlocal, hpullback⟩
  exact hpullback x

noncomputable instance localAbsoluteValuationHasExtension :
    (localCompleteDVF K).valuation.HasExtension
      (localAbsoluteValuationSubring K).valuation :=
  ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    (localCompleteDVF K).valuation (localAbsoluteValuationSubring K)
      (localAbsoluteValuationSubring_pullback K)

noncomputable def localSeparableValuationSubring :
    ValuationSubring (SeparableClosure K) :=
  (localAbsoluteValuationSubring K).comap
    (algebraMap (SeparableClosure K) (AlgebraicClosure K))

theorem localSeparableValuationSubring_pullback (x : K) :
    algebraMap K (SeparableClosure K) x ∈ localSeparableValuationSubring K ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring := by
  change algebraMap (SeparableClosure K) (AlgebraicClosure K)
      (algebraMap K (SeparableClosure K) x) ∈
        localAbsoluteValuationSubring K ↔ _
  rw [← IsScalarTower.algebraMap_apply K (SeparableClosure K)
    (AlgebraicClosure K)]
  exact localAbsoluteValuationSubring_pullback K x

noncomputable instance localSeparableValuationHasExtension :
    (localCompleteDVF K).valuation.HasExtension
      (localSeparableValuationSubring K).valuation :=
  ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    (localCompleteDVF K).valuation (localSeparableValuationSubring K)
      (localSeparableValuationSubring_pullback K)

end
end LocalFieldTheory
