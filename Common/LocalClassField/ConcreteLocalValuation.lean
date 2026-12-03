/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Mathlib.NumberTheory.LocalField.Basic
import Common.LocalClassField.ConcreteFixedUnits

/-! The normalized valuation of an actual nonarchimedean local field,
transported to the fixed-unit coefficient group. Adapted from
`NonarchimedeanLocalField/ValuationExactSequence.lean` and
`LocalReciprocity/HenselianValuationBase.lean` in the n-yamaguchi
ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section
open scoped ValuativeRel
open KummerTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The base fixed coefficient group is the actual multiplicative group of
the base field. -/
def concreteBaseUnitsEquivFixed :
    Additive Kˣ ≃+ ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      (concreteAbsoluteBase K) := by
  let eBot : Additive Kˣ ≃+
      Additive (⊥ : IntermediateField K (SeparableClosure K))ˣ :=
    MulEquiv.toAdditive
      (Units.mapEquiv
        (IntermediateField.botEquiv K (SeparableClosure K)).symm.toMulEquiv)
  exact eBot.trans (concreteIntermediateUnitsEquivFixed K ⊥)
/-- Base-field units in the distinguished abstract fixed subgroup. -/
def concreteBaseUnitsEquiv :
    Additive Kˣ ≃+ ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      (baseField (concreteAbsoluteGalois K)) :=
  (concreteBaseUnitsEquivFixed K).trans
    (AddEquiv.addSubgroupCongr
      (congrArg (ambientFixedAddSubgroup (concreteAbsoluteUnits K))
        (concreteAbsoluteBase_eq_base K)))

/-- The actual normalized valuation on nonzero field elements. -/
def concreteValuationUnitsMulHom : Kˣ →* Multiplicative ℤ :=
  (@WithZero.unitsWithZeroEquiv (Multiplicative ℤ) _).toMonoidHom.comp
    ((Units.map (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidHom).comp
      (Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom))

/-- The normalized valuation in additive notation. -/
def concreteValuationMap : Additive Kˣ →+ ℤ :=
  MonoidHom.toAdditive (concreteValuationUnitsMulHom K)

theorem concreteValuationMap_apply (x : Additive Kˣ) :
    concreteValuationMap K x =
      Multiplicative.toAdd
        (WithZero.unzero
          (x := (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
            (ValuativeRel.valuation K ((Additive.toMul x : Kˣ) : K)))
          (by simp)) := rfl

/-- Every integral value is attained by the normalized local valuation. -/
theorem concreteValuationMap_surjective :
    Function.Surjective (concreteValuationMap K) := by
  intro n
  let γ : ValuativeRel.ValueGroupWithZero K :=
    (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm
      ((Multiplicative.ofAdd n : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective γ
  have hγ_ne : γ ≠ 0 := by
    dsimp [γ]
    simp
  have ha0 : a ≠ 0 := by
    intro h
    apply hγ_ne
    simpa [h] using ha.symm
  refine ⟨Additive.ofMul (Units.mk0 a ha0), ?_⟩
  rw [concreteValuationMap_apply]
  simp [γ, ha]

/-- The valuation on the actual base fixed coefficients, embedded in the
profinite integers. -/
def concreteBaseValuation :
    ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      (baseField (concreteAbsoluteGalois K)) →+ ZHat := by
  exact (Int.castRingHom ZHat).toAddMonoidHom.comp
    ((concreteValuationMap K).comp (concreteBaseUnitsEquiv K).symm.toAddMonoidHom)

@[simp]
theorem concreteBaseValuation_apply_unit (x : Additive Kˣ) :
    concreteBaseValuation K (concreteBaseUnitsEquiv K x) =
      Int.castRingHom ZHat (concreteValuationMap K x) := by
  change Int.castRingHom ZHat
      (concreteValuationMap K
        ((concreteBaseUnitsEquiv K).symm
          (concreteBaseUnitsEquiv K x))) = _
  rw [AddEquiv.symm_apply_apply]

/-- The actual valuation image is exactly the ordinary integers in the
profinite integers. -/
theorem concreteBaseValuation_range :
    (concreteBaseValuation K).range =
      (Int.castRingHom ZHat).toAddMonoidHom.range := by
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    exact ⟨concreteValuationMap K ((concreteBaseUnitsEquiv K).symm x), rfl⟩
  · rintro z ⟨m, rfl⟩
    obtain ⟨x, hx⟩ := concreteValuationMap_surjective K m
    refine ⟨concreteBaseUnitsEquiv K x, ?_⟩
    rw [concreteBaseValuation_apply_unit, hx]
    rfl

theorem concreteBaseValuation_integers_mem (m : ℤ) :
    Int.castRingHom ZHat m ∈ (concreteBaseValuation K).range := by
  rw [concreteBaseValuation_range]
  exact ⟨m, rfl⟩

end

end ClassFormation
