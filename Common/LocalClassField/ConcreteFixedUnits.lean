/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteAbsoluteData
import Common.LocalClassField.AbstractFixedAddSubgroup

/-! Fixed units of the actual absolute Galois representation. Adapted from
`AbsoluteUnitsFixedField.lean` in the n-yamaguchi ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section

open KummerTheory

variable (K : Type) [Field K]

/-- Inclusion of the units of an intermediate field into the units of the
chosen separable closure, in additive notation. -/
def concreteIntermediateUnitsMap
    (L : IntermediateField K (SeparableClosure K)) :
    Additive Lˣ →+ Additive (SeparableClosure K)ˣ :=
  MonoidHom.toAdditive (Units.map L.val.toRingHom)

@[simp]
theorem concreteIntermediateUnitsMap_apply
    (L : IntermediateField K (SeparableClosure K)) (x : Lˣ) :
    concreteIntermediateUnitsMap K L (Additive.ofMul x) =
      Additive.ofMul (Units.map L.val.toRingHom x) := rfl

/-- The invariant units are exactly the nonzero elements of the actual
intermediate field. -/
theorem mem_concreteAbsoluteUnits_fixed_iff
    (L : IntermediateField K (SeparableClosure K))
    (x : Additive (SeparableClosure K)ˣ) :
    x ∈ ambientFixedAddSubgroup (concreteAbsoluteUnits K)
        (concreteClosedFixingSubgroup K L) ↔
      ((Additive.toMul x : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ L := by
  change (∀ h : (concreteClosedFixingSubgroup K L).toSubgroup,
    (concreteAbsoluteUnits K).ρ h.1 x = x) ↔ _
  constructor
  · intro hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup L,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσclosed : σ ∈ (concreteClosedFixingSubgroup K L).toSubgroup := by
      simpa only [concreteClosedFixingSubgroup] using hσ
    have hfixed := hx ⟨σ, hσclosed⟩
    have hρ :
        (Rep.ofAlgebraAutOnUnits K (SeparableClosure K)).ρ σ x =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul x)) := rfl
    rw [hρ] at hfixed
    have hval := congrArg
      (fun z : Additive (SeparableClosure K)ˣ =>
        ((Additive.toMul z : (SeparableClosure K)ˣ) : SeparableClosure K)) hfixed
    convert hval using 1
  · intro hx σ
    have hσL : σ.1 ∈ L.fixingSubgroup := by
      simpa only [concreteClosedFixingSubgroup] using σ.2
    have hρ :
        (Rep.ofAlgebraAutOnUnits K (SeparableClosure K)).ρ
            (σ : concreteAbsoluteGalois K) x =
          Additive.ofMul
            (Units.mapEquiv
              (σ : concreteAbsoluteGalois K).toMulEquiv (Additive.toMul x)) := rfl
    rw [hρ]
    apply Additive.ext
    rw [toMul_ofMul]
    apply Units.ext
    convert (IntermediateField.mem_fixingSubgroup_iff L σ.1).1 hσL _ hx using 1

/-- The image of `Lˣ` is the fixed subgroup of the actual coefficient
representation. -/
theorem concreteIntermediateUnitsMap_range
    (L : IntermediateField K (SeparableClosure K)) :
    (concreteIntermediateUnitsMap K L).range =
      ambientFixedAddSubgroup (concreteAbsoluteUnits K)
        (concreteClosedFixingSubgroup K L) := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    apply (mem_concreteAbsoluteUnits_fixed_iff K L _).2
    change ((Units.map L.val.toRingHom (Additive.toMul y) :
      (SeparableClosure K)ˣ) : SeparableClosure K) ∈ L
    exact (Additive.toMul y : Lˣ).1.property
  · intro hx
    have hxL :
        ((Additive.toMul x : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ L :=
      (mem_concreteAbsoluteUnits_fixed_iff K L x).1 hx
    let y₀ : L :=
      ⟨((Additive.toMul x : (SeparableClosure K)ˣ) : SeparableClosure K), hxL⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have h' :
          ((Additive.toMul x : (SeparableClosure K)ˣ) : SeparableClosure K) = 0 :=
        congrArg L.val h
      exact (Additive.toMul x : (SeparableClosure K)ˣ).ne_zero h'
    let y : Lˣ := Units.mk0 y₀ hy₀
    refine ⟨Additive.ofMul y, ?_⟩
    apply Additive.ext
    change Units.map L.val.toRingHom y = Additive.toMul x
    apply Units.ext
    rfl

/-- Canonical identification of the actual intermediate-field units with
the fixed coefficient group used by the abstract class formation. -/
def concreteIntermediateUnitsEquivFixed
    (L : IntermediateField K (SeparableClosure K)) :
    Additive Lˣ ≃+ ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      (concreteClosedFixingSubgroup K L) := by
  let eRange : Additive Lˣ ≃+
      (concreteIntermediateUnitsMap K L).range :=
    AddMonoidHom.ofInjective (by
      intro x y hxy
      apply Additive.toMul.injective
      exact (Units.map_injective L.val.injective) (congrArg Additive.toMul hxy))
  exact eRange.trans
    (AddEquiv.addSubgroupCongr (concreteIntermediateUnitsMap_range K L))

@[simp]
theorem concreteIntermediateUnitsEquivFixed_coe
    (L : IntermediateField K (SeparableClosure K)) (x : Additive Lˣ) :
    (concreteIntermediateUnitsEquivFixed K L x).1 =
      concreteIntermediateUnitsMap K L x := rfl

/-- A chosen embedding realizes a finite separable field's units as the
corresponding fixed coefficient group. -/
def concreteEmbeddedUnitsEquivFixed
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] SeparableClosure K) :
    Additive Lˣ ≃+ ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      (concreteClosedFixingSubgroup K (AlgHom.fieldRange i)) :=
  (MulEquiv.toAdditive
    (Units.mapEquiv (AlgEquiv.ofInjectiveField i).toMulEquiv)).trans
      (concreteIntermediateUnitsEquivFixed K (AlgHom.fieldRange i))

@[simp]
theorem concreteEmbeddedUnitsEquivFixed_coe
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] SeparableClosure K) (x : Lˣ) :
    (concreteEmbeddedUnitsEquivFixed K L i (Additive.ofMul x)).1 =
      Additive.ofMul (Units.map i.toRingHom.toMonoidHom x) := rfl

end

end ClassFormation
