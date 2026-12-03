/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteSeparableFixedNorm
import Common.LocalClassField.AbstractDegreeValuation

set_option autoImplicit false
namespace ClassFormation
noncomputable section
open KummerTheory CyclicCohomology
variable (k : Type) [Field k]

/-- The actual field fixed by the given closed absolute Galois subgroup. -/
def concreteAbstractFixedField (H : ClosedSubgroup (concreteAbsoluteGalois k)) :
    IntermediateField k (SeparableClosure k) := IntermediateField.fixedField H.toSubgroup

/-- Units of the concrete fixed field represented by an arbitrary closed
subgroup, identified directly with the corresponding fixed coefficients. -/
def concreteAbstractFixedUnits
    (H : ClosedSubgroup (Gal((SeparableClosure k) / k))) :
    Additive (concreteAbstractFixedField k H)ˣ ≃+
      ambientFixedAddSubgroup (concreteAbsoluteUnits k) H where
  toFun x := ⟨concreteIntermediateUnitsMap k
      (concreteAbstractFixedField k H) x, by
    intro σ
    apply Additive.ext
    apply Units.ext
    exact (IntermediateField.mem_fixedField_iff H.toSubgroup
      ((Additive.toMul x : (concreteAbstractFixedField k H)ˣ) : (SeparableClosure k))).1
        (Additive.toMul x : (concreteAbstractFixedField k H)ˣ).1.property σ.1 σ.2⟩
  invFun a := by
    have ha : ((Additive.toMul a.1 : (SeparableClosure k)ˣ) : (SeparableClosure k)) ∈
        concreteAbstractFixedField k H := by
      rw [concreteAbstractFixedField, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hfixed := a.2 ⟨σ, hσ⟩
      exact congrArg
        (fun z : Additive (SeparableClosure k)ˣ => ((Additive.toMul z : (SeparableClosure k)ˣ) : (SeparableClosure k))) hfixed
    let y₀ : concreteAbstractFixedField k H :=
      ⟨((Additive.toMul a.1 : (SeparableClosure k)ˣ) : (SeparableClosure k)), ha⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have h' : ((Additive.toMul a.1 : (SeparableClosure k)ˣ) : (SeparableClosure k)) = 0 :=
        congrArg (concreteAbstractFixedField k H).val h
      exact (Additive.toMul a.1 : (SeparableClosure k)ˣ).ne_zero h'
    exact Additive.ofMul (Units.mk0 y₀ hy₀)
  left_inv x := by
    apply Additive.ext
    apply Units.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    apply Additive.ext
    apply Units.ext
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    rfl

/-- States the theorem `abstractFixedFieldUnitsEquivGaloisFixed_coe`. -/
@[simp]
theorem concreteAbstractFixedUnits_coe
    (H : ClosedSubgroup (Gal((SeparableClosure k) / k)))
    (x : Additive (concreteAbstractFixedField k H)ˣ) :
    ((concreteAbstractFixedUnits k H x).1 :
        Additive (SeparableClosure k)ˣ) =
      concreteIntermediateUnitsMap k
        (concreteAbstractFixedField k H) x :=
  rfl


variable (K : Type) [Field K]

theorem concreteClosedFixingSubgroup_abstractFixedField
    (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    concreteClosedFixingSubgroup K (concreteAbstractFixedField K H) = H := by
  apply SetLike.coe_injective
  exact congrArg (fun S : Subgroup (concreteAbsoluteGalois K) => (S : Set (concreteAbsoluteGalois K)))
    (InfiniteGalois.fixingSubgroup_fixedField H)

theorem relativeNorm_coe_eq_of_closedSubgroup_eq
    {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G)
    (B B' C C' : ClosedSubgroup G)
    (hCB : C.toSubgroup ≤ B.toSubgroup)
    (hC'B' : C'.toSubgroup ≤ B'.toSubgroup)
    [hfinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B C hCB)]
    [hfinite' : Finite
      (B'.toSubgroup ⧸ extensionSubgroup B' C' hC'B')]
    (hB : B = B') (hC : C = C')
    (x : ambientFixedAddSubgroup A C)
    (x' : ambientFixedAddSubgroup A C')
    (hx : x.1 = x'.1) :
    ((relativeNorm A B C hCB x : ambientFixedAddSubgroup A B) : A.V) =
      ((relativeNorm A B' C' hC'B' x' :
        ambientFixedAddSubgroup A B') : A.V) := by
  subst B'
  subst C'
  have hle : hCB = hC'B' := Subsingleton.elim _ _
  subst hC'B'
  have hfin : hfinite = hfinite' := Subsingleton.elim _ _
  subst hfinite'
  have hxx' : x = x' := Subtype.ext hx
  subst x'
  rfl

/-- For an arbitrary finite separable abstract field, the abstract class-formation norm on
fixed coefficients has the same underlying field element as the ordinary
field norm from its concrete fixed field. -/
theorem normToBase_abstractFixedFieldUnit_val_of_isSeparable
    (H : ClosedSubgroup (Gal((SeparableClosure K) / K)))
    [Finite ((baseField (Gal((SeparableClosure K) / K))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal((SeparableClosure K) / K))) H (le_baseField H))]
    [FiniteDimensional K (concreteAbstractFixedField K H)]
    [Algebra.IsSeparable K (concreteAbstractFixedField K H)]
    (x : (concreteAbstractFixedField K H)ˣ) :
    ((Additive.toMul
      ((normToBase (concreteAbsoluteUnits K) H
        (concreteAbstractFixedUnits K H
          (Additive.ofMul x))).1 : Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) : (SeparableClosure K)) =
      algebraMap K (SeparableClosure K) (Algebra.norm K
        (x : concreteAbstractFixedField K H)) := by
  let E := concreteAbstractFixedField K H
  let y : ambientFixedAddSubgroup (concreteAbsoluteUnits K) H :=
    concreteAbstractFixedUnits K H (Additive.ofMul x)
  let yE := concreteIntermediateUnitsEquivFixed K E (Additive.ofMul x)
  have hy : yE.1 = y.1 := by
    rw [concreteIntermediateUnitsEquivFixed_coe]
    exact (concreteAbstractFixedUnits_coe
      K H (Additive.ofMul x)).symm
  have hnorm :=
    relativeNorm_intermediateFieldUnit_val_of_isSeparable K E x
  have htransport := relativeNorm_coe_eq_of_closedSubgroup_eq
    (concreteAbsoluteUnits K)
    (concreteAbsoluteBase K)
    (baseField (Gal((SeparableClosure K) / K)))
    (concreteClosedFixingSubgroup K E) H
    (concreteClosedFixingSubgroup_le_base K E) (le_baseField H)
    (concreteAbsoluteBase_eq_base K)
    (concreteClosedFixingSubgroup_abstractFixedField K H)
    yE y hy
  have htransport' := congrArg
    (fun z : Additive (SeparableClosure K)ˣ => ((Additive.toMul z : (SeparableClosure K)ˣ) : (SeparableClosure K))) htransport
  change
    ((Additive.toMul
      ((normToBase (concreteAbsoluteUnits K) H y).1 :
        Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) : (SeparableClosure K)) = _
  exact htransport'.symm.trans hnorm


end
end ClassFormation
