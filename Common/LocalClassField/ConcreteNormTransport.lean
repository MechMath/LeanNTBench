/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Mathlib.RingTheory.Norm.Transitivity
import Common.LocalClassField.ConcreteFiniteGalois
import Common.LocalClassField.AbstractDegreeNorm
import Common.LocalClassField.ConcreteLocalValuation
import Common.LocalClassField.AbstractFiniteNormQuotient
import Common.LocalClassField.NormClass

set_option maxHeartbeats 4000000

/-! The abstract relative norm on separable-closure units is the actual
field norm. Adapted from `SeparableUnitsNorm.lean` in the n-yamaguchi
ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section
open KummerTheory CyclicCohomology
open scoped BigOperators

variable (K : Type) [Field K]

@[simp]
theorem concreteBaseUnitsEquivFixed_val (x : Kˣ) :
    ((Additive.toMul
      ((concreteBaseUnitsEquivFixed K (Additive.ofMul x)).1 :
        Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) :
          SeparableClosure K) = algebraMap K (SeparableClosure K) (x : K) := rfl

variable (L : Type) [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

private abbrev E (i : L →ₐ[K] SeparableClosure K) :=
  concreteFiniteFieldRange K L i

private abbrev Q (i : L →ₐ[K] SeparableClosure K) :=
  (concreteAbsoluteBase K).toSubgroup ⧸
    extensionSubgroup (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (E K L i))
      (concreteClosedFixingSubgroup_le_base K (E K L i))

omit [FiniteDimensional K L] in
/-- One abstract coset action is the corresponding ordinary Galois
conjugate, viewed in the chosen separable closure. -/
theorem concreteRelativeCosetAction_val
    (i : L →ₐ[K] SeparableClosure K) (x : Lˣ) (q : Q K L i) :
    ((Additive.toMul
      (relativeCosetAction (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (E K L i))
        (concreteClosedFixingSubgroup_le_base K (E K L i))
        (concreteFiniteUnitsEquivFixed K L i (Additive.ofMul x)) q) :
          (SeparableClosure K)ˣ) : SeparableClosure K) =
      i ((concreteFiniteQuotientEquivGal K L i q) (x : L)) := by
  refine Quotient.inductionOn' q ?_
  intro σ
  rw [relativeCosetAction_mk]
  change σ.1 (i (x : L)) =
    i ((concreteFiniteQuotientEquivGal K L i
      (QuotientGroup.mk' _ σ)) (x : L))
  change σ.1 (i (x : L)) = i
    (((concreteFiniteFieldRangeEquiv K L i).autCongr.symm
      ((IntermediateField.equivOfEq
        (InfiniteGalois.fixedField_fixingSubgroup
          (concreteFiniteFieldRange K L i))).autCongr
        ((InfiniteGalois.normalAutEquivQuotient
          (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)))
          (QuotientGroup.mk' _ σ.1)))) (x : L))
  have hn := InfiniteGalois.normalAutEquivQuotient_apply
    (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)) σ.1
  change InfiniteGalois.normalAutEquivQuotient
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
      (QuotientGroup.mk' _ σ.1) = _ at hn
  rw [hn, AlgEquiv.autCongr_symm]
  simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
    IntermediateField.equivOfEq_symm, IntermediateField.equivOfEq_apply]
  have he : ∀ z : concreteFiniteFieldRange K L i,
      i ((concreteFiniteFieldRangeEquiv K L i).symm z) = (z : SeparableClosure K) := by
    intro z
    exact congrArg Subtype.val ((concreteFiniteFieldRangeEquiv K L i).apply_symm_apply z)
  rw [he]
  change σ.1 (i (x : L)) =
    ((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)).toSubgroup)
      σ.1 ⟨i (x : L), _⟩ : IntermediateField.fixedField
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)).toSubgroup) :
      SeparableClosure K)
  simp only [AlgEquiv.restrictNormalHom_apply]

theorem concreteRelativeNorm_val (i : L →ₐ[K] SeparableClosure K) (x : Lˣ) :
    ((Additive.toMul
      ((relativeNorm (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (E K L i)) (concreteClosedFixingSubgroup_le_base K (E K L i))
        (concreteFiniteUnitsEquivFixed K L i
          (Additive.ofMul x))).1 : Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) : (SeparableClosure K)) =
      algebraMap K (SeparableClosure K) (Algebra.norm K (x : L)) := by
  let Q := Q K L i
  let := Fintype.ofFinite Q
  change
    ((Additive.toMul
      (relativeNormValue (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (E K L i)) (concreteClosedFixingSubgroup_le_base K (E K L i))
        (concreteFiniteUnitsEquivFixed K L i
          (Additive.ofMul x))) : (SeparableClosure K)ˣ) : (SeparableClosure K)) = _
  rw [relativeNormValue]
  let action : Q → Additive (SeparableClosure K)ˣ := fun q =>
    relativeCosetAction (concreteAbsoluteUnits K)
      (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (E K L i)) (concreteClosedFixingSubgroup_le_base K (E K L i))
      (concreteFiniteUnitsEquivFixed K L i
        (Additive.ofMul x)) q
  change (↑(Additive.toMul (∑ q : Q, action q)) : (SeparableClosure K)) = _
  rw [toMul_sum]
  change (Units.coeHom (SeparableClosure K)) (∏ q : Q, Additive.toMul (action q)) = _
  rw [map_prod]
  change
    (∏ q : Q,
      ((Additive.toMul
        (relativeCosetAction (concreteAbsoluteUnits K)
          (concreteAbsoluteBase K)
          (concreteClosedFixingSubgroup K (E K L i)) (concreteClosedFixingSubgroup_le_base K (E K L i))
          (concreteFiniteUnitsEquivFixed K L i
            (Additive.ofMul x)) q) : (SeparableClosure K)ˣ) : (SeparableClosure K))) = _
  calc
    _ = ∏ σ : (L ≃ₐ[K] L), i (σ (x : L)) := by
      exact Fintype.prod_equiv
        (concreteFiniteQuotientEquivGal K L i).toEquiv
        (fun q : Q => ((Additive.toMul (action q) : (SeparableClosure K)ˣ) : (SeparableClosure K)))
        (fun σ : (L ≃ₐ[K] L) => i (σ (x : L)))
        (concreteRelativeCosetAction_val K L i x)
    _ = i (algebraMap K L (Algebra.norm K (x : L))) := by
      rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    _ = algebraMap K (SeparableClosure K) (Algebra.norm K (x : L)) := i.commutes _


/-- The abstract norm becomes the field norm under the actual fixed-unit
identifications. This pins the norm quotient used to define reciprocity. -/
theorem concreteRelativeNorm
    (i : L →ₐ[K] SeparableClosure K) (x : Lˣ) :
    relativeNorm (concreteAbsoluteUnits K) (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (E K L i))
      (concreteClosedFixingSubgroup_le_base K (E K L i))
      (concreteFiniteUnitsEquivFixed K L i (Additive.ofMul x)) =
    concreteBaseUnitsEquivFixed K
      (Additive.ofMul (Units.map (Algebra.norm K (S := L)) x)) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  exact concreteRelativeNorm_val K L i x

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The abstract norm image is the ordinary field-norm image under the
fixed-unit identification. -/
theorem concreteFiniteNormSubgroup_eq_fieldNormSubgroup
    (i : L →ₐ[K] SeparableClosure K) :
    (finiteNormSubgroup (concreteAbsoluteUnits K)
      (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (E K L i))
      (concreteClosedFixingSubgroup_le_base K (E K L i))).map
        (concreteBaseUnitsEquivFixed K).symm.toAddMonoidHom =
      (ClassFieldTheory.fieldNormSubgroup K L).toAddSubgroup := by
  ext y
  constructor
  · rintro ⟨a, ⟨b, rfl⟩, rfl⟩
    let u : Lˣ := Additive.toMul ((concreteFiniteUnitsEquivFixed K L i).symm b)
    have hb : concreteFiniteUnitsEquivFixed K L i (Additive.ofMul u) = b := by
      exact (concreteFiniteUnitsEquivFixed K L i).apply_symm_apply b
    rw [← hb, concreteRelativeNorm]
    change (concreteBaseUnitsEquivFixed K).symm
      (concreteBaseUnitsEquivFixed K
        (Additive.ofMul (ClassFieldTheory.fieldNormHom K L u))) ∈ _
    rw [(concreteBaseUnitsEquivFixed K).symm_apply_apply]
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨concreteBaseUnitsEquivFixed K
      (Additive.ofMul (ClassFieldTheory.fieldNormHom K L u)), ?_, ?_⟩
    · refine ⟨concreteFiniteUnitsEquivFixed K L i (Additive.ofMul u), ?_⟩
      exact concreteRelativeNorm K L i u
    · exact (concreteBaseUnitsEquivFixed K).symm_apply_apply _

end

end ClassFormation
