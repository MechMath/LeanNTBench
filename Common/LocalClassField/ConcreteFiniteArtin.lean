/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
-/

import Common.LocalClassField.ConcreteReciprocityEndpoint
import Common.LocalClassField.ConcreteNormTransport
import Mathlib.GroupTheory.Abelianization.Defs

set_option autoImplicit false

namespace ClassFormation

noncomputable section

open CyclicCohomology

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The base field in the concrete absolute Galois realization. -/
def concreteFiniteAbstractBase :
    FiniteAbstractField (concreteAbsoluteGalois K) where
  field := concreteAbsoluteBase K
  finite := by
    rw [concreteAbsoluteBase_eq_base]
    exact (FiniteAbstractField.base (concreteAbsoluteGalois K)).finite

/-- The realized finite Galois extension in the abstract reciprocity API. -/
def concreteFiniteAbstractExtension
    (i : L →ₐ[K] SeparableClosure K) :
    FiniteGaloisSubextension (concreteFiniteAbstractBase K).field where
  field := concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)
  below := concreteClosedFixingSubgroup_le_base K _
  normal := concreteExtensionSubgroup_normal K _
  finite := concreteFiniteQuotient_finite K L i

/-- The canonical abstract Artin class applied to actual field units. -/
def concreteFiniteArtinClass
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K)) :
    Additive Kˣ →+
      Additive (Abelianization
        (concreteFiniteAbstractExtension K L i).extensionQuotient) := by
  let E := concreteFiniteAbstractExtension K L i
  letI : Finite
      ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below) := E.finite
  exact (finiteArtinClass D (concreteAbsoluteUnits K) v hcf
      (concreteFiniteAbstractBase K) E).comp
    ((finiteNormClassHom (concreteAbsoluteUnits K)
      (concreteFiniteAbstractBase K).field E.field E.below).comp
        (concreteBaseUnitsEquivFixed K).toAddMonoidHom)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem finiteAbstractExtension_ext
    {E E' : FiniteGaloisSubextension (concreteFiniteAbstractBase K).field}
    (h : E.field = E'.field) : E = E' := by
  cases E
  cases E'
  cases h
  rfl

private theorem dependent_heq {α : Sort*} {β : α → Sort*}
    (f : ∀ x, β x) {x y : α} (h : x = y) : f x ≍ f y := by
  cases h
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The abstract Artin class from actual units depends on the image field,
which is the same for every embedding of a Galois extension. -/
theorem concreteFiniteArtinClass_heq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K))
    (a : Kˣ) :
    HEq (concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a))
      (concreteFiniteArtinClass K L j D v hcf (Additive.ofMul a)) := by
  have hfield := concreteFiniteFieldRange_eq K L i j
  have hext : concreteFiniteAbstractExtension K L i =
      concreteFiniteAbstractExtension K L j := by
    apply finiteAbstractExtension_ext K
    exact congrArg (concreteClosedFixingSubgroup K) hfield
  let F (E : FiniteGaloisSubextension (concreteFiniteAbstractBase K).field) :
      Additive (Abelianization E.extensionQuotient) := by
    letI : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below) := E.finite
    exact ((finiteArtinClass D (concreteAbsoluteUnits K) v hcf
      (concreteFiniteAbstractBase K) E).comp
        ((finiteNormClassHom (concreteAbsoluteUnits K)
          (concreteFiniteAbstractBase K).field E.field E.below).comp
          (concreteBaseUnitsEquivFixed K).toAddMonoidHom)) (Additive.ofMul a)
  unfold concreteFiniteArtinClass
  change F (concreteFiniteAbstractExtension K L i) ≍
    F (concreteFiniteAbstractExtension K L j)
  exact dependent_heq F hext

/-- Finite Artin reciprocity, valued in the actual Galois group of an
abelian extension. The reciprocity data come from the class-formation
construction; no Artin map is passed as an input. -/
def concreteAbelianArtinHom
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K)) :
    Kˣ →* (L ≃ₐ[K] L) :=
  let e := (concreteFiniteQuotientEquivGal K L i).abelianizationCongr.trans
    (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
  e.toMonoidHom.comp
    (concreteFiniteArtinClass K L i D v hcf).toMultiplicativeRight

private theorem abelianizationCongr_of_heq
    {G : Type*} [Group G] {H H' : Subgroup G} [H.Normal] [H'.Normal]
    (h : H = H') (a : Abelianization (G ⧸ H))
    (b : Abelianization (G ⧸ H')) (hab : HEq a b) :
    (QuotientGroup.quotientMulEquivOfEq h).abelianizationCongr a = b := by
  cases h
  cases hab
  have he : QuotientGroup.quotientMulEquivOfEq (Eq.refl H) =
      MulEquiv.refl (G ⧸ H) := by
    ext x
    refine Quotient.inductionOn' x ?_
    intro y
    rfl
  rw [he, abelianizationCongr_refl]
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The finite Artin map of an abelian extension is independent of its
embedding into the chosen separable closure. -/
theorem concreteAbelianArtinHom_embedding_independent
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K)) :
    concreteAbelianArtinHom K L i D v hcf =
      concreteAbelianArtinHom K L j D v hcf := by
  apply MonoidHom.ext
  intro a
  let hi := concreteFiniteFieldRange_eq K L i j
  let hs : extensionSubgroup (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
      (concreteClosedFixingSubgroup_le_base K _) =
    extensionSubgroup (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L j))
      (concreteClosedFixingSubgroup_le_base K _) := by rw [hi]
  let e := QuotientGroup.quotientMulEquivOfEq hs
  let ei := concreteFiniteQuotientEquivGal K L i
  let ej := concreteFiniteQuotientEquivGal K L j
  let ci := (concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a)).toMul
  let cj := (concreteFiniteArtinClass K L j D v hcf (Additive.ofMul a)).toMul
  have hci : HEq ci cj := concreteFiniteArtinClass_heq K L i j D v hcf a
  have hc : e.abelianizationCongr ci = cj :=
    abelianizationCongr_of_heq hs ci cj hci
  have he : e.trans ej = ei := by
    ext q x
    exact congrArg (fun g : L ≃ₐ[K] L => g x)
      (concreteFiniteQuotientEquivGal_independent K L i j hi q).symm
  have hgal : ei.abelianizationCongr ci = ej.abelianizationCongr cj := by
    calc
      ei.abelianizationCongr ci = (e.trans ej).abelianizationCongr ci := by rw [he]
      _ = ej.abelianizationCongr (e.abelianizationCongr ci) := by
        rw [← abelianizationCongr_trans]
        rfl
      _ = ej.abelianizationCongr cj := by rw [hc]
  unfold concreteAbelianArtinHom
  change (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
      (ei.abelianizationCongr ci) =
    (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
      (ej.abelianizationCongr cj)
  rw [hgal]

/-- The constructed Artin map has the concrete field-norm subgroup as its
kernel. -/
theorem concreteAbelianArtinHom_ker
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K)) :
    (concreteAbelianArtinHom K L i D v hcf).ker =
      ClassFieldTheory.fieldNormSubgroup K L := by
  let E := concreteFiniteAbstractExtension K L i
  letI : Finite
      ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below) := E.finite
  let f := finiteArtinClass D (concreteAbsoluteUnits K) v hcf
    (concreteFiniteAbstractBase K) E
  have hf : Function.Injective f :=
    (finiteArtinClass_bijective D (concreteAbsoluteUnits K) v hcf
      (concreteFiniteAbstractBase K) E).1
  ext a
  rw [MonoidHom.mem_ker]
  have hartin : concreteAbelianArtinHom K L i D v hcf a = 1 ↔
      concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a) = 0 := by
    let e := (concreteFiniteQuotientEquivGal K L i).abelianizationCongr.trans
      (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
    change e _ = 1 ↔ _ = 0
    rw [← map_one e]
    exact e.injective.eq_iff
  rw [hartin]
  have hclass : concreteFiniteArtinClass K L i D v hcf (Additive.ofMul a) = 0 ↔
      finiteNormClass (concreteAbsoluteUnits K)
        (concreteFiniteAbstractBase K).field E.field E.below
        (concreteBaseUnitsEquivFixed K (Additive.ofMul a)) = 0 := by
    change f _ = 0 ↔ _ = 0
    rw [← map_zero f]
    exact hf.eq_iff
  rw [hclass, finiteNormClass_eq_zero_iff]
  have hmap := concreteFiniteNormSubgroup_eq_fieldNormSubgroup K L i
  have hm := congrArg (fun H : AddSubgroup (Additive Kˣ) => Additive.ofMul a ∈ H) hmap
  change (concreteBaseUnitsEquivFixed K (Additive.ofMul a) ∈
      finiteNormSubgroup (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
        (concreteClosedFixingSubgroup_le_base K _)) ↔
      a ∈ ClassFieldTheory.fieldNormSubgroup K L
  exact Iff.of_eq (by simpa only [AddSubgroup.mem_map_equiv,
    AddEquiv.symm_symm] using hm)

/-- The constructed finite Artin map reaches every automorphism. -/
theorem concreteAbelianArtinHom_surjective
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGalois K))
    (v : ValuationData D (concreteAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnits K)) :
    Function.Surjective (concreteAbelianArtinHom K L i D v hcf) := by
  let E := concreteFiniteAbstractExtension K L i
  letI : Finite
      ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below) := E.finite
  have hclass : Function.Surjective (concreteFiniteArtinClass K L i D v hcf) :=
    (finiteArtinClass_bijective D (concreteAbsoluteUnits K) v hcf
      (concreteFiniteAbstractBase K) E).2.comp
      ((finiteNormClass_surjective (concreteAbsoluteUnits K)
        (concreteFiniteAbstractBase K).field E.field E.below).comp
          (concreteBaseUnitsEquivFixed K).surjective)
  let e := (concreteFiniteQuotientEquivGal K L i).abelianizationCongr.trans
    (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
  change Function.Surjective
    (e.toMonoidHom.comp
      (concreteFiniteArtinClass K L i D v hcf).toMultiplicativeRight)
  exact e.surjective.comp hclass

end

end ClassFormation
