/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Mathlib.FieldTheory.PrimitiveElement
import Common.LocalClassField.ConcreteSeparableNormProduct
import Common.LocalClassField.ConcreteNormTransport

set_option autoImplicit false

namespace ClassFormation
open KummerTheory



open ClassFormation CyclicCohomology

/-!
# Finite local reciprocity: norms from arbitrary finite separable fixed fields

The henselian condition in the abstract class-formation framework quantifies over every finite abstract
field, not only over normal ones.  For an intermediate finite separable field
`E` in a separably closed Galois ambient field, the left cosets of
`Gal((SeparableClosure K) / E)` are canonically the `K`-embeddings `E → (SeparableClosure K)`.  This file uses that
identification to compare the abstract class-formation coset norm with the ordinary field
norm, without a normality assumption on `E / K`.
-/

noncomputable section

open scoped BigOperators

variable (K : Type) [Field K]

section CosetsAndEmbeddings

variable (E : IntermediateField K (SeparableClosure K))

/-- Restriction to `E` sends a left coset of `Gal((SeparableClosure K)/E)` to the corresponding
`K`-embedding of `E` into `(SeparableClosure K)`. -/
def baseFixingCosetToAlgHom :
    ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)) →
      (E →ₐ[K] (SeparableClosure K)) := fun q =>
  Quotient.liftOn' q
    (fun σ => σ.1.toAlgHom.comp E.val)
    (by
      intro σ τ hστ
      have hmem : σ⁻¹ * τ ∈
          extensionSubgroup
            (concreteAbsoluteBase K)
            (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E) :=
        QuotientGroup.leftRel_apply.mp hστ
      let η : (concreteClosedFixingSubgroup K E).toSubgroup :=
        ⟨(σ⁻¹ * τ).1, hmem⟩
      have hτ : τ = σ * Subgroup.inclusion
          (concreteClosedFixingSubgroup_le_base K E) η := by
        apply Subtype.ext
        change τ.1 = σ.1 * η.1
        simp [η]
      apply AlgHom.ext
      intro x
      have hηfix :=
        (IntermediateField.mem_fixingSubgroup_iff E η.1).mp η.2
      have hηx : η.1 (x : (SeparableClosure K)) = (x : (SeparableClosure K)) := hηfix x x.2
      have hτ' := congrArg Subtype.val hτ
      change τ.1 = σ.1 * η.1 at hτ'
      change σ.1 (x : (SeparableClosure K)) = τ.1 (x : (SeparableClosure K))
      calc
        σ.1 (x : (SeparableClosure K)) = σ.1 (η.1 (x : (SeparableClosure K))) :=
          congrArg σ.1 hηx.symm
        _ = (σ.1 * η.1) (x : (SeparableClosure K)) := rfl
        _ = τ.1 (x : (SeparableClosure K)) := by rw [hτ'])

/-- States the theorem `baseFixingCosetToAlgHom_mk`. -/
@[simp]
theorem baseFixingCosetToAlgHom_mk
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    baseFixingCosetToAlgHom K E (QuotientGroup.mk σ) =
      σ.1.toAlgHom.comp E.val :=
  rfl

private theorem baseFixingCosetToAlgHom_surjective
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    Function.Surjective (baseFixingCosetToAlgHom K E) := by
  intro f
  let : Algebra.IsSeparable E (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K E (SeparableClosure K)
  obtain ⟨φ, hφ⟩ :=
    (IsSepClosed.surjective_restrictDomain_of_isSeparable
      (K := K) E (M := (SeparableClosure K)) (E := (SeparableClosure K))) f
  let σ : (SeparableClosure K) ≃ₐ[K] (SeparableClosure K) :=
    AlgEquiv.ofBijective φ
      (Normal.toIsAlgebraic.algHom_bijective₂
        φ (AlgHom.id K (SeparableClosure K))).1
  have hσ : σ ∈ (concreteAbsoluteBase K).toSubgroup := by
    change σ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  let σbase : (concreteAbsoluteBase K).toSubgroup := ⟨σ, hσ⟩
  refine ⟨QuotientGroup.mk σbase, ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun ψ : E →ₐ[K] (SeparableClosure K) => ψ x) hφ
  change φ (x : (SeparableClosure K)) = f x
  change φ (x : (SeparableClosure K)) = f x at hx
  exact hx

private theorem baseFixingCosetToAlgHom_injective :
    Function.Injective (baseFixingCosetToAlgHom K E) := by
  intro q r hqr
  rw [← Quotient.out_eq q, ← Quotient.out_eq r] at hqr ⊢
  apply Quotient.sound'
  apply QuotientGroup.leftRel_apply.mpr
  apply (mem_extensionSubgroup_iff
    (concreteAbsoluteBase K)
    (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
    ((Quotient.out q)⁻¹ * Quotient.out r)).2
  change (Quotient.out q).1⁻¹ * (Quotient.out r).1 ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : E := ⟨x, hx⟩
  have hy := congrArg (fun ψ : E →ₐ[K] (SeparableClosure K) => ψ y) hqr
  change (Quotient.out q).1 (y : (SeparableClosure K)) =
    (Quotient.out r).1 (y : (SeparableClosure K)) at hy
  change (Quotient.out q).1⁻¹ ((Quotient.out r).1 x) = x
  rw [← hy]
  simp [y]

/-- Left cosets of the absolute subgroup fixing `E` are the actual
`K`-embeddings of `E` into the separably closed ambient field. -/
def baseFixingCosetEquivAlgHom
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)) ≃
      (E →ₐ[K] (SeparableClosure K)) :=
  Equiv.ofBijective (baseFixingCosetToAlgHom K E)
    ⟨baseFixingCosetToAlgHom_injective K E,
      baseFixingCosetToAlgHom_surjective K E⟩

/-- Provides the instance `baseFixingExtensionQuotient_finite_of_isSeparable`. -/
noncomputable instance baseFixingExtensionQuotient_finite_of_isSeparable
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    Finite
      ((concreteAbsoluteBase K).toSubgroup ⧸
        extensionSubgroup
          (concreteAbsoluteBase K)
          (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)) :=
  (baseFixingCosetEquivAlgHom K E).finite_iff.mpr inferInstance

end CosetsAndEmbeddings

section NormAsProduct

noncomputable local instance finiteSeparableAlgHomFintype
    {k F T : Type} [Field k] [Field F] [Field T]
    [Algebra k F] [Algebra k T]
    [FiniteDimensional k F] [Algebra.IsSeparable k F] :
    Fintype (F →ₐ[k] T) :=
  PowerBasis.AlgHom.fintype (Field.powerBasisOfFiniteOfSeparable k F)

variable (E : IntermediateField K (SeparableClosure K))
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] in

/-- The abstract coset action on an `E`-unit is evaluation under the
corresponding actual `K`-embedding of `E`. -/
theorem relativeCosetAction_intermediateFieldUnit_val_of_isSeparable
    (x : Eˣ)
    (q : (concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)) :
    ((Additive.toMul
      (relativeCosetAction (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x)) q) : (SeparableClosure K)ˣ) : (SeparableClosure K)) =
      baseFixingCosetToAlgHom K E q (x : E) := by
  refine Quotient.inductionOn' q ?_
  intro σ
  rfl

/-- For every finite separable intermediate field, including a nonnormal
one, the abstract class-formation left-coset norm is the ordinary field norm. -/
theorem relativeNorm_intermediateFieldUnit_val_of_isSeparable (x : Eˣ) :
    ((Additive.toMul
      ((relativeNorm (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x))).1 : Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) : (SeparableClosure K)) =
      algebraMap K (SeparableClosure K) (Algebra.norm K (x : E)) := by
  let Q := (concreteAbsoluteBase K).toSubgroup ⧸
    extensionSubgroup
      (concreteAbsoluteBase K)
      (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
  let := Fintype.ofFinite Q
  change
    ((Additive.toMul
      (relativeNormValue (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x))) : (SeparableClosure K)ˣ) : (SeparableClosure K)) = _
  rw [relativeNormValue]
  change
    (↑(Additive.toMul (∑ q : Q,
      relativeCosetAction (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x)) q) : (SeparableClosure K)ˣ) : (SeparableClosure K)) = _

  change (Units.coeHom (SeparableClosure K)) (∏ q : Q,
    Additive.toMul
      (relativeCosetAction (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x)) q)) = _
  rw [map_prod]
  change
    (∏ q : Q,
      ((Additive.toMul
        (relativeCosetAction (concreteAbsoluteUnits K)
          (concreteAbsoluteBase K)
          (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
          (concreteIntermediateUnitsEquivFixed K E
            (Additive.ofMul x)) q) : (SeparableClosure K)ˣ) : (SeparableClosure K))) = _
  calc
    _ = ∏ σ : E →ₐ[K] (SeparableClosure K), σ (x : E) := by
      exact Fintype.prod_equiv
        (baseFixingCosetEquivAlgHom K E)
        (fun q : Q =>
          ((Additive.toMul
            (relativeCosetAction (concreteAbsoluteUnits K)
              (concreteAbsoluteBase K)
              (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
              (concreteIntermediateUnitsEquivFixed K E
                (Additive.ofMul x)) q) : (SeparableClosure K)ˣ) : (SeparableClosure K)))
        (fun σ : E →ₐ[K] (SeparableClosure K) => σ (x : E))
        (relativeCosetAction_intermediateFieldUnit_val_of_isSeparable
          K E x)
    _ = algebraMap K (SeparableClosure K) (Algebra.norm K (x : E)) :=
      (LocalClassFieldTheory.algebraMap_norm_eq_prod_embeddings_of_isSepClosed
        K (SeparableClosure K) E (x : E)).symm

/-- Equivariant form of the nonnormal finite-separable norm comparison. -/
theorem relativeNorm_intermediateFieldUnit_of_isSeparable (x : Eˣ) :
    relativeNorm (concreteAbsoluteUnits K)
        (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K E) (concreteClosedFixingSubgroup_le_base K E)
        (concreteIntermediateUnitsEquivFixed K E
          (Additive.ofMul x)) =
      concreteBaseUnitsEquivFixed K
        (Additive.ofMul (Units.map (Algebra.norm K (S := E)) x)) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  exact relativeNorm_intermediateFieldUnit_val_of_isSeparable K E x

end NormAsProduct

end
end ClassFormation
