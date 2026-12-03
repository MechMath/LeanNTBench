/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import Common.LocalClassField.ConcreteGaloisQuotient

/-! Realization of a finite Galois extension inside a chosen separable
closure. Adapted from `FiniteGaloisRealization.lean` in the n-yamaguchi
ClassFieldTheory project. -/

set_option autoImplicit false

namespace ClassFormation

noncomputable section
open CyclicCohomology KummerTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The actual image of a chosen realization of the finite extension. -/
def concreteFiniteFieldRange
    (i : L →ₐ[K] SeparableClosure K) :
    IntermediateField K (SeparableClosure K) :=
  AlgHom.fieldRange i

/-- The chosen embedding is an equivalence onto its image. -/
def concreteFiniteFieldRangeEquiv
    (i : L →ₐ[K] SeparableClosure K) :
    L ≃ₐ[K] concreteFiniteFieldRange K L i :=
  AlgEquiv.ofInjectiveField i

noncomputable instance concreteFiniteFieldRange_isGalois
    (i : L →ₐ[K] SeparableClosure K) :
    IsGalois K (concreteFiniteFieldRange K L i) :=
  IsGalois.of_algEquiv (concreteFiniteFieldRangeEquiv K L i)

omit [FiniteDimensional K L] in
/-- Two embeddings of a finite Galois extension into the same separable
closure have the same image field. -/
theorem concreteFiniteFieldRange_eq
    (i j : L →ₐ[K] SeparableClosure K) :
    concreteFiniteFieldRange K L i = concreteFiniteFieldRange K L j := by
  let E := concreteFiniteFieldRange K L j
  let e := concreteFiniteFieldRangeEquiv K L j
  let f : E →ₐ[K] SeparableClosure K := i.comp e.symm.toAlgHom
  letI : IsGalois K E := concreteFiniteFieldRange_isGalois K L j
  have hrange : f.fieldRange = E := AlgHom.fieldRange_of_normal f
  have hfe : f.fieldRange = i.fieldRange := by
    calc
      f.fieldRange = (e.symm.toAlgHom).fieldRange.map i :=
        (AlgHom.map_fieldRange e.symm.toAlgHom i).symm
      _ = (⊤ : IntermediateField K L).map i := by
        rw [show (e.symm.toAlgHom).fieldRange = ⊤ from e.symm.fieldRange_eq_top]
      _ = i.fieldRange := (AlgHom.fieldRange_eq_map i).symm
  exact hfe.symm.trans hrange

omit [FiniteDimensional K L] in
/-- Embeddings of a finite Galois extension into a separable closure differ
by an automorphism of the extension. -/
theorem concreteFiniteEmbeddings_related
    (i j : L →ₐ[K] SeparableClosure K) :
    ∃ σ : L ≃ₐ[K] L, i = j.comp σ.toAlgHom := by
  let h := concreteFiniteFieldRange_eq K L i j
  let σ := ((concreteFiniteFieldRangeEquiv K L i).trans
    (IntermediateField.equivOfEq h)).trans
      (concreteFiniteFieldRangeEquiv K L j).symm
  refine ⟨σ, ?_⟩
  ext x
  have hh := congrArg (fun z : concreteFiniteFieldRange K L j =>
      (z : SeparableClosure K))
    ((concreteFiniteFieldRangeEquiv K L j).apply_symm_apply
      ((IntermediateField.equivOfEq h) (concreteFiniteFieldRangeEquiv K L i x)))
  simpa [σ, concreteFiniteFieldRangeEquiv] using hh.symm

noncomputable instance concreteFiniteFieldRange_finiteDimensional
    (i : L →ₐ[K] SeparableClosure K) :
    FiniteDimensional K (concreteFiniteFieldRange K L i) :=
  (concreteFiniteFieldRangeEquiv K L i).toLinearEquiv.finiteDimensional

/-- The quotient of the actual absolute Galois group by the subgroup
fixing the realized extension is its relative Galois group. -/
def concreteFiniteQuotientEquivGal
    (i : L →ₐ[K] SeparableClosure K) :
    ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
        (concreteClosedFixingSubgroup_le_base K
          (concreteFiniteFieldRange K L i))) ≃*
      (L ≃ₐ[K] L) :=
  (concreteBaseQuotientEquivGalois K
    (concreteFiniteFieldRange K L i)).trans
      (AlgEquiv.autCongr (concreteFiniteFieldRangeEquiv K L i)).symm

omit [FiniteDimensional K L] in
/-- The quotient automorphism is restriction of the absolute automorphism
to the embedded finite extension. -/
theorem concreteFiniteQuotientEquivGal_mk_apply
    (i : L →ₐ[K] SeparableClosure K)
    (τ : (concreteAbsoluteBase K).toSubgroup) (x : L) :
    i ((concreteFiniteQuotientEquivGal K L i
      (QuotientGroup.mk' _ τ)) x) = τ.1 (i x) := by
  change i
    (((concreteFiniteFieldRangeEquiv K L i).autCongr.symm
      ((IntermediateField.equivOfEq
        (InfiniteGalois.fixedField_fixingSubgroup
          (concreteFiniteFieldRange K L i))).autCongr
          ((InfiniteGalois.normalAutEquivQuotient
            (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)))
              (QuotientGroup.mk' _ τ.1)))) x) = τ.1 (i x)
  have hn := InfiniteGalois.normalAutEquivQuotient_apply
    (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)) τ.1
  change InfiniteGalois.normalAutEquivQuotient
    (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
    (QuotientGroup.mk' _ τ.1) = _ at hn
  rw [hn, AlgEquiv.autCongr_symm]
  simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
    IntermediateField.equivOfEq_symm, IntermediateField.equivOfEq_apply]
  have he : ∀ z : concreteFiniteFieldRange K L i,
      i ((concreteFiniteFieldRangeEquiv K L i).symm z) =
        (z : SeparableClosure K) := by
    intro z
    exact congrArg Subtype.val
      ((concreteFiniteFieldRangeEquiv K L i).apply_symm_apply z)
  rw [he]
  change ((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)).toSubgroup)
      τ.1 ⟨i x, _⟩ : IntermediateField.fixedField
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)).toSubgroup) :
      SeparableClosure K) = τ.1 (i x)
  simp only [AlgEquiv.restrictNormalHom_apply]

omit [FiniteDimensional K L] in
/-- For an abelian extension, both embeddings transport the same absolute
automorphism to the same finite Galois automorphism. -/
theorem concreteFiniteQuotientEquivGal_mk_independent
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i j : L →ₐ[K] SeparableClosure K)
    (τ : (concreteAbsoluteBase K).toSubgroup) :
    concreteFiniteQuotientEquivGal K L i (QuotientGroup.mk' _ τ) =
      concreteFiniteQuotientEquivGal K L j (QuotientGroup.mk' _ τ) := by
  obtain ⟨σ, hij⟩ := concreteFiniteEmbeddings_related K L i j
  let α := concreteFiniteQuotientEquivGal K L i (QuotientGroup.mk' _ τ)
  let β := concreteFiniteQuotientEquivGal K L j (QuotientGroup.mk' _ τ)
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := σ.surjective y
  apply j.injective
  calc
    j (α (σ x)) = j (σ (α x)) := by
      congr 1
      have hcomm : α * σ = σ * α := mul_comm α σ
      exact congrArg (fun γ : L ≃ₐ[K] L => γ x) hcomm
    _ = i (α x) := by rw [hij]; rfl
    _ = τ.1 (i x) := concreteFiniteQuotientEquivGal_mk_apply K L i τ x
    _ = τ.1 (j (σ x)) := by rw [hij]; rfl
    _ = j (β (σ x)) := (concreteFiniteQuotientEquivGal_mk_apply K L j τ (σ x)).symm

omit [FiniteDimensional K L] in
/-- The quotient-to-Galois identification is independent of the embedding
after transporting between the equal fixing-subgroup quotients. -/
theorem concreteFiniteQuotientEquivGal_independent
    [IsMulCommutative (L ≃ₐ[K] L)]
    (i j : L →ₐ[K] SeparableClosure K)
    (h : concreteFiniteFieldRange K L i = concreteFiniteFieldRange K L j)
    (q : (concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
        (concreteClosedFixingSubgroup_le_base K _)) :
    concreteFiniteQuotientEquivGal K L i q =
      concreteFiniteQuotientEquivGal K L j
        (QuotientGroup.quotientMulEquivOfEq (by rw [h]) q) := by
  refine Quotient.inductionOn' q ?_
  intro τ
  simpa only [QuotientGroup.quotientMulEquivOfEq_mk] using
    concreteFiniteQuotientEquivGal_mk_independent K L i j τ

noncomputable instance concreteFiniteQuotient_finite
    (i : L →ₐ[K] SeparableClosure K) :
    Finite ((concreteAbsoluteBase K).toSubgroup ⧸
      extensionSubgroup (concreteAbsoluteBase K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i))
        (concreteClosedFixingSubgroup_le_base K
          (concreteFiniteFieldRange K L i))) :=
  (concreteFiniteQuotientEquivGal K L i).toEquiv.finite_iff.mpr inferInstance

/-- The same realization identifies actual units with abstract fixed
coefficients. -/
def concreteFiniteUnitsEquivFixed
    (i : L →ₐ[K] SeparableClosure K) :
    Additive Lˣ ≃+
      ambientFixedAddSubgroup (concreteAbsoluteUnits K)
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K L i)) :=
  concreteEmbeddedUnitsEquivFixed K L i

end

end ClassFormation
