/- @problem
id:          NT-0347
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 1.Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_1_Ex3.lean
status:      in-review
targets:     exercise_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/356
upstream:
reviewed_by:
defects:
-/
/-
NT-0347 standalone verified solution (2026-10-20).

Assembled and inlined from the verified NT0347 scratch chain under
`.workspace/tmp/` (the NT0347Final* modules and their transitive scratch
dependencies), so that the only imports are Mathlib and
`Common.LocalField.AbsoluteLocalTatePairing` — the sole Common import of the
statement authority file. Every Common module used by the scratch chain is
reachable transitively from that import, so no Common code is inlined.

Final target:
  `Neukirch_ANT_V_1_Ex3.Neukirch.Chapter5.Exercises.exercise_1_3`
depending only on [propext, Classical.choice, Quot.sound] (see the
`#print axioms` line at the end of this file).
-/
import Mathlib
import Common.LocalField.AbsoluteLocalTatePairing

/-! ===== inlined from `nt0347_norm_reduction.lean` ===== -/


namespace NT0347Scratch

open LeanNTBench.LocalField

theorem kummerNorm_mk
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ) (a : Lˣ) :
    kummerNorm K L n (QuotientGroup.mk a) =
      QuotientGroup.mk (unitsNorm K L a) := by
  rfl

/-! Equality of Kummer pairings can be checked on actual units, before
passing to the quotient by nth powers. -/
theorem kummer_pairing_eq_of_units
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ)
    (p : H1Kummer K n →* Multiplicative (ZMod n))
    (q : H1Kummer L n →* Multiplicative (ZMod n))
    (h : ∀ a : Lˣ,
      p (kummerNorm K L n (QuotientGroup.mk a)) =
        q (QuotientGroup.mk a)) :
    ∀ b : H1Kummer L n, p (kummerNorm K L n b) = q b := by
  intro b
  refine QuotientGroup.induction_on b ?_
  intro a
  exact h a

/-- The exact remaining bridge for the concrete NT-0347 target: on each
nonzero element of `L`, Artin evaluation after field norm equals evaluation
of the restricted character. -/
theorem absolutePairing_norm_restriction_of_units
    (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
    (n : ℕ) (χ : H1CyclicCharacters K n)
    (hArtin : ∀ a : Lˣ,
      absoluteLocalTatePairing K n χ
        (QuotientGroup.mk (unitsNorm K L a)) =
      absoluteLocalTatePairingOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ)
        (QuotientGroup.mk a))
    (b : H1Kummer L n) :
    absoluteLocalTatePairing K n χ (kummerNorm K L n b) =
      absoluteLocalTatePairingOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ) b := by
  apply kummer_pairing_eq_of_units K L n _ _
  intro a
  rw [kummerNorm_mk]
  exact hArtin a

end NT0347Scratch

#print axioms NT0347Scratch.kummerNorm_mk
#print axioms NT0347Scratch.kummer_pairing_eq_of_units
#print axioms NT0347Scratch.absolutePairing_norm_restriction_of_units

namespace NT0347Scratch

open LeanNTBench.LocalField

/-- Restriction has the literal pullback kernel under inclusion of absolute
Galois groups. -/
theorem cyclicCharacterRestriction_mem_ker
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n)
    (σ : Ω ≃ₐ[L] Ω) :
    σ ∈ (cyclicCharacterRestriction K Ω L n χ).toMonoidHom.ker ↔
      galInclusion K L Ω σ ∈ χ.toMonoidHom.ker := by
  rfl

/-- In the ambient closure, the restricted character cuts out the compositum
of the extension and the original character field. -/
theorem cyclicCharacterFieldOver_restriction
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n) :
    (cyclicCharacterFieldOver L Ω n
      (cyclicCharacterRestriction K Ω L n χ)).restrictScalars K =
      L ⊔ cyclicCharacterFieldOver K Ω n χ := by
  apply le_antisymm
  · intro x hx
    have hLK : L ≤ L ⊔ cyclicCharacterFieldOver K Ω n χ := le_sup_left
    let E : IntermediateField L Ω :=
      IntermediateField.extendScalars
        (E := L ⊔ cyclicCharacterFieldOver K Ω n χ) hLK
    have hfix : E.fixingSubgroup ≤
        (cyclicCharacterRestriction K Ω L n χ).toMonoidHom.ker := by
      intro σ hσ
      have hE : ∀ y ∈ E, σ y = y :=
        (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ
      apply MonoidHom.mem_ker.mpr
      change χ (galInclusion K L Ω σ) = 1
      have hχ : galInclusion K L Ω σ ∈ χ.toMonoidHom.ker := by
        have hf : cyclicCharacterFieldOver K Ω n χ ≤
            L ⊔ cyclicCharacterFieldOver K Ω n χ := le_sup_right
        have hσK : galInclusion K L Ω σ ∈
            (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup := by
          apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
          intro y hy
          exact hE y (by exact hf hy)
        have hh := InfiniteGalois.fixingSubgroup_fixedField
          (show ClosedSubgroup (Ω ≃ₐ[K] Ω) from
            ⟨χ.toMonoidHom.ker, by
              change IsClosed (χ ⁻¹' {1})
              exact IsClosed.preimage χ.continuous isClosed_singleton⟩)
        change _ = χ.toMonoidHom.ker at hh
        change (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup =
          χ.toMonoidHom.ker at hh
        rw [hh] at hσK
        exact hσK
      exact MonoidHom.mem_ker.mp hχ
    have hfield : cyclicCharacterFieldOver L Ω n
        (cyclicCharacterRestriction K Ω L n χ) ≤ E := by
      change IntermediateField.fixedField _ ≤ E
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact IntermediateField.fixedField_antitone hfix
    exact hfield hx
  · apply sup_le
    · intro y hy
      change y ∈ cyclicCharacterFieldOver L Ω n
        (cyclicCharacterRestriction K Ω L n χ)
      rw [cyclicCharacterFieldOver, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      simpa using σ.commutes ⟨y, hy⟩
    · intro y hy
      change y ∈ cyclicCharacterFieldOver L Ω n
        (cyclicCharacterRestriction K Ω L n χ)
      rw [cyclicCharacterFieldOver, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hσK : galInclusion K L Ω σ ∈ χ.toMonoidHom.ker :=
        (cyclicCharacterRestriction_mem_ker K Ω L n χ σ).mp hσ
      have hh := InfiniteGalois.fixingSubgroup_fixedField
        (show ClosedSubgroup (Ω ≃ₐ[K] Ω) from
          ⟨χ.toMonoidHom.ker, by
            change IsClosed (χ ⁻¹' {1})
            exact IsClosed.preimage χ.continuous isClosed_singleton⟩)
      change (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup =
        χ.toMonoidHom.ker at hh
      rw [← hh] at hσK
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσK y hy

/-- The finite character induced from an absolute character evaluates an
absolute automorphism through its restriction to the character field. -/
theorem cyclicCharacterFiniteOver_restrictNormalHom
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n)
    [Normal K (cyclicCharacterFieldOver K Ω n χ)]
    (σ : Ω ≃ₐ[K] Ω) :
    cyclicCharacterFiniteOver K Ω n χ
      (AlgEquiv.restrictNormalHom
        (cyclicCharacterFieldOver K Ω n χ) σ) = χ σ := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) :=
    ⟨χ.toMonoidHom.ker, by
      change IsClosed (χ ⁻¹' {1})
      exact IsClosed.preimage χ.continuous isClosed_singleton⟩
  letI : H.Normal := χ.toMonoidHom.normal_ker
  change χ.toMonoidHom.range.subtype
      ((QuotientGroup.quotientKerEquivRange χ.toMonoidHom).toMonoidHom
        ((InfiniteGalois.normalAutEquivQuotient H).symm.toMonoidHom
          ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.1)) σ))) = χ σ
  rw [← InfiniteGalois.normalAutEquivQuotient_apply H σ]
  simp
  rfl

/-- At a represented Kummer class, the absolute pairing is evaluation of
the concrete finite Artin map at the character field. -/
theorem absoluteLocalTatePairingOver_mk
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n) (a : Kˣ) :
    letI : FiniteDimensional K (cyclicCharacterFieldOver K Ω n χ) :=
      cyclicCharacterFieldOver_finite K Ω n χ
    letI : IsGalois K (cyclicCharacterFieldOver K Ω n χ) :=
      cyclicCharacterFieldOver_isGalois K Ω n χ
    letI : IsMulCommutative
        (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K]
          cyclicCharacterFieldOver K Ω n χ) := by
      refine ⟨⟨fun σ τ => ?_⟩⟩
      apply cyclicCharacterFiniteOver_injective K Ω n χ
      rw [map_mul, map_mul, mul_comm]
    absoluteLocalTatePairingOver K Ω n χ (QuotientGroup.mk a) =
      cyclicCharacterFiniteOver K Ω n χ
        (LocalClassFieldTheory.concreteLocalAbelianArtinHom K
          (cyclicCharacterFieldOver K Ω n χ)
          ((IsSepClosure.equiv K Ω (SeparableClosure K)).toAlgHom.comp
            (cyclicCharacterFieldOver K Ω n χ).val) a) := by
  letI := cyclicCharacterFieldOver_finite K Ω n χ
  letI := cyclicCharacterFieldOver_isGalois K Ω n χ
  letI : IsMulCommutative
      (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K]
        cyclicCharacterFieldOver K Ω n χ) := by
    refine ⟨⟨fun σ τ => ?_⟩⟩
    apply cyclicCharacterFiniteOver_injective K Ω n χ
    rw [map_mul, map_mul, mul_comm]
  rfl

end NT0347Scratch

#print axioms NT0347Scratch.cyclicCharacterRestriction_mem_ker
#print axioms NT0347Scratch.cyclicCharacterFieldOver_restriction
#print axioms NT0347Scratch.cyclicCharacterFiniteOver_restrictNormalHom
#print axioms NT0347Scratch.absoluteLocalTatePairingOver_mk

namespace NT0347Scratch

open LeanNTBench.LocalField

/-- The finite character of the restricted absolute character evaluates an
ambient automorphism by first including it in the absolute Galois group of
the ground field.  This is the character side of the norm diagram. -/
theorem cyclicCharacterFiniteOver_restriction_restrictNormalHom
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n)
    [Normal L (cyclicCharacterFieldOver L Ω n
      (cyclicCharacterRestriction K Ω L n χ))]
    [IsSepClosure L Ω]
    (σ : Ω ≃ₐ[L] Ω) :
    cyclicCharacterFiniteOver L Ω n
      (cyclicCharacterRestriction K Ω L n χ)
      (AlgEquiv.restrictNormalHom
        (cyclicCharacterFieldOver L Ω n
          (cyclicCharacterRestriction K Ω L n χ)) σ) =
      χ (galInclusion K L Ω σ) := by
  exact cyclicCharacterFiniteOver_restrictNormalHom L Ω n
    (cyclicCharacterRestriction K Ω L n χ) σ

end NT0347Scratch

#print axioms NT0347Scratch.cyclicCharacterFiniteOver_restriction_restrictNormalHom

namespace NT0347Scratch

open LocalFieldTheory

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
FixedFieldIntrinsicReciprocity/AmbientPrimeNormTransport.lean. -/
theorem normUnits_mapEquiv
    (F E F₀ E₀ : Type)
    [Field F] [Field E] [Field F₀] [Field E₀]
    [Algebra F E] [Algebra F₀ E₀]
    (phiF : F ≃+* F₀) (phiE : E ≃+* E₀)
    (hcomm :
      RingHom.comp (algebraMap F₀ E₀) phiF.toRingHom =
        RingHom.comp phiE.toRingHom (algebraMap F E))
    (y : Eˣ) :
    normUnits F₀ E₀ (Units.mapEquiv phiE.toMulEquiv y) =
      Units.mapEquiv phiF.toMulEquiv (normUnits F E y) := by
  apply Units.ext
  change
    Algebra.norm F₀ (phiE (y : E)) =
      phiF (Algebra.norm F (y : E))
  have hnorm := Algebra.norm_eq_of_equiv_equiv
    phiF phiE hcomm (y : E)
  apply phiF.symm.injective
  rw [phiF.symm_apply_apply]
  exact hnorm.symm

end NT0347Scratch

#print axioms NT0347Scratch.normUnits_mapEquiv

namespace NT0347Scratch

open ClassFormation

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

set_option synthInstance.maxHeartbeats 200000

/- The quotient comparison required to transport abstract reciprocity to
actual restriction between finite Galois intermediate fields. -/
theorem concreteQuotient_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) =
      concreteFiniteQuotientEquivGal K E E.val
        (QuotientGroup.mk σ) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val ((AlgEquiv.restrictNormalHom E)
        (concreteFiniteQuotientEquivGal K F F.val
          (QuotientGroup.mk σ)) x) =
      F.val ((concreteFiniteQuotientEquivGal K F F.val
        (QuotientGroup.mk σ))
          (IntermediateField.inclusion hEF x)) :=
            congrArg F.val (AlgEquiv.restrictNormal_commutes
              (concreteFiniteQuotientEquivGal K F F.val
                (QuotientGroup.mk σ)) E x)
    _ = σ.1 (F.val (IntermediateField.inclusion hEF x)) :=
      ClassFormation.concreteFiniteQuotientEquivGal_mk_apply
        K F F.val σ (IntermediateField.inclusion hEF x)
    _ = σ.1 (E.val x) := rfl
    _ = E.val ((concreteFiniteQuotientEquivGal K E E.val
          (QuotientGroup.mk σ)) x) :=
      (ClassFormation.concreteFiniteQuotientEquivGal_mk_apply K E E.val σ x).symm

end NT0347Scratch

#print axioms NT0347Scratch.concreteQuotient_restrict_mk

namespace NT0347Scratch

open ClassFormation

theorem concreteExtension_field_le
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    (concreteFiniteAbstractExtension K F F.val).field.toSubgroup ≤
      (concreteFiniteAbstractExtension K E E.val).field.toSubgroup := by
  change
    (concreteClosedFixingSubgroup K (AlgHom.fieldRange F.val)).toSubgroup ≤
      (concreteClosedFixingSubgroup K (AlgHom.fieldRange E.val)).toSubgroup
  simp only [IntermediateField.fieldRange_val]
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

theorem commGroup_abelianizationCongr_of
    {G H : Type*} [Group G] [CommGroup H]
    (q : G ≃* H) (x : G) :
    (Abelianization.equivOfComm (H := H)).symm
        (q.abelianizationCongr (Abelianization.of x)) = q x := by
  exact
    (congrArg (Abelianization.equivOfComm (H := H)).symm
      (abelianizationCongr_of q x)).trans
      ((Abelianization.equivOfComm (H := H)).symm_apply_apply (q x))

end NT0347Scratch

#print axioms NT0347Scratch.concreteExtension_field_le
#print axioms NT0347Scratch.commGroup_abelianizationCongr_of

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

namespace NT0347Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict_mk
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (σ : (concreteAbsoluteBase K).toSubgroup) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := F) (by
    apply RingHom.ext
    intro x
    apply F.val.injective
    rfl)
  let B := concreteAbsoluteBase K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let qE := concreteFiniteQuotientEquivGal K E E.val
  let qF := concreteFiniteQuotientEquivGal K F F.val
  have hrestriction :
      normResidueNaturalityAbelianizedRestriction
          B B EE.field EF.field EE.below EF.below le_rfl
          (concreteExtension_field_le K E F hEF)
          (Abelianization.of (QuotientGroup.mk σ)) =
        Abelianization.of (QuotientGroup.mk σ) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      B B EE.field EF.field EE.below EF.below le_rfl
      (concreteExtension_field_le K E F hEF) σ
  calc
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          (qF.abelianizationCongr
            (Abelianization.of (QuotientGroup.mk σ)))) =
      AlgEquiv.restrictNormalHom E (qF (QuotientGroup.mk σ)) :=
      congrArg (AlgEquiv.restrictNormalHom E)
        (commGroup_abelianizationCongr_of qF (QuotientGroup.mk σ))
    _ = qE (QuotientGroup.mk σ) :=
      concreteQuotient_restrict_mk K E F hEF σ
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (Abelianization.of (QuotientGroup.mk σ))) :=
      (commGroup_abelianizationCongr_of qE (QuotientGroup.mk σ)).symm
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl
            (concreteExtension_field_le K E F hEF)
            (Abelianization.of (QuotientGroup.mk σ)))) :=
      congrArg (fun w =>
        (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
          (qE.abelianizationCongr w)) hrestriction.symm

end NT0347Scratch

#print axioms NT0347Scratch.concreteQuotient_abelianized_restrict_mk

namespace NT0347Scratch

open ClassFormation

theorem concreteQuotient_abelianized_restrict
    (K : Type) [Field K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (z : Abelianization
      (concreteFiniteAbstractExtension K F F.val).extensionQuotient) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
          ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr z)) =
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (concreteAbsoluteBase K) (concreteAbsoluteBase K)
            (concreteFiniteAbstractExtension K E E.val).field
            (concreteFiniteAbstractExtension K F F.val).field
            (concreteFiniteAbstractExtension K E E.val).below
            (concreteFiniteAbstractExtension K F F.val).below
            le_rfl (concreteExtension_field_le K E F hEF) z)) := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  exact concreteQuotient_abelianized_restrict_mk K E F hEF σ

end NT0347Scratch

#print axioms NT0347Scratch.concreteQuotient_abelianized_restrict

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

theorem concreteLocalAbelianArtinHom_restrict
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (a : Kˣ) :
    letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
      (R := K) (S := E) (A := F) (by
        apply RingHom.ext
        intro x
        apply F.val.injective
        rfl)
    AlgEquiv.restrictNormalHom E
        (concreteLocalAbelianArtinHom K F F.val a) =
      concreteLocalAbelianArtinHom K E E.val a := by
  letI : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
    (R := K) (S := E) (A := F) (by
      apply RingHom.ext
      intro x
      apply F.val.injective
      rfl)
  let B := concreteAbsoluteBase K
  let A := concreteAbsoluteUnits K
  let EE := concreteFiniteAbstractExtension K E E.val
  let EF := concreteFiniteAbstractExtension K F F.val
  let D := localResidueDatum K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EF.field EF.below).Normal := EF.normal
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) := EE.finite
  letI : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below) := EF.finite
  let xE := finiteNormClass A B EE.field EE.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  let xF := finiteNormClass A B EF.field EF.below
    (concreteBaseUnitsEquivFixed K (Additive.ofMul a))
  have hFE : EF.field.toSubgroup ≤ EE.field.toSubgroup :=
    concreteExtension_field_le K E F hEF
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext σ
      constructor
      · intro _
        trivial
      · intro _
        exact σ.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) := {
    field := concreteFiniteAbstractBase K
    base := concreteFiniteAbstractBase K
    below := le_rfl
    finiteQuotient := hBBFinite }
  letI : (extensionSubgroup T.base.field EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup T.field.field EF.field EF.below).Normal := EF.normal
  letI : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := EE.finite
  letI : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EF.field EF.below) := EF.finite
  have hnorm : finiteReciprocityNaturalityNormMap A
      B B EE.field EF.field EE.below EF.below le_rfl hFE xF = xE := by
    let aB := concreteBaseUnitsEquivFixed K (Additive.ofMul a)
    have hmap := finiteReciprocityNaturalityNormMap_finiteNormClass
      A B B EE.field EF.field EE.below EF.below le_rfl hFE aB
    exact hmap.trans (congrArg
      (finiteNormClass A B EE.field EE.below)
      (relativeNorm_self A B aB))
  have hraw := D.normResidueNaturality_norm_restriction
    A v hcf T EE.field EF.field EE.below EF.below hFE
  have hrawa := DFunLike.congr_fun hraw xF
  change _ = D.normResidueSymbol A v hcf
    (concreteFiniteAbstractBase K) EE
    (finiteReciprocityNaturalityNormMap A B B EE.field EF.field
      EE.below EF.below le_rfl hFE xF) at hrawa
  rw [hnorm] at hrawa
  let zF := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EF xF
  let zE := D.normResidueSymbol A v hcf (concreteFiniteAbstractBase K) EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
      B B EE.field EF.field EE.below EF.below le_rfl hFE
      (Additive.toMul zF) = Additive.toMul zE :=
    congrArg Additive.toMul hrawa
  change AlgEquiv.restrictNormalHom E
      ((Abelianization.equivOfComm (H := F ≃ₐ[K] F)).symm
        ((concreteFiniteQuotientEquivGal K F F.val).abelianizationCongr
          (Additive.toMul zF))) =
    (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
        (Additive.toMul zE))
  calc
    _ = (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl hFE
            (Additive.toMul zF))) :=
      concreteQuotient_abelianized_restrict K E F hEF (Additive.toMul zF)
    _ = _ := congrArg (fun w =>
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr w)) hz

end NT0347Scratch

#print axioms NT0347Scratch.concreteLocalAbelianArtinHom_restrict

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory LocalFieldTheory
open scoped ValuativeRel

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
theorem fixedField_valuationAt_eq_normalizedValuation
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))]
    [IsIntegralClosure 𝒪[concreteAbstractFixedField K H.field] 𝒪[K]
      (concreteAbstractFixedField K H.field)]
    (x : (concreteAbstractFixedField K H.field)ˣ) :
    (((concreteLocalHenselianValuation K).valuationAt H
      (concreteAbstractFixedUnits K H.field (Additive.ofMul x))) : ZHat) =
      Int.castRingHom ZHat
        (concreteValuationMap (concreteAbstractFixedField K H.field)
          (Additive.ofMul x)) := by
  let F := concreteAbstractFixedField K H.field
  let a := concreteAbstractFixedUnits K H.field (Additive.ofMul x)
  let f := Module.finrank 𝓀[K] 𝓀[F]
  let z := Int.castRingHom ZHat (concreteValuationMap F (Additive.ofMul x))
  have hdegree : (H.residueDegree (localResidueDatum K) : ℕ) = f := by
    exact localResidueDatum_residueDegree_eq_residueFinrank K H
  have hnorm :
      (concreteLocalHenselianValuation K).normCompositeAt H a = f • z := by
    change concreteBaseValuation K
      (normToBase (concreteAbsoluteUnits K) H.field a) = f • z
    rw [show a = concreteAbstractFixedUnits K H.field
        (Additive.ofMul x) from rfl]
    rw [concreteBaseValuation_normToBase]
    change Int.castRingHom ZHat
        (concreteValuationMap K
          (Additive.ofMul (normUnits K F x))) =
      f • Int.castRingHom ZHat
        (concreteValuationMap F (Additive.ofMul x))
    have hnormInt :=
      v_normUnits_eq_residue_finrank_mul_of_isSeparable K F x
    change concreteValuationMap K
        (Additive.ofMul (normUnits K F x)) =
      (f : Int) * concreteValuationMap F (Additive.ofMul x) at hnormInt
    rw [hnormInt, ← map_nsmul]
    rfl
  have hnorm' :
      (concreteLocalHenselianValuation K).normCompositeAt H a =
      (H.residueDegree (localResidueDatum K) : ℕ) • z := by
    rw [hdegree]
    exact hnorm
  rw [(concreteLocalHenselianValuation K).valuationAt_coe]
  change zHatDivide (H.residueDegree (localResidueDatum K) : ℕ)
    (H.residueDegree (localResidueDatum K)).pos
    ((concreteLocalHenselianValuation K).normCompositeAtInResidueImage H a) = z
  have hsub :
      (concreteLocalHenselianValuation K).normCompositeAtInResidueImage H a =
      ⟨zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ) z,
        ⟨z, rfl⟩⟩ := by
    apply Subtype.ext
    change (concreteLocalHenselianValuation K).normCompositeAt H a =
      zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ) z
    simpa only [zHatMulNat_apply] using hnorm'
  exact (congrArg (zHatDivide (H.residueDegree (localResidueDatum K) : ℕ)
      (H.residueDegree (localResidueDatum K)).pos) hsub).trans
    (zHatDivide_zHatMulNat (H.residueDegree (localResidueDatum K) : ℕ)
      (H.residueDegree (localResidueDatum K)).pos z)

end NT0347Scratch

#print axioms NT0347Scratch.fixedField_valuationAt_eq_normalizedValuation

namespace NT0347Scratch

open LocalClassFieldTheory ClassFormation LocalFieldTheory
open scoped ValuativeRel

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/UnramifiedComparison.lean. -/
theorem localSeparableValuationSubring_comap_embedding
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    (localSeparableValuationSubring K).comap i.toRingHom =
      (ValuativeRel.valuation F).valuationSubring := by
  let A := localSeparableValuationSubring K
  let B := A.comap i.toRingHom
  let C := (ValuativeRel.valuation F).valuationSubring
  have hBext : (localCompleteDVF K).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change i (algebraMap K F x) ∈ A ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring
    rw [i.commutes]
    exact localSeparableValuationSubring_pullback K x
  have hCext : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change ValuativeRel.valuation F (algebraMap K F x) ≤ 1 ↔
      (localCompleteDVF K).valuation x ≤ 1
    rw [_root_.Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    rfl
  obtain ⟨target, htarget, _hintegral, _hFundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := K) (L := F) (localCompleteDVF K)
  letI : IsScalarTower (localCompleteDVF K).valuationSubring
      target.valuationSubring F :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation target.valuation
  have hB : target.valuation.valuationSubring = B :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target B
  have hC : target.valuation.valuationSubring = C :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target C
  exact hB.symm.trans hC

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
theorem localSeparableValuationSubring_eq_comap_equiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      localSeparableValuationSubring F =
        (localSeparableValuationSubring K).comap e.toRingHom := by
  letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e
  let A := localSeparableValuationSubring K
  let B := A.comap e.toRingHom
  have hcomap :
      A.comap i.toRingHom =
        (ValuativeRel.valuation F).valuationSubring :=
    localSeparableValuationSubring_comap_embedding K F i
  have hBext :
      (localCompleteDVF F).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change e (algebraMap F (SeparableClosure F) x) ∈ A ↔
      x ∈ (localCompleteDVF F).valuation.valuationSubring
    rw [e.commutes]
    change x ∈ A.comap i.toRingHom ↔
      x ∈ (ValuativeRel.valuation F).valuationSubring
    rw [hcomap]
  letI : (localCompleteDVF F).valuation.HasExtension B.valuation := hBext
  exact localSeparableValuationSubring_eq_of_hasExtension F B

end NT0347Scratch

#print axioms NT0347Scratch.localSeparableValuationSubring_eq_comap_equiv

namespace NT0347Scratch

open LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
theorem localSeparableDecompositionGroup_eq_top_equiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ _e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      decompositionGroup F (localSeparableValuationSubring K) = ⊤ := by
  letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e
  let A := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  have hAF : AF = A.comap e.toRingHom :=
    localSeparableValuationSubring_eq_comap_equiv K F i e
  have hAFtop : decompositionGroup F AF = ⊤ :=
    localSeparableDecompositionGroup_eq_top F
  apply top_unique
  intro sigma _hsigma
  let sigmaF : SeparableClosure F ≃ₐ[F] SeparableClosure F :=
    AlgEquiv.autCongr e.symm sigma
  have hsigmaF : sigmaF • AF = AF := by
    have : sigmaF ∈ decompositionGroup F AF := by
      rw [hAFtop]
      trivial
    change sigmaF • AF = AF at this
    exact this
  change sigma • A = A
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hmem (z : SeparableClosure K) :
      e.symm z ∈ AF ↔ z ∈ A := by
    rw [hAF]
    change e (e.symm z) ∈ A ↔ z ∈ A
    rw [e.apply_symm_apply]
  rw [← hmem (sigma⁻¹ • x), ← hmem x]
  have hx := congrArg
    (fun B : ValuationSubring (SeparableClosure F) => e.symm x ∈ B)
    hsigmaF
  change (e.symm x ∈ sigmaF • AF) = (e.symm x ∈ AF) at hx
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [sigmaF, AlgEquiv.autCongr_apply] using hx.to_iff

end NT0347Scratch

#print axioms NT0347Scratch.localSeparableDecompositionGroup_eq_top_equiv

namespace NT0347Scratch

open LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
private def valuationSubringEquivOfComapEq
    {L M : Type} [Field L] [Field M]
    (A : ValuationSubring M) (B : ValuationSubring L)
    (e : L ≃+* M) (h : B = A.comap e.toRingHom) :
    B ≃+* A where
  toFun x := ⟨e x, by
    change (x : L) ∈ A.comap e.toRingHom
    rw [← h]
    exact x.property⟩
  invFun y := ⟨e.symm y, by
    rw [h]
    change e (e.symm y) ∈ A
    simp⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_mul' x y := by
    ext
    simp
  map_add' x y := by
    ext
    simp

@[implicit_reducible]
private noncomputable def finiteExtensionDecompositionResidueFintype
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ _e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      Fintype (decompositionResidueField F
        (localSeparableValuationSubring K)) := by
  letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e
  let A := localSeparableValuationSubring K
  let C := (ValuativeRel.valuation F).valuationSubring
  have hcomap :
      A.comap (algebraMap F (SeparableClosure K)) = C := by
    change A.comap i.toRingHom =
      (ValuativeRel.valuation F).valuationSubring
    exact localSeparableValuationSubring_comap_embedding K F i
  have htop : decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_equiv K F i e
  let residueEquiv :
      IsLocalRing.ResidueField C ≃+* decompositionResidueField F A :=
    residueFieldEquivDecompositionResidueOfEqTop A C hcomap htop
  letI : Finite (IsLocalRing.ResidueField C) := by
    change Finite 𝓀[F]
    infer_instance
  letI : Fintype (IsLocalRing.ResidueField C) := Fintype.ofFinite _
  exact Fintype.ofEquiv _ residueEquiv.toEquiv

end NT0347Scratch

namespace NT0347Scratch

open LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
theorem localResidueDegree_eq_ambient_equiv
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (sigma : SeparableClosure F ≃ₐ[F] SeparableClosure F),
      letI : Fintype (decompositionResidueField F
          (localSeparableValuationSubring K)) :=
        finiteExtensionDecompositionResidueFintype K F i e
      localResidueDegree F sigma =
        residueAbsoluteDegreeIn
          (decompositionResidueField F
            (localSeparableValuationSubring K))
          (selectedResidueField (localSeparableValuationSubring K))
          (residueAlgActionOfEqTop F
            (localSeparableValuationSubring K)
            (localSeparableDecompositionGroup_eq_top_equiv K F i e)
            (AlgEquiv.autCongr e sigma)) := by
  letI : Algebra F (SeparableClosure K) := i.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e sigma
  letI : Fintype (decompositionResidueField F
      (localSeparableValuationSubring K)) :=
    finiteExtensionDecompositionResidueFintype K F i e
  let A := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  let C := (ValuativeRel.valuation F).valuationSubring
  let kF := IsLocalRing.ResidueField C
  let kA := decompositionResidueField F A
  let kAF := decompositionResidueField F AF
  let OmegaA := selectedResidueField A
  let OmegaF := selectedResidueField AF
  have hAcomap : A.comap (algebraMap F (SeparableClosure K)) = C := by
    change A.comap i.toRingHom =
      (ValuativeRel.valuation F).valuationSubring
    exact localSeparableValuationSubring_comap_embedding K F i
  have hAFcomap :
      AF.comap (algebraMap F (SeparableClosure F)) = C := by
    ext x
    exact localSeparableValuationSubring_pullback F x
  have hAtop : decompositionGroup F A = ⊤ :=
    localSeparableDecompositionGroup_eq_top_equiv K F i e
  have hAFtop : decompositionGroup F AF = ⊤ :=
    localSeparableDecompositionGroup_eq_top F
  let eA : kF ≃+* kA :=
    residueFieldEquivDecompositionResidueOfEqTop A C hAcomap hAtop
  let eAF : kF ≃+* kAF :=
    residueFieldEquivDecompositionResidueOfEqTop AF C hAFcomap hAFtop
  let tau : kAF ≃+* kA := eAF.symm.trans eA
  have hAF : AF = A.comap e.toRingHom :=
    localSeparableValuationSubring_eq_comap_equiv K F i e
  let r : AF ≃+* A :=
    valuationSubringEquivOfComapEq A AF e.toRingEquiv hAF
  let eResidue : OmegaF ≃+* OmegaA :=
    IsLocalRing.ResidueField.mapEquiv r
  have hr (x : AF) : ((r x : A) : SeparableClosure K) =
      e (x : SeparableClosure F) := by rfl
  have heResidue (x : kAF) :
      eResidue (algebraMap kAF OmegaF x) =
        algebraMap kA OmegaA (tau x) := by
    obtain ⟨y, rfl⟩ := eAF.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    have htau :
        tau (eAF (IsLocalRing.residue C a)) =
          eA (IsLocalRing.residue C a) := by simp [tau]
    rw [htau]
    change IsLocalRing.ResidueField.map r
        (IsLocalRing.residue AF _) =
      algebraMap kA OmegaA (eA (IsLocalRing.residue C a))
    rw [IsLocalRing.ResidueField.map_residue,
      residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    congr 1
    apply Subtype.ext
    exact (hr _).trans (e.commutes (a : F))
  let rhoF : OmegaF ≃ₐ[kAF] OmegaF :=
    localSeparableResidueAlgAction F sigma
  let rhoA : OmegaA ≃ₐ[kA] OmegaA :=
    residueAlgActionOfEqTop F A hAtop (AlgEquiv.autCongr e sigma)
  let conjugate : OmegaA ≃ₐ[kA] OmegaA :=
    { eResidue.symm.trans (rhoF.toRingEquiv.trans eResidue) with
      commutes' := fun x => by
        change eResidue
            (rhoF (eResidue.symm (algebraMap kA OmegaA x))) =
          algebraMap kA OmegaA x
        have hpre :
            eResidue.symm (algebraMap kA OmegaA x) =
              algebraMap kAF OmegaF (tau.symm x) := by
          apply eResidue.injective
          rw [eResidue.apply_symm_apply, heResidue,
            tau.apply_symm_apply]
        rw [hpre, rhoF.commutes, heResidue,
          tau.apply_symm_apply] }
  have hconjugate : conjugate = rhoA := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eResidue.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    change eResidue
        (rhoF (eResidue.symm
          (eResidue (IsLocalRing.residue AF a)))) =
      rhoA (eResidue (IsLocalRing.residue AF a))
    rw [eResidue.symm_apply_apply]
    change IsLocalRing.ResidueField.map r
        (residueAlgActionOfEqTop F AF hAFtop sigma
          (IsLocalRing.residue AF a)) =
      residueAlgActionOfEqTop F A hAtop
        (AlgEquiv.autCongr e sigma)
        (IsLocalRing.ResidueField.map r
          (IsLocalRing.residue AF a))
    dsimp only [residueAlgActionOfEqTop]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      decompositionGroupResidueAction_residue,
      IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      decompositionGroupResidueAction_residue]
    congr 1
    apply Subtype.ext
    change e (sigma (a : SeparableClosure F)) =
      AlgEquiv.autCongr e sigma (e (a : SeparableClosure F))
    simp [AlgEquiv.autCongr_apply]
  change residueAbsoluteDegreeIn kAF OmegaF rhoF =
    residueAbsoluteDegreeIn kA OmegaA rhoA
  rw [← hconjugate]
  exact (residueAbsoluteDegreeIn_semilinear_conjugation
    kAF OmegaF tau eResidue heResidue rhoF).symm

end NT0347Scratch

#print axioms NT0347Scratch.localResidueDegree_eq_ambient_equiv

namespace NT0347Scratch

open LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

theorem localResidueDegree_semilinear_conjugation
    (K F : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (phi : K ≃+* F)
    (e : SeparableClosure K ≃+* SeparableClosure F)
    (he : ∀ x : K,
      e (algebraMap K (SeparableClosure K) x) =
        algebraMap F (SeparableClosure F) (phi x))
    (hvaluation :
      localSeparableValuationSubring K =
        (localSeparableValuationSubring F).comap e.toRingHom)
    (sigma : Gal(SeparableClosure K / K)) :
    let sigmaF : Gal(SeparableClosure F / F) :=
      { e.symm.trans (sigma.toRingEquiv.trans e) with
        commutes' := fun x => by
          change e (sigma (e.symm
            (algebraMap F (SeparableClosure F) x))) =
              algebraMap F (SeparableClosure F) x
          have hpre :
              e.symm (algebraMap F (SeparableClosure F) x) =
                algebraMap K (SeparableClosure K) (phi.symm x) := by
            apply e.injective
            rw [e.apply_symm_apply, he, phi.apply_symm_apply]
          rw [hpre, sigma.commutes, he, phi.apply_symm_apply] }
    localResidueDegree F sigmaF =
      localResidueDegree K sigma := by
  dsimp only
  let AK := localSeparableValuationSubring K
  let AF := localSeparableValuationSubring F
  let CK := (localCompleteDVF K).valuation.valuationSubring
  let CF := (localCompleteDVF F).valuation.valuationSubring
  let kK := IsLocalRing.ResidueField CK
  let kF := IsLocalRing.ResidueField CF
  let kAK := decompositionResidueField K AK
  let kAF := decompositionResidueField F AF
  let OmegaK := selectedResidueField AK
  let OmegaF := selectedResidueField AF
  have hbase (x : K) :
      x ∈ CK ↔ phi x ∈ CF := by
    change
      x ∈ (localCompleteDVF K).valuation.valuationSubring ↔
        phi x ∈ (localCompleteDVF F).valuation.valuationSubring
    rw [← localSeparableValuationSubring_pullback K x,
      ← localSeparableValuationSubring_pullback F (phi x)]
    rw [hvaluation]
    change
      e (algebraMap K (SeparableClosure K) x) ∈ AF ↔
        algebraMap F (SeparableClosure F) (phi x) ∈ AF
    rw [he]
  let rBase : CK ≃+* CF := {
    toFun := fun x =>
      ⟨phi (x : K), (hbase (x : K)).1 x.property⟩
    invFun := fun y =>
      ⟨phi.symm (y : F), (hbase (phi.symm (y : F))).2 (by
        simpa only [phi.apply_symm_apply] using y.property)⟩
    left_inv := fun x => by
      ext
      simp
    right_inv := fun y => by
      ext
      simp
    map_mul' := fun x y => by
      ext
      simp
    map_add' := fun x y => by
      ext
      simp }
  let eBaseResidue : kK ≃+* kF :=
    IsLocalRing.ResidueField.mapEquiv rBase
  let r : AK ≃+* AF :=
    valuationSubringEquivOfComapEq AF AK e hvaluation
  let eResidue : OmegaK ≃+* OmegaF :=
    IsLocalRing.ResidueField.mapEquiv r
  have hr (x : AK) :
      ((r x : AF) : SeparableClosure F) =
        e (x : SeparableClosure K) := by
    rfl
  let bK : kK ≃+* kAK :=
    localBaseResidueEquivDecompositionResidue K
  let bF : kF ≃+* kAF :=
    localBaseResidueEquivDecompositionResidue F
  let tau : kAK ≃+* kAF :=
    bK.symm.trans (eBaseResidue.trans bF)
  have heResidue (x : kAK) :
      eResidue (algebraMap kAK OmegaK x) =
        algebraMap kAF OmegaF (tau x) := by
    obtain ⟨y, rfl⟩ := bK.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [localBaseResidueEquivDecompositionResidue_algebraMap]
    have htau :
        tau (bK (IsLocalRing.residue CK a)) =
          bF (eBaseResidue (IsLocalRing.residue CK a)) := by
      simp [tau]
    rw [htau]
    change IsLocalRing.ResidueField.map r
        (IsLocalRing.residue AK _) =
      algebraMap kAF OmegaF
        (bF (IsLocalRing.ResidueField.map rBase
          (IsLocalRing.residue CK a)))
    rw [IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      localBaseResidueEquivDecompositionResidue_algebraMap]
    congr 1
    apply Subtype.ext
    exact (hr _).trans (he (a : K))
  let sigmaF : Gal(SeparableClosure F / F) :=
    { e.symm.trans (sigma.toRingEquiv.trans e) with
      commutes' := fun x => by
        change e (sigma (e.symm
          (algebraMap F (SeparableClosure F) x))) =
            algebraMap F (SeparableClosure F) x
        have hpre :
            e.symm (algebraMap F (SeparableClosure F) x) =
              algebraMap K (SeparableClosure K) (phi.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply, he, phi.apply_symm_apply]
        rw [hpre, sigma.commutes, he, phi.apply_symm_apply] }
  let rhoK : OmegaK ≃ₐ[kAK] OmegaK :=
    localSeparableResidueAlgAction K sigma
  let rhoF : OmegaF ≃ₐ[kAF] OmegaF :=
    localSeparableResidueAlgAction F sigmaF
  let conjugate : OmegaF ≃ₐ[kAF] OmegaF :=
    { eResidue.symm.trans (rhoK.toRingEquiv.trans eResidue) with
      commutes' := fun x => by
        change eResidue
            (rhoK (eResidue.symm (algebraMap kAF OmegaF x))) =
          algebraMap kAF OmegaF x
        have hpre :
            eResidue.symm (algebraMap kAF OmegaF x) =
              algebraMap kAK OmegaK (tau.symm x) := by
          apply eResidue.injective
          rw [eResidue.apply_symm_apply, heResidue,
            tau.apply_symm_apply]
        rw [hpre, rhoK.commutes, heResidue,
          tau.apply_symm_apply] }
  have hconjugate : conjugate = rhoF := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := eResidue.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    change eResidue
        (rhoK (eResidue.symm
          (eResidue (IsLocalRing.residue AK a)))) =
      rhoF (eResidue (IsLocalRing.residue AK a))
    rw [eResidue.symm_apply_apply]
    change IsLocalRing.ResidueField.map r
        (residueAlgActionOfEqTop K AK
          (localSeparableDecompositionGroup_eq_top K) sigma
          (IsLocalRing.residue AK a)) =
      residueAlgActionOfEqTop F AF
        (localSeparableDecompositionGroup_eq_top F) sigmaF
        (IsLocalRing.ResidueField.map r
          (IsLocalRing.residue AK a))
    dsimp only [residueAlgActionOfEqTop]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      decompositionGroupResidueAction_residue,
      IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue,
      decompositionGroupResidueAction_residue]
    congr 1
    apply Subtype.ext
    change e (sigma (a : SeparableClosure K)) =
      sigmaF (e (a : SeparableClosure K))
    simp [sigmaF]
  change residueAbsoluteDegreeIn kAF OmegaF rhoF =
    residueAbsoluteDegreeIn kAK OmegaK rhoK
  rw [← hconjugate]
  exact
    residueAbsoluteDegreeIn_semilinear_conjugation
      kAK OmegaK tau eResidue heResidue rhoK

end NT0347Scratch

#print axioms NT0347Scratch.localResidueDegree_semilinear_conjugation

namespace NT0347Scratch

open LocalClassFieldTheory LocalFieldTheory RamificationTheory ClassFormation
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel Pointwise

/- Adapted from Naganori Yamaguchi's ClassFieldTheory,
   LocalReciprocity/FixedFieldLocalData.lean. -/
private theorem exists_fixedFieldResidueEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    ∃ tau :
      decompositionResidueField (concreteAbstractFixedField K H.field)
          (localSeparableValuationSubring K) ≃+*
        concreteAbstractFixedResidueIntermediateField K H.field,
      ∀ x : decompositionResidueField
          (concreteAbstractFixedField K H.field)
          (localSeparableValuationSubring K),
        algebraMap
          (decompositionResidueField
            (concreteAbstractFixedField K H.field)
            (localSeparableValuationSubring K))
          (selectedResidueField (localSeparableValuationSubring K)) x =
        algebraMap
          (concreteAbstractFixedResidueIntermediateField K H.field)
          (selectedResidueField (localSeparableValuationSubring K))
          (tau x) := by
  let F := concreteAbstractFixedField K H.field
  let A := localSeparableValuationSubring K
  let C := (ValuativeRel.valuation F).valuationSubring
  let V := (localCompleteDVF K).valuation.valuationSubring
  let kK := IsLocalRing.ResidueField V
  let kF := IsLocalRing.ResidueField C
  let k₀ := decompositionResidueField K A
  let kA := decompositionResidueField F A
  let Omega := selectedResidueField A
  let R := concreteAbstractFixedResidueIntermediateField K H.field
  have hC : A.comap (algebraMap F (SeparableClosure K)) = C :=
    localSeparableValuationSubring_comap_embedding K F F.val
  have htop : decompositionGroup F A = ⊤ :=
    concreteAbstractFixedDecompositionGroup_eq_top K H.field
  let eK : kK ≃+* k₀ :=
    localBaseResidueEquivDecompositionResidue K
  let eA : kF ≃+* kA :=
    residueFieldEquivDecompositionResidueOfEqTop A C hC htop
  let bar : kF →+* Omega :=
    (algebraMap kA Omega).comp eA.toRingHom
  letI : Algebra kK kF := by
    change Algebra 𝓀[K] 𝓀[F]
    exact IsLocalRing.ResidueField.instAlgebra
  have hExtC : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro y
    change ValuativeRel.valuation F (algebraMap K F y) ≤ 1 ↔
      (localCompleteDVF K).valuation y ≤ 1
    rw [_root_.Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    rfl
  letI : (localCompleteDVF K).valuation.HasExtension C.valuation := hExtC
  have hbar_base (x : kK) :
      bar (algebraMap kK kF x) =
        algebraMap k₀ Omega (eK x) := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    have hVC : V.valuation.HasExtension C.valuation := by
      apply
        ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
      intro y
      simpa only [V, ValuationSubring.valuationSubring_valuation] using
        (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
          (localCompleteDVF K).valuation C y)
    let j : V →+* C :=
      ValuationTheory.Valuations.valuationSubringMapOfHasExtension V C hVC
    have hres :
        algebraMap kK kF (IsLocalRing.residue V a) =
          IsLocalRing.residue C (j a) := by
      change algebraMap 𝓀[K] 𝓀[F]
          (IsLocalRing.residue 𝒪[K] a) =
        IsLocalRing.residue 𝒪[F] (algebraMap 𝒪[K] 𝒪[F] a)
      exact residueField_algebraMap_residue K F a
    rw [hres]
    change algebraMap kA Omega (eA (IsLocalRing.residue C (j a))) =
      algebraMap k₀ Omega (eK (IsLocalRing.residue V a))
    rw [residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    have hbase := localBaseResidueEquivDecompositionResidue_algebraMap K a
    change algebraMap k₀ Omega (eK (IsLocalRing.residue V a)) = _ at hbase
    rw [hbase]
    congr 1
  letI : Algebra k₀ kF :=
    ((algebraMap kK kF).comp eK.symm.toRingHom).toAlgebra
  let barAlg : kF →ₐ[k₀] Omega :=
    { bar with
      commutes' := fun z => by
        change bar (algebraMap kK kF (eK.symm z)) =
          algebraMap k₀ Omega z
        simpa using hbar_base (eK.symm z) }
  have hR : R = barAlg.fieldRange := by
    change IntermediateField.adjoin k₀
      (Set.range (algebraMap kA Omega)) = barAlg.fieldRange
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro y ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := eA.surjective z
      exact ⟨x, rfl⟩
    · rintro y ⟨x, rfl⟩
      apply IntermediateField.subset_adjoin
      exact ⟨eA x, rfl⟩
  let eRange : kF ≃+* barAlg.fieldRange :=
    (AlgEquiv.ofInjectiveField barAlg).toRingEquiv
  let eTop : kF ≃+* R :=
    eRange.trans (IntermediateField.equivOfEq hR.symm).toRingEquiv
  have heTop (x : kF) :
      algebraMap R Omega (eTop x) = bar x := by rfl
  let tau : kA ≃+* R := eA.symm.trans eTop
  refine ⟨tau, ?_⟩
  intro x
  change algebraMap kA Omega x =
    algebraMap R Omega (eTop (eA.symm x))
  rw [heTop]
  simp [bar]

end NT0347Scratch

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

theorem fixedField_normalizedDegree_eq_residueAbsoluteDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (σ : H.field.toSubgroup) :
    let A := localSeparableValuationSubring K
    let k := decompositionResidueField K A
    let Ω := selectedResidueField A
    let R := concreteAbstractFixedResidueIntermediateField K H.field
    letI : FiniteDimensional k R :=
      concreteAbstractFixedResidueIntermediateField_finiteDimensional K H.field
    letI : Finite R := Module.finite_of_finite k
    letI : Fintype R := Fintype.ofFinite R
    let ρ := localSeparableResidueAlgAction K σ.1
    let hρ : ρ ∈ R.fixingSubgroup := by
      rw [← concreteAbstractFixedResidueAction_map_eq_fixingSubgroup K H.field]
      exact ⟨σ.1, σ.2, rfl⟩
    let ρR := IntermediateField.fixingSubgroupEquiv R ⟨ρ, hρ⟩
    (localResidueDatum K).normalizedDegree
      (H.toFiniteResidueAbstractField (localResidueDatum K)) σ =
      residueAbsoluteDegreeIn R Ω ρR := by
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Ω := selectedResidueField A
  let R := concreteAbstractFixedResidueIntermediateField K H.field
  letI : FiniteDimensional k R :=
    concreteAbstractFixedResidueIntermediateField_finiteDimensional K H.field
  letI : Finite R := Module.finite_of_finite k
  letI : Fintype R := Fintype.ofFinite R
  let ρ := localSeparableResidueAlgAction K σ.1
  have hρ : ρ ∈ R.fixingSubgroup := by
    rw [← concreteAbstractFixedResidueAction_map_eq_fixingSubgroup K H.field]
    exact ⟨σ.1, σ.2, rfl⟩
  let ρR := IntermediateField.fixingSubgroupEquiv R ⟨ρ, hρ⟩
  have hrestrict : ρR.restrictScalars k = ρ := rfl
  have hdegree := localResidueDatum_residueDegree_eq_selectedResidueFinrank K H
  have hpow := residueAbsoluteDegreeIn_restrictScalars k Ω R ρR
  apply Multiplicative.ext
  apply zHatMulNat_injective
    (H.toFiniteResidueAbstractField (localResidueDatum K)).residueDegree.property
  calc
    ((H.toFiniteResidueAbstractField (localResidueDatum K)).residueDegree : ℕ) •
        ((localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField (localResidueDatum K)) σ).toAdd =
      ((localResidueDatum K).degree σ.1).toAdd :=
      (localResidueDatum K).residueDegree_nsmul_normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K)) σ
    _ = (residueAbsoluteDegreeIn k Ω ρ).toAdd := rfl
    _ = (Module.finrank k R) • (residueAbsoluteDegreeIn R Ω ρR).toAdd := by
      rw [← hrestrict, hpow]
      rfl
    _ = ((H.toFiniteResidueAbstractField (localResidueDatum K)).residueDegree : ℕ) •
        (residueAbsoluteDegreeIn R Ω ρR).toAdd := by
      rw [← hdegree]
      rfl

end NT0347Scratch

#print axioms NT0347Scratch.fixedField_normalizedDegree_eq_residueAbsoluteDegree

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel

theorem fixedField_ambientResidueDegree_eq_normalizedDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))]
    [Fintype (decompositionResidueField
      (concreteAbstractFixedField K H.field)
      (localSeparableValuationSubring K))]
    (σ : (SeparableClosure K) ≃ₐ[concreteAbstractFixedField K H.field]
      SeparableClosure K) :
    residueAbsoluteDegreeIn
      (decompositionResidueField (concreteAbstractFixedField K H.field)
        (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K))
      (residueAlgActionOfEqTop (concreteAbstractFixedField K H.field)
        (localSeparableValuationSubring K)
        (concreteAbstractFixedDecompositionGroup_eq_top K H.field) σ) =
    (localResidueDatum K).normalizedDegree
      (H.toFiniteResidueAbstractField (localResidueDatum K))
      ((concreteSubgroupEquivGaloisGroup K H.field).symm σ) := by
  let F := concreteAbstractFixedField K H.field
  let A := localSeparableValuationSubring K
  let kA := decompositionResidueField F A
  let Ω := selectedResidueField A
  let R := concreteAbstractFixedResidueIntermediateField K H.field
  letI : FiniteDimensional
      (decompositionResidueField K A) R :=
    concreteAbstractFixedResidueIntermediateField_finiteDimensional K H.field
  letI : Finite R :=
    Module.finite_of_finite (decompositionResidueField K A)
  letI : Fintype R := Fintype.ofFinite R
  obtain ⟨τ, hτ⟩ := exists_fixedFieldResidueEquiv K H
  let ρA : Ω ≃ₐ[kA] Ω :=
    residueAlgActionOfEqTop F A
      (concreteAbstractFixedDecompositionGroup_eq_top K H.field) σ
  let σH : H.field.toSubgroup :=
    (concreteSubgroupEquivGaloisGroup K H.field).symm σ
  let ρ := localSeparableResidueAlgAction K σH.1
  have hρ : ρ ∈ R.fixingSubgroup := by
    rw [← concreteAbstractFixedResidueAction_map_eq_fixingSubgroup K H.field]
    exact ⟨σH.1, σH.2, rfl⟩
  let ρR : Ω ≃ₐ[R] Ω :=
    IntermediateField.fixingSubgroupEquiv R ⟨ρ, hρ⟩
  have hbase : ∀ x : kA,
      (RingEquiv.refl Ω) (algebraMap kA Ω x) =
        algebraMap R Ω (τ x) := by
    intro x
    exact hτ x
  let ρconj : Ω ≃ₐ[R] Ω :=
    { ((RingEquiv.refl Ω).symm.trans
        (ρA.toRingEquiv.trans (RingEquiv.refl Ω))) with
      commutes' := fun x => by
        change ρA (algebraMap R Ω x) = algebraMap R Ω x
        have hpre :
            algebraMap R Ω x = algebraMap kA Ω (τ.symm x) := by
          simpa using (hτ (τ.symm x)).symm
        rw [hpre, ρA.commutes] }
  have hconj : ρconj = ρR := by
    apply AlgEquiv.ext
    intro x
    change ρA x = ρ x
    have hsigma :
        concreteSubgroupEquivGaloisGroup K H.field σH = σ :=
      (concreteSubgroupEquivGaloisGroup K H.field).apply_symm_apply σ
    rw [concreteAbstractFixedResidueAction_apply K H.field σH]
    rw [hsigma]
  calc
    residueAbsoluteDegreeIn kA Ω ρA =
        residueAbsoluteDegreeIn R Ω ρR := by
      exact Eq.trans
        (residueAbsoluteDegreeIn_semilinear_conjugation
          kA Ω τ (RingEquiv.refl Ω) hbase ρA).symm
        (congrArg (residueAbsoluteDegreeIn R Ω) hconj)
    _ = (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K)) σH :=
      (fixedField_normalizedDegree_eq_residueAbsoluteDegree K H σH).symm

end NT0347Scratch

#print axioms NT0347Scratch.fixedField_ambientResidueDegree_eq_normalizedDegree

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory RamificationTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped ValuativeRel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

theorem fixedField_intrinsicResidueDegree_eq_normalizedDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F),
      localResidueDegree F σ =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          ((concreteSubgroupEquivGaloisGroup K H.field).symm
            (AlgEquiv.autCongr e σ)) := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e σ
  letI : Fintype (decompositionResidueField F
      (localSeparableValuationSubring K)) :=
    finiteExtensionDecompositionResidueFintype K F F.val e
  calc
    localResidueDegree F σ =
        residueAbsoluteDegreeIn
          (decompositionResidueField F (localSeparableValuationSubring K))
          (selectedResidueField (localSeparableValuationSubring K))
          (residueAlgActionOfEqTop F
            (localSeparableValuationSubring K)
            (localSeparableDecompositionGroup_eq_top_equiv K F F.val e)
            (AlgEquiv.autCongr e σ)) :=
      localResidueDegree_eq_ambient_equiv K F F.val e σ
    _ = _ := by
      exact @fixedField_ambientResidueDegree_eq_normalizedDegree
        K _ _ _ _ H _ _ _ _ _
        (finiteExtensionDecompositionResidueFintype K F F.val e)
        (AlgEquiv.autCongr e σ)

end NT0347Scratch

#print axioms NT0347Scratch.fixedField_intrinsicResidueDegree_eq_normalizedDegree

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory

/-- The concrete absolute base has residue degree one, so its normalized
degree is the intrinsic residue degree. Adapted from the upstream
`intrinsicBase_normalizedDegree_eq_localResidueDegree` proof. -/
theorem concreteBase_normalizedDegree_eq_localResidueDegree
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (τ : (concreteFiniteAbstractBase F).field.toSubgroup) :
    (localResidueDatum F).normalizedDegree
      ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)) τ =
      localResidueDegree F τ.1 := by
  apply Multiplicative.ext
  have h := (localResidueDatum F).residueDegree_nsmul_normalizedDegree
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) τ
  have hbase : concreteFiniteAbstractBase F =
      FiniteAbstractField.base (concreteAbsoluteGalois F) := by
    exact FiniteAbstractField.eq_of_field_eq _ _
      (concreteAbsoluteBase_eq_base F)
  have hone :
      (((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)).residueDegree : ℕ) = 1 := by
    rw [← FiniteAbstractField.residueDegree_coe, hbase,
      FiniteAbstractField.base_residueDegree]
    rfl
  rw [hone] at h
  simpa [localResidueDatum] using h

end NT0347Scratch

#print axioms NT0347Scratch.concreteBase_normalizedDegree_eq_localResidueDegree

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

/-- On a concrete finite fixed field, the local degree datum on its own
absolute Galois group agrees with the ambient normalized degree. This is the
concrete version of upstream `intrinsicBase_normalizedDegree_eq_ambientFixedField`. -/
theorem concreteFixedFieldBase_normalizedDegree_eq_ambient
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) :=
      ⟨inferInstance, inferInstance⟩
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (concreteFiniteAbstractBase F).field.toSubgroup),
      (localResidueDatum F).normalizedDegree
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) τ =
      (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        ((concreteSubgroupEquivGaloisGroup K H.field).symm
          (AlgEquiv.autCongr e τ.1)) := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  letI : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  letI : IsSepClosure F (SeparableClosure K) :=
    ⟨inferInstance, inferInstance⟩
  intro e τ
  rw [concreteBase_normalizedDegree_eq_localResidueDegree F τ]
  exact fixedField_intrinsicResidueDegree_eq_normalizedDegree K H e τ.1

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldBase_normalizedDegree_eq_ambient

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory

/-- The intrinsic absolute Galois group of a fixed field is its ambient
fixing subgroup, via the chosen equivalence of separable closures. -/
noncomputable def concreteFixedFieldAbsoluteEquiv
    (K : Type) [Field K]
    (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (SeparableClosure F ≃ₐ[F] SeparableClosure F) ≃*
        H.toSubgroup := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  exact (AlgEquiv.autCongr e).trans
    (concreteSubgroupEquivGaloisGroup K H).symm

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldAbsoluteEquiv

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory

/- Adapted from Naganori Yamaguchi's
`FixedFieldIntrinsicReciprocity/EmbeddedFrobeniusTransport.lean`. -/
theorem concreteFixedFieldAbsoluteEquiv_continuous
    (K : Type) [Field K]
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      Continuous (concreteFixedFieldAbsoluteEquiv K H e) := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  apply continuous_induced_rng.mpr
  change Continuous fun τ : (SeparableClosure F ≃ₐ[F] SeparableClosure F) =>
    (AlgEquiv.autCongr e τ).restrictScalars K
  exact
    (RamificationTheory.Field.absoluteGaloisGroup.ofIntermediateFieldInExtension_continuous
      F).comp
      (RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
        (RingEquiv.refl F) e.toRingEquiv (by intro x; exact e.commutes x)
        (AlgEquiv.autCongr e).toMonoidHom (by intro g; rfl))

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldAbsoluteEquiv_continuous

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory

/- The reverse map is continuous because the intrinsic absolute Galois group
is compact and the ambient fixed subgroup is Hausdorff. -/
theorem concreteFixedFieldAbsoluteEquiv_symm_continuous
    (K : Type) [Field K]
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      Continuous (concreteFixedFieldAbsoluteEquiv K H e).symm := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  exact (concreteFixedFieldAbsoluteEquiv_continuous K H e).continuous_symm_of_equiv_compact_to_t2

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldAbsoluteEquiv_symm_continuous

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel

/- Adapted from Naganori Yamaguchi's
`FixedFieldIntrinsicReciprocity/BaseComparison/FixedFieldSpecialization.lean`.
The kernel of normalized degree is the field inertia subgroup. -/
theorem concreteFixedField_fieldInertia_mem_iff
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (concreteFiniteAbstractBase F).field.toSubgroup),
      τ ∈ (localResidueDatum F).fieldInertiaWithin
        (concreteFiniteAbstractBase F).field ↔
      concreteFixedFieldAbsoluteEquiv K H.field e τ.1 ∈
        (localResidueDatum K).fieldInertiaWithin H.field := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e τ
  let RF := (concreteFiniteAbstractBase F).toFiniteResidueAbstractField
    (localResidueDatum F)
  let RH := H.toFiniteResidueAbstractField (localResidueDatum K)
  have hdeg : (localResidueDatum F).normalizedDegree RF τ =
      (localResidueDatum K).normalizedDegree RH
        (concreteFixedFieldAbsoluteEquiv K H.field e τ.1) := by
    exact concreteFixedFieldBase_normalizedDegree_eq_ambient K H e τ
  change τ ∈ (localResidueDatum F).fieldInertiaWithin RF.field ↔
    concreteFixedFieldAbsoluteEquiv K H.field e τ.1 ∈
      (localResidueDatum K).fieldInertiaWithin RH.field
  rw [← (localResidueDatum F).normalizedDegree_ker RF,
    ← (localResidueDatum K).normalizedDegree_ker RH]
  change (localResidueDatum F).normalizedDegree RF τ = 1 ↔
    (localResidueDatum K).normalizedDegree RH
      (concreteFixedFieldAbsoluteEquiv K H.field e τ.1) = 1
  rw [hdeg]

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_fieldInertia_mem_iff

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory

/- Adapted from Naganori Yamaguchi's
`FixedFieldIntrinsicReciprocity/BaseComparison/FixedFieldSpecialization.lean`. -/
theorem concreteFixedField_extension_mem_iff
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup) :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F),
      let i : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp E.val
      σ ∈ (AlgHom.fieldRange i).fixingSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e σ).1 ∈ J.toSubgroup := by
  dsimp only
  let F := concreteAbstractFixedField K H
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e σ
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change (∀ y ∈ AlgHom.fieldRange i, σ y = y) ↔
    (concreteFixedFieldAbsoluteEquiv K H e σ).1 ∈ J
  rw [← concreteClosedFixingSubgroup_abstractFixedField K J]
  change (∀ y ∈ AlgHom.fieldRange i, σ y = y) ↔
    (concreteFixedFieldAbsoluteEquiv K H e σ).1 ∈
      (concreteAbstractFixedField K J).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change (∀ y ∈ AlgHom.fieldRange i, σ y = y) ↔
    (∀ y ∈ concreteAbstractFixedField K J,
      (concreteFixedFieldAbsoluteEquiv K H e σ).1.1 y = y)
  constructor
  · intro h y hy
    let z : E := ⟨y, hy⟩
    have hz : σ (i z) = i z := h (i z) ⟨z, rfl⟩
    change e (σ (i z)) = y
    rw [hz]
    exact e.apply_symm_apply y
  · intro h y hy
    rcases hy with ⟨z, rfl⟩
    have hh := h (z : SeparableClosure K) z.2
    change e (σ (e.symm (z : SeparableClosure K))) =
      (z : SeparableClosure K) at hh
    apply e.injective
    change e (σ (e.symm (z : SeparableClosure K))) =
      e (e.symm (z : SeparableClosure K))
    rw [e.apply_symm_apply]
    exact hh

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_extension_mem_iff

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedField_extensionInertia_mem_iff
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (concreteFiniteAbstractBase F).field.toSubgroup),
      let i : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      τ ∈ (localResidueDatum F).extensionInertiaWithin
        (concreteFiniteAbstractBase F).field JF hJF ↔
      concreteFixedFieldAbsoluteEquiv K H.field e τ.1 ∈
        (localResidueDatum K).extensionInertiaWithin H.field J hJH := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e τ
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  change
    (τ ∈ extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF ∧
      τ ∈ (localResidueDatum F).fieldInertiaWithin
        (concreteFiniteAbstractBase F).field) ↔
    (concreteFixedFieldAbsoluteEquiv K H.field e τ.1 ∈
        extensionSubgroup H.field J hJH ∧
      concreteFixedFieldAbsoluteEquiv K H.field e τ.1 ∈
        (localResidueDatum K).fieldInertiaWithin H.field)
  constructor
  · rintro ⟨hext, hinertia⟩
    exact ⟨(concreteFixedField_extension_mem_iff K H.field J hJH e τ.1).1 hext,
      (concreteFixedField_fieldInertia_mem_iff K H e τ).1 hinertia⟩
  · rintro ⟨hext, hinertia⟩
    exact ⟨(concreteFixedField_extension_mem_iff K H.field J hJH e τ.1).2 hext,
      (concreteFixedField_fieldInertia_mem_iff K H e τ).2 hinertia⟩

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_extensionInertia_mem_iff

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedField_extensionInertia_map
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      ((localResidueDatum F).extensionInertiaWithin
        (concreteFiniteAbstractBase F).field JF hJF).map
          ((concreteFixedFieldAbsoluteEquiv K H.field e).toMonoidHom.comp
            (concreteFiniteAbstractBase F).field.subtype) =
      (localResidueDatum K).extensionInertiaWithin H.field J hJH := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  let ψ := concreteFixedFieldAbsoluteEquiv K H.field e
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (concreteFixedField_extensionInertia_mem_iff K H J hJH e τ).1 hτ
  · intro hσ
    let τ : (concreteFiniteAbstractBase F).field.toSubgroup :=
      ⟨ψ.symm σ, by
        change ψ.symm σ ∈ (concreteAbsoluteBase F).toSubgroup
        rw [concreteAbsoluteBase_eq_base]
        trivial⟩
    refine ⟨τ, ?_, ψ.apply_symm_apply σ⟩
    apply (concreteFixedField_extensionInertia_mem_iff K H J hJH e τ).2
    change ψ (ψ.symm σ) ∈ _
    rw [ψ.apply_symm_apply]
    exact hσ

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_extensionInertia_map

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel

/-- The finite abstract base of a concrete field is the full absolute Galois
group, as a multiplicative equivalence. -/
noncomputable def concreteFiniteBaseEquivAbsolute
    (F : Type) [Field F] :
    (concreteFiniteAbstractBase F).field.toSubgroup ≃*
      concreteAbsoluteGalois F := by
  have htop : (concreteFiniteAbstractBase F).field.toSubgroup = ⊤ := by
    change (concreteAbsoluteBase F).toSubgroup = ⊤
    rw [concreteAbsoluteBase_eq_base]
    rfl
  exact (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv

end NT0347Scratch

#print axioms NT0347Scratch.concreteFiniteBaseEquivAbsolute

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel

/-- The base-subgroup presentation of the fixed field's absolute Galois
group and its ambient fixing subgroup are equivalent. -/
noncomputable def concreteFixedFieldBaseEquivAmbient
    (K : Type) [Field K]
    (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (concreteFiniteAbstractBase F).field.toSubgroup ≃* H.toSubgroup := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  exact (concreteFiniteBaseEquivAbsolute F).trans
    (concreteFixedFieldAbsoluteEquiv K H e)

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldBaseEquivAmbient

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedField_extensionInertia_map_baseEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      ((localResidueDatum F).extensionInertiaWithin
        (concreteFiniteAbstractBase F).field JF hJF).map
          (concreteFixedFieldBaseEquivAmbient K H.field e).toMonoidHom =
      (localResidueDatum K).extensionInertiaWithin H.field J hJH := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  convert concreteFixedField_extensionInertia_map K H J hJH e using 1

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_extensionInertia_map_baseEquiv

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

/-- Normality of the embedded relative-field fixing subgroup follows from
normality of its ambient upper fixing subgroup. -/
theorem concreteFixedField_extension_normal
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    [hJnormal : (extensionSubgroup H J hJH).Normal] :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
    let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
    (AlgHom.fieldRange i).fixingSubgroup.Normal := by
  dsimp only
  let F := concreteAbstractFixedField K H
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let φ := concreteFixedFieldAbsoluteEquiv K H e
  let q := (QuotientGroup.mk' (extensionSubgroup H J hJH)).comp
    φ.toMonoidHom
  have hker : q.ker = (AlgHom.fieldRange i).fixingSubgroup := by
    ext σ
    change QuotientGroup.mk (φ σ) = 1 ↔
      σ ∈ (AlgHom.fieldRange i).fixingSubgroup
    rw [QuotientGroup.eq_one_iff]
    exact (concreteFixedField_extension_mem_iff K H J hJH e σ).symm
  rw [← hker]
  infer_instance

/-- Transport the extension-inertia quotient of the intrinsic fixed field
to the corresponding ambient quotient. -/
noncomputable def concreteFixedFieldInertiaQuotientEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (concreteFiniteAbstractBase F).field JF hJF) ≃*
      (H.field.toSubgroup ⧸
        (localResidueDatum K).extensionInertiaWithin H.field J hJH) := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
  exact QuotientGroup.congr _ _
    (concreteFixedFieldBaseEquivAmbient K H.field e)
    (concreteFixedField_extensionInertia_map_baseEquiv K H J hJH e)

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldInertiaQuotientEquiv

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedFieldInertiaQuotientEquiv_mk
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K),
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ τ : (concreteFiniteAbstractBase F).field.toSubgroup,
        concreteFixedFieldInertiaQuotientEquiv K H J hJH e
            (QuotientGroup.mk τ) =
          QuotientGroup.mk (concreteFixedFieldBaseEquivAmbient K H.field e τ) := by
  dsimp only
  intro e τ
  rfl

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldInertiaQuotientEquiv_mk

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

/-- Normalized degree is preserved on extension-inertia quotient classes. -/
theorem concreteFixedFieldInertiaQuotientEquiv_normalizedDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ q : ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (concreteFiniteAbstractBase F).field JF hJF),
        (localResidueDatum K).extensionNormalizedDegree
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldInertiaQuotientEquiv K H J hJH e q) =
          (localResidueDatum F).extensionNormalizedDegree
            ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
              (localResidueDatum F)) JF hJF q := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro q
  refine Quotient.inductionOn' q ?_
  intro τ
  rw [concreteFixedFieldInertiaQuotientEquiv_mk]
  change (localResidueDatum K).normalizedDegree
      (H.toFiniteResidueAbstractField (localResidueDatum K))
        (concreteFixedFieldBaseEquivAmbient K H.field e τ) =
    (localResidueDatum F).normalizedDegree
      ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)) τ
  exact (concreteFixedFieldBase_normalizedDegree_eq_ambient K H e τ).symm

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldInertiaQuotientEquiv_normalizedDegree

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology LocalFieldTheory
open scoped ValuativeRel

/-- A genuine valuation-one unit of a concrete fixed field is a prime
element for the ambient local valuation datum. -/
theorem concreteFixedField_valuationOne_isPrimeElement
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))]
    [IsIntegralClosure 𝒪[concreteAbstractFixedField K H.field] 𝒪[K]
      (concreteAbstractFixedField K H.field)]
    (p : (concreteAbstractFixedField K H.field)ˣ)
    (hp : concreteValuationMap (concreteAbstractFixedField K H.field)
      (Additive.ofMul p) = 1) :
    (concreteLocalHenselianValuation K).IsPrimeElement H
      (concreteAbstractFixedUnits K H.field (Additive.ofMul p)) := by
  change (concreteLocalHenselianValuation K).valuationAt H
      (concreteAbstractFixedUnits K H.field (Additive.ofMul p)) =
    (concreteLocalHenselianValuation K).oneValue
  apply Subtype.ext
  change (((concreteLocalHenselianValuation K).valuationAt H
      (concreteAbstractFixedUnits K H.field (Additive.ofMul p)) :
      (concreteLocalHenselianValuation K).valueGroup) : ZHat) = 1
  rw [fixedField_valuationAt_eq_normalizedValuation K H p, hp]
  simp

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_valuationOne_isPrimeElement

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

/-- A positive Frobenius degree class remains a positive Frobenius degree
class after the concrete fixed-field quotient transport. -/
theorem concreteFixedFieldInertiaQuotientEquiv_frobeniusProperty
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        ∃ n : ℕ, 0 < n ∧
          (localResidueDatum K).extensionNormalizedDegree
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldInertiaQuotientEquiv K H J hJH e σ.1) =
              (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
  dsimp only
  intro e σ
  obtain ⟨n, hn, hdeg⟩ := σ.2
  refine ⟨n, hn, ?_⟩
  rw [concreteFixedFieldInertiaQuotientEquiv_normalizedDegree]
  exact hdeg

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldInertiaQuotientEquiv_frobeniusProperty

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory
open scoped ValuativeRel

/-- A finite concrete fixed field supplies a prime element represented by
an actual nonzero field element. -/
theorem concreteFixedField_exists_representedPrimeElement
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))]
    [IsIntegralClosure 𝒪[concreteAbstractFixedField K H.field] 𝒪[K]
      (concreteAbstractFixedField K H.field)] :
    ∃ p : (concreteAbstractFixedField K H.field)ˣ,
      (concreteLocalHenselianValuation K).IsPrimeElement H
        (concreteAbstractFixedUnits K H.field (Additive.ofMul p)) := by
  obtain ⟨p, hp⟩ :=
    concreteValuationMap_surjective (K := concreteAbstractFixedField K H.field) 1
  refine ⟨Additive.toMul p, ?_⟩
  apply concreteFixedField_valuationOne_isPrimeElement K H
  simpa using hp

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_exists_representedPrimeElement

/-! ===== inlined from `NT0347FinalFixedField.lean` ===== -/


set_option autoImplicit false

namespace NT0347Scratch

open LeanNTBench.LocalField
open ClassFormation

/-- (G1) The concrete fixed field of the fixing subgroup of an actual
intermediate field is the field itself. -/
theorem concreteAbstractFixedField_fixingSubgroup
    (K : Type) [Field K]
    (L : IntermediateField K (SeparableClosure K)) :
    concreteAbstractFixedField K (concreteClosedFixingSubgroup K L) = L := by
  show IntermediateField.fixedField L.fixingSubgroup = L
  exact InfiniteGalois.fixedField_fixingSubgroup L

/-- The closed fixing subgroup is antitone in the field. -/
theorem concreteClosedFixingSubgroup_le_of_le
    (K : Type) [Field K]
    {L M : IntermediateField K (SeparableClosure K)} (h : L ≤ M) :
    (concreteClosedFixingSubgroup K M).toSubgroup ≤
      (concreteClosedFixingSubgroup K L).toSubgroup :=
  IntermediateField.fixingSubgroup_le h

/-- The lower character field is contained in the character field of the
restricted character, viewed over the ground field. -/
theorem cyclicCharacterFieldOver_le_restrictScalars
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n) :
    cyclicCharacterFieldOver K Ω n χ ≤
      (cyclicCharacterFieldOver L Ω n
        (cyclicCharacterRestriction K Ω L n χ)).restrictScalars K := by
  intro x hx
  have hxK : x ∈ IntermediateField.fixedField χ.toMonoidHom.ker := hx
  rw [IntermediateField.mem_fixedField_iff] at hxK
  show x ∈ IntermediateField.fixedField
    (cyclicCharacterRestriction K Ω L n χ).toMonoidHom.ker
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hker : galInclusion K L Ω σ ∈ χ.toMonoidHom.ker := by
    rw [MonoidHom.mem_ker] at hσ ⊢
    exact hσ
  exact hxK _ hker

/-- The base field lies inside the character field of the restricted
character. -/
theorem le_restrictScalars_cyclicCharacterFieldOver
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n) :
    L ≤ (cyclicCharacterFieldOver L Ω n
      (cyclicCharacterRestriction K Ω L n χ)).restrictScalars K := by
  intro x hx
  have hmem : algebraMap L Ω ⟨x, hx⟩ ∈
      cyclicCharacterFieldOver L Ω n (cyclicCharacterRestriction K Ω L n χ) :=
    IntermediateField.algebraMap_mem _ _
  simpa using hmem

/-- Points of the lower character field embed in the restricted character
field. -/
theorem mem_cyclicCharacterFieldOver_restriction_of_mem
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (n : ℕ) (χ : H1CyclicCharactersOver K Ω n)
    (x : cyclicCharacterFieldOver K Ω n χ) :
    (x : Ω) ∈ cyclicCharacterFieldOver L Ω n
      (cyclicCharacterRestriction K Ω L n χ) :=
  cyclicCharacterFieldOver_le_restrictScalars K Ω L n χ x.2

end NT0347Scratch

#print axioms NT0347Scratch.concreteAbstractFixedField_fixingSubgroup
#print axioms NT0347Scratch.concreteClosedFixingSubgroup_le_of_le
#print axioms NT0347Scratch.cyclicCharacterFieldOver_le_restrictScalars
#print axioms NT0347Scratch.le_restrictScalars_cyclicCharacterFieldOver
#print axioms NT0347Scratch.mem_cyclicCharacterFieldOver_restriction_of_mem

/-! ===== inlined from `NT0347FinalCharacterCompat.lean` ===== -/


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

/-- Reduction of the NT-0347 pairing identity to the pointwise Artin
norm-restriction identity on the two character fields.  All character-side
compatibility (restriction of characters, lifts to the absolute Galois group)
is discharged here. -/
theorem exercise_1_3_of_pointwise_artin
    (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
    (n : ℕ) (hn : 1 ≤ n) (χ : H1CyclicCharacters K n)
    [FiniteDimensional K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)]
    [IsGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)]
    [IsMulCommutative
      (↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K]
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ))]
    [FiniteDimensional ↥L
      ↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ))]
    [IsGalois ↥L
      ↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ))]
    [IsMulCommutative
      (↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) ≃ₐ[↥L]
        ↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) L n χ)))]
    (hArtin : ∀ a : Lˣ,
      ∀ x : cyclicCharacterFieldOver K (SeparableClosure K) n χ,
      ((concreteLocalAbelianArtinHom K
          (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
          ((IsSepClosure.equiv K (SeparableClosure K)
              (SeparableClosure K)).toAlgHom.comp
            (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)
          (unitsNorm K L a)) x : SeparableClosure K) =
      ((concreteLocalAbelianArtinHom L
          (cyclicCharacterFieldOver L (SeparableClosure K) n
            (cyclicCharacterRestriction K (SeparableClosure K) L n χ))
          ((IsSepClosure.equiv L (SeparableClosure K)
              (SeparableClosure L)).toAlgHom.comp
            (cyclicCharacterFieldOver L (SeparableClosure K) n
              (cyclicCharacterRestriction K (SeparableClosure K) L n χ)).val)
          a) ⟨(x : SeparableClosure K),
            mem_cyclicCharacterFieldOver_restriction_of_mem K
              (SeparableClosure K) L n χ x⟩ :
        SeparableClosure K)) :
    ∀ b : H1Kummer L n,
      absoluteLocalTatePairing K n χ (kummerNorm K L n b) =
        absoluteLocalTatePairingOver L (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) L n χ) b := by
  haveI : Normal K (SeparableClosure K) := IsGalois.to_normal
  haveI : Normal ↥L (SeparableClosure K) := IsGalois.to_normal
  haveI : Normal ↥L ↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) :=
    IsGalois.to_normal
  haveI : Normal K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) :=
    IsGalois.to_normal
  haveI : IsScalarTower ↥L
      ↥(cyclicCharacterFieldOver ↥L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ))
      (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => rfl)
  apply absolutePairing_norm_restriction_of_units K L n χ
  intro a
  calc absoluteLocalTatePairing K n χ (QuotientGroup.mk (unitsNorm K L a))
      = cyclicCharacterFiniteOver K (SeparableClosure K) n χ
          (concreteLocalAbelianArtinHom K
            (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
            ((IsSepClosure.equiv K (SeparableClosure K)
                (SeparableClosure K)).toAlgHom.comp
              (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)
            (unitsNorm K L a)) :=
        absoluteLocalTatePairingOver_mk K (SeparableClosure K) n χ
          (unitsNorm K L a)
    _ = cyclicCharacterFiniteOver L (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) L n χ)
          (concreteLocalAbelianArtinHom L
            (cyclicCharacterFieldOver L (SeparableClosure K) n
              (cyclicCharacterRestriction K (SeparableClosure K) L n χ))
            ((IsSepClosure.equiv L (SeparableClosure K)
                (SeparableClosure L)).toAlgHom.comp
              (cyclicCharacterFieldOver L (SeparableClosure K) n
                (cyclicCharacterRestriction K (SeparableClosure K) L n χ)).val)
            a) := by
        obtain ⟨σ₁, hσ₁⟩ := AlgEquiv.restrictNormalHom_surjective
          (E := SeparableClosure K)
          (concreteLocalAbelianArtinHom K
            (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
            ((IsSepClosure.equiv K (SeparableClosure K)
                (SeparableClosure K)).toAlgHom.comp
              (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)
            (unitsNorm K L a))
        obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective
          (E := SeparableClosure K)
          (concreteLocalAbelianArtinHom L
            (cyclicCharacterFieldOver L (SeparableClosure K) n
              (cyclicCharacterRestriction K (SeparableClosure K) L n χ))
            ((IsSepClosure.equiv L (SeparableClosure K)
                (SeparableClosure L)).toAlgHom.comp
              (cyclicCharacterFieldOver L (SeparableClosure K) n
                (cyclicCharacterRestriction K (SeparableClosure K) L n χ)).val)
            a)
        rw [← hσ₁, ← hσ₀,
          cyclicCharacterFiniteOver_restrictNormalHom K
            (SeparableClosure K) n χ σ₁,
          cyclicCharacterFiniteOver_restrictNormalHom L
            (SeparableClosure K) n _ σ₀]
        have hres : (cyclicCharacterRestriction K (SeparableClosure K) L n χ)
              σ₀ = χ (galInclusion K L (SeparableClosure K) σ₀) := rfl
        have hG :
            AlgEquiv.restrictNormalHom
              (cyclicCharacterFieldOver K (SeparableClosure K) n χ) σ₁ =
            AlgEquiv.restrictNormalHom
              (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
              (galInclusion K L (SeparableClosure K) σ₀) := by
          rw [hσ₁]
          apply AlgEquiv.ext
          intro x
          apply Subtype.ext
          rw [AlgEquiv.restrictNormalHom_apply]
          show ((concreteLocalAbelianArtinHom K
                  (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
                  ((IsSepClosure.equiv K (SeparableClosure K)
                      (SeparableClosure K)).toAlgHom.comp
                    (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)
                  (unitsNorm K L a)) x : SeparableClosure K) =
                σ₀ (x : SeparableClosure K)
          have hz := AlgEquiv.restrictNormalHom_apply
            (cyclicCharacterFieldOver L (SeparableClosure K) n
              (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) σ₀
            ⟨(x : SeparableClosure K),
              mem_cyclicCharacterFieldOver_restriction_of_mem K
                (SeparableClosure K) L n χ x⟩
          rw [hσ₀] at hz
          rw [← hz]
          exact hArtin a x
        rw [hres,
          ← cyclicCharacterFiniteOver_restrictNormalHom K
            (SeparableClosure K) n χ σ₁,
          ← cyclicCharacterFiniteOver_restrictNormalHom K
            (SeparableClosure K) n χ
            (galInclusion K L (SeparableClosure K) σ₀),
          hG]
    _ = absoluteLocalTatePairingOver L (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) L n χ)
          (QuotientGroup.mk a) :=
        (absoluteLocalTatePairingOver_mk L (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) L n χ) a).symm

end

end NT0347Scratch

#print axioms NT0347Scratch.exercise_1_3_of_pointwise_artin

/-! ===== inlined from `NT0347FinalBridge.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

/-- Transport of the valuative relation along an equality of intermediate
fields.  The transported instance is definitionally the original one when
the equality is reflexivity. -/
def valuativeRelOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] : ValuativeRel F :=
  h.symm ▸ instV

/-- Transport of the topology along an equality of intermediate fields. -/
def topologicalSpaceOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instT : TopologicalSpace M] : TopologicalSpace F :=
  h.symm ▸ instT

/-- Transport of the local-field structure along an equality of
intermediate fields. -/
def isNonarchimedeanLocalFieldOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] [instT : TopologicalSpace M]
    [instLF : IsNonarchimedeanLocalField M] :
    letI : ValuativeRel F := valuativeRelOfEq h
    letI : TopologicalSpace F := topologicalSpaceOfEq h
    IsNonarchimedeanLocalField F := by
  cases h
  exact instLF

/-- Transport of finite dimensionality along an equality of intermediate
fields. -/
def finiteDimensionalOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [FiniteDimensional K M] : FiniteDimensional K F := by
  cases h
  infer_instance

/-- Transport of separability along an equality of intermediate fields. -/
theorem isSeparableOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [Algebra.IsSeparable K M] : Algebra.IsSeparable K F := by
  cases h
  infer_instance

/-- Pointwise comparison of the valuative relations along an equality of
intermediate fields. -/
theorem vle_ofEq_iff {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] (x y : F) :
    letI : ValuativeRel F := valuativeRelOfEq h
    (x ≤ᵥ y) ↔
      (⟨(x : SeparableClosure K), h ▸ (x : F).2⟩ : M) ≤ᵥ
        (⟨(y : SeparableClosure K), h ▸ (y : F).2⟩ : M) := by
  cases h
  exact Iff.rfl

/-- The value-group comparison along an equality of intermediate fields. -/
theorem valuation_le_ofEq_iff {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] [instVF : ValuativeRel F]
    (hinst : instVF = valuativeRelOfEq h) (x y : F) :
    (ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y) ↔
      (ValuativeRel.valuation M
          (⟨(x : SeparableClosure K), h ▸ (x : F).2⟩ : M)) ≤
        ValuativeRel.valuation M
          (⟨(y : SeparableClosure K), h ▸ (y : F).2⟩ : M) := by
  have hvle : ∀ u v : F,
      (@ValuativeRel.vle _ _ instVF u v) ↔
        letI : ValuativeRel F := valuativeRelOfEq h
        (u ≤ᵥ v) := fun u v => by rw [hinst]
  rw [← Valuation.vle_iff_le (ValuativeRel.valuation F),
    ← Valuation.vle_iff_le (ValuativeRel.valuation M)]
  rw [hvle, vle_ofEq_iff h]

/-- Transport of the valuation-extension hypothesis along an equality of
intermediate fields, with the target `ValuativeRel` kept abstract and
witnessed to be the transport. -/
theorem hasExtensionOfEq {K : Type} [Field K]
    [instVK : ValuativeRel K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] [instVF : ValuativeRel F]
    (hinst : instVF = valuativeRelOfEq h)
    [instHE : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation M)] :
    (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation F) := by
  obtain ⟨hcmp⟩ := instHE
  refine ⟨fun x0 x1 => ?_⟩
  have hkey := valuation_le_ofEq_iff h hinst
    (algebraMap K F x0) (algebraMap K F x1)
  refine (hcmp x0 x1).trans ?_
  have hmap : ∀ (S : IntermediateField K (SeparableClosure K)) (t : K),
      ((algebraMap K ↥S t : ↥S) : SeparableClosure K) =
        algebraMap K (SeparableClosure K) t := by
    intro S t
    exact IntermediateField.coe_algebraMap_apply S t
  have hpt0 : (⟨((algebraMap K F x0 : ↥F) : SeparableClosure K),
        h ▸ ((algebraMap K F x0 : ↥F)).2⟩ : ↥M) = algebraMap K M x0 := by
    apply Subtype.ext
    show ((algebraMap K F x0 : ↥F) : SeparableClosure K) =
      ((algebraMap K M x0 : ↥M) : SeparableClosure K)
    rw [hmap F x0, hmap M x0]
  have hpt1 : (⟨((algebraMap K F x1 : ↥F) : SeparableClosure K),
        h ▸ ((algebraMap K F x1 : ↥F)).2⟩ : ↥M) = algebraMap K M x1 := by
    apply Subtype.ext
    show ((algebraMap K F x1 : ↥F) : SeparableClosure K) =
      ((algebraMap K M x1 : ↥M) : SeparableClosure K)
    rw [hmap F x1, hmap M x1]
  rw [hpt0, hpt1] at hkey
  exact hkey.symm

/-- The transported value group carries its ordered-group structure,
computed tactic-side to avoid the statement-position synthesis loop. -/
noncomputable def valueGroupWithZero_instOfEq {K : Type} [Field K]
    {F M : IntermediateField K (SeparableClosure K)} (h : F = M)
    [instV : ValuativeRel M] :
    letI : ValuativeRel F := valuativeRelOfEq h
    LinearOrderedCommGroupWithZero (ValuativeRel.ValueGroupWithZero ↥F) := by
  letI : ValuativeRel F := valuativeRelOfEq h
  exact inferInstance

/-- Pointwise values of the local Artin map at a common embedded point are
equal across an equality of intermediate base fields, when the local field
structure is transported along the equality. -/
theorem artin_pointwise_congr_of_eq
    (K : Type) [Field K]
    (F M : IntermediateField K (SeparableClosure K)) (hFM : F = M)
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    (W_F : IntermediateField F (SeparableClosure K))
    (W_M : IntermediateField M (SeparableClosure K))
    (hW : W_F.restrictScalars K = W_M.restrictScalars K)
    [FiniteDimensional F W_F] [IsGalois F W_F]
    [IsMulCommutative (W_F ≃ₐ[F] W_F)]
    [FiniteDimensional M W_M] [IsGalois M W_M]
    [IsMulCommutative (W_M ≃ₐ[M] W_M)]
    (i : W_F →ₐ[F] SeparableClosure F)
    (j : W_M →ₐ[M] SeparableClosure M)
    (a_F : Fˣ) (a_M : Mˣ)
    (ha : ((a_F : F) : SeparableClosure K) = ((a_M : M) : SeparableClosure K))
    (y : SeparableClosure K) (hyF : y ∈ W_F) (hyM : y ∈ W_M) :
    letI : ValuativeRel F := valuativeRelOfEq hFM
    letI : TopologicalSpace F := topologicalSpaceOfEq hFM
    letI : IsNonarchimedeanLocalField F := isNonarchimedeanLocalFieldOfEq hFM
    (W_F.val (concreteLocalAbelianArtinHom F W_F i a_F ⟨y, hyF⟩) :
      SeparableClosure K) =
    W_M.val (concreteLocalAbelianArtinHom M W_M j a_M ⟨y, hyM⟩) := by
  subst hFM
  obtain rfl : W_F = W_M := by
    rw [IntermediateField.ext_iff] at hW ⊢
    intro x
    exact hW x
  obtain rfl : a_F = a_M := by
    apply Units.ext
    apply Subtype.ext
    exact ha
  have h := concreteLocalAbelianArtinHom_embedding_independent F W_F i j
  exact congrArg (fun g : W_F ≃ₐ[F] W_F =>
    (W_F.val (g ⟨y, hyF⟩) : SeparableClosure K))
    (congrArg (fun f : Fˣ →* (W_F ≃ₐ[F] W_F) => f a_F) h)

end

end NT0347Scratch

#print axioms NT0347Scratch.artin_pointwise_congr_of_eq
#print axioms NT0347Scratch.hasExtensionOfEq
#print axioms NT0347Scratch.valuation_le_ofEq_iff

/-! ===== inlined from `nt0347_frobenius_prime_norm.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology LocalFieldTheory
open scoped ValuativeRel

/-- The finite norm-residue symbol sends the field norm of a prime in the
chosen Frobenius fixed field to the selected quotient Galois class. -/
theorem concrete_selectedFrobenius_primeNorm
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : FiniteGaloisSubextension (concreteFiniteAbstractBase K).field)
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below)]
    (q : E.extensionQuotient)
    (σ : (localResidueDatum K).FrobeniusElements
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below)
    (hσ : (localResidueDatum K).frobeniusRestriction
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below σ = q)
    (p : (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))ˣ)
    (hp :
      let Sigma : FiniteAbstractField (concreteAbsoluteGalois K) :=
        ⟨(localResidueDatum K).frobeniusFixedField
          ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
            (localResidueDatum K)) E.field E.below σ,
          (localResidueDatum K).frobeniusFixedField_absoluteFinite
            (concreteFiniteAbstractBase K) E.field E.below σ⟩
      (concreteLocalHenselianValuation K).IsPrimeElement Sigma
        (concreteAbstractFixedUnits K Sigma.field (Additive.ofMul p))) :
    let S := (localResidueDatum K).frobeniusFixedField
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below σ
    letI : FiniteDimensional K (concreteAbstractFixedField K S) :=
      concreteAbstractFixedField_finiteDimensional K S
        ((localResidueDatum K).frobeniusFixedField_absoluteFinite
          (concreteFiniteAbstractBase K) E.field E.below σ)
    letI : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field S
        ((localResidueDatum K).frobeniusFixedField_le
          ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
            (localResidueDatum K)) E.field E.below σ)) :=
      (localResidueDatum K).frobeniusFixedField_finite
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ
    (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      (concreteFiniteAbstractBase K) E
      (finiteNormClass (concreteAbsoluteUnits K)
        (concreteFiniteAbstractBase K).field E.field E.below
        (concreteBaseUnitsEquivFixed K
          (Additive.ofMul (normUnits K (concreteAbstractFixedField K S) p)))) =
      Additive.ofMul (Abelianization.of q) := by
  dsimp only
  let D := localResidueDatum K
  let A := concreteAbsoluteUnits K
  let v := concreteLocalHenselianValuation K
  let B := concreteFiniteAbstractBase K
  let S := D.frobeniusFixedField (B.toFiniteResidueAbstractField D)
    E.field E.below σ
  let hSB := D.frobeniusFixedField_le (B.toFiniteResidueAbstractField D)
    E.field E.below σ
  letI : FiniteDimensional K (concreteAbstractFixedField K S) :=
    concreteAbstractFixedField_finiteDimensional K S
      (D.frobeniusFixedField_absoluteFinite B E.field E.below σ)
  letI : Finite (B.field.toSubgroup ⧸ extensionSubgroup B.field S hSB) :=
    D.frobeniusFixedField_finite (B.toFiniteResidueAbstractField D)
      E.field E.below σ
  letI : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) S
        (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite B E.field E.below σ
  letI : Finite (B.field.toSubgroup ⧸
      extensionSubgroup B.field E.field E.below) := E.finite
  have hprime := D.finiteReciprocityHom_apply_eq_primeNormClass
    A v (v.classFieldAxiom_implies_unramifiedUnitCohomology
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K))
    B E.field E.below (Additive.ofMul q) σ hσ
    (concreteAbstractFixedUnits K S (Additive.ofMul p)) hp
  have hnorm :
      relativeNorm A B.field S hSB
        (concreteAbstractFixedUnits K S (Additive.ofMul p)) =
      concreteBaseUnitsEquivFixed K
        (Additive.ofMul (normUnits K (concreteAbstractFixedField K S) p)) := by
    have h := congrArg Subtype.val (concreteNormToBase_eq K S p)
    apply Subtype.ext
    have hbase : B.field = baseField (concreteAbsoluteGalois K) :=
      concreteAbsoluteBase_eq_base K
    have htransport :=
      relativeNorm_coe_eq_of_closedSubgroup_eq A
        B.field (baseField (concreteAbsoluteGalois K))
        S S hSB (le_baseField S) hbase rfl
        (concreteAbstractFixedUnits K S (Additive.ofMul p))
        (concreteAbstractFixedUnits K S (Additive.ofMul p)) rfl
    calc
      ((relativeNorm A B.field S hSB
        (concreteAbstractFixedUnits K S (Additive.ofMul p))).1 :
          Additive (SeparableClosure K)ˣ) =
          ((normToBase A S
            (concreteAbstractFixedUnits K S (Additive.ofMul p))).1 :
              Additive (SeparableClosure K)ˣ) := htransport
      _ = (concreteBaseUnitsEquivFixed K
          (Additive.ofMul (normUnits K (concreteAbstractFixedField K S) p))).1 := by
        simpa only [concreteBaseUnitsEquiv, AddEquiv.trans_apply,
          AddEquiv.addSubgroupCongr_apply, normUnits] using h
  change
    D.finiteReciprocityHom A v
      (v.classFieldAxiom_implies_unramifiedUnitCohomology
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K))
      B E.field E.below (Additive.ofMul q) =
    finiteNormClass A B.field E.field E.below
      (relativeNorm A B.field S hSB
        (concreteAbstractFixedUnits K S (Additive.ofMul p))) at hprime
  rw [hnorm] at hprime
  rw [← hprime]
  exact D.normResidueSymbol_finiteReciprocityHom A v
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K) B E q

end NT0347Scratch

#print axioms NT0347Scratch.concrete_selectedFrobenius_primeNorm

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology LocalFieldTheory
open scoped ValuativeRel

/-- Every finite quotient element has a concrete Frobenius fixed-field
uniformizer whose field norm has exactly that Artin class. -/
theorem concrete_exists_selectedFrobenius_primeNorm
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : FiniteGaloisSubextension (concreteFiniteAbstractBase K).field)
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below)]
    (q : E.extensionQuotient) :
    ∃ a : Kˣ,
      (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        (concreteFiniteAbstractBase K) E
        (finiteNormClass (concreteAbsoluteUnits K)
          (concreteFiniteAbstractBase K).field E.field E.below
          (concreteBaseUnitsEquivFixed K (Additive.ofMul a))) =
        Additive.ofMul (Abelianization.of q) := by
  let D := localResidueDatum K
  let B := concreteFiniteAbstractBase K
  obtain ⟨σ, hσ⟩ :=
    D.frobeniusRestriction_surjective
      (B.toFiniteResidueAbstractField D) E.field E.below q
  let S := D.frobeniusFixedField
    (B.toFiniteResidueAbstractField D) E.field E.below σ
  let Sigma : FiniteAbstractField (concreteAbsoluteGalois K) :=
    ⟨S, D.frobeniusFixedField_absoluteFinite B E.field E.below σ⟩
  letI : FiniteDimensional K (concreteAbstractFixedField K S) :=
    concreteAbstractFixedField_finiteDimensional K S Sigma.finite
  let v := concreteLocalHenselianValuation K
  let π := v.chosenPrimeElement Sigma
  let p : (concreteAbstractFixedField K S)ˣ :=
    Additive.toMul ((concreteAbstractFixedUnits K S).symm π)
  have hp : v.IsPrimeElement Sigma
      (concreteAbstractFixedUnits K S (Additive.ofMul p)) := by
    have hπ : concreteAbstractFixedUnits K S (Additive.ofMul p) = π := by
      dsimp [p]
      exact (concreteAbstractFixedUnits K S).apply_symm_apply π
    rw [hπ]
    exact v.chosenPrimeElement_isPrime Sigma
  refine ⟨normUnits K (concreteAbstractFixedField K S) p, ?_⟩
  exact concrete_selectedFrobenius_primeNorm K E q σ hσ p hp

end NT0347Scratch

#print axioms NT0347Scratch.concrete_exists_selectedFrobenius_primeNorm

/-! ===== inlined from `nt0347_local_integral_closure.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open LocalFieldTheory
open scoped ValuativeRel

theorem localField_isIntegralClosure
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L := by
  let B := localCompleteDVF K
  let T := localCompleteDVF L
  letI : B.valuation.HasExtension T.valuation := by
    change (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)
    infer_instance
  letI : IsScalarTower B.valuationSubring T.valuationSubring L := by
    apply ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
  change IsIntegralClosure T.valuationSubring B.valuationSubring L
  exact ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable B T
end NT0347Scratch
#print axioms NT0347Scratch.localField_isIntegralClosure

/-! ===== inlined from `nt0347_selected_intrinsic_eval.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology
open scoped ValuativeRel

/-- A valuation-one unit in a selected Frobenius fixed field evaluates to
the corresponding finite local Artin class. -/
theorem concrete_selectedFrobenius_primeNorm_of_valuationOne
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : FiniteGaloisSubextension (concreteFiniteAbstractBase K).field)
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field E.field E.below)]
    (q : E.extensionQuotient)
    (σ : (localResidueDatum K).FrobeniusElements
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below)
    (hσ : (localResidueDatum K).frobeniusRestriction
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below σ = q)
    (p : (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))ˣ)
    [FiniteDimensional K (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))]
    [ValuativeRel (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))]
    [TopologicalSpace (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K
        ((localResidueDatum K).frobeniusFixedField
          ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
            (localResidueDatum K)) E.field E.below σ)))]
    (hp : concreteValuationMap (concreteAbstractFixedField K
      ((localResidueDatum K).frobeniusFixedField
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ))
      (Additive.ofMul p) = 1) :
    let S := (localResidueDatum K).frobeniusFixedField
      ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
        (localResidueDatum K)) E.field E.below σ
    letI : FiniteDimensional K (concreteAbstractFixedField K S) :=
      concreteAbstractFixedField_finiteDimensional K S
        ((localResidueDatum K).frobeniusFixedField_absoluteFinite
          (concreteFiniteAbstractBase K) E.field E.below σ)
    letI : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field S
        ((localResidueDatum K).frobeniusFixedField_le
          ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
            (localResidueDatum K)) E.field E.below σ)) :=
      (localResidueDatum K).frobeniusFixedField_finite
        ((concreteFiniteAbstractBase K).toFiniteResidueAbstractField
          (localResidueDatum K)) E.field E.below σ
    (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      (concreteFiniteAbstractBase K) E
      (finiteNormClass (concreteAbsoluteUnits K)
        (concreteFiniteAbstractBase K).field E.field E.below
        (concreteBaseUnitsEquivFixed K
          (Additive.ofMul (normUnits K (concreteAbstractFixedField K S) p)))) =
      Additive.ofMul (Abelianization.of q) := by
  dsimp only
  let D := localResidueDatum K
  let B := concreteFiniteAbstractBase K
  let S := D.frobeniusFixedField (B.toFiniteResidueAbstractField D)
    E.field E.below σ
  let Sigma : FiniteAbstractField (concreteAbsoluteGalois K) :=
    ⟨S, D.frobeniusFixedField_absoluteFinite B E.field E.below σ⟩
  let LF := concreteAbstractFixedField K S
  let iLF : LF →ₐ[K] SeparableClosure K := LF.val.restrictScalars K
  letI : IsScalarTower K LF (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (iLF.commutes x).symm)
  letI : Algebra.IsSeparable K LF :=
    Algebra.isSeparable_tower_bot_of_isSeparable K LF (SeparableClosure K)
  letI : IsIntegralClosure 𝒪[LF] 𝒪[K] LF :=
    localField_isIntegralClosure K LF
  have hprime : (concreteLocalHenselianValuation K).IsPrimeElement Sigma
      (concreteAbstractFixedUnits K S (Additive.ofMul p)) :=
    concreteFixedField_valuationOne_isPrimeElement K Sigma p hp
  exact concrete_selectedFrobenius_primeNorm K E q σ hσ p hprime

end NT0347Scratch

#print axioms NT0347Scratch.concrete_selectedFrobenius_primeNorm_of_valuationOne

/-! ===== inlined from `nt0347_simultaneous_prime.lean` ===== -/

set_option autoImplicit false
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory
open scoped ValuativeRel
/- Adapted from Naganori Yamaguchi, AmbientPrimeNormTransport.lean. -/
theorem exists_valuationOne_unit_of_ringEquiv
    (L M : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    (phi : L ≃+* M)
    (hmem : ∀ x : L,
      x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        phi x ∈ (ValuativeRel.valuation M).valuationSubring) :
    ∃ p : Lˣ,
      concreteValuationMap L
          (Additive.ofMul p) = 1 ∧
        concreteValuationMap M
          (Additive.ofMul
            (Units.mapEquiv phi.toMulEquiv p)) = 1 := by
  let r : 𝒪[L] ≃+* 𝒪[M] := {
    toFun := fun x =>
      ⟨phi (x : L), (hmem (x : L)).1 x.property⟩
    invFun := fun y =>
      ⟨phi.symm (y : M), (hmem (phi.symm (y : M))).2 (by
        rw [phi.apply_symm_apply]
        exact y.property)⟩
    left_inv := fun x => by
      ext
      simp
    right_inv := fun y => by
      ext
      simp
    map_mul' := fun x y => by
      ext
      simp
    map_add' := fun x y => by
      ext
      simp }
  let piOL : 𝒪[L] :=
    chosenIntegerRingUniformizer L
  have hpiOL : Irreducible piOL :=
    chosenIntegerRingUniformizer_irreducible L
  let piOM : 𝒪[M] := r piOL
  have hpiOM : Irreducible piOM :=
    (MulEquiv.irreducible_iff r.toMulEquiv).2 hpiOL
  let uL : Lˣ :=
    integerRingUniformizerFieldUnit L
  let uM : Mˣ :=
    Units.mapEquiv phi.toMulEquiv uL
  let pL : Lˣ := uL⁻¹
  let pM : Mˣ :=
    Units.mapEquiv phi.toMulEquiv pL
  have huL :
      (uL : L) = ((piOL : 𝒪[L]) : L) := rfl
  have huM :
      (uM : M) = ((piOM : 𝒪[M]) : M) := rfl
  have hpM : pM = uM⁻¹ := by
    simp [pM, pL, uM]
  have hpLvalue :
      concreteValuationMap L
        (Additive.ofMul pL) = 1 := by
    exact
      v_integerRingIrreducibleFieldUnit_inv
        L piOL hpiOL uL huL
  have hpMvalue :
      concreteValuationMap M
        (Additive.ofMul pM) = 1 := by
    rw [hpM]
    exact
      v_integerRingIrreducibleFieldUnit_inv
        M piOM hpiOM uM huM
  exact ⟨pL, hpLvalue, hpMvalue⟩


end NT0347Scratch
#print axioms NT0347Scratch.exists_valuationOne_unit_of_ringEquiv

/-! ===== inlined from `nt0347_embedded_valuation_transport.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory
open scoped ValuativeRel

theorem embeddedRingEquiv_valuationSubring_mem_iff
    (K F L M : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation L)]
    [Algebra K M] [FiniteDimensional K M] [Algebra.IsSeparable K M]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation M)]
    (iF : F →ₐ[K] SeparableClosure K) :
    letI : Algebra F (SeparableClosure K) := iF.toRingHom.toAlgebra
    letI : Algebra.IsSeparable F (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
    letI : IsSepClosure F (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (iL : L →ₐ[F] SeparableClosure F) (iM : M →ₐ[K] SeparableClosure K)
      (φ : L ≃+* M),
      (∀ x : L, iM (φ x) = e (iL x)) →
      ∀ x : L, x ∈ (ValuativeRel.valuation L).valuationSubring ↔
        φ x ∈ (ValuativeRel.valuation M).valuationSubring := by
  intro e iL iM φ hφ x
  have hL := localSeparableValuationSubring_comap_embedding F L iL
  have hM := localSeparableValuationSubring_comap_embedding K M iM
  have hF := localSeparableValuationSubring_eq_comap_equiv K F iF e
  rw [← hL, ← hM]
  change iL x ∈ localSeparableValuationSubring F ↔
    iM (φ x) ∈ localSeparableValuationSubring K
  rw [hF]
  change e (iL x) ∈ localSeparableValuationSubring K ↔ _
  rw [hφ]

end NT0347Scratch
#print axioms NT0347Scratch.embeddedRingEquiv_valuationSubring_mem_iff

/-! ===== inlined from `nt0347_quotient_restriction_square.lean` ===== -/


set_option autoImplicit false

namespace NT0347Scratch

noncomputable def fixedFieldEquiv_of_subgroupTransport
    {K F Ω Ω' : Type*} [Field K] [Field F] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra K Ω']
    (e : Ω ≃+* Ω') (H : Subgroup (Ω' ≃ₐ[K] Ω'))
    (φ : (Ω ≃ₐ[F] Ω) ≃* H)
    (hφ : ∀ σ x, (φ σ).1 (e x) = e (σ x))
    (S : Subgroup (Ω ≃ₐ[F] Ω)) (T : Subgroup (Ω' ≃ₐ[K] Ω'))
    (hTH : T ≤ H) (hST : ∀ σ, σ ∈ S ↔ (φ σ).1 ∈ T) :
    IntermediateField.fixedField S ≃+* IntermediateField.fixedField T where
  toFun x := ⟨e x, by
    rw [IntermediateField.mem_fixedField_iff]
    intro ρ hρ
    let τ := φ.symm ⟨ρ, hTH hρ⟩
    have ht : τ ∈ S := (hST τ).mpr (by
      change (φ (φ.symm ⟨ρ, hTH hρ⟩)).1 ∈ T
      rw [φ.apply_symm_apply]
      exact hρ)
    have heq : (φ τ).1 = ρ := congrArg Subtype.val (φ.apply_symm_apply _)
    rw [← heq, hφ]
    exact congrArg e ((IntermediateField.mem_fixedField_iff S x.1).mp x.2 τ ht)⟩
  invFun x := ⟨e.symm x, by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    apply e.injective
    rw [← hφ, e.apply_symm_apply]
    exact (IntermediateField.mem_fixedField_iff T x.1).mp x.2
      (φ τ).1 ((hST τ).mp hτ)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_mul' x y := Subtype.ext (e.map_mul x y)
  map_add' x y := Subtype.ext (e.map_add x y)

theorem fixedField_map_autCongr
    {F Ω Ω' : Type*} [Field F] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F Ω']
    (e : Ω ≃ₐ[F] Ω') (S : Subgroup (Ω ≃ₐ[F] Ω))
    (T : Subgroup (Ω' ≃ₐ[F] Ω'))
    (hST : S.map (AlgEquiv.autCongr e).toMonoidHom = T) :
    (IntermediateField.fixedField S).map e.toAlgHom =
      IntermediateField.fixedField T := by
  ext z
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [IntermediateField.mem_fixedField_iff] at hy ⊢
    intro σ hσ
    rw [← hST] at hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    change e (τ (e.symm (e y))) = e y
    rw [e.symm_apply_apply, hy τ hτ]
  · intro hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [IntermediateField.mem_fixedField_iff] at hz ⊢
    intro τ hτ
    have hσ : AlgEquiv.autCongr e τ ∈ T := by
      rw [← hST]
      exact ⟨τ, hτ, rfl⟩
    apply e.injective
    change (AlgEquiv.autCongr e τ) z = e (e.symm z)
    rw [hz _ hσ, e.apply_symm_apply]

theorem quotient_congr_continuous
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃* H) (he : Continuous e)
    (I : Subgroup G) (I' : Subgroup H) [I.Normal] [I'.Normal]
    (hI : I.map e.toMonoidHom = I') :
    Continuous (QuotientGroup.congr I I' e hI) := by
  apply (QuotientGroup.isQuotientMap_mk I).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp he

theorem closedGenerated_equiv_mem_iff
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃* H) (he : Continuous e) (hes : Continuous e.symm)
    (x y : G) :
    e y ∈ (ClassFormation.closedSubgroupGenerated ({e x} : Set H)).toSubgroup ↔
      y ∈ (ClassFormation.closedSubgroupGenerated ({x} : Set G)).toSubgroup := by
  constructor
  · intro h
    have hh := ClassFormation.map_mem_closedSubgroupGenerated_singleton
      ({ e.symm.toMonoidHom with continuous_toFun := hes } : H →ₜ* G)
      (e x) h
    change e.symm (e y) ∈
      (ClassFormation.closedSubgroupGenerated ({e.symm (e x)} : Set G)).toSubgroup at hh
    simpa only [MulEquiv.symm_apply_apply] using hh
  · intro h
    exact ClassFormation.map_mem_closedSubgroupGenerated_singleton
      ({ e.toMonoidHom with continuous_toFun := he } : G →ₜ* H) x h

theorem quotient_congr_symm_continuous
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃* H) (he : Continuous e.symm)
    (I : Subgroup G) (I' : Subgroup H) [I.Normal] [I'.Normal]
    (hI : I.map e.toMonoidHom = I') :
    Continuous (QuotientGroup.congr I I' e hI).symm := by
  apply (QuotientGroup.isQuotientMap_mk I').continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp he

/-- Transporting an inertia quotient and then restricting to the finite
extension quotient equals restricting first and transporting the result. -/
theorem quotient_transport_restriction
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H)
    (I J : Subgroup G) (I' J' : Subgroup H)
    [I.Normal] [J.Normal] [I'.Normal] [J'.Normal]
    (hIJ : I ≤ J) (hI'J' : I' ≤ J')
    (hI : I.map e.toMonoidHom = I')
    (hJ : J.map e.toMonoidHom = J')
    (q : G ⧸ I) :
    (QuotientGroup.map I' J' (MonoidHom.id H) hI'J')
        (QuotientGroup.congr I I' e hI q) =
      QuotientGroup.congr J J' e hJ
        ((QuotientGroup.map I J (MonoidHom.id G) hIJ) q) := by
  refine Quotient.inductionOn' q ?_
  intro g
  rfl

end NT0347Scratch

#print axioms NT0347Scratch.quotient_transport_restriction

/-! ===== inlined from `nt0347_frobenius_transport_next.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

noncomputable def concreteFixedFieldFrobeniusTransport
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        (localResidueDatum K).FrobeniusElements
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH := by
  dsimp only
  intro e σ
  exact ⟨concreteFixedFieldInertiaQuotientEquiv K H J hJH e σ.1,
    concreteFixedFieldInertiaQuotientEquiv_frobeniusProperty K H J hJH e σ⟩

theorem concreteFixedFieldFrobeniusTransport_mem_iff
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        ∀ τ : (concreteFiniteAbstractBase F).field.toSubgroup,
        concreteFixedFieldBaseEquivAmbient K H.field e τ ∈
          (localResidueDatum K).frobeniusFixedSubgroupWithin
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldFrobeniusTransport K H J hJH e σ) ↔
        τ ∈ (localResidueDatum F).frobeniusFixedSubgroupWithin
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro σ τ
  let ψ := concreteFixedFieldBaseEquivAmbient K H.field e
  let η := concreteFixedFieldInertiaQuotientEquiv K H J hJH e
  have hψ : Continuous ψ := by
    change Continuous fun x : (concreteFiniteAbstractBase F).field.toSubgroup =>
      concreteFixedFieldAbsoluteEquiv K H.field e x.1
    exact (concreteFixedFieldAbsoluteEquiv_continuous K H.field e).comp
      continuous_subtype_val
  have hψs : Continuous ψ.symm := by
    apply continuous_induced_rng.mpr
    change Continuous (concreteFixedFieldAbsoluteEquiv K H.field e).symm
    exact concreteFixedFieldAbsoluteEquiv_symm_continuous K H.field e
  have hη : Continuous η := quotient_congr_continuous ψ hψ _ _
    (concreteFixedField_extensionInertia_map_baseEquiv K H J hJH e)
  have hηs : Continuous η.symm := quotient_congr_symm_continuous ψ hψs _ _
    (concreteFixedField_extensionInertia_map_baseEquiv K H J hJH e)
  change QuotientGroup.mk (ψ τ) ∈
      (closedSubgroupGenerated (Set.range (fun _ : Unit => η σ.1))).toSubgroup ↔
    QuotientGroup.mk τ ∈
      (closedSubgroupGenerated (Set.range (fun _ : Unit => σ.1))).toSubgroup
  simp only [Set.range_const]
  change η (QuotientGroup.mk τ) ∈
      (closedSubgroupGenerated ({η σ.1} : Set _)).toSubgroup ↔ _
  exact closedGenerated_equiv_mem_iff η hη hηs σ.1 (QuotientGroup.mk τ)

theorem concreteFixedFieldFrobeniusTransport_absolute_mem_iff
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        ∀ τ : concreteAbsoluteGalois F,
        τ ∈ (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ ↔
        (concreteFixedFieldAbsoluteEquiv K H.field e τ).1 ∈
          (localResidueDatum K).frobeniusFixedField
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldFrobeniusTransport K H J hJH e σ) := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro σ τ
  let τB : (concreteFiniteAbstractBase F).field.toSubgroup :=
    ⟨τ, by
      change τ ∈ (concreteAbsoluteBase F).toSubgroup
      rw [concreteAbsoluteBase_eq_base]
      trivial⟩
  have h := concreteFixedFieldFrobeniusTransport_mem_iff K H J hJH e σ τB
  rw [← (localResidueDatum K).extensionSubgroup_frobeniusFixedField,
    ← (localResidueDatum F).extensionSubgroup_frobeniusFixedField] at h
  exact h.symm

noncomputable def concreteFixedFieldFrobeniusFixedFieldEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        concreteAbstractFixedField F
          ((localResidueDatum F).frobeniusFixedField
            ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
              (localResidueDatum F)) JF hJF σ) ≃+*
        concreteRelativeFixedField K
          ((localResidueDatum K).frobeniusFixedField_le
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldFrobeniusTransport K H J hJH e σ)) := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro σ
  let S := (localResidueDatum F).frobeniusFixedField
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  exact fixedFieldEquiv_of_subgroupTransport e.toRingEquiv H.field.toSubgroup
    (concreteFixedFieldAbsoluteEquiv K H.field e)
    (by intro τ x; change e (τ (e.symm (e x))) = e (τ x); rw [e.symm_apply_apply])
    S.toSubgroup T.toSubgroup
    ((localResidueDatum K).frobeniusFixedField_le
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
      (concreteFixedFieldFrobeniusTransport K H J hJH e σ))
    (concreteFixedFieldFrobeniusTransport_absolute_mem_iff K H J hJH e σ)

end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedFieldFrobeniusTransport
#print axioms NT0347Scratch.concreteFixedFieldFrobeniusTransport_mem_iff

#print axioms NT0347Scratch.concreteFixedFieldFrobeniusTransport_absolute_mem_iff

#print axioms NT0347Scratch.concreteFixedFieldFrobeniusFixedFieldEquiv

/-! ===== inlined from `nt0347_frobenius_valuation_equiv.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedFieldFrobeniusEquiv_valuationSubring
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
      let S := (localResidueDatum F).frobeniusFixedField
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF σ
      let T := (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
        (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
      let hTH := (localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
        (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
      let LF := concreteAbstractFixedField F S
      let LH := concreteRelativeFixedField K hTH
      ∀ [FiniteDimensional F LF] [FiniteDimensional K LH]
        [ValuativeRel LF] [TopologicalSpace LF] [IsNonarchimedeanLocalField LF]
        [ValuativeRel LH] [TopologicalSpace LH] [IsNonarchimedeanLocalField LH]
        [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation LF)]
        [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation LH)],
      ∀ x : LF,
        x ∈ (ValuativeRel.valuation LF).valuationSubring ↔
          (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ) x ∈
            (ValuativeRel.valuation LH).valuationSubring := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro σ
  let S := (localResidueDatum F).frobeniusFixedField
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let LF := concreteAbstractFixedField F S
  let LH := concreteRelativeFixedField K hTH
  intro _ _ _ _ _ _ _ _ _ _ x
  let phi := concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ
  let iLF : LF →ₐ[F] SeparableClosure F := LF.val
  let iLH : LH →ₐ[K] SeparableClosure K := LH.val.restrictScalars K
  letI : IsScalarTower K LH (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (iLH.commutes x).symm)
  letI : Algebra.IsSeparable K LH :=
    Algebra.isSeparable_tower_bot_of_isSeparable K LH (SeparableClosure K)
  have hphi (y : LF) : iLH (phi y) = e (iLF y) := rfl
  exact embeddedRingEquiv_valuationSubring_mem_iff K F LF LH F.val
    e iLF iLH phi hphi x

end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedFieldFrobeniusEquiv_valuationSubring

/-! ===== inlined from `nt0347_aux_local_field.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch
open LocalFieldTheory ValuationTheory
open scoped NNReal ValuativeRel

private theorem valuativeTopology_of_valued
    (F : Type) (Γ : Type)
    [Field F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued F Γ]
    [Valuation.IsNontrivial (Valued.v : Valuation F Γ)] :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation F Γ)
    IsValuativeTopology F := by
  let v : Valuation F Γ := Valued.v
  let : ValuativeRel F := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).2 inferInstance
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    refine
      ⟨δ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v).symm, ?_⟩
    intro z hz
    apply hδ
    exact
      (ValuativeRel.valuation_lt_symm_orderMonoidIso
        v δ.1 z).1
        (by simpa using hz)
  · rintro ⟨γ, hγ⟩
    refine
      ⟨γ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v), ?_⟩
    intro z hz
    apply hγ
    have hz' :
        v.restrict z <
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v)
            γ.1 := by
      exact hz
    exact
      (ValuativeRel.restrict_lt_orderMonoidIso
        v γ.1 z).1 hz'

/-- Local field structures on a finite extension obtained from the spectral norm.
The construction follows `concreteFiniteExtensionUnitsCohomology`. -/
noncomputable def finiteExtensionLocalField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
    letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
    letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
      { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
          MonoidWithZeroHom.ValueGroup₀.embedding
        strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
          MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
    letI : NontriviallyNormedField K :=
      Valued.toNontriviallyNormedField
        (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
    letI : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L
    letI : NormedSpace K L := spectralNorm.normedSpace K L
    letI : CompleteSpace L := spectralNorm.completeSpace K L
    letI : LocallyCompactSpace L :=
      LocallyCompactSpace.of_finiteDimensional_of_complete K L
    letI : IsUltrametricDist L :=
      ⟨fun x y z => by
        change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
        rw [← sub_add_sub_cancel x y z]
        exact isNonarchimedean_spectralNorm
          (K := K) (L := L) (x - y) (y - z)⟩
    letI : Valued L ℝ≥0 := NormedField.toValued
    let vL : Valuation L ℝ≥0 := Valued.v
    letI : vL.IsNontrivial :=
      (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
    letI : ValuativeRel L := ValuativeRel.ofValuation vL
    letI : vL.Compatible := Valuation.Compatible.ofValuation vL
    letI : ValuativeRel.IsNontrivial L :=
      (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
    letI : IsValuativeTopology L := valuativeTopology_of_valued L ℝ≥0
    letI : IsNonarchimedeanLocalField L :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  letI : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L
  letI : NormedSpace K L := spectralNorm.normedSpace K L
  letI : CompleteSpace L := spectralNorm.completeSpace K L
  letI : LocallyCompactSpace L :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K L
  letI : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  letI : Valued L ℝ≥0 := NormedField.toValued
  let vL : Valuation L ℝ≥0 := Valued.v
  letI : vL.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
  letI : ValuativeRel L := ValuativeRel.ofValuation vL
  letI : vL.Compatible := Valuation.Compatible.ofValuation vL
  letI : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  letI : IsValuativeTopology L := valuativeTopology_of_valued L ℝ≥0
  letI : IsNonarchimedeanLocalField L :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [← (ValuativeRel.valuation L).vle_one_iff, vL.vle_one_iff]
  change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [spectralNorm_extends]
  exact Valued.toNormedField.norm_le_one_iff

end NT0347Scratch
#print axioms NT0347Scratch.finiteExtensionLocalField

/-! ===== inlined from `nt0347_aux_instances.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch
open LocalFieldTheory ValuationTheory
open scoped NNReal ValuativeRel

private theorem valuativeTopology_of_valued_aux
    (F : Type) (Γ : Type)
    [Field F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued F Γ]
    [Valuation.IsNontrivial (Valued.v : Valuation F Γ)] :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation F Γ)
    IsValuativeTopology F := by
  let v : Valuation F Γ := Valued.v
  let : ValuativeRel F := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).2 inferInstance
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    refine
      ⟨δ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v).symm, ?_⟩
    intro z hz
    apply hδ
    exact
      (ValuativeRel.valuation_lt_symm_orderMonoidIso
        v δ.1 z).1
        (by simpa using hz)
  · rintro ⟨γ, hγ⟩
    refine
      ⟨γ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v), ?_⟩
    intro z hz
    apply hγ
    have hz' :
        v.restrict z <
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v)
            γ.1 := by
      exact hz
    exact
      (ValuativeRel.restrict_lt_orderMonoidIso
        v γ.1 z).1 hz'

/-- Canonical spectral norm on a finite extension. Adapted from the recovered
`FiniteExtensionTopology` reference, kept proof local to NT0347. -/
@[reducible] noncomputable def finiteExtensionSpectralNormedField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    NontriviallyNormedField L := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  exact spectralNorm.nontriviallyNormedField K L

@[reducible] noncomputable def finiteExtensionSpectralValuativeRel
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
    ValuativeRel L := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  exact ValuativeRel.ofValuation (NormedField.valuation (K := L))

theorem finiteExtensionSpectralHasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  letI : (NormedField.valuation (K := L)).Compatible :=
    Valuation.Compatible.ofValuation _
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [← (ValuativeRel.valuation L).vle_one_iff,
    (NormedField.valuation (K := L)).vle_one_iff]
  change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [spectralNorm_extends]
  exact Valued.toNormedField.norm_le_one_iff

theorem finiteExtensionSpectralLocalField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    IsNonarchimedeanLocalField L := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : NormedSpace K L := spectralNorm.normedSpace K L
  letI : CompleteSpace L := spectralNorm.completeSpace K L
  letI : LocallyCompactSpace L :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K L
  letI : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  letI : Valued L ℝ≥0 := NormedField.toValued
  let vL : Valuation L ℝ≥0 := Valued.v
  letI : vL.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
  letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  letI : vL.Compatible := Valuation.Compatible.ofValuation vL
  letI : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  letI : IsValuativeTopology L :=
    valuativeTopology_of_valued_aux L ℝ≥0
  exact
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

end NT0347Scratch
#print axioms NT0347Scratch.finiteExtensionSpectralNormedField
#print axioms NT0347Scratch.finiteExtensionSpectralValuativeRel
#print axioms NT0347Scratch.finiteExtensionSpectralHasExtension
#print axioms NT0347Scratch.finiteExtensionSpectralLocalField

/-! ===== inlined from `nt0347_actual_simultaneous_prime.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology
open scoped ValuativeRel

/-- In the two concrete fixed fields attached to the same Frobenius lift,
one unit is a uniformizer for both local-field valuations. -/
theorem concreteFixedFieldFrobenius_exists_simultaneousPrime
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)],
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        let S := (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ
        let T := (localResidueDatum K).frobeniusFixedField
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
          (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
        let hTH := (localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
          (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
        let LF := concreteAbstractFixedField F S
        let LH := concreteRelativeFixedField K hTH
        letI : FiniteDimensional F LF :=
          concreteAbstractFixedField_finiteDimensional F S
            ((localResidueDatum F).frobeniusFixedField_absoluteFinite
              (concreteFiniteAbstractBase F) JF hJF σ)
        letI : FiniteDimensional K LH :=
          concreteAbstractFixedField_finiteDimensional K T
            ((localResidueDatum K).frobeniusFixedField_absoluteFinite
              H J hJH (concreteFixedFieldFrobeniusTransport K H J hJH e σ))
        letI : NontriviallyNormedField LF := finiteExtensionSpectralNormedField F LF
        letI : ValuativeRel LF := finiteExtensionSpectralValuativeRel F LF
        letI : IsNonarchimedeanLocalField LF := finiteExtensionSpectralLocalField F LF
        letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
        letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
        letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
        ∃ p : LFˣ,
          concreteValuationMap LF (Additive.ofMul p) = 1 ∧
          concreteValuationMap LH
            (Additive.ofMul
              (Units.mapEquiv
                (concreteFixedFieldFrobeniusFixedFieldEquiv
                  K H J hJH e σ).toMulEquiv p)) = 1 := by
  dsimp only
  intro e hfinite σ
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  let S := (localResidueDatum F).frobeniusFixedField
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let LF := concreteAbstractFixedField F S
  let LH := concreteRelativeFixedField K hTH
  letI : FiniteDimensional F LF :=
    concreteAbstractFixedField_finiteDimensional F S
      ((localResidueDatum F).frobeniusFixedField_absoluteFinite
        (concreteFiniteAbstractBase F) JF hJF σ)
  letI : FiniteDimensional K LH :=
    concreteAbstractFixedField_finiteDimensional K T
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite
        H J hJH (concreteFixedFieldFrobeniusTransport K H J hJH e σ))
  letI : NontriviallyNormedField LF := finiteExtensionSpectralNormedField F LF
  letI : ValuativeRel LF := finiteExtensionSpectralValuativeRel F LF
  letI : IsNonarchimedeanLocalField LF := finiteExtensionSpectralLocalField F LF
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation LF) :=
    finiteExtensionSpectralHasExtension F LF
  letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
  letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
  letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
  letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralHasExtension K LH
  let φ := concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ
  exact exists_valuationOne_unit_of_ringEquiv LF LH φ
    (concreteFixedFieldFrobeniusEquiv_valuationSubring K H J hJH e σ)

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldFrobenius_exists_simultaneousPrime

/-! ===== inlined from `nt0347_relative_norm_equiv.lean` ===== -/

set_option autoImplicit false
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
open scoped BigOperators
noncomputable def cosetEquiv_of_mem_iff
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (S : Subgroup G) (T : Subgroup H)
    (h : ∀ x, e x ∈ T ↔ x ∈ S) : (G ⧸ S) ≃ (H ⧸ T) :=
  Quotient.congr e.toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    rw [← h (x⁻¹ * y), map_mul, map_inv]
    rfl)

theorem relativeNormValue_equiv
    {G H : IntegralRepGroupType} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (A : Rep ℤ G) (B : Rep ℤ H)
    (KA LA : ClosedSubgroup G) (KB LB : ClosedSubgroup H)
    (hLA : LA.toSubgroup ≤ KA.toSubgroup)
    (hLB : LB.toSubgroup ≤ KB.toSubgroup)
    [Finite (KA.toSubgroup ⧸ extensionSubgroup KA LA hLA)]
    [Finite (KB.toSubgroup ⧸ extensionSubgroup KB LB hLB)]
    (e : KA.toSubgroup ≃* KB.toSubgroup)
    (h : ∀ x, e x ∈ extensionSubgroup KB LB hLB ↔
      x ∈ extensionSubgroup KA LA hLA)
    (φ : A.V ≃+ B.V)
    (a : ambientFixedAddSubgroup A LA) (b : ambientFixedAddSubgroup B LB)
    (hact : ∀ x : KA.toSubgroup, φ (A.ρ x.1 a.1) = B.ρ (e x).1 b.1) :
    φ (relativeNormValue A KA LA hLA a) = relativeNormValue B KB LB hLB b := by
  letI := Fintype.ofFinite (KA.toSubgroup ⧸ extensionSubgroup KA LA hLA)
  letI := Fintype.ofFinite (KB.toSubgroup ⧸ extensionSubgroup KB LB hLB)
  let q := cosetEquiv_of_mem_iff e _ _ h
  have hq : ∀ z, φ (relativeCosetAction A KA LA hLA a z) =
      relativeCosetAction B KB LB hLB b (q z) := by
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    exact hact x
  change φ (∑ z, relativeCosetAction A KA LA hLA a z) =
    ∑ z, relativeCosetAction B KB LB hLB b z
  rw [map_sum]
  rw [← Equiv.sum_comp q]
  exact Finset.sum_congr rfl (fun z _ => hq z)
end NT0347Scratch
#print axioms NT0347Scratch.cosetEquiv_of_mem_iff
#print axioms NT0347Scratch.relativeNormValue_equiv

/-! ===== inlined from `nt0347_concrete_relative_norm_transport.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
noncomputable section

theorem concreteFixedField_relativeNorm_transport
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H T hTH)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
      [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
      (a : ambientFixedAddSubgroup (concreteAbsoluteUnits F) S)
      (b : ambientFixedAddSubgroup (concreteAbsoluteUnits K) T),
      (∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup) →
      MulEquiv.toAdditive (Units.mapEquiv e.toRingEquiv.toMulEquiv) a.1 = b.1 →
      MulEquiv.toAdditive (Units.mapEquiv e.toRingEquiv.toMulEquiv)
        (relativeNormValue (concreteAbsoluteUnits F)
          (concreteFiniteAbstractBase F).field S hS a) =
        relativeNormValue (concreteAbsoluteUnits K) H T hTH b := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e S hS hfinite a b hST hab
  let ψ := concreteFixedFieldBaseEquivAmbient K H e
  let φ := MulEquiv.toAdditive (Units.mapEquiv e.toRingEquiv.toMulEquiv)
  apply relativeNormValue_equiv (concreteAbsoluteUnits F) (concreteAbsoluteUnits K)
    (concreteFiniteAbstractBase F).field S H T hS hTH ψ
    (fun τ => (hST τ.1).symm) φ a b
  intro τ
  rw [← hab]
  apply Additive.toMul.injective
  apply Units.ext
  change e (τ.1 ((Additive.toMul a.1 : (SeparableClosure F)ˣ) : SeparableClosure F)) =
    e (τ.1 (e.symm (e ((Additive.toMul a.1 : (SeparableClosure F)ˣ) : SeparableClosure F))))
  rw [e.symm_apply_apply]
end
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_relativeNorm_transport

/-! ===== inlined from `nt0347_fixed_coeff_transport.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
noncomputable section

noncomputable def concreteFixedField_fixedCoefficientEquiv
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F)),
      (∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup) →
      ambientFixedAddSubgroup (concreteAbsoluteUnits F) S ≃+
        ambientFixedAddSubgroup (concreteAbsoluteUnits K) T := by
  dsimp only
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e S hST
  let f := fixedFieldEquiv_of_subgroupTransport e.toRingEquiv H.toSubgroup
    (concreteFixedFieldAbsoluteEquiv K H e)
    (by intro τ x; change e (τ (e.symm (e x))) = e (τ x); rw [e.symm_apply_apply])
    S.toSubgroup T.toSubgroup hTH hST
  exact (concreteAbstractFixedUnits F S).symm.trans
    ((MulEquiv.toAdditive (Units.mapEquiv f.toMulEquiv)).trans
      (concreteAbstractFixedUnits K T))

theorem concreteFixedField_fixedCoefficientEquiv_coe
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup)
      (a : ambientFixedAddSubgroup (concreteAbsoluteUnits F) S),
      (concreteFixedField_fixedCoefficientEquiv K H T hTH e S hST a).1 =
        MulEquiv.toAdditive (Units.mapEquiv e.toRingEquiv.toMulEquiv) a.1 := by
  dsimp only
  intro e S hST a
  obtain ⟨x, rfl⟩ := (concreteAbstractFixedUnits _ S).surjective a
  change (concreteAbstractFixedUnits K T
    ((MulEquiv.toAdditive (Units.mapEquiv
      (fixedFieldEquiv_of_subgroupTransport e.toRingEquiv H.toSubgroup
        (concreteFixedFieldAbsoluteEquiv K H e)
        (by intro τ y; change e (τ (e.symm (e y))) = e (τ y); rw [e.symm_apply_apply])
        S.toSubgroup T.toSubgroup hTH hST).toMulEquiv))
      ((concreteAbstractFixedUnits _ S).symm
        ((concreteAbstractFixedUnits _ S) x)))).1 = _
  rw [AddEquiv.symm_apply_apply]
  rw [concreteAbstractFixedUnits_coe, concreteAbstractFixedUnits_coe]
  apply Additive.toMul.injective
  apply Units.ext
  rfl
noncomputable def concreteFixedField_baseCoefficientEquiv
    (K : Type) [Field K] (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    let F := concreteAbstractFixedField K H
    ambientFixedAddSubgroup (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field ≃+
      ambientFixedAddSubgroup (concreteAbsoluteUnits K) H :=
  (concreteBaseUnitsEquivFixed _).symm.trans (concreteAbstractFixedUnits K H)

theorem concreteFixedField_baseCoefficientEquiv_coe
    (K : Type) [Field K] (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (a : ambientFixedAddSubgroup (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field),
      (concreteFixedField_baseCoefficientEquiv K H a).1 =
        MulEquiv.toAdditive (Units.mapEquiv e.toRingEquiv.toMulEquiv) a.1 := by
  dsimp only
  intro e a
  obtain ⟨x, rfl⟩ := (concreteBaseUnitsEquivFixed _).surjective a
  change (concreteAbstractFixedUnits K H
      ((concreteBaseUnitsEquivFixed _).symm
        ((concreteBaseUnitsEquivFixed _) x))).1 = _
  rw [AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  apply Units.ext
  change (Additive.toMul (concreteAbstractFixedUnits K H x).1 : (SeparableClosure K)ˣ).val =
    e (Additive.toMul (concreteBaseUnitsEquivFixed _ x).1 : (SeparableClosure _)ˣ).val
  cases x with
  | ofMul y =>
    rw [concreteBaseUnitsEquivFixed_val, e.commutes]
    change (y : SeparableClosure K) = (y : SeparableClosure K)
    rfl

end
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_fixedCoefficientEquiv
#print axioms NT0347Scratch.concreteFixedField_fixedCoefficientEquiv_coe

#print axioms NT0347Scratch.concreteFixedField_baseCoefficientEquiv_coe

/-! ===== inlined from `nt0347_norm_quotient_equiv.lean` ===== -/

set_option autoImplicit false
namespace NT0347Scratch
noncomputable def normQuotientEquiv_of_square
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (u : A ≃+ B) (v : C ≃+ D) (n : C →+ A) (m : D →+ B)
    (h : ∀ x, u (n x) = m (v x)) : (A ⧸ n.range) ≃+ (B ⧸ m.range) := by
  have hrange : n.range.map u.toAddMonoidHom = m.range := by
    ext b
    constructor
    · rintro ⟨a, ⟨c, rfl⟩, rfl⟩
      exact ⟨v c, (h c).symm⟩
    · rintro ⟨d, rfl⟩
      refine ⟨n (v.symm d), ⟨v.symm d, rfl⟩, ?_⟩
      change u (n (v.symm d)) = m d
      rw [h, v.apply_symm_apply]
  exact QuotientAddGroup.congr n.range m.range u hrange

theorem normQuotientEquiv_of_square_mk
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (u : A ≃+ B) (v : C ≃+ D) (n : C →+ A) (m : D →+ B)
    (h : ∀ x, u (n x) = m (v x)) (a : A) :
    normQuotientEquiv_of_square u v n m h (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (u a) := rfl
end NT0347Scratch
#print axioms NT0347Scratch.normQuotientEquiv_of_square
#print axioms NT0347Scratch.normQuotientEquiv_of_square_mk

/-! ===== inlined from `nt0347_fixed_norm_square.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
noncomputable section

theorem concreteFixedField_relativeNorm_square
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H T hTH)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
      [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup)
      (a : ambientFixedAddSubgroup (concreteAbsoluteUnits F) S),
      concreteFixedField_baseCoefficientEquiv K H
        (relativeNorm (concreteAbsoluteUnits F)
          (concreteFiniteAbstractBase F).field S hS a) =
        relativeNorm (concreteAbsoluteUnits K) H T hTH
          (concreteFixedField_fixedCoefficientEquiv K H T hTH e S hST a) := by
  dsimp only
  intro e S hS hfinite hST a
  apply Subtype.ext
  rw [concreteFixedField_baseCoefficientEquiv_coe K H e]
  exact concreteFixedField_relativeNorm_transport K H T hTH e S hS a
    (concreteFixedField_fixedCoefficientEquiv K H T hTH e S hST a)
    hST (concreteFixedField_fixedCoefficientEquiv_coe K H T hTH e S hST a).symm
end
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_relativeNorm_square

/-! ===== inlined from `nt0347_ambient_prime_eval.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The ambient Artin symbol at a finite fixed field sends the field norm
of a prime above a selected Frobenius class to that class. -/
theorem concreteFixedField_selectedFrobenius_primeNorm
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸
      extensionSubgroup H.field J hJH)]
    (q : H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)
    (σ : (localResidueDatum K).FrobeniusElements
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH)
    (hσ : (localResidueDatum K).frobeniusRestriction
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ = q)
    (p : (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))ˣ)
    (π : ambientFixedAddSubgroup (concreteAbsoluteUnits K)
      ((localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))
    (hp :
      let S := (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      (concreteLocalHenselianValuation K).IsPrimeElement
        ⟨S, (localResidueDatum K).frobeniusFixedField_absoluteFinite
          H J hJH σ⟩
        π)
    (hnormClass :
      let S := (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      let hSH := (localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      let F := concreteAbstractFixedField K H.field
      let LH := concreteRelativeFixedField K hSH
      letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field S hSH) :=
        (localResidueDatum K).frobeniusFixedField_finite
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      letI : FiniteDimensional F LH :=
        concreteRelativeFixedField_finiteDimensional K H.field S hSH
          ((localResidueDatum K).frobeniusFixedField_finite
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)
      finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (relativeNorm (concreteAbsoluteUnits K) H.field S hSH π) =
      finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (concreteAbstractFixedUnits K H.field
          (Additive.ofMul (normUnits F LH p)))) :
    let S := (localResidueDatum K).frobeniusFixedField
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
    let hSH := (localResidueDatum K).frobeniusFixedField_le
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
    let F := concreteAbstractFixedField K H.field
    let LH := concreteRelativeFixedField K hSH
    letI : FiniteDimensional F LH :=
      concreteRelativeFixedField_finiteDimensional K H.field S hSH
        ((localResidueDatum K).frobeniusFixedField_finite
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)
    (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      H ⟨J, hJH, hJnormal, hJfinite⟩
      (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (concreteAbstractFixedUnits K H.field
          (Additive.ofMul (normUnits F LH p)))) =
      Additive.ofMul (Abelianization.of q) := by
  dsimp only
  let D := localResidueDatum K
  let A := concreteAbsoluteUnits K
  let v := concreteLocalHenselianValuation K
  let hcf := concreteAbsoluteUnits_satisfiesClassFieldAxiom K
  let S := D.frobeniusFixedField (H.toFiniteResidueAbstractField D) J hJH σ
  let hSH := D.frobeniusFixedField_le (H.toFiniteResidueAbstractField D) J hJH σ
  letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field S hSH) :=
    D.frobeniusFixedField_finite (H.toFiniteResidueAbstractField D) J hJH σ
  let F := concreteAbstractFixedField K H.field
  let LH := concreteRelativeFixedField K hSH
  letI : FiniteDimensional F LH :=
    concreteRelativeFixedField_finiteDimensional K H.field S hSH
      (D.frobeniusFixedField_finite (H.toFiniteResidueAbstractField D) J hJH σ)
  have hprime := D.finiteReciprocityHom_apply_eq_primeNormClass
    A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
    H J hJH (Additive.ofMul q) σ hσ
    π hp
  change
    D.finiteReciprocityHom A v
      (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
      H J hJH (Additive.ofMul q) =
    finiteNormClass A H.field J hJH
      (relativeNorm A H.field S hSH π) at hprime
  rw [hnormClass] at hprime
  rw [← hprime]
  exact D.normResidueSymbol_finiteReciprocityHom A v hcf
    H ⟨J, hJH, hJnormal, hJfinite⟩ q

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_selectedFrobenius_primeNorm

/-! ===== inlined from `nt0347_tower_valuation.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch
open LocalFieldTheory ValuationTheory
open scoped NNReal ValuativeRel

/- The spectral valuation on a finite tower extends the intermediate spectral
valuation. Adapted from Yamaguchi's FiniteExtensionTopology. -/
theorem finiteExtensionSpectralHasExtension_of_tower
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
    letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
    letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    (ValuativeRel.valuation E).HasExtension (ValuativeRel.valuation L) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : IsUltrametricDist E :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := E) (x - y) (y - z)⟩
  letI : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  letI : (NormedField.valuation (K := E)).Compatible :=
    Valuation.Compatible.ofValuation _
  letI : (NormedField.valuation (K := L)).Compatible :=
    Valuation.Compatible.ofValuation _
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change ValuativeRel.valuation L (algebraMap E L x) ≤ 1 ↔
    ValuativeRel.valuation E x ≤ 1
  rw [← (ValuativeRel.valuation L).vle_one_iff,
    (NormedField.valuation (K := L)).vle_one_iff,
    ← (ValuativeRel.valuation E).vle_one_iff,
    (NormedField.valuation (K := E)).vle_one_iff]
  change spectralNorm K L (algebraMap E L x) ≤ 1 ↔
    spectralNorm K E x ≤ 1
  rw [(spectralNorm.eq_of_tower (K := K) (E := E) (L := L) x).symm]

end NT0347Scratch
#print axioms NT0347Scratch.finiteExtensionSpectralHasExtension_of_tower

/-! ===== inlined from `nt0347_relative_norm.lean` ===== -/


set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped BigOperators

/-- A unit of the upper concrete fixed field as an ambient coefficient fixed
by the upper subgroup. -/
noncomputable def concreteRelativeFixedUnit
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (a : (concreteRelativeFixedField K hJH)ˣ) :
    ambientFixedAddSubgroup (concreteAbsoluteUnits K) J := by
  let E := concreteRelativeFixedField K hJH
  let u : (SeparableClosure K)ˣ := Units.map E.val a
  refine ⟨Additive.ofMul u, ?_⟩
  intro σ
  apply Additive.ext
  apply Units.ext
  have ha : (a : SeparableClosure K) ∈ concreteAbstractFixedField K J :=
    a.1.property
  exact (IntermediateField.mem_fixedField_iff J.toSubgroup
    (a : SeparableClosure K)).1 ha σ.1 σ.2

/-- Each abstract relative coset acts on an actual fixed-field unit through
the corresponding finite Galois automorphism. -/
theorem relativeCosetAction_concreteRelativeFixedUnit_val
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    (a : (concreteRelativeFixedField K hJH)ˣ)
    (q : H.toSubgroup ⧸ extensionSubgroup H J hJH) :
    ((Additive.toMul
      (relativeCosetAction (concreteAbsoluteUnits K) H J hJH
        (concreteRelativeFixedUnit K H J hJH a) q) :
        (SeparableClosure K)ˣ) : SeparableClosure K) =
    ((concreteExtensionQuotientEquivGaloisGroup
        K H J hJH hnormal q) (a : concreteRelativeFixedField K hJH) :
      SeparableClosure K) := by
  letI := hnormal
  refine Quotient.inductionOn' q ?_
  intro σ
  change σ.1 (a : SeparableClosure K) = _
  exact concreteExtensionQuotientEquivGaloisGroup_mk_apply_val
    K H J hJH hnormal σ (a : concreteRelativeFixedField K hJH)

/-- For a finite Galois tower of concrete fixed fields, the relative norm
in the ambient unit representation is the ordinary field norm. -/
theorem relativeNorm_concreteRelativeFixedUnit_eq_normUnits
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    [hfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H J hJH)]
    (a : (concreteRelativeFixedField K hJH)ˣ) :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : FiniteDimensional F E :=
      concreteRelativeFixedField_finiteDimensional K H J hJH hfinite
    relativeNorm (concreteAbsoluteUnits K) H J hJH
        (concreteRelativeFixedUnit K H J hJH a) =
      concreteAbstractFixedUnits K H
        (Additive.ofMul (normUnits F E a)) := by
  letI := hnormal
  let F := concreteAbstractFixedField K H
  let E := concreteRelativeFixedField K hJH
  letI : FiniteDimensional F E :=
    concreteRelativeFixedField_finiteDimensional K H J hJH hfinite
  letI : IsGalois F E :=
    concreteRelativeFixedField_isGalois K H J hJH hnormal
  let Q := H.toSubgroup ⧸ extensionSubgroup H J hJH
  letI : Fintype Q := Fintype.ofFinite Q
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  change
    ((Additive.toMul
      (relativeNormValue (concreteAbsoluteUnits K) H J hJH
        (concreteRelativeFixedUnit K H J hJH a)) :
        (SeparableClosure K)ˣ) : SeparableClosure K) =
      ((normUnits F E a : Fˣ) : SeparableClosure K)
  rw [relativeNormValue]
  change
    (Units.coeHom (SeparableClosure K))
      (∏ q : Q,
        Additive.toMul
          (relativeCosetAction (concreteAbsoluteUnits K) H J hJH
            (concreteRelativeFixedUnit K H J hJH a) q)) = _
  rw [map_prod]
  let eQ := concreteExtensionQuotientEquivGaloisGroup
    K H J hJH hnormal
  calc
    (∏ q : Q,
      (((Additive.toMul
        (relativeCosetAction (concreteAbsoluteUnits K) H J hJH
          (concreteRelativeFixedUnit K H J hJH a) q)) :
          (SeparableClosure K)ˣ) : SeparableClosure K)) =
        ∏ q : Q, ((eQ q) (a : E) : SeparableClosure K) := by
          congr 1
          funext q
          exact relativeCosetAction_concreteRelativeFixedUnit_val
            K H J hJH hnormal a q
    _ = ∏ σ : E ≃ₐ[F] E, (σ (a : E) : SeparableClosure K) := by
      exact Fintype.prod_equiv eQ
        (fun q : Q => ((eQ q) (a : E) : SeparableClosure K))
        (fun σ : E ≃ₐ[F] E => (σ (a : E) : SeparableClosure K))
        (fun _ => rfl)
    _ = ((normUnits F E a : Fˣ) : SeparableClosure K) := by
      have hn := Algebra.norm_eq_prod_automorphisms (K := F) (L := E)
        (a : E)
      have hn' := congrArg (fun x : E => (x : SeparableClosure K)) hn
      simpa [map_prod] using hn'.symm

end NT0347Scratch

#print axioms NT0347Scratch.concreteRelativeFixedUnit
#print axioms NT0347Scratch.relativeCosetAction_concreteRelativeFixedUnit_val
#print axioms NT0347Scratch.relativeNorm_concreteRelativeFixedUnit_eq_normUnits

/-! ===== inlined from `nt0347_relative_prime_from_valuation.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- A valuation-one relative fixed-field unit gives the actual ambient
prime element used by the selected Frobenius norm formula. -/
theorem concreteRelativeFixedField_valuationOne_isPrime
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (S : FiniteAbstractField (concreteAbsoluteGalois K))
    (hSH : S.field.toSubgroup ≤ H.field.toSubgroup)
    [Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field S.field hSH)]
    [FiniteDimensional K (concreteRelativeFixedField K hSH)]
    [ValuativeRel (concreteRelativeFixedField K hSH)]
    [TopologicalSpace (concreteRelativeFixedField K hSH)]
    [IsNonarchimedeanLocalField (concreteRelativeFixedField K hSH)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteRelativeFixedField K hSH))]
    (p : (concreteRelativeFixedField K hSH)ˣ)
    (hp : concreteValuationMap (concreteRelativeFixedField K hSH)
      (Additive.ofMul p) = 1) :
    (concreteLocalHenselianValuation K).IsPrimeElement S
      (concreteRelativeFixedUnit K H.field S.field hSH p) := by
  let LH := concreteRelativeFixedField K hSH
  let LS := concreteAbstractFixedField K S.field
  letI : FiniteDimensional K LS :=
    concreteAbstractFixedField_finiteDimensional K S.field S.finite
  letI : ValuativeRel LS := by
    change ValuativeRel LH
    infer_instance
  letI : TopologicalSpace LS := by
    change TopologicalSpace LH
    infer_instance
  letI : IsNonarchimedeanLocalField LS := by
    change IsNonarchimedeanLocalField LH
    infer_instance
  letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LS) := by
    change (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH)
    infer_instance
  let iLH : LH →ₐ[K] SeparableClosure K := LH.val.restrictScalars K
  letI : IsScalarTower K LH (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (iLH.commutes x).symm)
  letI : Algebra.IsSeparable K LH :=
    Algebra.isSeparable_tower_bot_of_isSeparable K LH (SeparableClosure K)
  letI : IsIntegralClosure 𝒪[LH] 𝒪[K] LH :=
    localField_isIntegralClosure K LH
  letI : IsIntegralClosure 𝒪[LS] 𝒪[K] LS := by
    change IsIntegralClosure 𝒪[LH] 𝒪[K] LH
    infer_instance
  have hprime := concreteFixedField_valuationOne_isPrimeElement K S p hp
  change (concreteLocalHenselianValuation K).IsPrimeElement S
    (concreteAbstractFixedUnits K S.field (Additive.ofMul p)) at hprime
  convert hprime using 1

end NT0347Scratch

#print axioms NT0347Scratch.concreteRelativeFixedField_valuationOne_isPrime

/-! ===== inlined from `nt0347_prime_coefficient_bridge.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The transported fixed coefficient is the concrete relative fixed-field
unit represented by the transported field element. -/
theorem concreteFixedField_fixedCoefficientEquiv_eq_relativeFixedUnit
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup)
      (p : (concreteAbstractFixedField F S)ˣ),
      concreteFixedField_fixedCoefficientEquiv K H T hTH e S hST
          (concreteAbstractFixedUnits F S (Additive.ofMul p)) =
        concreteRelativeFixedUnit K H T hTH
          (Units.mapEquiv
            (fixedFieldEquiv_of_subgroupTransport e.toRingEquiv H.toSubgroup
              (concreteFixedFieldAbsoluteEquiv K H e)
              (by intro τ x; change e (τ (e.symm (e x))) = e (τ x)
                  rw [e.symm_apply_apply])
              S.toSubgroup T.toSubgroup hTH hST).toMulEquiv p) := by
  dsimp only
  intro e S hST p
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  rw [concreteFixedField_fixedCoefficientEquiv_coe K H T hTH e S hST]
  rw [concreteAbstractFixedUnits_coe]
  rfl

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_fixedCoefficientEquiv_eq_relativeFixedUnit

/-! ===== inlined from `nt0347_intrinsic_prime_norm_value.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory

/-- The relative norm from an arbitrary finite concrete fixed field to the
actual base field is its ordinary field norm, also for nonnormal fields. -/
theorem concreteBase_relativeNorm_fixedUnit_eq_fieldNorm
    (F : Type) [Field F]
    (S : ClosedSubgroup (concreteAbsoluteGalois F))
    (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
    [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
    [Finite ((baseField (concreteAbsoluteGalois F)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois F)) S
        (le_baseField S))]
    [FiniteDimensional F (concreteAbstractFixedField F S)]
    (p : (concreteAbstractFixedField F S)ˣ) :
    relativeNorm (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field S hS
        (concreteAbstractFixedUnits F S (Additive.ofMul p)) =
      concreteBaseUnitsEquivFixed F
        (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p)) := by
  have hbase : (concreteFiniteAbstractBase F).field =
      baseField (concreteAbsoluteGalois F) := concreteAbsoluteBase_eq_base F
  have htransport := relativeNorm_coe_eq_of_closedSubgroup_eq
    (concreteAbsoluteUnits F)
    (concreteFiniteAbstractBase F).field
    (baseField (concreteAbsoluteGalois F)) S S
    hS
    (le_baseField S) hbase rfl
    (concreteAbstractFixedUnits F S (Additive.ofMul p))
    (concreteAbstractFixedUnits F S (Additive.ofMul p)) rfl
  have hnorm := concreteNormToBase_eq F S p
  apply Subtype.ext
  calc
    ((relativeNorm (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field S hS
        (concreteAbstractFixedUnits F S (Additive.ofMul p))).1 :
        Additive (SeparableClosure F)ˣ) =
      ((normToBase (concreteAbsoluteUnits F) S
        (concreteAbstractFixedUnits F S (Additive.ofMul p))).1 :
        Additive (SeparableClosure F)ˣ) := htransport
    _ = _ := by
      simpa only [concreteBaseUnitsEquivFixed, AddEquiv.trans_apply,
        AddEquiv.addSubgroupCongr_apply, normUnits] using
        congrArg Subtype.val hnorm

end NT0347Scratch

#print axioms NT0347Scratch.concreteBase_relativeNorm_fixedUnit_eq_fieldNorm

/-! ===== inlined from `nt0347_transported_prime_norm_value.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory

/-- A fixed-field norm square sends an actual unit norm to the norm of its
transported relative fixed-field unit, including the nonnormal case. -/
theorem concreteFixedField_relativeNorm_transportedFieldUnit
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H T hTH)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
      [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
      [Finite ((baseField (concreteAbsoluteGalois F)).toSubgroup ⧸
        extensionSubgroup (baseField (concreteAbsoluteGalois F)) S
          (le_baseField S))]
      [FiniteDimensional F (concreteAbstractFixedField F S)]
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup)
      (p : (concreteAbstractFixedField F S)ˣ),
      relativeNorm (concreteAbsoluteUnits K) H T hTH
        (concreteRelativeFixedUnit K H T hTH
          (Units.mapEquiv
            (fixedFieldEquiv_of_subgroupTransport e.toRingEquiv H.toSubgroup
              (concreteFixedFieldAbsoluteEquiv K H e)
              (by intro τ x; change e (τ (e.symm (e x))) = e (τ x)
                  rw [e.symm_apply_apply])
              S.toSubgroup T.toSubgroup hTH hST).toMulEquiv p)) =
        concreteAbstractFixedUnits K H
          (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p)) := by
  dsimp only
  intro e S hS hfinite hfiniteAbs hdim hST p
  let F := concreteAbstractFixedField K H
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  have hsquare := concreteFixedField_relativeNorm_square K H T hTH
    e S hS hST (concreteAbstractFixedUnits F S (Additive.ofMul p))
  have hsource := concreteBase_relativeNorm_fixedUnit_eq_fieldNorm
    F S hS p
  have htarget := concreteFixedField_fixedCoefficientEquiv_eq_relativeFixedUnit
    K H T hTH e S hST p
  rw [hsource, htarget] at hsquare
  have hbase : concreteFixedField_baseCoefficientEquiv K H
      (concreteBaseUnitsEquivFixed F
        (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p))) =
      concreteAbstractFixedUnits K H
        (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p)) := by
    change concreteAbstractFixedUnits K H
      ((concreteBaseUnitsEquivFixed F).symm
        ((concreteBaseUnitsEquivFixed F)
          (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p)))) = _
    rw [AddEquiv.symm_apply_apply]
  exact hsquare.symm.trans hbase

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_relativeNorm_transportedFieldUnit

/-! ===== inlined from `nt0347_frobenius_norm_transport.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedFieldFrobeniusFixedFieldEquiv_normUnits
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        ∀ p : (concreteAbstractFixedField F
          ((localResidueDatum F).frobeniusFixedField
            ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
              (localResidueDatum F)) JF hJF σ))ˣ,
        normUnits F _ (Units.mapEquiv
          (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ).toMulEquiv p) =
          normUnits F _ p := by
  dsimp only
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  intro σ p
  let S := (localResidueDatum F).frobeniusFixedField
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let LF := concreteAbstractFixedField F S
  let LH := concreteRelativeFixedField K hTH
  let φ := concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ
  have hcomm : RingHom.comp (algebraMap F LH) (RingEquiv.refl F).toRingHom =
      RingHom.comp φ.toRingHom (algebraMap F LF) := by
    apply RingHom.ext
    intro x
    apply LH.val.injective
    change (x : SeparableClosure K) = e (algebraMap F (SeparableClosure F) x)
    exact (e.commutes x).symm
  simpa using normUnits_mapEquiv F LF F LH (RingEquiv.refl F) φ hcomm p
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedFieldFrobeniusFixedFieldEquiv_normUnits

/-! ===== inlined from `nt0347_selected_transported_norm.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The selected Frobenius norm square gives the exact ambient relative norm
of the transported intrinsic prime, expressed as the actual field norm. -/
theorem concreteFixedField_selectedFrobenius_relativeNorm
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)],
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        let S := (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ
        let T := (localResidueDatum K).frobeniusFixedField
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
          (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
        let hTH := (localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
          (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
        letI : FiniteDimensional F (concreteAbstractFixedField F S) :=
          concreteAbstractFixedField_finiteDimensional F S
            ((localResidueDatum F).frobeniusFixedField_absoluteFinite
              (concreteFiniteAbstractBase F) JF hJF σ)
        letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field T hTH) :=
          (localResidueDatum K).frobeniusFixedField_finite
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
        ∀ p : (concreteAbstractFixedField F S)ˣ,
          relativeNorm (concreteAbsoluteUnits K) H.field T hTH
            (concreteRelativeFixedUnit K H.field T hTH
              (Units.mapEquiv
                (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ).toMulEquiv p)) =
          concreteAbstractFixedUnits K H.field
            (Additive.ofMul
              (normUnits F (concreteRelativeFixedField K hTH)
                (Units.mapEquiv
                  (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ).toMulEquiv p))) := by
  dsimp only
  intro e hfinite σ p
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  let S := (localResidueDatum F).frobeniusFixedField
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  let hST := concreteFixedFieldFrobeniusTransport_absolute_mem_iff K H J hJH e σ
  let hS := (localResidueDatum F).frobeniusFixedField_le
    ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)) JF hJF σ
  let hT := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
    (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase F).field S hS) :=
    (localResidueDatum F).frobeniusFixedField_finite
      ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)) JF hJF σ
  letI : Finite ((baseField (concreteAbsoluteGalois F)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois F)) S
        (le_baseField S)) :=
    (localResidueDatum F).frobeniusFixedField_absoluteFinite
      (concreteFiniteAbstractBase F) JF hJF σ
  letI : FiniteDimensional F (concreteAbstractFixedField F S) :=
    concreteAbstractFixedField_finiteDimensional F S
      ((localResidueDatum F).frobeniusFixedField_absoluteFinite
        (concreteFiniteAbstractBase F) JF hJF σ)
  letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field T hT) :=
    (localResidueDatum K).frobeniusFixedField_finite
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
      (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
  have h := concreteFixedField_relativeNorm_transportedFieldUnit
    K H.field T hT e S hS hST p
  have hnorm := concreteFixedFieldFrobeniusFixedFieldEquiv_normUnits
    K H J hJH e σ p
  rw [hnorm]
  change
    relativeNorm (concreteAbsoluteUnits K) H.field T hT
      (concreteRelativeFixedUnit K H.field T hT
        (Units.mapEquiv
          (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ).toMulEquiv p)) =
      concreteAbstractFixedUnits K H.field
        (Additive.ofMul (normUnits F (concreteAbstractFixedField F S) p))
  · simpa only [concreteFixedFieldFrobeniusFixedFieldEquiv] using h

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_selectedFrobenius_relativeNorm

/-! ===== inlined from `nt0347_selected_ambient_eval.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- At an actual Frobenius lift, the ambient norm-residue symbol of the
norm of a valuation-one relative fixed-field unit is its Frobenius class. -/
theorem concreteFixedField_selectedFrobenius_primeNorm_of_valuationOne
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸
      extensionSubgroup H.field J hJH)]
    (σ : (localResidueDatum K).FrobeniusElements
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH)
    (p : (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))ˣ)
    [FiniteDimensional K (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))]
    [ValuativeRel (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))]
    [TopologicalSpace (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))]
    [IsNonarchimedeanLocalField (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteRelativeFixedField K
        ((localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)))]
    (hp : concreteValuationMap (concreteRelativeFixedField K
      ((localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ))
      (Additive.ofMul p) = 1)
    (hnorm :
      let S := (localResidueDatum K).frobeniusFixedField
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      let hSH := (localResidueDatum K).frobeniusFixedField_le
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      let F := concreteAbstractFixedField K H.field
      let LH := concreteRelativeFixedField K hSH
      letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field S hSH) :=
        (localResidueDatum K).frobeniusFixedField_finite
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
      letI : FiniteDimensional F LH :=
        concreteRelativeFixedField_finiteDimensional K H.field S hSH
          ((localResidueDatum K).frobeniusFixedField_finite
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)
      relativeNorm (concreteAbsoluteUnits K) H.field S hSH
        (concreteRelativeFixedUnit K H.field S hSH p) =
      concreteAbstractFixedUnits K H.field
        (Additive.ofMul (normUnits F LH p))) :
    let S := (localResidueDatum K).frobeniusFixedField
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
    let hSH := (localResidueDatum K).frobeniusFixedField_le
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ
    let F := concreteAbstractFixedField K H.field
    let LH := concreteRelativeFixedField K hSH
    letI : FiniteDimensional F LH :=
      concreteRelativeFixedField_finiteDimensional K H.field S hSH
        ((localResidueDatum K).frobeniusFixedField_finite
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)
    (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      H ⟨J, hJH, hJnormal, hJfinite⟩
      (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (concreteAbstractFixedUnits K H.field
          (Additive.ofMul (normUnits F LH p)))) =
      Additive.ofMul (Abelianization.of
        ((localResidueDatum K).frobeniusRestriction
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH σ)) := by
  dsimp only
  let D := localResidueDatum K
  let S := D.frobeniusFixedField (H.toFiniteResidueAbstractField D) J hJH σ
  let hSH := D.frobeniusFixedField_le (H.toFiniteResidueAbstractField D) J hJH σ
  let LH := concreteRelativeFixedField K hSH
  let F := concreteAbstractFixedField K H.field
  letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field S hSH) :=
    D.frobeniusFixedField_finite (H.toFiniteResidueAbstractField D) J hJH σ
  letI : FiniteDimensional F LH :=
    concreteRelativeFixedField_finiteDimensional K H.field S hSH
      (D.frobeniusFixedField_finite (H.toFiniteResidueAbstractField D) J hJH σ)
  let π := concreteRelativeFixedUnit K H.field S hSH p
  have hpPrime : (concreteLocalHenselianValuation K).IsPrimeElement
      ⟨S, D.frobeniusFixedField_absoluteFinite H J hJH σ⟩ π :=
    concreteRelativeFixedField_valuationOne_isPrime K H
      ⟨S, D.frobeniusFixedField_absoluteFinite H J hJH σ⟩ hSH p hp
  have hnormClass :
      finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (relativeNorm (concreteAbsoluteUnits K) H.field S hSH π) =
      finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
        (concreteAbstractFixedUnits K H.field
          (Additive.ofMul (normUnits F LH p))) :=
    congrArg (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH) hnorm
  exact concreteFixedField_selectedFrobenius_primeNorm K H J hJH
    (D.frobeniusRestriction (H.toFiniteResidueAbstractField D) J hJH σ)
    σ rfl p π hpPrime hnormClass

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_selectedFrobenius_primeNorm_of_valuationOne

/-! ===== inlined from `nt0347_selected_ambient_transport_eval.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- An intrinsic Frobenius fixed-field unit whose transported valuation is one
has the expected ambient Artin value at its field norm. -/
theorem concreteFixedField_selectedFrobenius_transportedPrimeNorm
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)],
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        let S := (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ
        let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
        let T := (localResidueDatum K).frobeniusFixedField
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let hTH := (localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let LF := concreteAbstractFixedField F S
        let LH := concreteRelativeFixedField K hTH
        letI : FiniteDimensional F LF :=
          concreteAbstractFixedField_finiteDimensional F S
            ((localResidueDatum F).frobeniusFixedField_absoluteFinite
              (concreteFiniteAbstractBase F) JF hJF σ)
        letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field T hTH) :=
          (localResidueDatum K).frobeniusFixedField_finite
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        letI : FiniteDimensional K LH :=
          concreteAbstractFixedField_finiteDimensional K T
            ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
        letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
        letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
        letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
        letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
          finiteExtensionSpectralHasExtension K LH
        ∀ p : LFˣ,
          concreteValuationMap LH
            (Additive.ofMul (Units.mapEquiv
              (concreteFixedFieldFrobeniusFixedFieldEquiv
                K H J hJH e σ).toMulEquiv p)) = 1 →
          (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
            (concreteLocalHenselianValuation K)
            (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
            H ⟨J, hJH, hJnormal, hJfinite⟩
            (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
              (concreteAbstractFixedUnits K H.field
                (Additive.ofMul (normUnits F LH
                  (Units.mapEquiv
                    (concreteFixedFieldFrobeniusFixedFieldEquiv
                      K H J hJH e σ).toMulEquiv p))))) =
          Additive.ofMul (Abelianization.of
            ((localResidueDatum K).frobeniusRestriction
              (H.toFiniteResidueAbstractField (localResidueDatum K))
              J hJH τ)) := by
  dsimp only
  intro e hfinite σ p hp
  let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let LH := concreteRelativeFixedField K hTH
  letI : FiniteDimensional K LH :=
    concreteAbstractFixedField_finiteDimensional K T
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
  letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
  letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
  letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
  letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralHasExtension K LH
  have hnorm := concreteFixedField_selectedFrobenius_relativeNorm
    K H J hJH e σ p
  exact concreteFixedField_selectedFrobenius_primeNorm_of_valuationOne
    K H J hJH (concreteFixedFieldFrobeniusTransport K H J hJH e σ)
    (Units.mapEquiv
      (concreteFixedFieldFrobeniusFixedFieldEquiv K H J hJH e σ).toMulEquiv p)
    hp hnorm

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedField_selectedFrobenius_transportedPrimeNorm

/-! ===== inlined from `nt0347_frobenius_restriction_transport.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

theorem concreteFixedField_frobeniusRestriction_transport
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
        concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        (QuotientGroup.congr _ _
          (concreteFixedFieldBaseEquivAmbient K H.field e)
          (by
            ext τ
            constructor
            · rintro ⟨ρ, hρ, rfl⟩
              exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).1 hρ
            · intro hτ
              let ρ := (concreteFixedFieldBaseEquivAmbient K H.field e).symm τ
              refine ⟨ρ, ?_, by simp [ρ]⟩
              exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).2
                (by
                  change ((concreteFixedFieldBaseEquivAmbient K H.field e) ρ).1 ∈ J
                  rw [show (concreteFixedFieldBaseEquivAmbient K H.field e) ρ = τ from
                    (concreteFixedFieldBaseEquivAmbient K H.field e).apply_symm_apply τ]
                  exact hτ)))
          ((localResidueDatum F).frobeniusRestriction
            ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
              (localResidueDatum F)) JF hJF σ) =
          (localResidueDatum K).frobeniusRestriction
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
            (concreteFixedFieldFrobeniusTransport K H J hJH e σ) := by
  dsimp only
  intro e σ
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF : JF.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base F _
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  let ψ := concreteFixedFieldBaseEquivAmbient K H.field e
  let η := concreteFixedFieldInertiaQuotientEquiv K H J hJH e
  have hsquare := quotient_transport_restriction ψ
    ((localResidueDatum F).extensionInertiaWithin
      (concreteFiniteAbstractBase F).field JF hJF)
    (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)
    ((localResidueDatum K).extensionInertiaWithin H.field J hJH)
    (extensionSubgroup H.field J hJH)
    inf_le_left inf_le_left
    (concreteFixedField_extensionInertia_map_baseEquiv K H J hJH e)
    (by
      ext τ
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).1 hρ
      · intro hτ
        let ρ := ψ.symm τ
        refine ⟨ρ, ?_, by simp [ρ]⟩
        exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).2
          (by
            change (ψ ρ).1 ∈ J
            rw [show ψ ρ = τ from ψ.apply_symm_apply τ]
            exact hτ)) σ.1
  exact hsquare.symm
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_frobeniusRestriction_transport

/-! ===== inlined from `nt0347_quotient_consistent.lean` ===== -/


set_option maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

namespace NT0347Scratch

open ClassFormation LocalClassFieldTheory CyclicCohomology

/-- The intrinsic relative Galois quotient is the quotient of the ambient
fixing subgroup by the upper fixing subgroup. -/
noncomputable def concreteFixedFieldQuotientEquiv
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    [hJnormal : (extensionSubgroup H J hJH).Normal] :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
    let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
    letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
      concreteFixedField_extension_normal K H J hJH e
    ((SeparableClosure F ≃ₐ[F] SeparableClosure F) ⧸
        (AlgHom.fieldRange i).fixingSubgroup) ≃*
      (H.toSubgroup ⧸ extensionSubgroup H J hJH) := by
  dsimp only
  let F := concreteAbstractFixedField K H
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  intro e
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let φ := concreteFixedFieldAbsoluteEquiv K H e
  let q := (QuotientGroup.mk' (extensionSubgroup H J hJH)).comp
    φ.toMonoidHom
  have hker : q.ker = (AlgHom.fieldRange i).fixingSubgroup := by
    ext σ
    change QuotientGroup.mk (φ σ) = 1 ↔
      σ ∈ (AlgHom.fieldRange i).fixingSubgroup
    rw [QuotientGroup.eq_one_iff]
    exact (concreteFixedField_extension_mem_iff K H J hJH e σ).symm
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H J hJH e
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨σ, rfl⟩ := φ.surjective z
    exact ⟨σ, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hsurj)

theorem concreteFixedFieldQuotientEquiv_mk
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    [hJnormal : (extensionSubgroup H J hJH).Normal] :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F),
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
        concreteFixedField_extension_normal K H J hJH e
      concreteFixedFieldQuotientEquiv K H J hJH e
          (QuotientGroup.mk σ) =
        QuotientGroup.mk (concreteFixedFieldAbsoluteEquiv K H e σ) := by
  dsimp only
  intro e σ
  rfl

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldQuotientEquiv
#print axioms NT0347Scratch.concreteFixedFieldQuotientEquiv_mk

/-! ===== inlined from `nt0347_intrinsic_finite_consistent.lean` ===== -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 5000000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology

theorem concreteFixedField_intrinsicFinite
    (K : Type) [Field K]
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    [hJnormal : (extensionSubgroup H J hJH).Normal]
    [hJfinite : Finite (H.toSubgroup ⧸ extensionSubgroup H J hJH)] :
    let F := concreteAbstractFixedField K H
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) := by
  dsimp only
  intro e
  let F := concreteAbstractFixedField K H
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  haveI : Finite (
      (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⧸
        (AlgHom.fieldRange i).fixingSubgroup) :=
    Finite.of_equiv _
      (concreteFixedFieldQuotientEquiv K H J hJH e).symm.toEquiv
  let φ : (⊤ : Subgroup (concreteAbsoluteGalois F)) ≃*
      concreteAbsoluteGalois F := Subgroup.topEquiv
  have hmap :
      (i.fieldRange.fixingSubgroup.subgroupOf ⊤).map φ.toMonoidHom =
        i.fieldRange.fixingSubgroup := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, trivial⟩, hx, rfl⟩
  haveI : Finite ((⊤ : Subgroup (concreteAbsoluteGalois F)) ⧸
      i.fieldRange.fixingSubgroup.subgroupOf ⊤) :=
    Finite.of_equiv _
      (QuotientGroup.congr _ _ φ hmap).symm.toEquiv
  have hbase : (concreteFiniteAbstractBase F).field.toSubgroup =
      (⊤ : Subgroup (concreteAbsoluteGalois F)) := by
    rw [show (concreteFiniteAbstractBase F).field =
      concreteAbsoluteBase F from rfl, concreteAbsoluteBase_eq_base]
    rfl
  let Ψ : (concreteFiniteAbstractBase F).field.toSubgroup ≃*
      (⊤ : Subgroup (concreteAbsoluteGalois F)) :=
    { toFun := fun x => ⟨x.1, trivial⟩
      invFun := fun x => ⟨x.1, hbase.symm ▸ x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun x y => Subtype.ext rfl }
  have hJmap : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).map
      Ψ.toMonoidHom = i.fieldRange.fixingSubgroup.subgroupOf ⊤ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.1, hbase.symm ▸ x.2⟩, hx, Subtype.ext rfl⟩
  exact Finite.of_equiv _
    (QuotientGroup.congr _ _ Ψ hJmap).symm.toEquiv
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_intrinsicFinite

/-! ===== inlined from `nt0347_selected_actual_goal.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

theorem concreteFixedField_intrinsicArtinValue_surjective
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
          concreteFixedField_intrinsicFinite K H.field J hJH e
      ∀ q : (concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF,
      ∃ x : FiniteNormQuotient (concreteAbsoluteUnits F)
          (concreteFiniteAbstractBase F).field JF hJF,
        (localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
          (concreteLocalHenselianValuation F)
          (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
          (concreteFiniteAbstractBase F) ⟨JF, hJF, inferInstance, inferInstance⟩ x =
            Additive.ofMul (Abelianization.of q) := by
  dsimp only
  intro e q
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
      concreteFixedField_intrinsicFinite K H.field J hJH e
  exact (localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
    (concreteLocalHenselianValuation F)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
    (concreteFiniteAbstractBase F)
    (⟨JF, hJF, inferInstance, inferInstance⟩ :
      FiniteGaloisSubextension (concreteFiniteAbstractBase F).field) |>.surjective
      (Additive.ofMul (Abelianization.of q))
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_intrinsicArtinValue_surjective

/-! ===== inlined from `nt0347_selected_quotient_frob.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel

/-- The finite intrinsic and ambient Galois quotients coincide by the
fixed-field equivalence of absolute Galois groups. -/
noncomputable def concreteFixedField_extensionQuotientEquiv
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) ≃*
        (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH) := by
  dsimp only
  intro e
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  let ψ := concreteFixedFieldBaseEquivAmbient K H.field e
  have hJ : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).map
      ψ.toMonoidHom = extensionSubgroup H.field J hJH := by
    ext τ
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).1 hρ
    · intro hτ
      let ρ := ψ.symm τ
      refine ⟨ρ, ?_, by simp [ρ]⟩
      exact (concreteFixedField_extension_mem_iff K H.field J hJH e ρ.1).2
        (by
          change (ψ ρ).1 ∈ J
          rw [show ψ ρ = τ from ψ.apply_symm_apply τ]
          exact hτ)
  exact QuotientGroup.congr _ _ ψ hJ
/-- The chosen quotient equivalence sends the selected intrinsic Frobenius
class to the selected ambient Frobenius class. -/
theorem concreteFixedField_extensionQuotientEquiv_frobenius
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
      concreteFixedField_extensionQuotientEquiv K H J hJH e
        ((localResidueDatum F).frobeniusRestriction
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ) =
      (localResidueDatum K).frobeniusRestriction
        (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH
        (concreteFixedFieldFrobeniusTransport K H J hJH e σ) := by
  dsimp only
  intro e σ
  exact concreteFixedField_frobeniusRestriction_transport K H J hJH e σ

end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_extensionQuotientEquiv_frobenius

/-! ===== inlined from `NT0347SelectedComparison.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The intrinsic and ambient Artin symbols agree on one selected
Frobenius prime transported between the two concrete fixed fields. -/
theorem concreteFixedField_selectedPrime_artinComparison
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)],
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        let S := (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ
        let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
        let T := (localResidueDatum K).frobeniusFixedField
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let hTH := (localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let LF := concreteAbstractFixedField F S
        let LH := concreteRelativeFixedField K hTH
        letI : FiniteDimensional F LF :=
          concreteAbstractFixedField_finiteDimensional F S
            ((localResidueDatum F).frobeniusFixedField_absoluteFinite
              (concreteFiniteAbstractBase F) JF hJF σ)
        letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field T hTH) :=
          (localResidueDatum K).frobeniusFixedField_finite
            (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        letI : FiniteDimensional K LH :=
          concreteAbstractFixedField_finiteDimensional K T
            ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
        letI : NontriviallyNormedField LF := finiteExtensionSpectralNormedField F LF
        letI : ValuativeRel LF := finiteExtensionSpectralValuativeRel F LF
        letI : IsNonarchimedeanLocalField LF := finiteExtensionSpectralLocalField F LF
        letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation LF) :=
          finiteExtensionSpectralHasExtension F LF
        letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
        letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
        letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
        letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
          finiteExtensionSpectralHasExtension K LH
        ∀ p : LFˣ,
          concreteValuationMap LF (Additive.ofMul p) = 1 →
          concreteValuationMap LH
            (Additive.ofMul (Units.mapEquiv
              (concreteFixedFieldFrobeniusFixedFieldEquiv
                K H J hJH e σ).toMulEquiv p)) = 1 →
          (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
            (concreteLocalHenselianValuation K)
            (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
            H ⟨J, hJH, hJnormal, hJfinite⟩
            (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
              (concreteAbstractFixedUnits K H.field
                (Additive.ofMul (normUnits F LH
                  (Units.mapEquiv
                    (concreteFixedFieldFrobeniusFixedFieldEquiv
                      K H J hJH e σ).toMulEquiv p))))) =
          (concreteFixedField_extensionQuotientEquiv K H J hJH e).abelianizationCongr
            ((localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
              (concreteLocalHenselianValuation F)
              (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
              (concreteFiniteAbstractBase F)
              ⟨JF, hJF, inferInstance, inferInstance⟩
              (finiteNormClass (concreteAbsoluteUnits F)
                (concreteFiniteAbstractBase F).field JF hJF
                (concreteBaseUnitsEquivFixed F (Additive.ofMul (normUnits F LF p))))) := by
  dsimp only
  intro e hfinite σ p hpF hpK
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) := hfinite
  let D := localResidueDatum F
  let B := concreteFiniteAbstractBase F
  let q := D.frobeniusRestriction (B.toFiniteResidueAbstractField D) JF hJF σ
  let EF : FiniteGaloisSubextension B.field :=
    ⟨JF, hJF, inferInstance, inferInstance⟩
  let S := D.frobeniusFixedField (B.toFiniteResidueAbstractField D) JF hJF σ
  let LF := concreteAbstractFixedField F S
  let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let LH := concreteRelativeFixedField K hTH
  letI : FiniteDimensional F LF :=
    concreteAbstractFixedField_finiteDimensional F S
      (D.frobeniusFixedField_absoluteFinite B JF hJF σ)
  letI : FiniteDimensional K LH :=
    concreteAbstractFixedField_finiteDimensional K T
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
  letI : NontriviallyNormedField LF := finiteExtensionSpectralNormedField F LF
  letI : ValuativeRel LF := finiteExtensionSpectralValuativeRel F LF
  letI : IsNonarchimedeanLocalField LF := finiteExtensionSpectralLocalField F LF
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation LF) :=
    finiteExtensionSpectralHasExtension F LF
  letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
  letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
  letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
  letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralHasExtension K LH
  letI : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field T hTH) :=
    (localResidueDatum K).frobeniusFixedField_finite
      (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  have hF := concrete_selectedFrobenius_primeNorm_of_valuationOne
    F EF q σ rfl p hpF
  have hK := concreteFixedField_selectedFrobenius_transportedPrimeNorm
    K H J hJH e σ p hpK
  have hq := concreteFixedField_extensionQuotientEquiv_frobenius
    K H J hJH e σ
  rw [hK, hF]
  rw [← hq]
  exact (abelianizationCongr_of
    (concreteFixedField_extensionQuotientEquiv K H J hJH e) q).symm
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_selectedPrime_artinComparison

/-! ===== inlined from `nt0347_fixed_norm_quotient.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
noncomputable section

noncomputable def concreteFixedField_finiteNormQuotientEquiv
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H T hTH)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
      [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup),
      FiniteNormQuotient (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field S hS ≃+
      FiniteNormQuotient (concreteAbsoluteUnits K) H T hTH := by
  dsimp only
  let F := concreteAbstractFixedField K H
  intro e S hS hfinite hST
  let u := concreteFixedField_baseCoefficientEquiv K H
  let v := concreteFixedField_fixedCoefficientEquiv K H T hTH e S hST
  exact normQuotientEquiv_of_square u v
    (relativeNorm (concreteAbsoluteUnits F)
      (concreteFiniteAbstractBase F).field S hS)
    (relativeNorm (concreteAbsoluteUnits K) H T hTH)
    (concreteFixedField_relativeNorm_square K H T hTH e S hS hST)

theorem concreteFixedField_finiteNormQuotientEquiv_class
    (K : Type) [Field K]
    (H T : ClosedSubgroup (concreteAbsoluteGalois K))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H T hTH)] :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (S : ClosedSubgroup (concreteAbsoluteGalois F))
      (hS : S.toSubgroup ≤ (concreteFiniteAbstractBase F).field.toSubgroup)
      [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field S hS)]
      (hST : ∀ τ : concreteAbsoluteGalois F, τ ∈ S.toSubgroup ↔
        (concreteFixedFieldAbsoluteEquiv K H e τ).1 ∈ T.toSubgroup),
      ∀ (a : ambientFixedAddSubgroup (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field),
      concreteFixedField_finiteNormQuotientEquiv K H T hTH e S hS hST
        (finiteNormClass (concreteAbsoluteUnits F)
          (concreteFiniteAbstractBase F).field S hS a) =
        finiteNormClass (concreteAbsoluteUnits K) H T hTH
          (concreteFixedField_baseCoefficientEquiv K H a) := by
  dsimp only
  intro e S hS hfinite hST a
  rfl
end
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_finiteNormQuotientEquiv
#print axioms NT0347Scratch.concreteFixedField_finiteNormQuotientEquiv_class

/-! ===== inlined from `NT0347NormTransportTarget.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The quotient equivalence sends the ordinary norm of a selected
intrinsic prime to the ordinary norm of its transported ambient prime. -/
theorem concreteFixedField_selectedNormClass_transport
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      ∀ [Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF)],
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
        let S := (localResidueDatum F).frobeniusFixedField
          ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) JF hJF σ
        let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
        let T := (localResidueDatum K).frobeniusFixedField
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let hTH := (localResidueDatum K).frobeniusFixedField_le
          (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
        let LF := concreteAbstractFixedField F S
        let LH := concreteRelativeFixedField K hTH
        letI : FiniteDimensional F LF :=
          concreteAbstractFixedField_finiteDimensional F S
            ((localResidueDatum F).frobeniusFixedField_absoluteFinite
              (concreteFiniteAbstractBase F) JF hJF σ)
        letI : FiniteDimensional K LH :=
          concreteAbstractFixedField_finiteDimensional K T
            ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
        ∀ p : LFˣ,
          concreteFixedField_finiteNormQuotientEquiv
            K H.field J hJH e JF hJF
            (fun ρ => concreteFixedField_extension_mem_iff K H.field J hJH e ρ)
            (finiteNormClass (concreteAbsoluteUnits F)
              (concreteFiniteAbstractBase F).field JF hJF
              (concreteBaseUnitsEquivFixed F
                (Additive.ofMul (normUnits F LF p)))) =
          finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
            (concreteAbstractFixedUnits K H.field
              (Additive.ofMul (normUnits F LH
                (Units.mapEquiv
                  (concreteFixedFieldFrobeniusFixedFieldEquiv
                    K H J hJH e σ).toMulEquiv p)))) := by
  dsimp only
  intro e hfinite σ p
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) := hfinite
  let D := localResidueDatum F
  let B := concreteFiniteAbstractBase F
  let S := D.frobeniusFixedField (B.toFiniteResidueAbstractField D) JF hJF σ
  let LF := concreteAbstractFixedField F S
  let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let LH := concreteRelativeFixedField K hTH
  letI : FiniteDimensional F LF :=
    concreteAbstractFixedField_finiteDimensional F S
      (D.frobeniusFixedField_absoluteFinite B JF hJF σ)
  letI : FiniteDimensional K LH :=
    concreteAbstractFixedField_finiteDimensional K T
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
  have hclass := concreteFixedField_finiteNormQuotientEquiv_class
    K H.field J hJH e JF hJF
    (fun ρ => concreteFixedField_extension_mem_iff K H.field J hJH e ρ)
    (concreteBaseUnitsEquivFixed F (Additive.ofMul (normUnits F LF p)))
  have hnorm := concreteFixedFieldFrobeniusFixedFieldEquiv_normUnits
    K H J hJH e σ p
  rw [hnorm]
  have hbase :
      concreteFixedField_baseCoefficientEquiv K H.field
        (concreteBaseUnitsEquivFixed F
          (Additive.ofMul (normUnits F LF p))) =
      concreteAbstractFixedUnits K H.field
        (Additive.ofMul (normUnits F LF p)) := by
    change concreteAbstractFixedUnits K H.field
      ((concreteBaseUnitsEquivFixed F).symm
        ((concreteBaseUnitsEquivFixed F)
          (Additive.ofMul (normUnits F LF p)))) = _
    rw [AddEquiv.symm_apply_apply]
  rw [hbase] at hclass
  exact hclass
end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_selectedNormClass_transport

/-! ===== inlined from `NT0347FixedSigmaWitness.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- Every intrinsic Artin quotient class has a simultaneously selected
prime norm preimage, and its ambient value is the transported class. -/
theorem concreteFixedField_selectedPrime_normClassWitness
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
          concreteFixedField_intrinsicFinite K H.field J hJH e
      ∀ σ : (localResidueDatum F).FrobeniusElements
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF,
      let q := (localResidueDatum F).frobeniusRestriction
        ((concreteFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) JF hJF σ
      ∃ x : FiniteNormQuotient (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field JF hJF,
      (localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
        (concreteLocalHenselianValuation F)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
        (concreteFiniteAbstractBase F)
        ⟨JF, hJF, inferInstance, inferInstance⟩ x = Additive.ofMul (Abelianization.of q) ∧
      (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        H ⟨J, hJH, hJnormal, hJfinite⟩
        (concreteFixedField_finiteNormQuotientEquiv
          K H.field J hJH e JF hJF
          (fun τ => concreteFixedField_extension_mem_iff K H.field J hJH e τ) x) =
      Additive.ofMul
        ((concreteFixedField_extensionQuotientEquiv K H J hJH e).abelianizationCongr (Abelianization.of q)) := by
  dsimp only
  intro e σ
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
      concreteFixedField_intrinsicFinite K H.field J hJH e
  let D := localResidueDatum F
  let B := concreteFiniteAbstractBase F
  let EF : FiniteGaloisSubextension B.field :=
    ⟨JF, hJF, inferInstance, inferInstance⟩
  let q := D.frobeniusRestriction (B.toFiniteResidueAbstractField D) JF hJF σ
  let S := D.frobeniusFixedField (B.toFiniteResidueAbstractField D) JF hJF σ
  let LF := concreteAbstractFixedField F S
  let τ := concreteFixedFieldFrobeniusTransport K H J hJH e σ
  let T := (localResidueDatum K).frobeniusFixedField
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let hTH := (localResidueDatum K).frobeniusFixedField_le
    (H.toFiniteResidueAbstractField (localResidueDatum K)) J hJH τ
  let LH := concreteRelativeFixedField K hTH
  letI : FiniteDimensional F LF :=
    concreteAbstractFixedField_finiteDimensional F S
      (D.frobeniusFixedField_absoluteFinite B JF hJF σ)
  letI : FiniteDimensional K LH :=
    concreteAbstractFixedField_finiteDimensional K T
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite H J hJH τ)
  letI : NontriviallyNormedField LF := finiteExtensionSpectralNormedField F LF
  letI : ValuativeRel LF := finiteExtensionSpectralValuativeRel F LF
  letI : IsNonarchimedeanLocalField LF := finiteExtensionSpectralLocalField F LF
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation LF) :=
    finiteExtensionSpectralHasExtension F LF
  letI : NontriviallyNormedField LH := finiteExtensionSpectralNormedField K LH
  letI : ValuativeRel LH := finiteExtensionSpectralValuativeRel K LH
  letI : IsNonarchimedeanLocalField LH := finiteExtensionSpectralLocalField K LH
  letI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation LH) :=
    finiteExtensionSpectralHasExtension K LH
  obtain ⟨p, hpF, hpK⟩ :=
    concreteFixedFieldFrobenius_exists_simultaneousPrime K H J hJH e σ
  let x : FiniteNormQuotient (concreteAbsoluteUnits F) B.field JF hJF :=
    finiteNormClass (concreteAbsoluteUnits F) B.field JF hJF
      (concreteBaseUnitsEquivFixed F (Additive.ofMul (normUnits F LF p)))
  refine ⟨x, ?_, ?_⟩
  · exact concrete_selectedFrobenius_primeNorm_of_valuationOne
      F EF q σ rfl p hpF
  · have hnorm := concreteFixedField_selectedNormClass_transport
      K H J hJH e σ p
    have hcomparison := concreteFixedField_selectedPrime_artinComparison
      K H J hJH e σ p hpF hpK
    have hF := concrete_selectedFrobenius_primeNorm_of_valuationOne
      F EF q σ rfl p hpF
    have hnormSymbol := congrArg
      ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        H ⟨J, hJH, hJnormal, hJfinite⟩) hnorm
    have hFtransport := congrArg
      (concreteFixedField_extensionQuotientEquiv K H J hJH e).abelianizationCongr hF
    exact hnormSymbol.trans (hcomparison.trans hFtransport)
end NT0347Scratch

/-! ===== inlined from `NT0347AllClassGeneric.lean` ===== -/


set_option autoImplicit false
namespace NT0347Scratch

theorem comparison_of_selected_surjective
    {A B C D Q S : Type*}
    (u : A ≃ C) (s : A → B) (t : B → D) (v : C → D)
    (c : Q → C) (r : S → Q)
    (hc : Function.Surjective c) (hr : Function.Surjective r)
    (hw : ∀ σ : S, ∃ y : A,
      u y = c (r σ) ∧ t (s y) = v (c (r σ)))
    (x : A) : t (s x) = v (u x) := by
  obtain ⟨q, hq⟩ := hc (u x)
  obtain ⟨σ, hσ⟩ := hr q
  obtain ⟨y, hy, hty⟩ := hw σ
  have hyx : y = x := u.injective (hy.trans (by rw [hσ, hq]))
  subst y
  exact hty.trans (by rw [hσ, hq])

end NT0347Scratch
#print axioms NT0347Scratch.comparison_of_selected_surjective

/-! ===== inlined from `NT0347AllClassSquare.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology
open scoped ValuativeRel


/-- Intrinsic finite Artin reciprocity agrees with ambient finite Artin
reciprocity on every norm class of the fixed field. -/
theorem concreteFixedField_allNormClasses_artinComparison
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
          concreteFixedField_intrinsicFinite K H.field J hJH e
      ∀ x : FiniteNormQuotient (concreteAbsoluteUnits F)
        (concreteFiniteAbstractBase F).field JF hJF,
      (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        H ⟨J, hJH, hJnormal, hJfinite⟩
        (concreteFixedField_finiteNormQuotientEquiv
          K H.field J hJH e JF hJF
          (fun τ => concreteFixedField_extension_mem_iff K H.field J hJH e τ) x) =
      (concreteFixedField_extensionQuotientEquiv K H J hJH e).abelianizationCongr
        ((localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
          (concreteLocalHenselianValuation F)
          (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
          (concreteFiniteAbstractBase F)
          ⟨JF, hJF, inferInstance, inferInstance⟩ x) := by
  dsimp only
  intro e x
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
      concreteFixedField_intrinsicFinite K H.field J hJH e
  let D := localResidueDatum F
  let B := concreteFiniteAbstractBase F
  let EF : FiniteGaloisSubextension B.field :=
    ⟨JF, hJF, inferInstance, inferInstance⟩
  let u := (D.normResidueSymbol (concreteAbsoluteUnits F)
    (concreteLocalHenselianValuation F)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom F) B EF).toEquiv
  let s := concreteFixedField_finiteNormQuotientEquiv
    K H.field J hJH e JF hJF
    (fun τ => concreteFixedField_extension_mem_iff K H.field J hJH e τ)
  let t := (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
    (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
    H ⟨J, hJH, hJnormal, hJfinite⟩
  let v := (concreteFixedField_extensionQuotientEquiv
    K H J hJH e).abelianizationCongr
  let c : (B.field.toSubgroup ⧸ extensionSubgroup B.field JF hJF) →
      Additive (Abelianization
        (B.field.toSubgroup ⧸ extensionSubgroup B.field JF hJF)) :=
    fun q => Additive.ofMul (Abelianization.of q)
  let r := D.frobeniusRestriction (B.toFiniteResidueAbstractField D) JF hJF
  exact comparison_of_selected_surjective u s t v c r
    (by
      intro z
      obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective z.toMul
      exact ⟨q, congrArg Additive.ofMul hq⟩)
    (D.frobeniusRestriction_surjective
      (B.toFiniteResidueAbstractField D) JF hJF)
    (by
      intro σ
      exact concreteFixedField_selectedPrime_normClassWitness
        K H J hJH e σ) x
end NT0347Scratch

/-! ===== inlined from `NT0347NonnormalBaseNorm.lean` ===== -/


set_option autoImplicit false
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology KummerTheory
open LocalFieldTheory
set_option synthInstance.maxHeartbeats 500000

/-- Abstract relative norm for an arbitrary finite separable intermediate
field, identified with its ordinary field norm. -/
theorem relativeNorm_intermediateFieldUnit_eq_normUnits
    (K : Type) [Field K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K L)
        (concreteClosedFixingSubgroup_le_base K L))]
    (a : Lˣ) :
    relativeNorm (concreteAbsoluteUnits K)
      (concreteFiniteAbstractBase K).field
      (concreteClosedFixingSubgroup K L)
      (concreteClosedFixingSubgroup_le_base K L)
      (concreteIntermediateUnitsEquivFixed K L (Additive.ofMul a)) =
    concreteBaseUnitsEquivFixed K
      (Additive.ofMul (normUnits K L a)) := by
  have h := relativeNorm_intermediateFieldUnit_of_isSeparable K L a
  simpa only [concreteFiniteAbstractBase, normUnits] using h

end NT0347Scratch
#print axioms NT0347Scratch.relativeNorm_intermediateFieldUnit_eq_normUnits

/-! ===== inlined from `NT0347NonnormalNormClass.lean` ===== -/


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory

/-- Finite norm-class naturality for a nonnormal finite separable
intermediate field over the original base field. -/
theorem finiteNormClass_intermediateField_norm
    (K : Type) [Field K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (J J' : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJ : J.toSubgroup ≤ (concreteFiniteAbstractBase K).field.toSubgroup)
    (hJ' : J'.toSubgroup ≤ (concreteClosedFixingSubgroup K L).toSubgroup)
    (hL : (concreteClosedFixingSubgroup K L).toSubgroup ≤
      (concreteFiniteAbstractBase K).field.toSubgroup)
    (hJ'J : J'.toSubgroup ≤ J.toSubgroup)
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field J hJ)]
    [Finite ((concreteClosedFixingSubgroup K L).toSubgroup ⧸
      extensionSubgroup (concreteClosedFixingSubgroup K L) J' hJ')]
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K L) hL)]
    (a : Lˣ) :
    finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
      (concreteFiniteAbstractBase K).field (concreteClosedFixingSubgroup K L)
      J J' hJ hJ' hL hJ'J
      (finiteNormClass (concreteAbsoluteUnits K)
        (concreteClosedFixingSubgroup K L) J' hJ'
        (concreteIntermediateUnitsEquivFixed K L (Additive.ofMul a))) =
    finiteNormClass (concreteAbsoluteUnits K)
      (concreteFiniteAbstractBase K).field J hJ
      (concreteBaseUnitsEquivFixed K
        (Additive.ofMul (normUnits K L a))) := by
  rw [finiteReciprocityNaturalityNormMap_finiteNormClass]
  exact congrArg
    (finiteNormClass (concreteAbsoluteUnits K)
      (concreteFiniteAbstractBase K).field J hJ)
    (relativeNorm_intermediateFieldUnit_eq_normUnits K L a)

end NT0347Scratch
#print axioms NT0347Scratch.finiteNormClass_intermediateField_norm

/-! ===== inlined from `NT0347NonnormalAmbientNaturality.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory

/-- Ambient norm-residue naturality for an arbitrary finite separable
intermediate field over the actual base field. -/
theorem concreteIntermediateField_normResidue_naturality
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (J J' : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJ : J.toSubgroup ≤ (concreteFiniteAbstractBase K).field.toSubgroup)
    (hJ' : J'.toSubgroup ≤ (concreteClosedFixingSubgroup K L).toSubgroup)
    (hL : (concreteClosedFixingSubgroup K L).toSubgroup ≤
      (concreteFiniteAbstractBase K).field.toSubgroup)
    (hJ'J : J'.toSubgroup ≤ J.toSubgroup)
    [hJnormal : (extensionSubgroup (concreteFiniteAbstractBase K).field J hJ).Normal]
    [hJ'normal : (extensionSubgroup (concreteClosedFixingSubgroup K L) J' hJ').Normal]
    [hJfinite : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field J hJ)]
    [hJ'finite : Finite ((concreteClosedFixingSubgroup K L).toSubgroup ⧸
      extensionSubgroup (concreteClosedFixingSubgroup K L) J' hJ')]
    [hLfinite : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K L) hL)]
    [hLabsolute : Finite (((baseField (concreteAbsoluteGalois K)).toSubgroup) ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K))
        (concreteClosedFixingSubgroup K L)
        (le_baseField (concreteClosedFixingSubgroup K L)))]
    (a : Lˣ) :
    normResidueNaturalityAbelianizedRestriction
      (concreteFiniteAbstractBase K).field (concreteClosedFixingSubgroup K L)
      J J' hJ hJ' hL hJ'J
      ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        ⟨concreteClosedFixingSubgroup K L, hLabsolute⟩
        ⟨J', hJ', hJ'normal, hJ'finite⟩
        (finiteNormClass (concreteAbsoluteUnits K)
          (concreteClosedFixingSubgroup K L) J' hJ'
          (concreteIntermediateUnitsEquivFixed K L (Additive.ofMul a)))) =
    (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      (concreteFiniteAbstractBase K)
      ⟨J, hJ, hJnormal, hJfinite⟩
      (finiteNormClass (concreteAbsoluteUnits K)
        (concreteFiniteAbstractBase K).field J hJ
        (concreteBaseUnitsEquivFixed K
          (Additive.ofMul (normUnits K L a)))) := by
  let B := concreteFiniteAbstractBase K
  let H := concreteClosedFixingSubgroup K L
  let T : FiniteAbstractFieldExtension (concreteAbsoluteGalois K) :=
    { base := B
      field := ⟨H, hLabsolute⟩
      below := hL
      finiteQuotient := hLfinite }
  have h := DFunLike.congr_fun
    ((localResidueDatum K).normResidueNaturality_norm_restriction
      (concreteAbsoluteUnits K) (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      T J J' hJ hJ' hJ'J)
    (finiteNormClass (concreteAbsoluteUnits K) H J' hJ'
      (concreteIntermediateUnitsEquivFixed K L (Additive.ofMul a)))
  dsimp only [AddMonoidHom.comp_apply] at h
  change _ = (localResidueDatum K).normResidueSymbol
    (concreteAbsoluteUnits K) (concreteLocalHenselianValuation K)
    (concreteAbsoluteUnits_satisfiesClassFieldAxiom K) B
    ⟨J, hJ, hJnormal, hJfinite⟩
    (finiteReciprocityNaturalityNormMap (concreteAbsoluteUnits K)
      B.field H J J' hJ hJ' hL hJ'J
      (finiteNormClass (concreteAbsoluteUnits K) H J' hJ'
        (concreteIntermediateUnitsEquivFixed K L (Additive.ofMul a)))) at h
  rw [finiteNormClass_intermediateField_norm K L J J' hJ hJ' hL hJ'J a] at h
  exact h

end NT0347Scratch
#print axioms NT0347Scratch.concreteIntermediateField_normResidue_naturality

/-! ===== inlined from `NT0347NonnormalFiniteIndex.lean` ===== -/


set_option autoImplicit false
namespace NT0347Scratch
open ClassFormation CyclicCohomology

private theorem finiteQuotient_of_base_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    {H H' J : ClosedSubgroup G}
    (h : H = H')
    (p : J.toSubgroup ≤ H.toSubgroup)
    (p' : J.toSubgroup ≤ H'.toSubgroup)
    [Finite (H.toSubgroup ⧸ extensionSubgroup H J p)] :
    Finite (H'.toSubgroup ⧸ extensionSubgroup H' J p') := by
  subst H'
  have hp : p = p' := Subsingleton.elim _ _
  subst p'
  infer_instance

/-- A finite separable intermediate field has finite index in the
absolute Galois group, in the exact ambient form used by naturality. -/
theorem concreteIntermediateField_absoluteFinite
    (K : Type) [Field K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K))
        (concreteClosedFixingSubgroup K L)
        (le_baseField (concreteClosedFixingSubgroup K L))) := by
  exact finiteQuotient_of_base_eq (concreteAbsoluteBase_eq_base K)
    (concreteClosedFixingSubgroup_le_base K L)
    (le_baseField (concreteClosedFixingSubgroup K L))

end NT0347Scratch
#print axioms NT0347Scratch.concreteIntermediateField_absoluteFinite

/-! ===== inlined from `NT0347NonnormalQuotientAction.lean` ===== -/


set_option autoImplicit false
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology

/-- The ambient quotient action above a possibly nonnormal intermediate field
and the absolute quotient action agree on every common embedded element. -/
theorem concreteIntermediateField_quotientAction_mk
    (K : Type) [Field K]
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E]
    (H J' : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJ'H : J'.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J' hJ'H).Normal)
    (hEupper : ∀ x : E,
      (x : SeparableClosure K) ∈ concreteRelativeFixedField K hJ'H)
    (σ : H.toSubgroup) (x : E) :
    letI := hnormal
    (((concreteExtensionQuotientEquivGaloisGroup K H J' hJ'H hnormal
        (QuotientGroup.mk σ))
      ⟨(x : SeparableClosure K), hEupper x⟩ :
      concreteRelativeFixedField K hJ'H) : SeparableClosure K) =
    E.val ((concreteFiniteQuotientEquivGal K E E.val
      (QuotientGroup.mk
        (show (concreteAbsoluteBase K).toSubgroup from
          ⟨σ.1, by
            rw [concreteAbsoluteBase_eq_base]
            exact le_baseField H σ.2⟩))) x) := by
  letI := hnormal
  calc
    (((concreteExtensionQuotientEquivGaloisGroup K H J' hJ'H hnormal
        (QuotientGroup.mk σ))
      ⟨(x : SeparableClosure K), hEupper x⟩ :
      concreteRelativeFixedField K hJ'H) : SeparableClosure K) =
      σ.1 (x : SeparableClosure K) :=
        (concreteExtensionQuotientEquivGaloisGroup_mk_apply_val
          K H J' hJ'H hnormal σ ⟨(x : SeparableClosure K), hEupper x⟩).symm
    _ = E.val ((concreteFiniteQuotientEquivGal K E E.val
      (QuotientGroup.mk
        (show (concreteAbsoluteBase K).toSubgroup from
          ⟨σ.1, by
            rw [concreteAbsoluteBase_eq_base]
            exact le_baseField H σ.2⟩))) x) :=
        (concreteFiniteQuotientEquivGal_mk_apply K E E.val
          ⟨σ.1, by
            rw [concreteAbsoluteBase_eq_base]
            exact le_baseField H σ.2⟩ x).symm

/-- A field fixed by the lower subgroup embeds in the upper relative fixed
field whenever the upper subgroup lies below its fixing subgroup. -/
theorem concreteIntermediateField_mem_relativeFixedField
    (K : Type) [Field K]
    (E : IntermediateField K (SeparableClosure K))
    (H J' : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJ'H : J'.toSubgroup ≤ H.toSubgroup)
    (hJ'J : J'.toSubgroup ≤
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val)).toSubgroup)
    (x : E) :
    (x : SeparableClosure K) ∈ concreteRelativeFixedField K hJ'H := by
  change (x : SeparableClosure K) ∈ concreteAbstractFixedField K J'
  have hfix : J'.toSubgroup ≤ E.fixingSubgroup := by
    simpa only [concreteClosedFixingSubgroup, concreteFiniteFieldRange,
      IntermediateField.fieldRange_val] using hJ'J
  have hfield : E ≤ concreteAbstractFixedField K J' := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact IntermediateField.fixedField_antitone hfix
  exact hfield x.2

end NT0347Scratch
#print axioms NT0347Scratch.concreteIntermediateField_quotientAction_mk
#print axioms NT0347Scratch.concreteIntermediateField_mem_relativeFixedField

/-! ===== inlined from `NT0347NonnormalQuotientRestriction.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory CyclicCohomology

/-- Quotient restriction acts on a common embedded element as restriction
of the corresponding actual Galois automorphism, even if the intermediate
base extension is nonnormal. -/
theorem concreteIntermediateField_quotientAction_restriction
    (K : Type) [Field K]
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative (E ≃ₐ[K] E)]
    (H J' : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJ'H : J'.toSubgroup ≤ H.toSubgroup)
    (hHB : H.toSubgroup ≤ (concreteFiniteAbstractBase K).field.toSubgroup)
    (hJ'J : J'.toSubgroup ≤
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val)).toSubgroup)
    (hJ : (concreteClosedFixingSubgroup K
      (concreteFiniteFieldRange K E E.val)).toSubgroup ≤
      (concreteFiniteAbstractBase K).field.toSubgroup)
    [hJnormal : (extensionSubgroup (concreteFiniteAbstractBase K).field
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val)) hJ).Normal]
    [hJ'normal : (extensionSubgroup H J' hJ'H).Normal]
    [IsMulCommutative
      (concreteRelativeFixedField K hJ'H ≃ₐ[concreteAbstractFixedField K H]
        concreteRelativeFixedField K hJ'H)]
    (hEupper : ∀ x : E,
      (x : SeparableClosure K) ∈ concreteRelativeFixedField K hJ'H)
    (z : Abelianization (H.toSubgroup ⧸ extensionSubgroup H J' hJ'H))
    (x : E) :
    letI := hJ'normal
    let qUpper := concreteExtensionQuotientEquivGaloisGroup K H J' hJ'H hJ'normal
    let qLower := concreteFiniteQuotientEquivGal K E E.val
    (((Abelianization.equivOfComm
        (H := concreteRelativeFixedField K hJ'H ≃ₐ[concreteAbstractFixedField K H]
          concreteRelativeFixedField K hJ'H)).symm
      (qUpper.abelianizationCongr z)
      ⟨(x : SeparableClosure K), hEupper x⟩ :
      concreteRelativeFixedField K hJ'H) : SeparableClosure K) =
    E.val (((Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      (qLower.abelianizationCongr
        (normResidueNaturalityAbelianizedRestriction
          (concreteFiniteAbstractBase K).field H
          (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val))
          J' hJ hJ'H hHB hJ'J z))) x) := by
  letI := hJ'normal
  dsimp only
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  have hres :
      normResidueNaturalityAbelianizedRestriction
        (concreteFiniteAbstractBase K).field H
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val))
        J' hJ hJ'H hHB hJ'J
        (Abelianization.of (QuotientGroup.mk σ)) =
      Abelianization.of (QuotientGroup.mk (Subgroup.inclusion hHB σ)) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      (concreteFiniteAbstractBase K).field H
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K E E.val))
      J' hJ hJ'H hHB hJ'J σ
  have hcoerce :
      (QuotientGroup.mk (QuotientGroup.mk σ) :
        Abelianization (H.toSubgroup ⧸ extensionSubgroup H J' hJ'H)) =
      Abelianization.of (QuotientGroup.mk σ) := rfl
  rw [hcoerce]
  rw [hres]
  have hupper :
      (Abelianization.equivOfComm
        (H := concreteRelativeFixedField K hJ'H ≃ₐ[concreteAbstractFixedField K H]
          concreteRelativeFixedField K hJ'H)).symm
        ((concreteExtensionQuotientEquivGaloisGroup K H J' hJ'H hJ'normal).abelianizationCongr
          (Abelianization.of (QuotientGroup.mk σ))) =
      concreteExtensionQuotientEquivGaloisGroup K H J' hJ'H hJ'normal
        (QuotientGroup.mk σ) := by
    rw [abelianizationCongr_of]
    rfl
  have hlower :
      (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        ((concreteFiniteQuotientEquivGal K E E.val).abelianizationCongr
          (Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion hHB σ)))) =
      concreteFiniteQuotientEquivGal K E E.val
        (QuotientGroup.mk (Subgroup.inclusion hHB σ)) := by
    rw [abelianizationCongr_of]
    rfl
  rw [hupper]
  have ha := concreteIntermediateField_quotientAction_mk K E H J' hJ'H
    hJ'normal hEupper σ x
  have hb := congrArg (fun τ : E ≃ₐ[K] E => E.val (τ x)) hlower
  exact ha.trans hb.symm

end NT0347Scratch
#print axioms NT0347Scratch.concreteIntermediateField_quotientAction_restriction

/-! ===== inlined from `NT0347FixedFieldUnitSquare.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000
namespace NT0347Scratch
open ClassFormation LocalClassFieldTheory LocalFieldTheory CyclicCohomology KummerTheory
open scoped ValuativeRel

/-- The all-class square, specialized to an actual unit of the intrinsic
fixed field. -/
theorem concreteFixedField_unit_artinComparison
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
        by
          letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
            concreteFixedField_extension_normal K H.field J hJH e
          have hJFNormal : JF.toSubgroup.Normal := by
            change (AlgHom.fieldRange i).fixingSubgroup.Normal
            infer_instance
          letI := hJFNormal
          exact Subgroup.normal_subgroupOf
      letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
        extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
          concreteFixedField_intrinsicFinite K H.field J hJH e
      ∀ a : Fˣ,
      (localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        H ⟨J, hJH, hJnormal, hJfinite⟩
        (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH
          (concreteAbstractFixedUnits K H.field (Additive.ofMul a))) =
      (concreteFixedField_extensionQuotientEquiv K H J hJH e).abelianizationCongr
        ((localResidueDatum F).normResidueSymbol (concreteAbsoluteUnits F)
          (concreteLocalHenselianValuation F)
          (concreteAbsoluteUnits_satisfiesClassFieldAxiom F)
          (concreteFiniteAbstractBase F)
          ⟨JF, hJF, inferInstance, inferInstance⟩
          (finiteNormClass (concreteAbsoluteUnits F)
            (concreteFiniteAbstractBase F).field JF hJF
            (concreteBaseUnitsEquivFixed F (Additive.ofMul a)))) := by
  dsimp only
  intro e a
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  letI : Finite ((concreteFiniteAbstractBase F).field.toSubgroup ⧸
    extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF) :=
      concreteFixedField_intrinsicFinite K H.field J hJH e
  let b := concreteBaseUnitsEquivFixed F (Additive.ofMul a)
  let x := finiteNormClass (concreteAbsoluteUnits F)
    (concreteFiniteAbstractBase F).field JF hJF b
  have hsquare := concreteFixedField_allNormClasses_artinComparison
    K H J hJH e x
  have hclass := concreteFixedField_finiteNormQuotientEquiv_class
    K H.field J hJH e JF hJF
    (fun τ => concreteFixedField_extension_mem_iff K H.field J hJH e τ) b
  have hbase : concreteFixedField_baseCoefficientEquiv K H.field b =
      concreteAbstractFixedUnits K H.field (Additive.ofMul a) := by
    change concreteAbstractFixedUnits K H.field
      ((concreteBaseUnitsEquivFixed F).symm
        ((concreteBaseUnitsEquivFixed F) (Additive.ofMul a))) = _
    rw [AddEquiv.symm_apply_apply]
  have hclass' := hclass.trans
    (congrArg (finiteNormClass (concreteAbsoluteUnits K) H.field J hJH) hbase)
  have hsymbol := congrArg
    ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      H ⟨J, hJH, hJnormal, hJfinite⟩) hclass'
  exact hsymbol.symm.trans hsquare

end NT0347Scratch
#print axioms NT0347Scratch.concreteFixedField_unit_artinComparison

/-! ===== inlined from `NT0347FinalInstances.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory
open ClassFormation CyclicCohomology

noncomputable section

section CharFieldSetup

variable (K : Type) [Field K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (M : IntermediateField K (SeparableClosure K))
  [FiniteDimensional K M] [Algebra.IsSeparable K M]
  (n : ℕ) (χ : H1CyclicCharacters K n)

/-- The fixing subgroup of the character field is the character kernel. -/
theorem charField_fixingSubgroup :
    (cyclicCharacterFieldOver K (SeparableClosure K) n χ).fixingSubgroup =
      χ.toMonoidHom.ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨χ.toMonoidHom.ker, by
      change IsClosed (χ.toMonoidHom ⁻¹' {1})
      exact IsClosed.preimage χ.continuous isClosed_singleton⟩

/-- The fixing subgroup of the restricted character field is the restricted
kernel. -/
theorem restrictCharField_fixingSubgroup :
    (cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).fixingSubgroup =
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ).toMonoidHom.ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨(cyclicCharacterRestriction K (SeparableClosure K) M n χ).toMonoidHom.ker, by
      change IsClosed ((cyclicCharacterRestriction K (SeparableClosure K) M n χ).toMonoidHom ⁻¹'
        {1})
      exact IsClosed.preimage
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ).continuous
        isClosed_singleton⟩

/-- The fixing subgroup of the restricted character field, viewed over the
ground field, is the meet of the base fixing subgroup and the character
kernel. -/
theorem fixingEKM_eq_inf :
    (concreteClosedFixingSubgroup K
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup =
      M.fixingSubgroup ⊓ χ.toMonoidHom.ker := by
  change ((cyclicCharacterFieldOver M (SeparableClosure K) n
    (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K).fixingSubgroup = _
  rw [cyclicCharacterFieldOver_restriction K (SeparableClosure K) M n χ]
  rw [IntermediateField.fixingSubgroup_sup, charField_fixingSubgroup K n χ]

/-- The compositum of the intermediate field and the character field is
stable under any absolute automorphism fixing the intermediate field. -/
theorem sup_charField_map_of_fixing
    (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : σ ∈ M.fixingSubgroup) :
    (M ⊔ cyclicCharacterFieldOver K (SeparableClosure K) n χ).map σ.toAlgHom =
      M ⊔ cyclicCharacterFieldOver K (SeparableClosure K) n χ := by
  haveI : Normal K (SeparableClosure K) := IsGalois.to_normal
  haveI : IsGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) :=
    cyclicCharacterFieldOver_isGalois K (SeparableClosure K) n χ
  haveI : Normal K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) :=
    IsGalois.to_normal
  rw [IntermediateField.map_sup]
  congr 1
  · apply IntermediateField.ext
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hfix : σ w = w := (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ w hw
      have h1 : σ.toAlgHom w ∈ M := by
        rw [show σ.toAlgHom w = σ w from rfl, hfix]
        exact hw
      exact h1
    · intro hz
      refine ⟨σ⁻¹ z, ?_, by simp⟩
      have hfix : σ⁻¹ z = z :=
        (IntermediateField.mem_fixingSubgroup_iff M σ⁻¹).mp
          (M.fixingSubgroup.inv_mem hσ) z hz
      rw [hfix]
      exact hz
  · apply IntermediateField.ext
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h2 := AlgEquiv.restrictNormalHom_apply
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ) σ ⟨w, hw⟩
      have h3 : σ.toAlgHom w ∈ cyclicCharacterFieldOver K (SeparableClosure K) n χ := by
        have h4 : σ w ∈ cyclicCharacterFieldOver K (SeparableClosure K) n χ := by
          rw [← h2]
          exact Subtype.mem _
        exact h4
      exact h3
    · intro hz
      refine ⟨σ⁻¹ z, ?_, by simp⟩
      have h2 := AlgEquiv.restrictNormalHom_apply
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ) σ⁻¹ ⟨z, hz⟩
      have h3 : σ⁻¹ z ∈ cyclicCharacterFieldOver K (SeparableClosure K) n χ := by
        rw [← h2]
        exact Subtype.mem _
      exact h3

/-- Points of the restricted character field are preserved by the inverse of
an automorphism fixing the base intermediate field. -/
theorem inv_mem_restrictScalars_charField
    (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : σ ∈ M.fixingSubgroup)
    (y : SeparableClosure K)
    (hy : y ∈ (cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) :
    σ⁻¹ y ∈ (cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K := by
  rw [cyclicCharacterFieldOver_restriction K (SeparableClosure K) M n χ] at hy ⊢
  have hmap := sup_charField_map_of_fixing K M n χ σ hσ
  have hy' : y ∈ (M ⊔ cyclicCharacterFieldOver K (SeparableClosure K) n χ).map
      σ.toAlgHom := by
    rw [hmap]
    exact hy
  obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).mp hy'
  have hw' : σ⁻¹ y = w := by
    rw [← hwz]
    simp
  rw [hw']
  exact hw

/-- Conjugating a fixing automorphism of the restricted character field by
an automorphism of the base intermediate field stays fixing. -/
theorem conjugate_fixingEKM
    (σ τ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hσ : σ ∈ M.fixingSubgroup)
    (hτ : τ ∈ ((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K).fixingSubgroup)
    (y : SeparableClosure K)
    (hy : y ∈ (cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) :
    (σ * τ * σ⁻¹) y = y := by
  have hstab := inv_mem_restrictScalars_charField K M n χ σ hσ y hy
  have h1 : τ (σ⁻¹ y) = σ⁻¹ y :=
    (IntermediateField.mem_fixingSubgroup_iff _ τ).mp hτ _ hstab
  calc (σ * τ * σ⁻¹) y = σ (τ (σ⁻¹ y)) := by
        simp [AlgEquiv.mul_apply]
    _ = σ (σ⁻¹ y) := by rw [h1]
    _ = y := by simp

/-- The extension subgroup of the restricted character field's fixing
subgroup inside the base fixing subgroup is normal. -/
theorem extFixingEKM_normal
    (hJM : (concreteClosedFixingSubgroup K
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup ≤
      (concreteClosedFixingSubgroup K M).toSubgroup) :
    (extensionSubgroup (concreteClosedFixingSubgroup K M)
      (concreteClosedFixingSubgroup K
        ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
      hJM).Normal := by
  refine ⟨fun g hg σ => ?_⟩
  rw [mem_extensionSubgroup_iff] at hg ⊢
  change (g : SeparableClosure K ≃ₐ[K] SeparableClosure K) ∈
    ((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K).fixingSubgroup
      at hg
  change _ ∈ ((cyclicCharacterFieldOver M (SeparableClosure K) n
    (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hσM : (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) ∈ M.fixingSubgroup := σ.2
  have hgn : (((σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) * g * σ⁻¹)) y = y :=
    conjugate_fixingEKM K M n χ σ.1 g.1 hσM hg y hy
  have hcoe : ((σ * g * σ⁻¹ : (concreteClosedFixingSubgroup K M).toSubgroup) :
      SeparableClosure K ≃ₐ[K] SeparableClosure K) =
      (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) * g * σ⁻¹ := rfl
  rw [hcoe]
  exact hgn

/-- The fixing subgroup of a finite-dimensional intermediate field has
finite quotient in the absolute Galois group. -/
theorem fixingSubgroup_finite_quotient
    (S : IntermediateField K (SeparableClosure K)) [FiniteDimensional K S] :
    Finite ((SeparableClosure K ≃ₐ[K] SeparableClosure K) ⧸
      (concreteClosedFixingSubgroup K S).toSubgroup) := by
  apply Subgroup.quotient_finite_of_isOpen
  exact IntermediateField.fixingSubgroup_isOpen S

/-- The extension quotient of a fixing subgroup inside any closed subgroup
is finite, when the fixed field is finite-dimensional. -/
theorem finiteQuotient_subgroupOf_fixing
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    (S : IntermediateField K (SeparableClosure K)) [FiniteDimensional K S]
    (h : (concreteClosedFixingSubgroup K S).toSubgroup ≤ H.toSubgroup) :
    Finite (H.toSubgroup ⧸ extensionSubgroup H (concreteClosedFixingSubgroup K S) h) := by
  have hopen : IsOpen ((concreteClosedFixingSubgroup K S).toSubgroup :
      Set (concreteAbsoluteGalois K)) :=
    IntermediateField.fixingSubgroup_isOpen S
  haveI : CompactSpace H.toSubgroup :=
    isCompact_iff_compactSpace.mp (IsClosed.isCompact H.isClosed')
  apply Subgroup.quotient_finite_of_isOpen
  show IsOpen ((Subgroup.subtype H.toSubgroup) ⁻¹'
    ((concreteClosedFixingSubgroup K S).toSubgroup : Set (concreteAbsoluteGalois K)))
  exact hopen.preimage continuous_subtype_val

/-- The finite quotient instance for the full concrete base over the fixing
subgroup of a finite-dimensional intermediate field. -/
theorem finiteQuotient_concreteBase_fixing :
    Finite (((concreteFiniteAbstractBase K).field).toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K M)
        (concreteClosedFixingSubgroup_le_base K M)) :=
  finiteQuotient_subgroupOf_fixing K (concreteFiniteAbstractBase K).field M
    (concreteClosedFixingSubgroup_le_base K M)

/-- The restricted character field is finite-dimensional over the ground
field. -/
theorem finiteDimensional_restrictScalars_charField :
    FiniteDimensional K ↥((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) := by
  haveI : FiniteDimensional ↥M ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)) :=
    cyclicCharacterFieldOver_finite M (SeparableClosure K) n _
  haveI : FiniteDimensional K ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)) :=
    FiniteDimensional.trans K ↥M _
  show FiniteDimensional K ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
    (cyclicCharacterRestriction K (SeparableClosure K) M n χ))
  infer_instance

/-- The Galois group of the relative fixed field of the restricted character
field over the fixed field of the base is commutative: the character injects
the quotient into `ℤ/n`. -/
theorem charField_relativeFixedField_isMulCommutative
    (hJM : (concreteClosedFixingSubgroup K
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup ≤
      (concreteClosedFixingSubgroup K M).toSubgroup)
    [hJn : (extensionSubgroup (concreteClosedFixingSubgroup K M)
      (concreteClosedFixingSubgroup K
        ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
      hJM).Normal] :
    IsMulCommutative
      (concreteRelativeFixedField K hJM ≃ₐ[concreteAbstractFixedField K
        (concreteClosedFixingSubgroup K M)]
        concreteRelativeFixedField K hJM) := by
  refine ⟨⟨fun σ τ => ?_⟩⟩
  obtain ⟨qσ, rfl⟩ :=
    (concreteExtensionQuotientEquivGaloisGroup K (concreteClosedFixingSubgroup K M)
      (concreteClosedFixingSubgroup K
        ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
      hJM hJn).surjective σ
  obtain ⟨qτ, rfl⟩ :=
    (concreteExtensionQuotientEquivGaloisGroup K (concreteClosedFixingSubgroup K M)
      (concreteClosedFixingSubgroup K
        ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
      hJM hJn).surjective τ
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective qσ
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective qτ
  have hst : (QuotientGroup.mk (s * t) : (concreteClosedFixingSubgroup K M).toSubgroup ⧸
      extensionSubgroup (concreteClosedFixingSubgroup K M)
        (concreteClosedFixingSubgroup K
          ((cyclicCharacterFieldOver M (SeparableClosure K) n
            (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
        hJM) = QuotientGroup.mk (t * s) := by
    rw [QuotientGroup.eq]
    rw [mem_extensionSubgroup_iff]
    have hinf := fixingEKM_eq_inf K M n χ
    have hmemM : ((s * t)⁻¹ * (t * s) : (concreteClosedFixingSubgroup K M).toSubgroup).1 ∈
        M.fixingSubgroup := Subtype.mem _
    have hχ : χ.toMonoidHom (((s * t)⁻¹ * (t * s) :
        (concreteClosedFixingSubgroup K M).toSubgroup).1) = 1 := by
      have hcoe : (((s * t)⁻¹ * (t * s) :
          (concreteClosedFixingSubgroup K M).toSubgroup).1) = (s.1 * t.1)⁻¹ * (t.1 * s.1) := rfl
      rw [hcoe]
      have h1 : χ.toMonoidHom (s.1 * t.1) = χ.toMonoidHom (t.1 * s.1) := by
        rw [map_mul, map_mul, mul_comm]
      simp only [map_mul, map_inv]
      rw [mul_comm (χ.toMonoidHom ↑t) (χ.toMonoidHom ↑s), inv_mul_cancel]
    change _ ∈ (concreteClosedFixingSubgroup K _).toSubgroup
    rw [hinf]
    exact ⟨hmemM, hχ⟩
  rw [← map_mul, ← map_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hst]


/-- The character field has commutative Galois group, via injectivity of the
induced finite character. -/
theorem charField_isMulCommutative
    (K₀ Ω : Type) [Field K₀] [Field Ω] [Algebra K₀ Ω] [IsSepClosure K₀ Ω]
    (n₀ : ℕ) (χ₀ : H1CyclicCharactersOver K₀ Ω n₀) :
    IsMulCommutative
      (cyclicCharacterFieldOver K₀ Ω n₀ χ₀ ≃ₐ[K₀]
        cyclicCharacterFieldOver K₀ Ω n₀ χ₀) := by
  refine ⟨⟨fun σ τ => ?_⟩⟩
  apply cyclicCharacterFiniteOver_injective K₀ Ω n₀ χ₀
  rw [map_mul, map_mul, mul_comm]

end CharFieldSetup


end

end NT0347Scratch

#print axioms NT0347Scratch.charField_fixingSubgroup
#print axioms NT0347Scratch.fixingEKM_eq_inf
#print axioms NT0347Scratch.extFixingEKM_normal
#print axioms NT0347Scratch.fixingSubgroup_finite_quotient
#print axioms NT0347Scratch.finiteQuotient_subgroupOf_fixing
#print axioms NT0347Scratch.finiteQuotient_concreteBase_fixing
#print axioms NT0347Scratch.finiteDimensional_restrictScalars_charField
#print axioms NT0347Scratch.charField_relativeFixedField_isMulCommutative

/-! ===== inlined from `NT0347FinalQuotientComp.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory
open ClassFormation CyclicCohomology

noncomputable section

/-- The ambient base equivalence of the fixed field's absolute Galois group
acts pointwise by conjugation through the separable-closure equivalence. -/
theorem concreteFixedFieldBaseEquivAmbient_apply
    (K : Type) [Field K]
    (H : ClosedSubgroup (concreteAbsoluteGalois K)) :
    let F := concreteAbstractFixedField K H
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (concreteFiniteAbstractBase F).field.toSubgroup)
      (y : SeparableClosure K),
      ((concreteFixedFieldBaseEquivAmbient K H e τ) : H.toSubgroup).1 y =
        e (τ.1 (e.symm y)) := by
  dsimp only
  intro e τ y
  rfl

/-- (G3) The ambient quotient Galois equivalence composed with the
intrinsic-to-ambient quotient equivalence equals the intrinsic quotient
equivalence.  Both sides are equal as actual Galois automorphisms of the
relative fixed field. -/
theorem concreteFixedField_quotientComp
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField (concreteAbsoluteGalois K))
    (J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    [FiniteDimensional K (concreteAbstractFixedField K H.field)]
    [ValuativeRel (concreteAbstractFixedField K H.field)]
    [TopologicalSpace (concreteAbstractFixedField K H.field)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H.field))]
    [FiniteDimensional (concreteAbstractFixedField K H.field)
      (concreteRelativeFixedField K hJH)]
    [IsGalois (concreteAbstractFixedField K H.field)
      (concreteRelativeFixedField K hJH)] :
    let F := concreteAbstractFixedField K H.field
    let E := concreteRelativeFixedField K hJH
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
      let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
      let hJF := concreteClosedFixingSubgroup_le_base F _
      ∀ w : (concreteFiniteAbstractBase F).field.toSubgroup ⧸
          extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF,
        concreteExtensionQuotientEquivGaloisGroup K H.field J hJH hJnormal
            (concreteFixedField_extensionQuotientEquiv K H J hJH e w) =
          concreteFiniteQuotientEquivGal F E i w := by
  dsimp only
  intro e w
  let F := concreteAbstractFixedField K H.field
  let E := concreteRelativeFixedField K hJH
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : Algebra F (SeparableClosure K) := F.val.toRingHom.toAlgebra
  let i : E →ₐ[F] SeparableClosure F := e.symm.toAlgHom.comp E.val
  let JF := concreteClosedFixingSubgroup F (AlgHom.fieldRange i)
  let hJF := concreteClosedFixingSubgroup_le_base F (AlgHom.fieldRange i)
  letI : (AlgHom.fieldRange i).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K H.field J hJH e
  have hJFNormal : JF.toSubgroup.Normal := by
    change (AlgHom.fieldRange i).fixingSubgroup.Normal
    infer_instance
  letI : JF.toSubgroup.Normal := hJFNormal
  letI : (extensionSubgroup (concreteFiniteAbstractBase F).field JF hJF).Normal :=
    Subgroup.normal_subgroupOf
  haveI : FiniteDimensional F E :=
    concreteRelativeFixedField_finiteDimensional K H.field J hJH hJfinite
  haveI : IsGalois F E :=
    concreteRelativeFixedField_isGalois K H.field J hJH hJnormal
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective _ w
  have hcongr :
      concreteFixedField_extensionQuotientEquiv K H J hJH e
          (QuotientGroup.mk' _ τ) =
        QuotientGroup.mk' _ (concreteFixedFieldBaseEquivAmbient K H.field e τ) :=
    rfl
  rw [hcongr]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hRHSi : i ((concreteFiniteQuotientEquivGal F E i (QuotientGroup.mk' _ τ)) x) =
      τ.1 (i x) :=
    concreteFiniteQuotientEquivGal_mk_apply F E i τ x
  have hRHS : ((concreteFiniteQuotientEquivGal F E i (QuotientGroup.mk' _ τ)) x :
      SeparableClosure K) = e (τ.1 (e.symm (x : SeparableClosure K))) := by
    have hi : ∀ z : E, (i z : SeparableClosure F) =
        e.symm (z : SeparableClosure K) := fun z => rfl
    simp only [hi] at hRHSi
    have h3 := congrArg e hRHSi
    rw [AlgEquiv.apply_symm_apply] at h3
    exact h3
  have hLHS : ((concreteExtensionQuotientEquivGaloisGroup K H.field J hJH hJnormal
        (QuotientGroup.mk' _ (concreteFixedFieldBaseEquivAmbient K H.field e τ))) x :
      SeparableClosure K) =
      (concreteFixedFieldBaseEquivAmbient K H.field e τ).1 (x : SeparableClosure K) :=
    (concreteExtensionQuotientEquivGaloisGroup_mk_apply_val K H.field J hJH hJnormal
      (concreteFixedFieldBaseEquivAmbient K H.field e τ) x).symm
  exact hLHS.trans ((concreteFixedFieldBaseEquivAmbient_apply K H.field e τ
    (x : SeparableClosure K)).trans hRHS.symm)

end

end NT0347Scratch

#print axioms NT0347Scratch.concreteFixedFieldBaseEquivAmbient_apply
#print axioms NT0347Scratch.concreteFixedField_quotientComp

/-! ===== inlined from `NT0347FinalArtinNormRestriction.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory
open ClassFormation CyclicCohomology

noncomputable section

/-- The actual local Artin map on a unit is the norm-residue symbol
transported through the quotient-Galois equivalence, for any realization. -/
theorem artin_eq_symbol_of_embedding
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (i : L →ₐ[K] SeparableClosure K)
    [Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteFiniteAbstractExtension K L i).field
        (concreteFiniteAbstractExtension K L i).below)]
    (a : Kˣ) :
    concreteLocalAbelianArtinHom K L i a =
      (Abelianization.equivOfComm (H := L ≃ₐ[K] L)).symm
        ((concreteFiniteQuotientEquivGal K L i).abelianizationCongr
          (Additive.toMul ((localResidueDatum K).normResidueSymbol
            (concreteAbsoluteUnits K)
            (concreteLocalHenselianValuation K)
            (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
            (concreteFiniteAbstractBase K)
            (concreteFiniteAbstractExtension K L i)
            (finiteNormClass (concreteAbsoluteUnits K)
              (concreteFiniteAbstractBase K).field
              (concreteFiniteAbstractExtension K L i).field
              (concreteFiniteAbstractExtension K L i).below
              (concreteBaseUnitsEquivFixed K (Additive.ofMul a)))))) := by
  rfl

/-- The pointwise Artin norm-restriction identity on the two character
fields, for an intermediate field with a chosen local-field structure. -/
theorem concreteFixedField_artin_normRestriction_pointwise
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (M : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K M] [Algebra.IsSeparable K M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation M)]
    (n : ℕ) (χ : H1CyclicCharacters K n)
    [FiniteDimensional K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)]
    [IsGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)]
    [IsMulCommutative (↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K]
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ))]
    [FiniteDimensional ↥M ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ))]
    [IsGalois ↥M ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ))]
    [IsMulCommutative (↥(cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)) ≃ₐ[↥M]
      ↥(cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)))]
    (a : Mˣ) (x : cyclicCharacterFieldOver K (SeparableClosure K) n χ) :
    ((concreteLocalAbelianArtinHom K
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val
        (unitsNorm K M a)) x : SeparableClosure K) =
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).val
        ((concreteLocalAbelianArtinHom ↥M
          (cyclicCharacterFieldOver M (SeparableClosure K) n
            (cyclicCharacterRestriction K (SeparableClosure K) M n χ))
          ((IsSepClosure.equiv ↥M (SeparableClosure K)
              (SeparableClosure ↥M)).toAlgHom.comp
            (cyclicCharacterFieldOver M (SeparableClosure K) n
              (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).val)
          a)
          ⟨(x : SeparableClosure K),
            mem_cyclicCharacterFieldOver_restriction_of_mem K
              (SeparableClosure K) M n χ x⟩) :
        SeparableClosure K) := by
  -- character-field instances
  haveI : FiniteDimensional K ↥((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) :=
    finiteDimensional_restrictScalars_charField K M n χ
  -- subgroup-level data
  have hAbs : Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K))
        (concreteClosedFixingSubgroup K M)
        (le_baseField (concreteClosedFixingSubgroup K M))) :=
    concreteIntermediateField_absoluteFinite K M
  haveI := hAbs
  have hJM : (concreteClosedFixingSubgroup K
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup ≤
      (concreteClosedFixingSubgroup K M).toSubgroup :=
    concreteClosedFixingSubgroup_le_of_le K
      (le_restrictScalars_cyclicCharacterFieldOver K (SeparableClosure K) M n χ)
  have hJ'n : (extensionSubgroup (concreteClosedFixingSubgroup K M)
      (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM).Normal :=
    extFixingEKM_normal K M n χ hJM
  haveI := hJ'n
  have hJ'f : Finite ((concreteClosedFixingSubgroup K M).toSubgroup ⧸
      extensionSubgroup (concreteClosedFixingSubgroup K M)
        (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM) :=
    finiteQuotient_subgroupOf_fixing K (concreteClosedFixingSubgroup K M)
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) hJM
  haveI := hJ'f
  have hJE : (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
      (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)).toSubgroup ≤
      (concreteFiniteAbstractBase K).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base K _
  have hJnormE : (extensionSubgroup (concreteFiniteAbstractBase K).field
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)) hJE).Normal :=
    (concreteFiniteAbstractExtension K _ _).normal
  haveI := hJnormE
  have hJfE : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K
          ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
          (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)) hJE) :=
    concreteFiniteQuotient_finite K _ _
  haveI := hJfE
  have hMbase : (concreteClosedFixingSubgroup K M).toSubgroup ≤
      (concreteFiniteAbstractBase K).field.toSubgroup :=
    concreteClosedFixingSubgroup_le_base K M
  have hMf : Finite ((concreteFiniteAbstractBase K).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase K).field
        (concreteClosedFixingSubgroup K M) hMbase) :=
    finiteQuotient_concreteBase_fixing K M
  haveI := hMf
  have hJ'JE : (concreteClosedFixingSubgroup K
      ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup ≤
      (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)).toSubgroup := by
    have h1 := concreteClosedFixingSubgroup_le_of_le K
      (cyclicCharacterFieldOver_le_restrictScalars K (SeparableClosure K) M n χ)
    have h2 : concreteFiniteFieldRange K
        ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
        (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val =
        cyclicCharacterFieldOver K (SeparableClosure K) n χ :=
      IntermediateField.fieldRange_val
        (S := cyclicCharacterFieldOver K (SeparableClosure K) n χ)
    rw [h2]
    exact h1
  -- the fixed field of M and its local-field structure
  have hG1M : concreteAbstractFixedField K (concreteClosedFixingSubgroup K M) = M :=
    concreteAbstractFixedField_fixingSubgroup K M
  letI : ValuativeRel ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) :=
    valuativeRelOfEq hG1M
  letI : TopologicalSpace ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) :=
    topologicalSpaceOfEq hG1M
  letI : IsNonarchimedeanLocalField
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) :=
    isNonarchimedeanLocalFieldOfEq hG1M
  haveI : FiniteDimensional K
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) :=
    finiteDimensionalOfEq hG1M
  haveI : Algebra.IsSeparable K
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) :=
    isSeparableOfEq hG1M
  haveI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))) :=
    hasExtensionOfEq hG1M rfl
  have hG1Mp : concreteAbstractFixedField K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field = M := hG1M
  letI : ValuativeRel ↥(concreteAbstractFixedField K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field) := valuativeRelOfEq hG1Mp
  letI : TopologicalSpace ↥(concreteAbstractFixedField K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field) := topologicalSpaceOfEq hG1Mp
  letI : IsNonarchimedeanLocalField ↥(concreteAbstractFixedField K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field) :=
    isNonarchimedeanLocalFieldOfEq hG1Mp
  haveI : FiniteDimensional K ↥(concreteAbstractFixedField K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field) := finiteDimensionalOfEq hG1Mp
  haveI : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation
      ↥(concreteAbstractFixedField K
        (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
          FiniteAbstractField (concreteAbsoluteGalois K)).field)) :=
    hasExtensionOfEq (instVF := valuativeRelOfEq hG1Mp) hG1Mp rfl
  -- the relative fixed field and its instances
  haveI : FiniteDimensional ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))
      ↥(concreteRelativeFixedField K hJM) :=
    concreteRelativeFixedField_finiteDimensional K (concreteClosedFixingSubgroup K M) _ hJM hJ'f
  haveI : IsGalois ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))
      ↥(concreteRelativeFixedField K hJM) :=
    concreteRelativeFixedField_isGalois K (concreteClosedFixingSubgroup K M) _ hJM hJ'n
  haveI : IsMulCommutative (↥(concreteRelativeFixedField K hJM) ≃ₐ[
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))]
      ↥(concreteRelativeFixedField K hJM)) :=
    charField_relativeFixedField_isMulCommutative K M n χ hJM
  -- the separable-closure equivalence and embedding, with algebra instances
  -- aligned with the concrete machine forms
  letI : Algebra ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))) :=
    (separableClosure _ (AlgebraicClosure _)).algebra
  letI : Algebra ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure K) :=
    ((concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))).val.toRingHom.toAlgebra
  haveI : IsScalarTower K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure K) := by
    apply IsScalarTower.of_algebraMap_eq'
    apply RingHom.ext
    intro x
    show algebraMap K (SeparableClosure K) x =
      ((concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)).val.toRingHom.comp
        (algebraMap K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)))) x
    rw [RingHom.comp_apply]
    show algebraMap K (SeparableClosure K) x =
      (concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)).val
        (algebraMap K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) x)
    rw [show (concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)).val
        (algebraMap K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) x) =
        ((algebraMap K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) x : ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))) : SeparableClosure K) from rfl]
    exact (IntermediateField.coe_algebraMap_apply _ _).symm
  haveI : Algebra.IsSeparable ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure K)
  haveI : IsSepClosure ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) (SeparableClosure K) :=
    ⟨IsSepClosure.sep_closed K, inferInstance⟩
  let e : SeparableClosure ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) ≃ₐ[
      ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))] SeparableClosure K :=
    IsSepClosure.equiv _ _ _
  -- the transported unit
  let aF : (↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)))ˣ :=
    Units.mapEquiv ((IntermediateField.equivOfEq hG1M).symm).toMulEquiv a
  -- the ambient unit classes coincide
  have hunit : concreteAbstractFixedUnits K (concreteClosedFixingSubgroup K M)
        (Additive.ofMul aF) =
      concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a) := by
    apply Subtype.ext
    rw [concreteAbstractFixedUnits_coe, concreteIntermediateUnitsEquivFixed_coe,
      concreteIntermediateUnitsMap_apply, concreteIntermediateUnitsMap_apply]
    apply Additive.ofMul.injective
    apply Units.ext
    show (((IntermediateField.equivOfEq hG1M).symm (a : ↥M)) :
        SeparableClosure K) = ((a : ↥M) : SeparableClosure K)
    rfl
  -- the intrinsic normal/finite data for the quotient equivalence
  letI : (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)).fixingSubgroup.Normal :=
    concreteFixedField_extension_normal K (concreteClosedFixingSubgroup K M) _ hJM e
  have hJFnP : (concreteClosedFixingSubgroup
      ↥(concreteAbstractFixedField K
        (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
          FiniteAbstractField (concreteAbsoluteGalois K)).field)
      (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val))).toSubgroup.Normal := by
    change (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)).fixingSubgroup.Normal
    infer_instance
  haveI := hJFnP
  have hJFnext : (extensionSubgroup (concreteFiniteAbstractBase
        ↥(concreteAbstractFixedField K
          (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
            FiniteAbstractField (concreteAbsoluteGalois K)).field)).field
      (concreteClosedFixingSubgroup
        ↥(concreteAbstractFixedField K
          (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
            FiniteAbstractField (concreteAbsoluteGalois K)).field)
        (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)))
      (concreteClosedFixingSubgroup_le_base _ _)).Normal :=
    Subgroup.normal_subgroupOf
  haveI := hJFnext
  have hJFf : Finite ((concreteFiniteAbstractBase
        ↥(concreteAbstractFixedField K
          (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
            FiniteAbstractField (concreteAbsoluteGalois K)).field)).field.toSubgroup ⧸
      extensionSubgroup (concreteFiniteAbstractBase
        ↥(concreteAbstractFixedField K
          (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
            FiniteAbstractField (concreteAbsoluteGalois K)).field)).field
        (concreteClosedFixingSubgroup
          ↥(concreteAbstractFixedField K
            (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
              FiniteAbstractField (concreteAbsoluteGalois K)).field)
          (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)))
        (concreteClosedFixingSubgroup_le_base _ _)) :=
    concreteFixedField_intrinsicFinite K
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field _ hJM e
  haveI := hJFf
  -- the relative fixed field membership of x
  have hEupper : ∀ x0 : ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ),
      (x0 : SeparableClosure K) ∈ concreteRelativeFixedField K hJM :=
    fun x0 => concreteIntermediateField_mem_relativeFixedField K _ _ _ hJM hJ'JE x0
  -- ((e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)) norm-restriction naturality at the symbol level
  have hNat := concreteIntermediateField_normResidue_naturality K M
    (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
      (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val))
    (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
    hJE hJM hMbase hJ'JE a
  -- (ii) the intrinsic-vs-ambient comparison at the transported unit
  have hUC := concreteFixedField_unit_artinComparison K
    ⟨concreteClosedFixingSubgroup K M, hAbs⟩
    (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
    hJM e aF
  -- (iii) the ambient class of the transported unit is the class of a
  have hclass : finiteNormClass (concreteAbsoluteUnits K)
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field
      (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
      (concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a)) =
    finiteNormClass (concreteAbsoluteUnits K)
      (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
        FiniteAbstractField (concreteAbsoluteGalois K)).field
      (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
      (concreteAbstractFixedUnits K
        (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
          FiniteAbstractField (concreteAbsoluteGalois K)).field
        (Additive.ofMul aF)) :=
    congrArg _ hunit.symm
  -- the symbol at the class of a coincides with the symbol at the
  -- transported unit's class
  have hsym := (congrArg (fun c => (localResidueDatum K).normResidueSymbol
      (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      ⟨concreteClosedFixingSubgroup K M, hAbs⟩
      ⟨concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K),
        hJM, hJ'n, hJ'f⟩ c) hclass).trans hUC
  -- (iv) the quotient equivalence composition
  have hG3 : ∀ w, (concreteExtensionQuotientEquivGaloisGroup K
        (⟨concreteClosedFixingSubgroup K M, hAbs⟩ :
          FiniteAbstractField (concreteAbsoluteGalois K)).field
        (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
        hJM hJ'n
        ((concreteFixedField_extensionQuotientEquiv K
          ⟨concreteClosedFixingSubgroup K M, hAbs⟩
          (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
            (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
          hJM e) w)) =
      concreteFiniteQuotientEquivGal
        ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))
        ↥(concreteRelativeFixedField K hJM) (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val) w :=
    fun w => concreteFixedField_quotientComp K
      ⟨concreteClosedFixingSubgroup K M, hAbs⟩
      (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
      hJM e w
  -- (v) the quotient restriction identity, evaluated at the lower symbol
  have hQA := concreteIntermediateField_quotientAction_restriction K
    (cyclicCharacterFieldOver K (SeparableClosure K) n χ)
    (concreteClosedFixingSubgroup K M)
    (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
    hJM hMbase hJ'JE hJE hEupper
    ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
      (concreteLocalHenselianValuation K)
      (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
      ⟨concreteClosedFixingSubgroup K M, hAbs⟩
      ⟨concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K),
        hJM, hJ'n, hJ'f⟩
      (finiteNormClass (concreteAbsoluteUnits K)
        (concreteClosedFixingSubgroup K M)
        (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n
          (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
        (concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a))))
    x
  -- (vi) the Artin unfoldings
  haveI := (concreteFiniteAbstractExtension K
    ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val).finite
  haveI := (concreteFiniteAbstractExtension
    ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) ↥(concreteRelativeFixedField K hJM) (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)).finite
  have hArtinK := artin_eq_symbol_of_embedding K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val (unitsNorm K M a)
  have hArtinF := artin_eq_symbol_of_embedding ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) ↥(concreteRelativeFixedField K hJM) (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val) aF
  -- (vii) the K-side Galois element identity
  have hG1 : ((Abelianization.equivOfComm (H := ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K] ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ))).symm ((concreteFiniteQuotientEquivGal K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val).abelianizationCongr (normResidueNaturalityAbelianizedRestriction (concreteFiniteAbstractBase K).field
          (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K (concreteFiniteFieldRange K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K))
          hJE hJM hMbase hJ'JE
          ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
        (concreteLocalHenselianValuation K)
        (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
        (⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))
        ⟨(concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)), hJM, hJ'n, hJ'f⟩
        (finiteNormClass (concreteAbsoluteUnits K)
          (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
          (concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a))))))) = (concreteLocalAbelianArtinHom K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val (unitsNorm K M a)) :=
    (congrArg (fun w => (Abelianization.equivOfComm (H := ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K] ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ))).symm ((concreteFiniteQuotientEquivGal K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val).abelianizationCongr w)) hNat).trans hArtinK.symm
  -- (viii) the quotient-level identity, as a MulEquiv equality
  have hqq : ((concreteFixedField_extensionQuotientEquiv K (⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K)) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM e).abelianizationCongr.trans (concreteExtensionQuotientEquivGaloisGroup K (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM hJ'n).abelianizationCongr) =
      (concreteFiniteQuotientEquivGal ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) ↥(concreteRelativeFixedField K hJM) (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)).abelianizationCongr := by
    rw [abelianizationCongr_trans]
    exact congrArg MulEquiv.abelianizationCongr (MulEquiv.ext hG3)
  -- (ix) the ambient upper element is the intrinsic Artin element
  have hG2 : ((Abelianization.equivOfComm (H := ↥(concreteRelativeFixedField K hJM) ≃ₐ[↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))] ↥(concreteRelativeFixedField K hJM))).symm ((concreteExtensionQuotientEquivGaloisGroup K (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM hJ'n).abelianizationCongr ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
            (concreteLocalHenselianValuation K)
            (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
            (⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))
            ⟨(concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)), hJM, hJ'n, hJ'f⟩
            (finiteNormClass (concreteAbsoluteUnits K)
              (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
              (concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a)))))) = (concreteLocalAbelianArtinHom ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) ↥(concreteRelativeFixedField K hJM) (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val) aF) := by
    rw [show ((localResidueDatum K).normResidueSymbol (concreteAbsoluteUnits K)
            (concreteLocalHenselianValuation K)
            (concreteAbsoluteUnits_satisfiesClassFieldAxiom K)
            (⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))
            ⟨(concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)), hJM, hJ'n, hJ'f⟩
            (finiteNormClass (concreteAbsoluteUnits K)
              (concreteClosedFixingSubgroup K M) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM
              (concreteIntermediateUnitsEquivFixed K M (Additive.ofMul a)))) = (concreteFixedField_extensionQuotientEquiv K (⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K)) (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) hJM e).abelianizationCongr ((localResidueDatum ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field)).normResidueSymbol
              (concreteAbsoluteUnits ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteLocalHenselianValuation ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteAbsoluteUnits_satisfiesClassFieldAxiom ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteFiniteAbstractBase ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              ⟨(concreteClosedFixingSubgroup ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val))), concreteClosedFixingSubgroup_le_base _ _, hJFnext, hJFf⟩
              (finiteNormClass (concreteAbsoluteUnits ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
                (concreteFiniteAbstractBase ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field)).field (concreteClosedFixingSubgroup ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val))) (concreteClosedFixingSubgroup_le_base _ _)
                (concreteBaseUnitsEquivFixed ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (Additive.ofMul aF)))) from hsym]
    exact (congrArg (fun g => (Abelianization.equivOfComm (H := ↥(concreteRelativeFixedField K hJM) ≃ₐ[↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))] ↥(concreteRelativeFixedField K hJM))).symm (g ((localResidueDatum ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field)).normResidueSymbol
              (concreteAbsoluteUnits ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteLocalHenselianValuation ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteAbsoluteUnits_satisfiesClassFieldAxiom ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              (concreteFiniteAbstractBase ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
              ⟨(concreteClosedFixingSubgroup ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val))), concreteClosedFixingSubgroup_le_base _ _, hJFnext, hJFf⟩
              (finiteNormClass (concreteAbsoluteUnits ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field))
                (concreteFiniteAbstractBase ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field)).field (concreteClosedFixingSubgroup ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (AlgHom.fieldRange (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val))) (concreteClosedFixingSubgroup_le_base _ _)
                (concreteBaseUnitsEquivFixed ↥(concreteAbstractFixedField K ((⟨(concreteClosedFixingSubgroup K M), hAbs⟩ : FiniteAbstractField (concreteAbsoluteGalois K))).field) (Additive.ofMul aF)))))) hqq).trans hArtinF.symm
  -- (x) the bridge to M
  have hW : (concreteRelativeFixedField K hJM).restrictScalars K = ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) := by
    apply IntermediateField.ext
    intro y
    calc (y ∈ (concreteRelativeFixedField K hJM))
        ↔ (y ∈ IntermediateField.fixedField (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup) := Iff.rfl
      _ ↔ (y ∈ ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)) := by
          rw [show IntermediateField.fixedField (concreteClosedFixingSubgroup K ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K)).toSubgroup = ((cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).restrictScalars K) from
            InfiniteGalois.fixedField_fixingSubgroup _]
      _ ↔ (y ∈ (cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ))) := Iff.rfl
  have ha : ((aF : ↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))) : SeparableClosure K) = ((a : ↥M) : SeparableClosure K) := rfl
  have hBridge := artin_pointwise_congr_of_eq K (concreteAbstractFixedField K (concreteClosedFixingSubgroup K M)) M hG1M (concreteRelativeFixedField K hJM) (cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)) hW (e.symm.toAlgHom.comp (concreteRelativeFixedField K hJM).val)
    ((IsSepClosure.equiv ↥M (SeparableClosure K) (SeparableClosure ↥M)).toAlgHom.comp (cyclicCharacterFieldOver M (SeparableClosure K) n (cyclicCharacterRestriction K (SeparableClosure K) M n χ)).val)
    aF a ha (↑x) (hEupper x)
    (mem_cyclicCharacterFieldOver_restriction_of_mem K (SeparableClosure K) M n χ x)
  -- (xi) pointwise combination
  exact (congrArg (fun g : ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K] ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) => ((g x : ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)) : SeparableClosure K))
      hG1.symm).trans
    (hQA.symm.trans
      ((congrArg (fun g : ↥(concreteRelativeFixedField K hJM) ≃ₐ[↥(concreteAbstractFixedField K (concreteClosedFixingSubgroup K M))] ↥(concreteRelativeFixedField K hJM) =>
          ((g ⟨(x : SeparableClosure K), hEupper x⟩ : ↥(concreteRelativeFixedField K hJM)) : SeparableClosure K))
        hG2).trans hBridge))

end

end NT0347Scratch

#print axioms NT0347Scratch.artin_eq_symbol_of_embedding
#print axioms NT0347Scratch.concreteFixedField_artin_normRestriction_pointwise

/-! ===== inlined from `NT0347FinalPairing.lean` ===== -/


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace NT0347Scratch

open LeanNTBench.LocalField
open LocalClassFieldTheory

noncomputable section

/-- The NT-0347 target (Neukirch, Algebraic Number Theory, Ch. V, §1,
Exercise 3): the local Tate pairing is compatible with corestriction and
restriction.  This is the exact statement of `Bench/hard_unproved/Neukirch_ANT_V_1_Ex3.lean`. -/
theorem exercise_1_3_proved
    (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
    (n : ℕ) (hn : 1 ≤ n) (χ : H1CyclicCharacters K n) (b : H1Kummer L n) :
    absoluteLocalTatePairing K n χ (kummerNorm K L n b) =
      absoluteLocalTatePairingOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ) b := by
  haveI : FiniteDimensional K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) :=
    cyclicCharacterFieldOver_finite K (SeparableClosure K) n χ
  haveI : IsGalois K ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) :=
    cyclicCharacterFieldOver_isGalois K (SeparableClosure K) n χ
  haveI : IsMulCommutative (↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ) ≃ₐ[K]
      ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)) :=
    charField_isMulCommutative K (SeparableClosure K) n χ
  haveI : FiniteDimensional ↥L ↥(cyclicCharacterFieldOver L (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) :=
    cyclicCharacterFieldOver_finite L (SeparableClosure K) n _
  haveI : IsGalois ↥L ↥(cyclicCharacterFieldOver L (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) :=
    cyclicCharacterFieldOver_isGalois L (SeparableClosure K) n _
  haveI : IsMulCommutative (↥(cyclicCharacterFieldOver L (SeparableClosure K) n
      (cyclicCharacterRestriction K (SeparableClosure K) L n χ)) ≃ₐ[↥L]
      ↥(cyclicCharacterFieldOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ))) :=
    charField_isMulCommutative ↥L (SeparableClosure K) n _
  apply exercise_1_3_of_pointwise_artin K L n hn χ
  intro a x
  rw [concreteLocalAbelianArtinHom_embedding_independent K
    ↥(cyclicCharacterFieldOver K (SeparableClosure K) n χ)
    ((IsSepClosure.equiv K (SeparableClosure K) (SeparableClosure K)).toAlgHom.comp
      (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val)
    (cyclicCharacterFieldOver K (SeparableClosure K) n χ).val]
  exact concreteFixedField_artin_normRestriction_pointwise K L n χ a x

end

end NT0347Scratch

#print axioms NT0347Scratch.exercise_1_3_proved

/-! ===== final wrapper: the exact Bench statement ===== -/

namespace Neukirch_ANT_V_1_Ex3

namespace Neukirch.Chapter5.Exercises

open scoped Classical
open LeanNTBench.LocalField

noncomputable section

/-- §1 Exercise 3: If `L|K` is a finite extension of p-adic number fields, then the
local-duality pairing is compatible with corestriction/restriction: there is a
commutative diagram
```
H¹(L, ℤ/nℤ) × H¹(L, μ_n) → ℤ/nℤ
     ↑(res)      ↓(N=cores)    ‖
H¹(K, ℤ/nℤ) × H¹(K, μ_n) → ℤ/nℤ
```
i.e. `pairing_K (χ, N b) = pairing_L (res χ, b)` for `χ ∈ H¹(K,ℤ/n)`, `b ∈ H¹(L,μ_n)`. -/
theorem exercise_1_3
    (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
    (n : ℕ) (hn : 1 ≤ n) (χ : H1CyclicCharacters K n) (b : H1Kummer L n) :
    absoluteLocalTatePairing K n χ (kummerNorm K L n b) =
      absoluteLocalTatePairingOver L (SeparableClosure K) n
        (cyclicCharacterRestriction K (SeparableClosure K) L n χ) b :=
  NT0347Scratch.exercise_1_3_proved K L n hn χ b

end

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_1_Ex3

#print axioms Neukirch_ANT_V_1_Ex3.Neukirch.Chapter5.Exercises.exercise_1_3
