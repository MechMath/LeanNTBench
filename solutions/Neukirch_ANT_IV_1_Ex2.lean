/- @problem
id:          NT-0273
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/283
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace Neukirch_ANT_IV_1_Ex2


namespace Sec1

namespace IV_1_ex2

variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
variable {ι : Type*} (Ki : ι → IntermediateField k Ω)

/-- Each `Kᵢ` sits inside the composite `K = ⨆ j, Kⱼ`, via the inclusion
`Kᵢ ≤ ⨆ j, Kⱼ`; this is the algebra structure along which automorphisms of `K|k`
are restricted to `Kᵢ|k`. -/
noncomputable scoped instance (i : ι) : Algebra ↥(Ki i) ↥(⨆ j, Ki j) :=
  (IntermediateField.inclusion (le_iSup Ki i)).toAlgebra

scoped instance (i : ι) : IsScalarTower k ↥(Ki i) ↥(⨆ j, Ki j) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `Kᵢ' = ` the composite of the extensions `Kⱼ|k` with `j ≠ i`. -/
def compositeAway (i : ι) : IntermediateField k Ω :=
  ⨆ (j : ι) (_ : j ≠ i), Ki j

private theorem sup_compositeAway (i : ι) :
    Ki i ⊔ compositeAway k Ω Ki i = ⨆ j, Ki j := by
  apply le_antisymm
  · apply sup_le
    · exact le_iSup Ki i
    · apply iSup_le
      intro j
      apply iSup_le
      intro _
      exact le_iSup Ki j
  · apply iSup_le
    intro j
    by_cases hij : j = i
    · subst j
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hij le_rfl))

variable [∀ i, IsGalois k ↥(Ki i)]

private theorem composite_isGalois : IsGalois k ↥(⨆ i, Ki i) := by
  letI : ∀ i, Algebra.IsSeparable k ↥(Ki i) := fun i => (inferInstance : IsGalois k ↥(Ki i)).to_isSeparable
  letI : ∀ i, Normal k ↥(Ki i) := fun i => (inferInstance : IsGalois k ↥(Ki i)).to_normal
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

omit [∀ i, IsGalois k ↥(Ki i)] in
private theorem iSup_restrict_eq_top :
    (⨆ i, (Ki i).restrict (le_iSup Ki i) : IntermediateField k ↥(⨆ j, Ki j)) = ⊤ := by
  let E := ⨆ i, Ki i
  let F (i : ι) : IntermediateField k E := (Ki i).restrict (le_iSup Ki i)
  apply (IntermediateField.lift_injective E)
  rw [IntermediateField.lift_top]
  apply le_antisymm
  · exact IntermediateField.lift_le _
  · change (⨆ i, Ki i) ≤ IntermediateField.lift (⨆ i, F i)
    apply iSup_le
    intro i
    rw [← IntermediateField.lift_restrict (le_iSup Ki i)]
    exact IntermediateField.map_mono E.val (le_iSup F i)

/-- The canonical map `G(K|k) → ∏ᵢ G(Kᵢ|k)`, `σ ↦ (σ|_{Kᵢ})ᵢ` (each component well
defined because `Kᵢ|k` is normal), as a group homomorphism. Its target carries the
product topology, each factor having its Krull topology. -/
noncomputable def restrictionHom :
    (↥(⨆ i, Ki i) ≃ₐ[k] ↥(⨆ i, Ki i)) →* (∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) :=
  Pi.monoidHom fun i =>
    AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥(⨆ j, Ki j)) ↥(Ki i)

private theorem restrictionHom_continuous : Continuous (restrictionHom k Ω Ki) := by
  let E := ⨆ i, Ki i
  apply continuous_pi
  intro i
  let j : Ki i →ₐ[k] E := IntermediateField.inclusion (le_iSup Ki i)
  change Continuous (AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥E) ↥(Ki i))
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr ?_)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨F, hF, hFU⟩ := hU
  let F' : IntermediateField k E := F.map j
  haveI : FiniteDimensional k F := hF
  haveI : FiniteDimensional k F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap F j).toLinearEquiv
  apply mem_nhds_iff.mpr
  refine ⟨(F'.fixingSubgroup : Set (E ≃ₐ[k] E)), ?_,
    F'.fixingSubgroup_isOpen, F'.fixingSubgroup.one_mem⟩
  intro σ hσ
  apply hFU
  change σ ∈ F'.fixingSubgroup at hσ
  change (AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥E) ↥(Ki i) σ) ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  apply j.injective
  have hc := AlgEquiv.restrictNormal_commutes (χ := σ) (E := ↥(Ki i)) x
  exact hc.trans (hσ (j x) ((IntermediateField.map_mem_map F j).mpr hx))

private theorem coordinate_surjective
    (h : ∀ i, Ki i ⊓ compositeAway k Ω Ki i = ⊥) (i : ι) :
    ∀ τ : ↥(Ki i) ≃ₐ[k] ↥(Ki i),
      ∃ σ : ↥(⨆ j, Ki j) ≃ₐ[k] ↥(⨆ j, Ki j),
        σ ∈ ((compositeAway k Ω Ki i).restrict
          (by rw [← sup_compositeAway k Ω Ki i]; exact le_sup_right)).fixingSubgroup ∧
        restrictionHom k Ω Ki σ i = τ := by
  let E := ⨆ j, Ki j
  let A : IntermediateField k E := (compositeAway k Ω Ki i).restrict
    (by change compositeAway k Ω Ki i ≤ ⨆ j, Ki j
        rw [← sup_compositeAway k Ω Ki i]
        exact le_sup_right)
  let j : Ki i →ₐ[k] E := IntermediateField.inclusion (le_iSup Ki i)
  letI : IsGalois k E := composite_isGalois k Ω Ki
  letI : CompactSpace (E ≃ₐ[k] E) := inferInstance
  letI : T2Space (↥(Ki i) ≃ₐ[k] ↥(Ki i)) := krullTopology_t2
  let r : A.fixingSubgroup →* (↥(Ki i) ≃ₐ[k] ↥(Ki i)) :=
    (AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥E) ↥(Ki i)).comp A.fixingSubgroup.subtype
  have hc : Continuous r :=
    ((continuous_apply i).comp (restrictionHom_continuous k Ω Ki)).comp continuous_subtype_val
  letI : CompactSpace A.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed A).isCompact
  have hclosed : IsClosed (Set.range r) := (isCompact_range hc).isClosed
  let H : ClosedSubgroup (↥(Ki i) ≃ₐ[k] ↥(Ki i)) := ⟨r.range, hclosed⟩
  have hfield : IntermediateField.fixedField r.range = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hxA : j x ∈ A := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup A]
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hr : r ⟨σ, hσ⟩ x = x := by
        rw [IntermediateField.mem_fixedField_iff] at hx
        exact hx _ ⟨⟨σ, hσ⟩, rfl⟩
      have hcomm := AlgEquiv.restrictNormal_commutes (χ := σ) (E := ↥(Ki i)) x
      exact hcomm.symm.trans (congrArg j hr)
    have hxAway : (x : Ω) ∈ compositeAway k Ω Ki i := by
      exact (IntermediateField.mem_restrict _ (j x)).mp hxA
    have hxbot : (x : Ω) ∈ (⊥ : IntermediateField k Ω) := by
      rw [← h i]
      exact ⟨x.property, hxAway⟩
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hxbot
    exact IntermediateField.mem_bot.mpr ⟨a, Subtype.val_injective ha⟩
  have hsurj : Function.Surjective r := by
    apply MonoidHom.range_eq_top.mp
    have htop : H.toSubgroup = ⊤ := by
      rw [← InfiniteGalois.fixingSubgroup_fixedField H]
      change (IntermediateField.fixedField r.range).fixingSubgroup = ⊤
      rw [hfield, IntermediateField.fixingSubgroup_bot]
    exact htop
  intro τ
  obtain ⟨σ, hστ⟩ := hsurj τ
  exact ⟨σ.1, σ.2, hστ⟩

/-- **Neukirch IV.§1, Exercise 2** (p. 264).

"Given a family of Galois extensions `Kᵢ|k` in `Ω|k`, let `K|k` be the composite
of all `Kᵢ|k`, and `Kᵢ'|k` the composite of the extensions `Kⱼ|k` such that
`j ≠ i`. If `Kᵢ ∩ Kᵢ' = k` for all `i`, then one has a topological isomorphism
`G(K|k) ≅ ∏ᵢ G(Kᵢ|k)`."

The composite `K` is `⨆ i, Ki i`, `Kᵢ ∩ Kᵢ' = k` is `Ki i ⊓ compositeAway k Ω Ki i = ⊥`,
and the topological isomorphism is realized by the canonical restriction map
`restrictionHom` (a `MonoidHom` by construction) being bijective and a
homeomorphism onto the product of the groups `G(Kᵢ|k)` with the product topology. -/
theorem statement (h : ∀ i, Ki i ⊓ compositeAway k Ω Ki i = ⊥) :
    Function.Bijective (restrictionHom k Ω Ki) ∧
      IsHomeomorph (restrictionHom k Ω Ki) := by
  let E := ⨆ i, Ki i
  letI : IsGalois k E := composite_isGalois k Ω Ki
  letI : CompactSpace (E ≃ₐ[k] E) := inferInstance
  have hc : Continuous (restrictionHom k Ω Ki) := restrictionHom_continuous k Ω Ki
  have hinj : Function.Injective (restrictionHom k Ω Ki) := by
    refine (injective_iff_map_eq_one _).mpr fun σ hσ => ?_
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ IntermediateField.adjoin k
        (⋃ i, ((Ki i).restrict (le_iSup Ki i) : Set E)) := by
      rw [← IntermediateField.iSup_eq_adjoin,
        iSup_restrict_eq_top (k := k) (Ω := Ω) Ki]
      trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hxKi : (x : Ω) ∈ Ki i :=
          (IntermediateField.mem_restrict (le_iSup Ki i) x).mp hi
        let y : Ki i := ⟨(x : Ω), hxKi⟩
        let j : Ki i →ₐ[k] E := IntermediateField.inclusion (le_iSup Ki i)
        have hxy : j y = x := Subtype.ext rfl
        rw [← hxy]
        have hr : (restrictionHom k Ω Ki σ i) y = y := by rw [hσ]; rfl
        have hcomm := AlgEquiv.restrictNormal_commutes (χ := σ) (E := ↥(Ki i)) y
        exact hcomm.symm.trans (congrArg j hr)
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  have hsurj : Function.Surjective (restrictionHom k Ω Ki) := by
    classical
    let f := restrictionHom k Ω Ki
    let lift (τ : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) (i : ι) : E ≃ₐ[k] E :=
      Classical.choose (coordinate_surjective k Ω Ki h i (τ i))
    have hlift (τ : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) (i : ι) :=
      Classical.choose_spec (coordinate_surjective k Ω Ki h i (τ i))
    have hsame (τ : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) (i : ι) :
        f (lift τ i) i = τ i := by
      simpa [f, lift] using (hlift τ i).2
    have hne (τ : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) (i j : ι) (hij : j ≠ i) :
        f (lift τ i) j = 1 := by
      apply AlgEquiv.ext
      intro x
      let jmap : Ki j →ₐ[k] E := IntermediateField.inclusion (le_iSup Ki j)
      have haway : Ki j ≤ compositeAway k Ω Ki i :=
        le_iSup_of_le j (le_iSup_of_le hij le_rfl)
      have hxA : jmap x ∈ (compositeAway k Ω Ki i).restrict
          (by change compositeAway k Ω Ki i ≤ ⨆ j, Ki j
              rw [← sup_compositeAway k Ω Ki i]
              exact le_sup_right) := by
        exact (IntermediateField.mem_restrict _ (jmap x)).mpr (haway x.property)
      have hfix := (hlift τ i).1
      rw [IntermediateField.mem_fixingSubgroup_iff] at hfix
      have hfix' := hfix (jmap x) hxA
      have hcomm := AlgEquiv.restrictNormal_commutes
        (χ := lift τ i) (E := ↥(Ki j)) x
      apply jmap.injective
      exact hcomm.trans hfix'
    have hfinite (τ : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i)) (I : Finset ι) :
        ∃ σ : E ≃ₐ[k] E, f σ = I.piecewise τ 1 := by
      induction I using Finset.induction with
      | empty => exact ⟨1, by simp⟩
      | @insert i I hi ih =>
        obtain ⟨σ, hσ⟩ := ih
        refine ⟨(lift τ i) * σ, ?_⟩
        funext j
        rw [map_mul, Pi.mul_apply, hσ]
        by_cases hij : j = i
        · subst j
          simp [hsame, hi]
        · simp [hne τ i j hij, hij]
    have hclosed : IsClosed (Set.range f) := (isCompact_range hc).isClosed
    have hdense : Dense (Set.range f) := by
      rw [dense_iff_closure_eq]
      apply Set.eq_univ_of_forall
      intro τ
      apply mem_closure_iff_nhds.mpr
      intro U hU
      obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds hU (1 : ∀ i, ↥(Ki i) ≃ₐ[k] ↥(Ki i))
      obtain ⟨σ, hσ⟩ := hfinite τ I
      exact ⟨I.piecewise τ 1, ⟨hI, σ, hσ⟩⟩
    intro τ
    have hτ : τ ∈ Set.range f := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
      trivial
    exact hτ
  exact ⟨⟨hinj, hsurj⟩, (isHomeomorph_iff_continuous_bijective).mpr
    ⟨hc, ⟨hinj, hsurj⟩⟩⟩

end IV_1_ex2

end Sec1

end Neukirch_ANT_IV_1_Ex2
