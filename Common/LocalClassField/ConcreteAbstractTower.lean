import Common.LocalClassField.ConcreteFiniteAbstractFixedField

set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology

noncomputable section

variable (K : Type) [Field K]

theorem concreteAbstractFixedField_le
    {H J : ClosedSubgroup (concreteAbsoluteGalois K)}
    (hJH : J.toSubgroup ≤ H.toSubgroup) :
    concreteAbstractFixedField K H ≤ concreteAbstractFixedField K J :=
  IntermediateField.fixedField_le hJH

/-- The upper fixed field, with scalars extended from the lower fixed field. -/
def concreteRelativeFixedField
    {H J : ClosedSubgroup (concreteAbsoluteGalois K)}
    (hJH : J.toSubgroup ≤ H.toSubgroup) :
    IntermediateField (concreteAbstractFixedField K H) (SeparableClosure K) :=
  IntermediateField.extendScalars (concreteAbstractFixedField_le K hJH)

/-- The abstract relative subgroup corresponds to automorphisms fixing
the upper concrete field. -/
theorem concreteMapExtensionSubgroup_eq_fixingSubgroup
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup) :
    (extensionSubgroup H J hJH).map
      (concreteSubgroupEquivGaloisGroup K H).toMonoidHom =
      (concreteRelativeFixedField K hJH).fixingSubgroup := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hσJ : (σ.1 : concreteAbsoluteGalois K) ∈ J :=
      (mem_extensionSubgroup_iff H J hJH σ).1 hσ
    have hfix : ∀ y ∈ concreteAbstractFixedField K J, σ.1 y = y := by
      have hσfix : σ.1 ∈ (concreteAbstractFixedField K J).fixingSubgroup := by
        change σ.1 ∈ (IntermediateField.fixedField J.toSubgroup).fixingSubgroup
        rw [InfiniteGalois.fixingSubgroup_fixedField J]
        exact hσJ
      exact (IntermediateField.mem_fixingSubgroup_iff
        (concreteAbstractFixedField K J) σ.1).1 hσfix
    exact hfix x hx
  · intro hτ
    let σ : H.toSubgroup :=
      (concreteSubgroupEquivGaloisGroup K H).symm τ
    refine ⟨σ, ?_, (concreteSubgroupEquivGaloisGroup K H).apply_symm_apply τ⟩
    apply (mem_extensionSubgroup_iff H J hJH σ).2
    have hσfix : (σ.1 : concreteAbsoluteGalois K) ∈
        (concreteAbstractFixedField K J).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hτfix := (IntermediateField.mem_fixingSubgroup_iff
        (concreteRelativeFixedField K hJH) τ).1 hτ x hx
      calc
        σ.1 x = concreteSubgroupEquivGaloisGroup K H σ x := rfl
        _ = τ x := by
          rw [show concreteSubgroupEquivGaloisGroup K H σ = τ by
            exact (concreteSubgroupEquivGaloisGroup K H).apply_symm_apply τ]
        _ = x := hτfix
    change σ.1 ∈ (IntermediateField.fixedField J.toSubgroup).fixingSubgroup at hσfix
    rw [InfiniteGalois.fixingSubgroup_fixedField J] at hσfix
    exact hσfix

theorem concreteRelativeFixingSubgroup_normal
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    (concreteRelativeFixedField K hJH).fixingSubgroup.Normal := by
  have hmap : ((extensionSubgroup H J hJH).map
      (concreteSubgroupEquivGaloisGroup K H).toMonoidHom).Normal :=
    hnormal.map (concreteSubgroupEquivGaloisGroup K H).toMonoidHom
      (concreteSubgroupEquivGaloisGroup K H).surjective
  rw [concreteMapExtensionSubgroup_eq_fixingSubgroup K H J hJH] at hmap
  exact hmap

theorem concreteRelativeFixedField_isGalois
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    IsGalois (concreteAbstractFixedField K H)
      (concreteRelativeFixedField K hJH) := by
  apply (InfiniteGalois.normal_iff_isGalois
    (concreteRelativeFixedField K hJH)).1
  exact concreteRelativeFixingSubgroup_normal K H J hJH hnormal

def concreteRelativeToAmbientQuotient
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := concreteRelativeFixingSubgroup_normal K H J hJH hnormal
    H.toSubgroup →*
      Gal(SeparableClosure K / concreteAbstractFixedField K H) ⧸
        (concreteRelativeFixedField K hJH).fixingSubgroup := by
  letI : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  exact (QuotientGroup.mk'
    (concreteRelativeFixedField K hJH).fixingSubgroup).comp
      (concreteSubgroupEquivGaloisGroup K H).toMonoidHom

theorem concreteRelativeToAmbientQuotient_ker
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := concreteRelativeFixingSubgroup_normal K H J hJH hnormal
    (concreteRelativeToAmbientQuotient K H J hJH hnormal).ker =
      extensionSubgroup H J hJH := by
  let : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  ext σ
  change
    QuotientGroup.mk' (concreteRelativeFixedField K hJH).fixingSubgroup
        (concreteSubgroupEquivGaloisGroup K H σ) = 1 ↔
      σ ∈ extensionSubgroup H J hJH
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [← concreteMapExtensionSubgroup_eq_fixingSubgroup K H J hJH]
  constructor
  · rintro ⟨τ, hτ, hτσ⟩
    have : τ = σ :=
      (concreteSubgroupEquivGaloisGroup K H).injective hτσ
    simpa [this] using hτ
  · intro hσ
    exact ⟨σ, hσ, rfl⟩

theorem concreteRelativeToAmbientQuotient_surjective
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := concreteRelativeFixingSubgroup_normal K H J hJH hnormal
    Function.Surjective
      (concreteRelativeToAmbientQuotient K H J hJH hnormal) := by
  let : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  intro q
  refine Quotient.inductionOn' q ?_
  intro τ
  refine ⟨(concreteSubgroupEquivGaloisGroup K H).symm τ, ?_⟩
  change QuotientGroup.mk
    (concreteSubgroupEquivGaloisGroup K H
      ((concreteSubgroupEquivGaloisGroup K H).symm τ)) =
      QuotientGroup.mk τ
  rw [(concreteSubgroupEquivGaloisGroup K H).apply_symm_apply]

def concreteExtensionQuotientEquivAmbient
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := hnormal
    letI := concreteRelativeFixingSubgroup_normal K H J hJH hnormal
    H.toSubgroup ⧸ extensionSubgroup H J hJH ≃*
      Gal(SeparableClosure K / concreteAbstractFixedField K H) ⧸
        (concreteRelativeFixedField K hJH).fixingSubgroup := by
  letI := hnormal
  letI : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  exact (QuotientGroup.quotientMulEquivOfEq
      (concreteRelativeToAmbientQuotient_ker K H J hJH hnormal).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (concreteRelativeToAmbientQuotient K H J hJH hnormal)
      (concreteRelativeToAmbientQuotient_surjective K H J hJH hnormal))

def concreteExtensionQuotientEquivGaloisGroup
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal) :
    letI := hnormal
    H.toSubgroup ⧸ extensionSubgroup H J hJH ≃*
      Gal(concreteRelativeFixedField K hJH / concreteAbstractFixedField K H) := by
  letI := hnormal
  letI : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  let M : ClosedSubgroup (Gal(SeparableClosure K / concreteAbstractFixedField K H)) :=
    ⟨(concreteRelativeFixedField K hJH).fixingSubgroup,
      InfiniteGalois.fixingSubgroup_isClosed (concreteRelativeFixedField K hJH)⟩
  letI : M.toSubgroup.Normal := by
    exact concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  exact (concreteExtensionQuotientEquivAmbient K H J hJH hnormal).trans
    ((InfiniteGalois.normalAutEquivQuotient M).trans
      (AlgEquiv.autCongr
        (IntermediateField.equivOfEq
          (InfiniteGalois.fixedField_fixingSubgroup
            (concreteRelativeFixedField K hJH)))))

theorem concreteRelativeFixedField_finiteDimensional
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H J hJH)) :
    FiniteDimensional (concreteAbstractFixedField K H)
      (concreteRelativeFixedField K hJH) := by
  let e := concreteSubgroupEquivGaloisGroup K H
  have himage : (extensionSubgroup H J hJH).map e.toMonoidHom =
      (concreteRelativeFixedField K hJH).fixingSubgroup :=
    concreteMapExtensionSubgroup_eq_fixingSubgroup K H J hJH
  have hindex : (concreteRelativeFixedField K hJH).fixingSubgroup.index ≠ 0 := by
    rw [← himage]
    intro hzero
    have hdiv : ((extensionSubgroup H J hJH).map e.toMonoidHom).index ∣
        (extensionSubgroup H J hJH).index :=
      (extensionSubgroup H J hJH).index_map_dvd e.surjective
    rw [hzero] at hdiv
    exact (@Subgroup.index_ne_zero_of_finite _ _
      (extensionSubgroup H J hJH) hfinite)
        (eq_zero_of_zero_dvd hdiv)
  let : Finite
      (Gal(SeparableClosure K / concreteAbstractFixedField K H) ⧸
        (concreteRelativeFixedField K hJH).fixingSubgroup) :=
    (Subgroup.index_ne_zero_iff_finite
      (H := (concreteRelativeFixedField K hJH).fixingSubgroup)).mp hindex
  let : Subgroup.FiniteIndex
      (concreteRelativeFixedField K hJH).fixingSubgroup :=
    (concreteRelativeFixedField K hJH).fixingSubgroup.finiteIndex_of_finite_quotient
  apply (InfiniteGalois.isOpen_iff_finite
    (K := SeparableClosure K) (concreteRelativeFixedField K hJH)).1
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex
    (concreteRelativeFixedField K hJH).fixingSubgroup
    (InfiniteGalois.fixingSubgroup_isClosed (concreteRelativeFixedField K hJH))

theorem concreteFiniteAbstractExtension_degree_eq_finrank
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    (hfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H J hJH)) :
    ((DegreeData.FiniteAbstractExtension.ofInclusion J H hJH).degree : ℕ) =
      Module.finrank (concreteAbstractFixedField K H)
        (concreteRelativeFixedField K hJH) := by
  let := hnormal
  let : Finite (H.toSubgroup ⧸ extensionSubgroup H J hJH) := hfinite
  let : FiniteDimensional (concreteAbstractFixedField K H)
      (concreteRelativeFixedField K hJH) :=
    concreteRelativeFixedField_finiteDimensional K H J hJH hfinite
  let : IsGalois (concreteAbstractFixedField K H)
      (concreteRelativeFixedField K hJH) :=
    concreteRelativeFixedField_isGalois K H J hJH hnormal
  calc
    ((DegreeData.FiniteAbstractExtension.ofInclusion J H hJH).degree : ℕ) =
        (extensionSubgroup H J hJH).index :=
      (DegreeData.FiniteAbstractExtension.ofInclusion J H hJH).extensionSubgroup_index_eq_degree.symm
    _ = Nat.card (H.toSubgroup ⧸ extensionSubgroup H J hJH) :=
      Subgroup.index_eq_card (extensionSubgroup H J hJH)
    _ = Nat.card (Gal(concreteRelativeFixedField K hJH / concreteAbstractFixedField K H)) :=
      Nat.card_congr
        (concreteExtensionQuotientEquivGaloisGroup K H J hJH hnormal).toEquiv
    _ = Module.finrank (concreteAbstractFixedField K H)
        (concreteRelativeFixedField K hJH) :=
      IsGalois.card_aut_eq_finrank
        (concreteAbstractFixedField K H)
        (concreteRelativeFixedField K hJH)

theorem concreteExtensionQuotientEquivGaloisGroup_mk_apply_val
    (H J : ClosedSubgroup (concreteAbsoluteGalois K))
    (hJH : J.toSubgroup ≤ H.toSubgroup)
    (hnormal : (extensionSubgroup H J hJH).Normal)
    (σ : H.toSubgroup)
    (x : concreteRelativeFixedField K hJH) :
    letI := hnormal
    σ.1 (x : SeparableClosure K) =
      (((concreteExtensionQuotientEquivGaloisGroup K H J hJH hnormal
          (QuotientGroup.mk' (extensionSubgroup H J hJH) σ)) x :
        concreteRelativeFixedField K hJH) : SeparableClosure K) := by
  let := hnormal
  let : (concreteRelativeFixedField K hJH).fixingSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  let M : ClosedSubgroup (Gal(SeparableClosure K / concreteAbstractFixedField K H)) :=
    ⟨(concreteRelativeFixedField K hJH).fixingSubgroup,
      InfiniteGalois.fixingSubgroup_isClosed (concreteRelativeFixedField K hJH)⟩
  let : M.toSubgroup.Normal :=
    concreteRelativeFixingSubgroup_normal K H J hJH hnormal
  have hq :
      concreteExtensionQuotientEquivAmbient K H J hJH hnormal
          (QuotientGroup.mk' (extensionSubgroup H J hJH) σ) =
        QuotientGroup.mk'
          (concreteRelativeFixedField K hJH).fixingSubgroup
          (concreteSubgroupEquivGaloisGroup K H σ) := by
    rfl
  rw [concreteExtensionQuotientEquivGaloisGroup, MulEquiv.trans_apply, hq,
    MulEquiv.trans_apply]
  change σ.1 (x : SeparableClosure K) =
    ((((IntermediateField.equivOfEq
      (InfiniteGalois.fixedField_fixingSubgroup
        (concreteRelativeFixedField K hJH))).autCongr
      (InfiniteGalois.normalAutEquivQuotient M
        ((concreteSubgroupEquivGaloisGroup K H σ :
          Gal(SeparableClosure K / concreteAbstractFixedField K H)) :
          Gal(SeparableClosure K / concreteAbstractFixedField K H) ⧸
            (concreteRelativeFixedField K hJH).fixingSubgroup))) x :
      concreteRelativeFixedField K hJH) : SeparableClosure K)
  rw [InfiniteGalois.normalAutEquivQuotient_apply,
    AlgEquiv.autCongr_apply]
  simp only [AlgEquiv.trans_apply, IntermediateField.equivOfEq_symm,
    IntermediateField.equivOfEq_apply]
  change σ.1 (x : SeparableClosure K) =
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField M.toSubgroup)
      (concreteSubgroupEquivGaloisGroup K H σ))
      ⟨(x : SeparableClosure K), _⟩ : IntermediateField.fixedField M.toSubgroup) :
        SeparableClosure K)
  rw [AlgEquiv.restrictNormalHom_apply]
  rfl

end

end LocalClassFieldTheory
