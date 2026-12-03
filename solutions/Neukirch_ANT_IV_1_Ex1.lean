/- @problem
id:          NT-0272
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/282
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_1_Ex1


namespace Sec1

namespace IV_1_ex1

variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
variable (L K : IntermediateField k Ω)

/-- The composite `LK = L ⊔ K` (inside `Ω`) is an algebra over `K`,
via the inclusion `K ≤ L ⊔ K`. This realizes the extension `LK|K`, so that
`↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)` is the Galois group `G(LK|K)` with its Krull topology. -/
noncomputable scoped instance : Algebra ↥K ↥(L ⊔ K) :=
  (IntermediateField.inclusion (le_sup_right : K ≤ L ⊔ K)).toAlgebra

scoped instance : IsScalarTower k ↥K ↥(L ⊔ K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The composite `LK = L ⊔ K` is an algebra over `L`, via the inclusion `L ≤ L ⊔ K`
(used to restrict automorphisms of `LK` to the normal subextension `L|k`). -/
noncomputable scoped instance : Algebra ↥L ↥(L ⊔ K) :=
  (IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ K)).toAlgebra

scoped instance : IsScalarTower k ↥L ↥(L ⊔ K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Forgetting scalars: a `K`-automorphism of `LK = L ⊔ K` is in particular a
`k`-automorphism (`K|k` being an extension), as a homomorphism of groups. -/
noncomputable def restrictScalarsHom :
    (↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)) →* (↥(L ⊔ K) ≃ₐ[k] ↥(L ⊔ K)) where
  toFun σ := AlgEquiv.restrictScalars k σ
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsGalois k ↥L]

private theorem compositum_isGalois : IsGalois ↥K ↥(L ⊔ K) := by
  let E := L ⊔ K
  let S : Set E := {x | (x : Ω) ∈ L}
  let j : L →ₐ[k] E := IntermediateField.inclusion le_sup_left
  have hS (x : E) (hx : x ∈ S) :
      IsIntegral ↥K x ∧ ((minpoly ↥K x).map (algebraMap ↥K E)).Splits := by
    let y : L := ⟨(x : Ω), hx⟩
    have hj : j y = x := Subtype.ext rfl
    have hy : IsIntegral k y := IsGalois.integral k y
    have hsplit : ((minpoly k y).map (algebraMap k E)).Splits := by
      have h₁ : ((minpoly k y).map (algebraMap k L)).Splits := IsGalois.splits k y
      simpa only [Polynomial.map_map, j.comp_algebraMap] using h₁.map j.toRingHom
    have hxint : IsIntegral k x := by
      rw [← hj]
      exact hy.map j
    have hmin : minpoly k y = minpoly k x := by
      rw [← hj]
      exact (minpoly.algHom_eq j j.injective y).symm
    rw [hmin] at hsplit
    exact ⟨hxint.tower_top, hxint.minpoly_splits_tower_top hsplit⟩
  have hadjoin : IntermediateField.adjoin (↥K) S = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    let L' : IntermediateField k E := L.restrict le_sup_left
    let K' : IntermediateField k E := K.restrict le_sup_right
    have hjoin : L' ⊔ K' = ⊤ := by
      rw [← IntermediateField.lift_inj, IntermediateField.lift_top,
        IntermediateField.lift_sup, IntermediateField.lift_restrict le_sup_left,
        IntermediateField.lift_restrict le_sup_right]
    apply top_unique
    rw [← hjoin]
    apply sup_le
    · intro x hx
      exact IntermediateField.subset_adjoin (↥K) S
        ((IntermediateField.mem_restrict (le_sup_left : L ≤ E) x).mp hx)
    · intro x hx
      have hxK : (x : Ω) ∈ K :=
        (IntermediateField.mem_restrict (le_sup_right : K ≤ E) x).mp hx
      have hxeq : (algebraMap ↥K E ⟨(x : Ω), hxK⟩) = x := Subtype.ext rfl
      rw [← hxeq]
      exact (IntermediateField.adjoin (↥K) S).algebraMap_mem _
  have hnormal : Normal ↥K E := by
    apply normal_iff.mpr
    intro x
    have hx : x ∈ IntermediateField.adjoin (↥K) S := hadjoin ▸ trivial
    have hsplit := IntermediateField.splits_of_mem_adjoin (F := ↥K) (K := E) (L := E) hS hx
    have halg : Algebra.IsAlgebraic ↥K (IntermediateField.adjoin (↥K) S) :=
      IntermediateField.isAlgebraic_adjoin fun y hy => (hS y hy).1
    have hxint : IsIntegral ↥K x := by
      let z : IntermediateField.adjoin (↥K) S := ⟨x, hadjoin ▸ trivial⟩
      letI : Algebra.IsIntegral ↥K (IntermediateField.adjoin (↥K) S) := halg.isIntegral
      have hz := (show IsIntegral ↥K z from Algebra.IsIntegral.isIntegral z).map
        (IntermediateField.adjoin (↥K) S).val
      simpa only [Subtype.coe_mk] using hz
    exact ⟨hxint, hsplit⟩
  have hsep : Algebra.IsSeparable ↥K E := by
    have hsepS : ∀ x ∈ S, IsSeparable ↥K x := by
      intro x hx
      let y : L := ⟨(x : Ω), hx⟩
      have hy : IsSeparable k y := IsGalois.separable k y
      have hy' : IsSeparable k x := by
        have hj : j y = x := Subtype.ext rfl
        rw [← hj]
        exact hy.map j j.injective
      exact IsSeparable.tower_top ↥K hy'
    letI : Algebra.IsSeparable ↥K (IntermediateField.adjoin (↥K) S) :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable (↥K) E).mpr hsepS
    constructor
    intro x
    let z : IntermediateField.adjoin (↥K) S := ⟨x, hadjoin ▸ trivial⟩
    have hz : IsSeparable ↥K z := Algebra.IsSeparable.isSeparable ↥K z
    have hx := hz.map (IntermediateField.adjoin (↥K) S).val
      (IntermediateField.adjoin (↥K) S).val.injective
    simpa only [Subtype.coe_mk] using hx
  exact isGalois_iff.mpr ⟨hsep, hnormal⟩

/-- The canonical restriction map `G(LK|K) → G(L|k)`, `σ ↦ σ|_L` (well defined
because `L|k` is normal, via `AlgEquiv.restrictNormalHom`), as a group homomorphism. -/
noncomputable def restrictionHom :
    (↥(L ⊔ K) ≃ₐ[↥K] ↥(L ⊔ K)) →* (↥L ≃ₐ[k] ↥L) :=
  (AlgEquiv.restrictNormalHom (F := k) (K₁ := ↥(L ⊔ K)) ↥L).comp
    (restrictScalarsHom k Ω L K)

private theorem restrictionHom_continuous :
    Continuous (restrictionHom k Ω L K) := by
  let E := L ⊔ K
  let j : L →ₐ[k] E := IntermediateField.inclusion le_sup_left
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr ?_)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨F, hF, hFU⟩ := hU
  let F' : IntermediateField k E := F.map j
  let T : IntermediateField ↥K E := IntermediateField.adjoin ↥K (F' : Set E)
  haveI : FiniteDimensional k F := hF
  haveI : FiniteDimensional k F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap F j).toLinearEquiv
  haveI : Algebra.IsAlgebraic k F' := Algebra.IsAlgebraic.of_finite k F'
  have hT : FiniteDimensional ↥K T := by
    apply Module.rank_lt_aleph0_iff.mp
    exact lt_of_le_of_lt
      (IntermediateField.adjoin_rank_le_of_isAlgebraic_right (↥K) F')
      (Module.rank_lt_aleph0 k F')
  letI : FiniteDimensional ↥K T := hT
  apply mem_nhds_iff.mpr
  refine ⟨(T.fixingSubgroup : Set (E ≃ₐ[↥K] E)), ?_,
    T.fixingSubgroup_isOpen, T.fixingSubgroup.one_mem⟩
  intro σ hσ
  apply hFU
  change σ ∈ T.fixingSubgroup at hσ
  change (restrictionHom k Ω L K σ) ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  have hxF' : j x ∈ F' := (IntermediateField.map_mem_map F j).mpr hx
  have hxT : j x ∈ T := IntermediateField.subset_adjoin ↥K (F' : Set E) hxF'
  apply j.injective
  have hc := AlgEquiv.restrictNormal_commutes
    (χ := AlgEquiv.restrictScalars k σ) (E := ↥L) x
  simpa only [restrictionHom, restrictScalarsHom, MonoidHom.coe_comp,
    Function.comp_apply] using hc.trans (hσ (j x) hxT)

/-- **Neukirch IV.§1, Exercise 1** (p. 264).

"Let `L|k` be a Galois extension and `K|k` an arbitrary extension, both contained
in a common extension `Ω|k`. If `L ∩ K = k`, then the mapping
`G(LK|K) → G(L|k)`, `σ ↦ σ|_L`,
is a topological isomorphism, that is, an isomorphism of groups and a
homeomorphism of topological spaces."

Here `L ∩ K = k` is `L ⊓ K = ⊥` (the bottom intermediate field of `Ω|k` is `k`),
the map is the canonical `restrictionHom` above (a `MonoidHom` by construction),
and both automorphism groups carry the Krull topology. -/
theorem statement (h : L ⊓ K = ⊥) :
    Function.Bijective (restrictionHom k Ω L K) ∧
      IsHomeomorph (restrictionHom k Ω L K) := by
  let E := L ⊔ K
  let j : L →ₐ[k] E := IntermediateField.inclusion le_sup_left
  letI : IsGalois ↥K E := compositum_isGalois k Ω L K
  letI : CompactSpace (E ≃ₐ[↥K] E) := inferInstance
  letI : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  have hc : Continuous (restrictionHom k Ω L K) :=
    restrictionHom_continuous k Ω L K
  have hclosed : IsClosed (Set.range (restrictionHom k Ω L K)) :=
    (isCompact_range hc).isClosed
  let H : ClosedSubgroup (L ≃ₐ[k] L) :=
    ⟨(restrictionHom k Ω L K).range, hclosed⟩
  have hfield : IntermediateField.fixedField (restrictionHom k Ω L K).range = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hxK : (x : Ω) ∈ K := by
      have hxE : j x ∈ (⊥ : IntermediateField ↥K E) := by
        apply (InfiniteGalois.mem_bot_iff_fixed (j x)).mpr
        intro σ
        have hr : (restrictionHom k Ω L K σ) x = x := by
          rw [IntermediateField.mem_fixedField_iff] at hx
          exact hx _ ⟨σ, rfl⟩
        have hcσ := AlgEquiv.restrictNormal_commutes
          (χ := AlgEquiv.restrictScalars k σ) (E := ↥L) x
        calc
          σ (j x) = j ((restrictionHom k Ω L K σ) x) := by
            simpa only [restrictionHom, restrictScalarsHom, MonoidHom.coe_comp,
              Function.comp_apply] using hcσ.symm
          _ = j x := congrArg j hr
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hxE
      have hyΩ := congrArg (fun z : E => (z : Ω)) hy
      change (algebraMap ↥K E y : Ω) = (j x : Ω) at hyΩ
      have hyΩ' : (algebraMap ↥K E y : Ω) = (x : Ω) := hyΩ
      exact hyΩ' ▸ y.property
    have hxbot : (x : Ω) ∈ (⊥ : IntermediateField k Ω) := by
      rw [← h]
      exact ⟨x.property, hxK⟩
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hxbot
    exact IntermediateField.mem_bot.mpr ⟨a, Subtype.val_injective ha⟩
  have hsurj : Function.Surjective (restrictionHom k Ω L K) := by
    apply MonoidHom.range_eq_top.mp
    have htop : H.toSubgroup = ⊤ := by
      rw [← InfiniteGalois.fixingSubgroup_fixedField H]
      change (IntermediateField.fixedField (restrictionHom k Ω L K).range).fixingSubgroup = ⊤
      rw [hfield, IntermediateField.fixingSubgroup_bot]
    exact htop
  have hinj : Function.Injective (restrictionHom k Ω L K) := by
    let L' : IntermediateField k E := L.restrict le_sup_left
    let K' : IntermediateField k E := K.restrict le_sup_right
    have hjoin : L' ⊔ K' = ⊤ := by
      rw [← IntermediateField.lift_inj, IntermediateField.lift_top,
        IntermediateField.lift_sup, IntermediateField.lift_restrict le_sup_left,
        IntermediateField.lift_restrict le_sup_right]
    refine (injective_iff_map_eq_one _).mpr fun σ hσ => ?_
    have hfix : AlgEquiv.restrictScalars k σ ∈ (⊤ : IntermediateField k E).fixingSubgroup := by
      rw [← hjoin, IntermediateField.fixingSubgroup_sup]
      constructor
      · change AlgEquiv.restrictScalars k σ ∈ L'.fixingSubgroup
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hxL : (x : Ω) ∈ L :=
          (IntermediateField.mem_restrict (le_sup_left : L ≤ E) x).mp hx
        let y : L := ⟨(x : Ω), hxL⟩
        have hxy : j y = x := Subtype.ext rfl
        rw [← hxy]
        have hcomm := AlgEquiv.restrictNormal_commutes
          (χ := AlgEquiv.restrictScalars k σ) (E := ↥L) y
        have hr : (restrictionHom k Ω L K σ) y = y := by rw [hσ]; rfl
        simpa only [restrictionHom, restrictScalarsHom, MonoidHom.coe_comp,
          Function.comp_apply] using hcomm.symm.trans (congrArg j hr)
      · change AlgEquiv.restrictScalars k σ ∈ K'.fixingSubgroup
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hxK : (x : Ω) ∈ K :=
          (IntermediateField.mem_restrict (le_sup_right : K ≤ E) x).mp hx
        have hxy : algebraMap ↥K E ⟨(x : Ω), hxK⟩ = x := Subtype.ext rfl
        rw [← hxy]
        exact σ.commutes _
    have hσk : AlgEquiv.restrictScalars k σ = 1 := by
      simpa only [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] using hfix
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : E ≃ₐ[k] E => f x) hσk
  exact ⟨⟨hinj, hsurj⟩, (isHomeomorph_iff_continuous_bijective).mpr
    ⟨hc, ⟨hinj, hsurj⟩⟩⟩

end IV_1_ex1

end Sec1

end Neukirch_ANT_IV_1_Ex1
