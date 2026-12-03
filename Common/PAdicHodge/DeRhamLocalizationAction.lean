import Common.PAdicHodge.ValuedAutomorphism
import Common.PAdicHodge.DeRhamFractionCandidate

/-! The canonical valued action on Mathlib's theta-generator localization.
This is an action on the constructed localization; its field and cyclotomic
period properties remain separate geometric theorems. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
open scoped NNReal
noncomputable section

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

def thetaKernelGenerators : Set (AInfInvertP C p) :=
  {a | RingHom.ker (thetaQ C p) = Ideal.span {a}}

private theorem thetaKernelGenerators_image
    (σ : valuedAutomorphismGroup C) :
    (valuedAutomorphismAInfInvertP C p σ) '' thetaKernelGenerators C p =
      thetaKernelGenerators C p := by
  let e := valuedAutomorphismAInfInvertP C p σ
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change RingHom.ker (thetaQ C p) = Ideal.span {a} at ha
    have h := congrArg (fun I : Ideal (AInfInvertP C p) => I.map e.toRingHom) ha
    change (RingHom.ker (thetaQ C p)).map
      (valuedAutomorphismAInfInvertP C p σ).toRingHom =
        (Ideal.span {a}).map (valuedAutomorphismAInfInvertP C p σ).toRingHom at h
    rw [valuedAutomorphismAInfInvertP_mapThetaKer, Ideal.map_span,
      Set.image_singleton] at h
    exact h
  · intro hb
    have hσ : e.symm = valuedAutomorphismAInfInvertP C p σ⁻¹ := by
      have h := (valuedAutomorphismAInfInvertPHom C p).map_inv σ
      exact h.symm
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [hσ]
    have h := congrArg (fun I : Ideal (AInfInvertP C p) =>
      I.map (valuedAutomorphismAInfInvertP C p σ⁻¹).toRingHom) hb
    change (RingHom.ker (thetaQ C p)).map
      (valuedAutomorphismAInfInvertP C p σ⁻¹).toRingHom =
        (Ideal.span {b}).map (valuedAutomorphismAInfInvertP C p σ⁻¹).toRingHom at h
    rw [valuedAutomorphismAInfInvertP_mapThetaKer, Ideal.map_span,
      Set.image_singleton] at h
    exact h

def nativeInvertedSubmonoid : Submonoid (deRhamPlus C p) :=
  Submonoid.closure (toDeRhamPlus C p '' thetaKernelGenerators C p)

theorem nativeInvertedSubmonoid_image
    (σ : valuedAutomorphismGroup C) :
    (nativeInvertedSubmonoid C p).map
      (valuedAutomorphismDeRhamPlus C p σ).toMonoidHom =
      nativeInvertedSubmonoid C p := by
  unfold nativeInvertedSubmonoid
  rw [MonoidHom.map_mclosure]
  congr 1
  ext b
  simp only [Set.mem_image]
  constructor
  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    change ∃ x₁ ∈ thetaKernelGenerators C p,
      toDeRhamPlus C p x₁ =
        valuedAutomorphismDeRhamPlus C p σ (toDeRhamPlus C p x)
    rw [valuedAutomorphismDeRhamPlus_toDeRhamPlus]
    have hx' : valuedAutomorphismAInfInvertP C p σ x ∈ thetaKernelGenerators C p := by
      rw [← thetaKernelGenerators_image C p σ]
      exact Set.mem_image_of_mem _ hx
    exact ⟨valuedAutomorphismAInfInvertP C p σ x, hx', rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ : x ∈ (valuedAutomorphismAInfInvertP C p σ) ''
        thetaKernelGenerators C p := by
      rw [thetaKernelGenerators_image]
      exact hx
    exact ⟨toDeRhamPlus C p y, ⟨y, hy, rfl⟩,
      valuedAutomorphismDeRhamPlus_toDeRhamPlus C p σ y⟩

/-- Fontaine's generator localization expressed using the concrete theta kernel. -/
abbrev deRhamGeneratorLocalization := Localization (nativeInvertedSubmonoid C p)

/-- The valued action extends to the actual theta-generator localization. -/
noncomputable def valuedAutomorphismDeRhamLocalization
    (σ : valuedAutomorphismGroup C) :
    deRhamGeneratorLocalization C p ≃+* deRhamGeneratorLocalization C p :=
  IsLocalization.ringEquivOfRingEquiv _ _
    (valuedAutomorphismDeRhamPlus C p σ)
    (nativeInvertedSubmonoid_image C p σ)

noncomputable def valuedAutomorphismDeRhamLocalizationHom :
    valuedAutomorphismGroup C →*
      (deRhamGeneratorLocalization C p ≃+* deRhamGeneratorLocalization C p) where
  toFun := valuedAutomorphismDeRhamLocalization C p
  map_one' := by
    have heq : (valuedAutomorphismDeRhamLocalization C p 1).toRingHom =
        RingHom.id (deRhamGeneratorLocalization C p) := by
      apply IsLocalization.ringHom_ext (nativeInvertedSubmonoid C p)
      ext a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change valuedAutomorphismDeRhamLocalization C p 1
          (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) a) = _
      unfold valuedAutomorphismDeRhamLocalization
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      exact congrArg (fun e : deRhamPlus C p ≃+* deRhamPlus C p =>
        algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) (e a))
        ((valuedAutomorphismDeRhamPlusHom C p).map_one)
    apply RingEquiv.ext
    intro x
    exact congrArg (fun f : deRhamGeneratorLocalization C p →+*
      deRhamGeneratorLocalization C p => f x) heq
  map_mul' σ τ := by
    have heq : (valuedAutomorphismDeRhamLocalization C p (σ * τ)).toRingHom =
        (valuedAutomorphismDeRhamLocalization C p σ *
          valuedAutomorphismDeRhamLocalization C p τ).toRingHom := by
      apply IsLocalization.ringHom_ext (nativeInvertedSubmonoid C p)
      ext a
      simp only [RingHom.comp_apply]
      change valuedAutomorphismDeRhamLocalization C p (σ * τ)
          (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) a) =
        (valuedAutomorphismDeRhamLocalization C p σ *
          valuedAutomorphismDeRhamLocalization C p τ)
          (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) a)
      unfold valuedAutomorphismDeRhamLocalization
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)
          (valuedAutomorphismDeRhamPlus C p (σ * τ) a) =
        valuedAutomorphismDeRhamLocalization C p σ
          (valuedAutomorphismDeRhamLocalization C p τ
            (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) a))
      unfold valuedAutomorphismDeRhamLocalization
      rw [IsLocalization.ringEquivOfRingEquiv_eq,
        IsLocalization.ringEquivOfRingEquiv_eq]
      exact congrArg (fun e : deRhamPlus C p ≃+* deRhamPlus C p =>
        algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p) (e a))
        ((valuedAutomorphismDeRhamPlusHom C p).map_mul σ τ)
    apply RingEquiv.ext
    intro x
    exact congrArg (fun f : deRhamGeneratorLocalization C p →+*
      deRhamGeneratorLocalization C p => f x) heq

end
end LeanNTBench.PAdicHodge.ValuedFontaine
