import Common.PAdicHodge.GeneralDeRhamAction

/-! The actual absolute Galois action preserves the general-base
theta-generator filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

omit [IsDiscreteValuationRing (baseIntegers K)]
  [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
  [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] in
private theorem galois_thetaGenerator_mem (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
      a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
    ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
      (completedGaloisValuedHom K σ) a.val ∈
        ValuedFontaine.thetaKernelGenerators (Completed K) p := by
  let e := ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
    (completedGaloisValuedHom K σ)
  have h := congrArg
    (fun I : Ideal (ValuedFontaine.AInfInvertP (Completed K) p) =>
      I.map e.toRingHom) a.property
  change (RingHom.ker (ValuedFontaine.thetaQ (Completed K) p)).map e.toRingHom =
    (Ideal.span {a.val}).map e.toRingHom at h
  rw [ValuedFontaine.valuedAutomorphismAInfInvertP_mapThetaKer,
    Ideal.map_span, Set.image_singleton] at h
  exact h

private theorem galois_thetaGeneratorUnit (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
      a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
    deRhamGaloisHom K p σ
      (generalThetaGeneratorUnit K p a :
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
      (generalThetaGeneratorUnit K p
        ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
          (completedGaloisValuedHom K σ) a.val,
          galois_thetaGenerator_mem K p σ a⟩ :
            ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) := by
  have hu (b : {b : ValuedFontaine.AInfInvertP (Completed K) p //
      b ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p}) :
      (generalThetaGeneratorUnit K p b :
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p
          (ValuedFontaine.toDeRhamPlus (Completed K) p b.val) :=
    (IsLocalization.map_units
      (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)
      (⟨ValuedFontaine.toDeRhamPlus (Completed K) p b.val,
        Submonoid.subset_closure ⟨b.val, b.property, rfl⟩⟩ :
          ValuedFontaine.nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [hu a, deRhamGaloisHom_algebraMap]
  change toGeneralGeneratorDeRham K p
    (ValuedFontaine.valuedAutomorphismDeRhamPlus (Completed K) p
      (completedGaloisValuedHom K σ)
      (ValuedFontaine.toDeRhamPlus (Completed K) p a.val)) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlus_toDeRhamPlus]
  exact (hu ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
    (completedGaloisValuedHom K σ) a.val,
    galois_thetaGenerator_mem K p σ a⟩).symm

/-- Every actual Galois automorphism preserves each integer-indexed
theta-generator filtration term. -/
theorem generalGeneratorFiltrationK_galois (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (i : ℤ) {x : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p}
    (hx : x ∈ generalGeneratorFiltrationK K p i) :
    deRhamGaloisHom K p σ x ∈ generalGeneratorFiltrationK K p i := by
  let e := generalDeRhamGaloisAlgHom K p σ
  have hgen : ∀ y ∈ {y : ValuedFontaine.deRhamGeneratorLocalization (Completed K) p |
      ∃ a : {a : ValuedFontaine.AInfInvertP (Completed K) p //
        a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p},
      ∃ b : ValuedFontaine.deRhamPlus (Completed K) p,
        y = (((generalThetaGeneratorUnit K p a)^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
            ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) *
            toGeneralGeneratorDeRham K p b},
      e y ∈ generalGeneratorFiltrationK K p i := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := hy
    apply Submodule.subset_span
    let a' : {a : ValuedFontaine.AInfInvertP (Completed K) p //
        a ∈ ValuedFontaine.thetaKernelGenerators (Completed K) p} :=
      ⟨ValuedFontaine.valuedAutomorphismAInfInvertP (Completed K) p
        (completedGaloisValuedHom K σ) a.val,
        galois_thetaGenerator_mem K p σ a⟩
    refine ⟨a', deRhamPlusGaloisHom K p σ b, ?_⟩
    change deRhamGaloisHom K p σ
      (((((generalThetaGeneratorUnit K p a)^i :
        (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) *
            toGeneralGeneratorDeRham K p b)) = _
    rw [map_mul, deRhamGaloisHom_algebraMap]
    have hz : deRhamGaloisHom K p σ
        (((generalThetaGeneratorUnit K p a)^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p a')^i :
          (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)ˣ) :
          ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) := by
      have hu : Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom
          (generalThetaGeneratorUnit K p a) = generalThetaGeneratorUnit K p a' := by
        apply Units.ext
        exact galois_thetaGeneratorUnit K p σ a
      have hz' := congrArg Units.val
        ((Units.map (deRhamGaloisHom K p σ).toRingHom.toMonoidHom).map_zpow
          (generalThetaGeneratorUnit K p a) i)
      simpa only [Units.coe_map, hu] using hz'
    rw [hz]
  have hmap : (generalGeneratorFiltrationK K p i).map e.toLinearMap ≤
      generalGeneratorFiltrationK K p i := by
    unfold generalGeneratorFiltrationK
    exact (Submodule.map_span_le e.toLinearMap _ _).mpr hgen
  exact hmap ⟨x, hx, rfl⟩

end
end LeanNTBench.PAdicHodge.GeneralBase
