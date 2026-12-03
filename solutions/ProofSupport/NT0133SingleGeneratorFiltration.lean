import solutions.ProofSupport.NT0133GeneratorMultiplication
import solutions.ProofSupport.NT0133CompletedLocal

/-! All actual theta generators give the same period-ring filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open scoped NNReal
open ValuedFontaine

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

theorem generalGeneratorFiltrationK_eq_selected (i : ℤ)
    (e : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p}) :
    generalGeneratorFiltrationK K p i =
      Submodule.span K {x | ∃ b : deRhamPlus (Completed K) p,
        x = (((generalThetaGeneratorUnit K p e)^i :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
              toGeneralGeneratorDeRham K p b} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, b, rfl⟩
    obtain ⟨u, hu⟩ := nt0133GeneratorUnitRatio K p e a
    have hz : (((generalThetaGeneratorUnit K p a)^i :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p e)^i :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p (u^i : (deRhamPlus (Completed K) p)ˣ) := by
      rw [hu, mul_zpow]
      simp only [Units.val_mul]
      congr 1
      simpa only [Units.coe_map] using congrArg Units.val
        ((Units.map (toGeneralGeneratorDeRham K p).toMonoidHom).map_zpow u i).symm
    apply Submodule.subset_span
    refine ⟨(u^i : (deRhamPlus (Completed K) p)ˣ) * b, ?_⟩
    rw [hz, map_mul]
    ring
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    apply Submodule.subset_span
    exact ⟨e, b, rfl⟩

theorem generalGeneratorFiltrationK_nat_eq_projective_span (n : ℕ) :
    generalGeneratorFiltrationK K p (n : ℤ) =
      Submodule.span K
        (toGeneralGeneratorDeRham K p ''
          (deRhamProjectiveFiltration (Completed K) p n :
            Set (deRhamPlus (Completed K) p))) := by
  let e : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p} :=
    ⟨explicitThetaQKernelElement (Completed K) p,
      explicitThetaQKernelElement_mem_generators (Completed K) p⟩
  let t := toDeRhamPlus (Completed K) p (explicitThetaQKernelElement (Completed K) p)
  have he : (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p t :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨t, Submonoid.subset_closure
        ⟨e.val, e.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  have hpow : (((generalThetaGeneratorUnit K p e)^((n : ℕ) : ℤ) :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) :
        deRhamGeneratorLocalization (Completed K) p) =
      toGeneralGeneratorDeRham K p (t ^ n) := by
    rw [zpow_natCast]
    change (generalThetaGeneratorUnit K p e :
      deRhamGeneratorLocalization (Completed K) p) ^ n = _
    rw [he, map_pow]
  rw [generalGeneratorFiltrationK_eq_selected K p (n : ℤ) e]
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨t ^ n * b, ?_, ?_⟩
    · rw [deRhamProjectiveFiltration_eq_span_explicit_pow (Completed K) p n]
      exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    · rw [hpow, map_mul]
  · rintro ⟨b, hb, rfl⟩
    rw [deRhamProjectiveFiltration_eq_span_explicit_pow (Completed K) p n] at hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨c, ?_⟩
    rw [hc, map_mul, ← hpow]

theorem generalGeneratorFiltrationK_nat_eq_projective_image (n : ℕ) :
    (generalGeneratorFiltrationK K p (n : ℤ) :
      Set (deRhamGeneratorLocalization (Completed K) p)) =
      toGeneralGeneratorDeRham K p ''
        (deRhamProjectiveFiltration (Completed K) p n :
          Set (deRhamPlus (Completed K) p)) := by
  rw [generalGeneratorFiltrationK_nat_eq_projective_span K p n]
  ext x
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, (deRhamProjectiveFiltration (Completed K) p n).zero_mem,
        map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, (deRhamProjectiveFiltration (Completed K) p n).add_mem ha hb,
        map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      refine ⟨generalDeRhamLift K p c * b,
        (deRhamProjectiveFiltration (Completed K) p n).mul_mem_left _ hb, ?_⟩
      rw [map_mul]
      change c • toGeneralGeneratorDeRham K p b =
        baseToGeneratorDeRham K p c * toGeneralGeneratorDeRham K p b
      rfl
  · intro hx
    exact Submodule.subset_span hx

theorem toGeneralGeneratorDeRham_mem_filtration_iff (n : ℕ)
    (b : deRhamPlus (Completed K) p) :
    toGeneralGeneratorDeRham K p b ∈ generalGeneratorFiltrationK K p (n : ℤ) ↔
      b ∈ deRhamProjectiveFiltration (Completed K) p n := by
  rw [← SetLike.mem_coe, generalGeneratorFiltrationK_nat_eq_projective_image K p n]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hinj := toGeneratorDeRham_injective (Completed K) p
    exact (hinj heq) ▸ ha
  · intro hb
    exact ⟨b, hb, rfl⟩

end
end LeanNTBench.PAdicHodge.GeneralBase
