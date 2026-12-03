import Common.PAdicHodge.GeneralDeRhamGeneratorFiltration
import solutions.ProofSupport.NT0133PeriodDomain

/-! Multiplication support for the actual generator filtration. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

open ValuedFontaine

omit [IsDiscreteValuationRing (baseIntegers K)]
  [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
  [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p] in
/-- Two selected generator units differ by the image of a unit of the
unlocalized completion. -/
theorem nt0133GeneratorUnitRatio
    (a b : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p}) :
    ∃ u : (deRhamPlus (Completed K) p)ˣ,
      generalThetaGeneratorUnit K p b =
        generalThetaGeneratorUnit K p a *
          u.map (toGeneralGeneratorDeRham K p) := by
  obtain ⟨u, hu⟩ := nt0133CompletedGeneratorsAssociated (Completed K) p a b
  refine ⟨u, ?_⟩
  apply Units.ext
  change (generalThetaGeneratorUnit K p b :
    deRhamGeneratorLocalization (Completed K) p) =
      (generalThetaGeneratorUnit K p a : _) *
        toGeneralGeneratorDeRham K p u
  have ha : (generalThetaGeneratorUnit K p a :
      deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p (toDeRhamPlus (Completed K) p a.val) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨toDeRhamPlus (Completed K) p a.val,
        Submonoid.subset_closure ⟨a.val, a.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  have hb : (generalThetaGeneratorUnit K p b :
      deRhamGeneratorLocalization (Completed K) p) =
        toGeneralGeneratorDeRham K p (toDeRhamPlus (Completed K) p b.val) :=
    (IsLocalization.map_units
      (deRhamGeneratorLocalization (Completed K) p)
      (⟨toDeRhamPlus (Completed K) p b.val,
        Submonoid.subset_closure ⟨b.val, b.property, rfl⟩⟩ :
          nativeInvertedSubmonoid (Completed K) p)).unit_spec
  rw [ha, hb, ← map_mul]
  exact congrArg (toGeneralGeneratorDeRham K p) hu.symm

/-- Products of pure generators from two filtration pieces belong to the
piece indexed by the sum. -/
theorem nt0133GeneratorProductMem
    (i j : ℤ)
    (a b : {x : AInfInvertP (Completed K) p //
      x ∈ thetaKernelGenerators (Completed K) p})
    (r s : deRhamPlus (Completed K) p) :
    ((((generalThetaGeneratorUnit K p a)^i :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
        toGeneralGeneratorDeRham K p r) *
      ((((generalThetaGeneratorUnit K p b)^j :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
          toGeneralGeneratorDeRham K p s) ∈
      generalGeneratorFiltrationK K p (i + j) := by
  obtain ⟨u, hu⟩ := nt0133GeneratorUnitRatio K p a b
  have hz : (((generalThetaGeneratorUnit K p b)^j :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) :
        deRhamGeneratorLocalization (Completed K) p) =
        (((generalThetaGeneratorUnit K p a)^j :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) :
            deRhamGeneratorLocalization (Completed K) p) *
        toGeneralGeneratorDeRham K p (u^j : (deRhamPlus (Completed K) p)ˣ) := by
    rw [hu, mul_zpow]
    simp only [Units.val_mul]
    congr 1
    simpa only [Units.coe_map] using congrArg Units.val
      ((Units.map (toGeneralGeneratorDeRham K p).toMonoidHom).map_zpow u j).symm
  apply Submodule.subset_span
  refine ⟨a, (u^j : (deRhamPlus (Completed K) p)ˣ) * r * s, ?_⟩
  rw [hz, map_mul, map_mul]
  have hp : (((generalThetaGeneratorUnit K p a)^i :
      (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
      (((generalThetaGeneratorUnit K p a)^j :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) =
      (((generalThetaGeneratorUnit K p a)^(i+j) :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) :
          deRhamGeneratorLocalization (Completed K) p) := by
    rw [← Units.val_mul, ← zpow_add]
  calc
    _ = ((((generalThetaGeneratorUnit K p a)^i :
        (deRhamGeneratorLocalization (Completed K) p)ˣ) : _) *
        (((generalThetaGeneratorUnit K p a)^j :
          (deRhamGeneratorLocalization (Completed K) p)ˣ) : _)) *
        (toGeneralGeneratorDeRham K p (u^j : (deRhamPlus (Completed K) p)ˣ) *
          toGeneralGeneratorDeRham K p r * toGeneralGeneratorDeRham K p s) := by ring
    _ = _ := by rw [hp]

/-- The constructed generator filtration is multiplicative. -/
theorem nt0133GeneratorFiltration_mul (i j : ℤ)
    (x y : deRhamGeneratorLocalization (Completed K) p)
    (hx : x ∈ generalGeneratorFiltrationK K p i)
    (hy : y ∈ generalGeneratorFiltrationK K p j) :
    x * y ∈ generalGeneratorFiltrationK K p (i + j) := by
  unfold generalGeneratorFiltrationK at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, r, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, s, rfl⟩ := hy
      exact nt0133GeneratorProductMem K p i j a b r s
    | zero => simp
    | add y z _ _ hxy hxz => simpa only [mul_add] using
        (generalGeneratorFiltrationK K p (i + j)).add_mem hxy hxz
    | smul c y _ hxy =>
      rw [mul_smul_comm]
      exact (generalGeneratorFiltrationK K p (i + j)).smul_mem c hxy
  | zero => simp
  | add x z _ _ hxy hxz => simpa only [add_mul] using
      (generalGeneratorFiltrationK K p (i + j)).add_mem hxy hxz
  | smul c x _ hxy =>
    rw [smul_mul_assoc]
    exact (generalGeneratorFiltrationK K p (i + j)).smul_mem c hxy

end
end LeanNTBench.PAdicHodge.GeneralBase
