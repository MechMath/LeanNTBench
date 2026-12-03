import Common.LocalClassField.ConcreteSeparableNormValuation
import Common.LocalClassField.ConcreteAbstractFixedNorm
import Common.LocalClassField.ConcreteLocalValuation

set_option autoImplicit false
namespace ClassFormation
noncomputable section
open KummerTheory CyclicCohomology
open scoped ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The fixed-unit norm is the actual field norm, expressed in base units. -/
theorem concreteNormToBase_eq
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    [Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))]
    [FiniteDimensional K (concreteAbstractFixedField K H)]
    (x : (concreteAbstractFixedField K H)ˣ) :
    normToBase (concreteAbsoluteUnits K) H
      (concreteAbstractFixedUnits K H (Additive.ofMul x)) =
    concreteBaseUnitsEquiv K
      (Additive.ofMul (Units.map (Algebra.norm K (S := concreteAbstractFixedField K H)) x)) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  exact normToBase_abstractFixedFieldUnit_val_of_isSeparable K H x

/-- The valuation on the abstract norm is the normalized valuation of the
ordinary field norm. -/
theorem concreteBaseValuation_normToBase
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    [Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))]
    [FiniteDimensional K (concreteAbstractFixedField K H)]
    (x : (concreteAbstractFixedField K H)ˣ) :
    concreteBaseValuation K
      (normToBase (concreteAbsoluteUnits K) H
        (concreteAbstractFixedUnits K H (Additive.ofMul x))) =
    Int.castRingHom ZHat (concreteValuationMap K
      (Additive.ofMul (Units.map (Algebra.norm K (S := concreteAbstractFixedField K H)) x))) := by
  rw [concreteNormToBase_eq, concreteBaseValuation_apply_unit]

/-- The valuation image of the actual fixed-field norm is the residue-degree
multiple of the base value group. -/
theorem concreteBaseValuation_normToBase_range_eq_residueFinrank
    (H : ClosedSubgroup (concreteAbsoluteGalois K))
    [Finite ((baseField (concreteAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (concreteAbsoluteGalois K)) H (le_baseField H))]
    [FiniteDimensional K (concreteAbstractFixedField K H)]
    [ValuativeRel (concreteAbstractFixedField K H)]
    [TopologicalSpace (concreteAbstractFixedField K H)]
    [IsNonarchimedeanLocalField (concreteAbstractFixedField K H)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (concreteAbstractFixedField K H))]
    [IsIntegralClosure 𝒪[concreteAbstractFixedField K H] 𝒪[K]
      (concreteAbstractFixedField K H)] :
    ((concreteBaseValuation K).comp
      (normToBase (concreteAbsoluteUnits K) H)).range =
      nsmulImage (concreteBaseValuation K).range
        (Module.finrank 𝓀[K] 𝓀[concreteAbstractFixedField K H]) := by
  let E := concreteAbstractFixedField K H
  let f := Module.finrank 𝓀[K] 𝓀[E]
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    let x : Additive Eˣ := (concreteAbstractFixedUnits K H).symm a
    have hxa : concreteAbstractFixedUnits K H x = a :=
      (concreteAbstractFixedUnits K H).apply_symm_apply a
    rw [← hxa]
    change concreteBaseValuation K
      (normToBase (concreteAbsoluteUnits K) H
        (concreteAbstractFixedUnits K H
          (Additive.ofMul (Additive.toMul x)))) ∈ _
    rw [concreteBaseValuation_normToBase]
    have hnorm :=
      LocalClassFieldTheory.v_normUnits_eq_residue_finrank_mul_of_isSeparable
        K E (Additive.toMul x)
    change concreteValuationMap K
        (Additive.ofMul (Units.map (Algebra.norm K) (Additive.toMul x))) =
      (f : Int) * concreteValuationMap E x at hnorm
    rw [hnorm, mem_nsmulImage_iff]
    refine ⟨Int.castRingHom ZHat
      (concreteValuationMap E x), concreteBaseValuation_integers_mem K _, ?_⟩
    rw [← map_nsmul]
    congr 1
  · rw [mem_nsmulImage_iff]
    rintro ⟨w, hw, hwz⟩
    rw [concreteBaseValuation_range K] at hw
    obtain ⟨m, rfl⟩ := hw
    obtain ⟨x, hx⟩ := concreteValuationMap_surjective E m
    refine ⟨concreteAbstractFixedUnits K H x, ?_⟩
    change concreteBaseValuation K
      (normToBase (concreteAbsoluteUnits K) H
        (concreteAbstractFixedUnits K H
          (Additive.ofMul (Additive.toMul x)))) = z
    rw [concreteBaseValuation_normToBase]
    have hnorm :=
      LocalClassFieldTheory.v_normUnits_eq_residue_finrank_mul_of_isSeparable
        K E (Additive.toMul x)
    change concreteValuationMap K
        (Additive.ofMul (Units.map (Algebra.norm K) (Additive.toMul x))) =
      (f : Int) * concreteValuationMap E x at hnorm
    rw [hnorm, hx]
    calc
      Int.castRingHom ZHat ((f : Int) * m) =
          f • Int.castRingHom ZHat m := by
        rw [← map_nsmul]
        congr 1
      _ = z := hwz

end
end ClassFormation
