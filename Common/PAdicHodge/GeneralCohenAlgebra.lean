import Common.PAdicHodge.GeneralCohenFontaine
import Common.PAdicHodge.GeneralCohenModPGeneration
import Common.PAdicHodge.WittCoefficientField
import Common.PAdicHodge.GeneralBaseLocalization

/-! The actual Cohen coefficient algebras and their compatible scalar towers.
These identify the finite extension needed to lift a general base field into
the theta-adic completion. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
local instance instAnonGeneralCohenAlgebra1 : Valued K ℝ≥0 := NormedField.toValued
variable [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]

abbrev CoefficientRing := WittVector p (IsLocalRing.ResidueField (baseIntegers K))
abbrev CoefficientField := ValuedFontaine.WittCoefficientField p
  (IsLocalRing.ResidueField (baseIntegers K))

private instance : Fact (Valued.v (p : K) ≠ 0) :=
  ⟨by simp only [ne_eq, map_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
private instance : Fact (Valued.v (p : K) < 1) := ⟨(Fact.out : ‖(p : K)‖ < 1)⟩
private instance : IsAdicComplete (Ideal.span {(p : baseIntegers K)}) (baseIntegers K) :=
  ValuedFontaine.integers_adicComplete K p

instance cohenIntegersAlgebra : Algebra (CoefficientRing K p) (baseIntegers K) :=
  (canonicalCohenMap p (baseIntegers K)).toAlgebra
instance cohenRingBaseAlgebra : Algebra (CoefficientRing K p) K :=
  ((algebraMap (baseIntegers K) K).comp (canonicalCohenMap p (baseIntegers K))).toAlgebra
instance cohenFieldBaseAlgebra : Algebra (CoefficientField K p) K :=
  (cohenCoefficientToBase K p).toAlgebra

instance cohenIntegersTower : IsScalarTower (CoefficientRing K p) (baseIntegers K) K :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance cohenFieldTower : IsScalarTower (CoefficientRing K p) (CoefficientField K p) K := by
  apply IsScalarTower.of_algebraMap_eq (R := CoefficientRing K p)
    (S := CoefficientField K p) (A := K)
  intro x
  change ((canonicalCohenMap p (baseIntegers K) x : baseIntegers K) : K) =
    cohenCoefficientToBase K p (algebraMap _ _ x)
  unfold cohenCoefficientToBase
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- The actual Cohen coefficient extension of integer rings is finite. -/
instance cohenIntegersFinite : Module.Finite (CoefficientRing K p) (baseIntegers K) :=
  finite_over_canonicalCohenMap p (baseIntegers K)

/-- Finite generation of the coefficient integer extension gives the
required finite extension of actual base fields. -/
theorem finite_coefficientExtension :
    Module.Finite (CoefficientField K p) K := by
  have he : Algebra.algebraMapSubmonoid (baseIntegers K)
      (Submonoid.powers (p : CoefficientRing K p)) =
      Submonoid.powers (p : baseIntegers K) := by
    simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  letI : IsLocalization (Algebra.algebraMapSubmonoid (baseIntegers K)
      (Submonoid.powers (p : CoefficientRing K p))) K := by
    rw [he]
    infer_instance
  exact Module.Finite.of_isLocalization (CoefficientRing K p) (baseIntegers K)
    (Submonoid.powers (p : CoefficientRing K p))


/-- The canonical rational p-adic scalars enter K through its Cohen field. -/
def padicToBase : ℚ_[p] →+* K :=
  (cohenCoefficientToBase K p).comp
    (ValuedFontaine.padicToWittCoefficient p (IsLocalRing.ResidueField (baseIntegers K)))

instance cohenPadicBaseAlgebra : Algebra ℚ_[p] K := (padicToBase K p).toAlgebra

instance cohenPadicFieldTower : IsScalarTower ℚ_[p] (CoefficientField K p) K :=
  IsScalarTower.of_algebraMap_eq (R := ℚ_[p]) (S := CoefficientField K p)
    (A := K) (fun _ => rfl)

end
end LeanNTBench.PAdicHodge.GeneralBase
