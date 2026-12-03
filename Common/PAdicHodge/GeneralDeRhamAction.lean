import Common.PAdicHodge.GeneralDeRhamGeneratorFiltration
import Common.PAdicHodge.GeneralCohenAction

/-! The actual absolute Galois action on the general de Rham localization
as K-algebra automorphisms, using the constructed and Galois-fixed base lift. -/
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

theorem deRhamGaloisHom_algebraMap (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : ValuedFontaine.deRhamPlus (Completed K) p) :
    deRhamGaloisHom K p σ (toGeneralGeneratorDeRham K p x) =
      toGeneralGeneratorDeRham K p (deRhamPlusGaloisHom K p σ x) := by
  change ValuedFontaine.valuedAutomorphismDeRhamLocalization (Completed K) p
    (completedGaloisValuedHom K σ) (algebraMap _ _ x) = _
  unfold ValuedFontaine.valuedAutomorphismDeRhamLocalization
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

/-- The action fixes the actual K-scalars in the localized period ring. -/
theorem galois_baseToGeneratorDeRham (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : K) :
    deRhamGaloisHom K p σ (baseToGeneratorDeRham K p x) = baseToGeneratorDeRham K p x := by
  change deRhamGaloisHom K p σ (toGeneralGeneratorDeRham K p (generalDeRhamLift K p x)) = _
  rw [deRhamGaloisHom_algebraMap, galois_generalDeRhamLift]
  rfl

/-- The actual action used to define D_dR over the full original base-field scope. -/
def generalDeRhamGaloisAlgHom :
    (Algebraic K ≃ₐ[K] Algebraic K) →*
      (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p ≃ₐ[K]
        ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) where
  toFun σ := { deRhamGaloisHom K p σ with commutes' := galois_baseToGeneratorDeRham K p σ }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x) (deRhamGaloisHom K p).map_one
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun e : _ ≃+* _ => e x) ((deRhamGaloisHom K p).map_mul σ τ)


/-- Canonical Q_p scalars in the concrete general de Rham localization. -/
def padicToGeneralDeRham : ℚ_[p] →+*
    ValuedFontaine.deRhamGeneratorLocalization (Completed K) p :=
  (baseToGeneratorDeRham K p).comp (padicToBase K p)

/-- The Q_p scalars obtained through K agree with the prime-field Witt construction. -/
theorem padicToGeneralDeRham_eq (x : ℚ_[p]) :
    padicToGeneralDeRham K p x =
      toGeneralGeneratorDeRham K p
        (ValuedFontaine.toDeRhamPlus (Completed K) p
          (ValuedFontaine.padicToAInfInvertP p (Completed K) x)) := by
  change toGeneralGeneratorDeRham K p
    (generalDeRhamLift K p
      (cohenCoefficientToBase K p
        (ValuedFontaine.padicToWittCoefficient p _ x))) = _
  rw [generalDeRhamLift_commutes]
  congr 2
  exact congrArg (fun f : ℚ_[p] →+* ValuedFontaine.AInfInvertP (Completed K) p => f x)
    (ValuedFontaine.wittConstantsQ_padic p _ (Completed K) (cohenToCompletedIntegers K p))


instance generalDeRhamPadicBaseTower : IsScalarTower ℚ_[p] K
    (ValuedFontaine.deRhamGeneratorLocalization (Completed K) p) :=
  IsScalarTower.of_algebraMap_eq (R := ℚ_[p]) (S := K)
    (A := ValuedFontaine.deRhamGeneratorLocalization (Completed K) p)
    (fun x => (padicToGeneralDeRham_eq K p x).symm)

end
end LeanNTBench.PAdicHodge.GeneralBase
