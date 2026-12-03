import Common.PAdicHodge.FontaineObjects
import Common.PAdicHodge.FontainePeriodObjects
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.Localization.FractionRing

/-! Canonical p-adic scalar maps for the actual Fontaine period rings.
They come from W(F_p)=Z_p and localization, rather than independent algebra
structures supplied to a statement. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The canonical prime-field map into the tilt. -/
def primeFieldToTilt : ZMod p →+* Tilt p := ZMod.castHom (dvd_refl p) (Tilt p)

/-- The canonical Z_p scalar map into W(O_Cp^flat). -/
def padicIntToAInf : ℤ_[p] →+* AInf p :=
  (WittVector.map (primeFieldToTilt p)).comp (WittVector.equiv p).symm.toRingHom

/-- The same scalar map after inverting p. -/
def padicIntToAInfInvertP : ℤ_[p] →+* ValuedFontaine.AInfInvertP ℂ_[p] p :=
  (algebraMap (AInf p) (ValuedFontaine.AInfInvertP ℂ_[p] p)).comp (padicIntToAInf p)

private theorem padicIntToAInfInvertP_isUnit (x : ℤ_[p]) (hx : x ≠ 0) :
    IsUnit (padicIntToAInfInvertP p x) := by
  nth_rw 1 [PadicInt.unitCoeff_spec hx]
  rw [map_mul,map_pow,map_natCast]
  have hu : IsUnit (p : ValuedFontaine.AInfInvertP ℂ_[p] p) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (p : AInf p)
  exact ((PadicInt.unitCoeff hx).isUnit.map (padicIntToAInfInvertP p)).mul (hu.pow _)

/-- The canonical Q_p scalar map, extending W(F_p)=Z_p through p inversion. -/
def padicToAInfInvertP : ℚ_[p] →+* ValuedFontaine.AInfInvertP ℂ_[p] p :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) fun x =>
    padicIntToAInfInvertP_isUnit p x (mem_nonZeroDivisors_iff_ne_zero.mp x.property)

@[simp]
theorem padicToAInfInvertP_coe (x : ℤ_[p]) :
    padicToAInfInvertP p x = padicIntToAInfInvertP p x := IsLocalization.lift_eq _ x

/-- In particular the logarithm coefficients have a fixed rational scalar map. -/
def rationalToAInfInvertP : ℚ →+* ValuedFontaine.AInfInvertP ℂ_[p] p :=
  (padicToAInfInvertP p).comp (algebraMap ℚ ℚ_[p])

/-- The canonical Q_p scalar map into the actual theta-adic completion. -/
def padicToDeRhamPlus : ℚ_[p] →+* ValuedFontaine.deRhamPlus ℂ_[p] p :=
  (algebraMap (ValuedFontaine.AInfInvertP ℂ_[p] p)
    (ValuedFontaine.deRhamPlus ℂ_[p] p)).comp (padicToAInfInvertP p)

/-- These scalar maps are embeddings into the actual rings. -/
theorem padicToAInfInvertP_injective : Function.Injective (padicToAInfInvertP p) := by
  letI := (ValuedFontaine.thetaQ ℂ_[p] p).domain_nontrivial
  exact (padicToAInfInvertP p).injective

theorem padicToDeRhamPlus_injective : Function.Injective (padicToDeRhamPlus p) := by
  letI := (ValuedFontaine.deRhamReduction ℂ_[p] p).domain_nontrivial
  exact (padicToDeRhamPlus p).injective

end
end LeanNTBench.PAdicHodge.Fontaine
