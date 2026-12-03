import Common.PAdicHodge.GeneratorLocalizationGaloisAction
import Common.PAdicHodge.FinitePadicDeRhamAction

/-! The actual localized Galois action fixes the embedded finite base field. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]

/-- The localizing map sends the actual finite K lift to fixed elements. -/
theorem galois_finitePadicGeneratorScalar
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : K) :
    PAdicHodge.fontaineGeneratorDeRhamGaloisHom p K σ
      (algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
        (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p)
        (finitePadicDeRhamLift p K x)) =
    algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
      (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p)
      (finitePadicDeRhamLift p K x) := by
  rw [PAdicHodge.fontaineGeneratorDeRhamGaloisHom_algebraMap,
    galois_finitePadicDeRhamLift]

end
end LeanNTBench.PAdicHodge.Fontaine
