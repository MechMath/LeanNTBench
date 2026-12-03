import Common.PAdicHodge.DeRhamLocalizationAction
import Common.PAdicHodge.CompletedClosureAction

/-! The actual Galois action on the localization at theta-kernel generators. -/
namespace LeanNTBench.PAdicHodge

noncomputable section
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The actual K-Galois action on the generator localization of B_dR^+. -/
def fontaineGeneratorDeRhamGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
      (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p ≃+*
        ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p) :=
  (ValuedFontaine.valuedAutomorphismDeRhamLocalizationHom ℂ_[p] p).comp
    (completedGaloisValuedHom p K)

/-- The localization action restricts to the completed action. -/
theorem fontaineGeneratorDeRhamGaloisHom_algebraMap
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : ValuedFontaine.deRhamPlus ℂ_[p] p) :
    fontaineGeneratorDeRhamGaloisHom p K σ
      (algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
        (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p) x) =
    algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
      (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p)
      (fontaineDeRhamPlusGaloisHom p K σ x) := by
  change ValuedFontaine.valuedAutomorphismDeRhamLocalization ℂ_[p] p
      (completedGaloisValuedHom p K σ)
      (algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
        (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p) x) =
    algebraMap (ValuedFontaine.deRhamPlus ℂ_[p] p)
      (ValuedFontaine.deRhamGeneratorLocalization ℂ_[p] p)
      (ValuedFontaine.valuedAutomorphismDeRhamPlus ℂ_[p] p
        (completedGaloisValuedHom p K σ) x)
  exact IsLocalization.ringEquivOfRingEquiv_eq _ x

end
end LeanNTBench.PAdicHodge
