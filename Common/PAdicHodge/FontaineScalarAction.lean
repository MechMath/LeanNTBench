import Common.PAdicHodge.CompletedClosureAction
import Common.PAdicHodge.FontaineScalars

/-! The canonical Q_p scalar maps are fixed by the actual Galois action. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)

private theorem galois_primeFieldToTilt (x : ZMod p) :
    PAdicHodge.fontaineTiltGaloisHom p K σ (primeFieldToTilt p x) =
      primeFieldToTilt p x := by
  exact congrArg (fun f : ZMod p →+* Tilt p => f x)
    (RingHom.ext_zmod
      ((PAdicHodge.fontaineTiltGaloisHom p K σ).toRingHom.comp
        (primeFieldToTilt p)) (primeFieldToTilt p))

theorem galois_padicIntToAInf (x : ℤ_[p]) :
    PAdicHodge.fontaineAInfGaloisHom p K σ (padicIntToAInf p x) =
      padicIntToAInf p x := by
  apply WittVector.ext
  intro n
  simp only [padicIntToAInf, RingHom.comp_apply, WittVector.map_coeff]
  exact galois_primeFieldToTilt p K σ _

theorem galois_padicIntToAInfInvertP (x : ℤ_[p]) :
    PAdicHodge.fontaineAInfInvertPGaloisHom p K σ
      (padicIntToAInfInvertP p x) = padicIntToAInfInvertP p x := by
  change ValuedFontaine.valuedAutomorphismAInfInvertP ℂ_[p] p
      (PAdicHodge.completedGaloisValuedHom p K σ)
      (algebraMap (AInf p) (ValuedFontaine.AInfInvertP ℂ_[p] p)
        (padicIntToAInf p x)) = _
  rw [ValuedFontaine.valuedAutomorphismAInfInvertP,
    IsLocalization.ringEquivOfRingEquiv_eq]
  exact congrArg (algebraMap (AInf p) (ValuedFontaine.AInfInvertP ℂ_[p] p))
    (galois_padicIntToAInf p K σ x)

theorem galois_padicToAInfInvertP (x : ℚ_[p]) :
    PAdicHodge.fontaineAInfInvertPGaloisHom p K σ
      (padicToAInfInvertP p x) = padicToAInfInvertP p x := by
  have h : (PAdicHodge.fontaineAInfInvertPGaloisHom p K σ).toRingHom.comp
      (padicToAInfInvertP p) = padicToAInfInvertP p := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    ext y
    simp only [RingHom.comp_apply, PadicInt.algebraMap_apply,
      padicToAInfInvertP_coe]
    exact galois_padicIntToAInfInvertP p K σ y
  exact congrArg (fun f : ℚ_[p] →+* ValuedFontaine.AInfInvertP ℂ_[p] p => f x) h

/-- The same canonical Q_p scalars are fixed in the actual theta-adic completion. -/
theorem galois_padicToDeRhamPlus (x : ℚ_[p]) :
    PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ
      (padicToDeRhamPlus p x) = padicToDeRhamPlus p x := by
  change ValuedFontaine.valuedAutomorphismDeRhamPlus ℂ_[p] p
      (PAdicHodge.completedGaloisValuedHom p K σ)
      (ValuedFontaine.toDeRhamPlus ℂ_[p] p (padicToAInfInvertP p x)) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlus_toDeRhamPlus]
  exact congrArg (ValuedFontaine.toDeRhamPlus ℂ_[p] p)
    (galois_padicToAInfInvertP p K σ x)

end
end LeanNTBench.PAdicHodge.Fontaine
