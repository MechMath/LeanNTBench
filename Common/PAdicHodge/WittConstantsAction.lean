import Common.PAdicHodge.GeneralWittTheta
import Common.PAdicHodge.ValuedAutomorphism

/-! Actual valued automorphisms fixing coefficient integers fix their Witt
constants. This makes the general Cohen field a scalar field for Galois
period-ring actions. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
variable (h : WittVector p k →+* Integers C) (σ : valuedAutomorphismGroup C)
variable (hfix : ∀ w, valuedAutomorphismIntegers C σ (h w) = h w)

include hfix

theorem valuedAutomorphism_constantsModP (x : k) :
    valuedAutomorphismModP C p σ (constantsModP C p k h x) =
      constantsModP C p k h x := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    ((WittVector.quotientPEquiv (p := p) (k := k)).symm x)
  unfold constantsModP
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  change valuedAutomorphismModP C p σ
    ((Ideal.quotientMap _ h _) ((WittVector.quotientPEquiv (p := p) (k := k)).symm x)) = _
  rw [← hw]
  simp only [Ideal.quotientMap_mk]
  rw [valuedAutomorphismModP_mk, hfix]
  change Ideal.Quotient.mk _ (h w) =
    (Ideal.quotientMap _ h _) ((WittVector.quotientPEquiv (p := p) (k := k)).symm x)
  rw [← hw]
  rfl

theorem valuedAutomorphism_constantsToTilt (x : k) :
    valuedAutomorphismTilt C p σ (constantsToTilt C p k h x) =
      constantsToTilt C p k h x := by
  apply Perfection.ext
  intro n
  change valuedAutomorphismModP C p σ
      (constantsModP C p k h (((frobeniusEquiv k p).symm : k →+* k)^[n] x)) = _
  exact valuedAutomorphism_constantsModP C p k h σ hfix _

theorem valuedAutomorphism_wittConstants (x : WittVector p k) :
    valuedAutomorphismAInf C p σ (wittConstants C p k h x) =
      wittConstants C p k h x := by
  apply WittVector.ext
  intro n
  change valuedAutomorphismTilt C p σ (constantsToTilt C p k h (x.coeff n)) = _
  exact valuedAutomorphism_constantsToTilt C p k h σ hfix _

theorem valuedAutomorphism_wittConstantsQ (x : WittCoefficientField p k) :
    valuedAutomorphismAInfInvertP C p σ (wittConstantsQ C p k h x) =
      wittConstantsQ C p k h x := by
  have he : (valuedAutomorphismAInfInvertP C p σ).toRingHom.comp
      (wittConstantsQ C p k h) = wittConstantsQ C p k h := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p k))
    ext w
    change valuedAutomorphismAInfInvertP C p σ
      (wittConstantsQ C p k h (algebraMap _ _ w)) =
        wittConstantsQ C p k h (algebraMap _ _ w)
    rw [wittConstantsQ, IsLocalization.Away.lift_eq]
    change valuedAutomorphismAInfInvertP C p σ
      (algebraMap _ _ (wittConstants C p k h w)) = _
    rw [valuedAutomorphismAInfInvertP, IsLocalization.ringEquivOfRingEquiv_eq]
    exact congrArg (algebraMap (AInf C p) (AInfInvertP C p))
      (valuedAutomorphism_wittConstants C p k h σ hfix w)
  exact congrArg (fun f : WittCoefficientField p k →+* AInfInvertP C p => f x) he

end
end LeanNTBench.PAdicHodge.ValuedFontaine
