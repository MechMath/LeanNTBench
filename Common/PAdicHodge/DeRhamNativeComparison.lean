import Common.PAdicHodge.DeRhamLocalizationAction

/-! Comparison with the pinned Mathlib BDeRham definition. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
open scoped NNReal
noncomputable section
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- Both constructions localize the same completion at the same kernel generators. -/
def deRhamGeneratorLocalizationEquivNative :
    deRhamGeneratorLocalization C p ≃+* deRhamNativeLocalization C p := by
  unfold deRhamGeneratorLocalization nativeInvertedSubmonoid thetaKernelGenerators
    deRhamNativeLocalization BDeRham toDeRhamPlus deRhamPlus AInfInvertP
  rw [thetaQ_ker_eq_native_theta_ker]
  exact RingEquiv.refl _

end
end LeanNTBench.PAdicHodge.ValuedFontaine
