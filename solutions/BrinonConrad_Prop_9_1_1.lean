import Mathlib

namespace PAdicHodge.Section09

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Bcris
section BrinonConrad_9_1_1

theorem prop_9_1_1 {p : ℕ} [Fact p.Prime]
    (WR : Type*) [CommRing WR]
    (Acris : Type*) [CommRing Acris] [Algebra (PadicInt p) Acris]
    (BdRp : Type*) [CommRing BdRp] [IsDomain BdRp]
    (CK : Type*) [Field CK]
    (OCK : Type*) [CommRing OCK]
    (hptf : ∀ a : Acris, (p : Acris) * a = 0 → a = 0)
    (f : WR →+* Acris)
    (j : Acris →+* BdRp) (hj : Function.Injective j)
    (q : BdRp →+* CK)
    (θ : WR →+* OCK) (hθ : Function.Surjective θ)
    (ι : OCK →+* CK) (hι : Function.Injective ι)
    (thetaCris : Acris →+* OCK)
    (hfactor : q.comp j = ι.comp thetaCris)
    (hcomm : thetaCris.comp f = θ) :
    Module.Flat (PadicInt p) Acris ∧ IsDomain Acris ∧ Function.Surjective thetaCris := by
  have hp_smul : ∀ x : Acris, (p : PadicInt p) • x = 0 → x = 0 := by
    intro x hx
    apply hptf x
    simpa [Algebra.smul_def] using hx
  have hpow : ∀ n : ℕ, ∀ x : Acris, (p : PadicInt p) ^ n • x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
        intro x hx
        simpa using hx
    | succ n ih =>
        intro x hx
        apply ih
        apply hp_smul
        simpa [pow_succ, mul_smul, mul_comm, mul_left_comm, mul_assoc] using hx
  have htf : Module.IsTorsionFree (PadicInt p) Acris := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro z x hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hunit :
          (↑(PadicInt.unitCoeff hz0) : PadicInt p) •
              ((p : PadicInt p) ^ z.valuation • x) = 0 := by
        rw [← mul_smul, ← PadicInt.unitCoeff_spec hz0]
        exact hz
      have hbase : (p : PadicInt p) ^ z.valuation • x = 0 := by
        have hcancel := congrArg
          (fun y : Acris =>
            (↑((PadicInt.unitCoeff hz0)⁻¹) : PadicInt p) • y) hunit
        simpa [Units.smul_def, smul_smul] using hcancel
      exact hpow z.valuation x hbase
  letI : Module.IsTorsionFree (PadicInt p) Acris := htf
  have hflat : Module.Flat (PadicInt p) Acris := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact htf
  have hdom : IsDomain Acris := Function.Injective.isDomain j hj
  have hsurj : Function.Surjective thetaCris := by
    intro y
    obtain ⟨w, hw⟩ := hθ y
    refine ⟨f w, ?_⟩
    have := congrFun (congrArg DFunLike.coe hcomm) w
    simpa [hw] using this
  exact ⟨hflat, hdom, hsurj⟩

end BrinonConrad_9_1_1
end Bcris
end PAdicHodge.Section09
