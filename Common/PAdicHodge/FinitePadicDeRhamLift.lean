import Common.PAdicHodge.FinitePadicEtale
import Common.PAdicHodge.FontaineScalarTheta
import Common.PAdicHodge.ThetaSurjectivity

/-! Lift a finite p-adic subfield of C_p from the theta residue to the actual
theta-adic Fontaine completion. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]

/-- The finite extension embeds into the actual theta-adic completion. -/
def finitePadicDeRhamLift :
    K →+* ValuedFontaine.deRhamPlus ℂ_[p] p := by
  let B := ValuedFontaine.AInfInvertP ℂ_[p] p
  let I := RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p)
  letI : Algebra ℚ_[p] B := (padicToAInfInvertP p).toAlgebra
  letI : Algebra.FormallyEtale ℚ_[p] K :=
    PAdicHodge.finitePadicExtension_formallyEtale p K
  let θAlg : B →ₐ[ℚ_[p]] ℂ_[p] :=
    { ValuedFontaine.thetaQ ℂ_[p] p with
      commutes' := by
        intro x
        exact congrArg (fun f : ℚ_[p] →+* ℂ_[p] => f x)
          (thetaQ_padicToAInfInvertP p) }
  let e : (B ⧸ I) ≃ₐ[ℚ_[p]] ℂ_[p] :=
    Ideal.quotientKerAlgEquivOfSurjective (f := θAlg) (thetaQ_surjective p)
  let f : K →ₐ[ℚ_[p]] B ⧸ I :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p])
  exact (PAdicHodge.etaleCompletionLift I f).toRingHom

/-- Reduction is the ordinary embedding of the finite subfield in C_p. -/
theorem deRhamReduction_finitePadicDeRhamLift (x : K) :
    ValuedFontaine.deRhamReduction ℂ_[p] p (finitePadicDeRhamLift p K x) =
      (x : ℂ_[p]) := by
  let B := ValuedFontaine.AInfInvertP ℂ_[p] p
  let I := RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p)
  letI : Algebra ℚ_[p] B := (padicToAInfInvertP p).toAlgebra
  letI : Algebra.FormallyEtale ℚ_[p] K :=
    PAdicHodge.finitePadicExtension_formallyEtale p K
  let θAlg : B →ₐ[ℚ_[p]] ℂ_[p] :=
    { ValuedFontaine.thetaQ ℂ_[p] p with
      commutes' := by
        intro y
        exact congrArg (fun h : ℚ_[p] →+* ℂ_[p] => h y)
          (thetaQ_padicToAInfInvertP p) }
  let e : (B ⧸ I) ≃ₐ[ℚ_[p]] ℂ_[p] :=
    Ideal.quotientKerAlgEquivOfSurjective (f := θAlg) (thetaQ_surjective p)
  let f : K →ₐ[ℚ_[p]] B ⧸ I :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p])
  change (RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p))
    (AdicCompletion.evalOneₐ I (PAdicHodge.etaleCompletionLift I f x)) = _
  rw [PAdicHodge.etaleCompletionLift_residue]
  change e (f x) = _
  simpa only [f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    e.apply_symm_apply, IsScalarTower.toAlgHom_apply] using
    (show algebraMap K ℂ_[p] x = (x : ℂ_[p]) from rfl)

/-- The actual finite subfield map is injective, since its reduction is. -/
theorem finitePadicDeRhamLift_injective :
    Function.Injective (finitePadicDeRhamLift p K) := by
  intro x y hxy
  have h := congrArg (ValuedFontaine.deRhamReduction ℂ_[p] p) hxy
  rw [deRhamReduction_finitePadicDeRhamLift,
    deRhamReduction_finitePadicDeRhamLift] at h
  exact (IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p]).injective h

/-- The lifted finite extension uses the canonical Q_p scalars. -/
theorem finitePadicDeRhamLift_commutes (x : ℚ_[p]) :
    finitePadicDeRhamLift p K (algebraMap ℚ_[p] K x) =
      padicToDeRhamPlus p x := by
  let B := ValuedFontaine.AInfInvertP ℂ_[p] p
  let I := RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p)
  letI : Algebra ℚ_[p] B := (padicToAInfInvertP p).toAlgebra
  letI : Algebra.FormallyEtale ℚ_[p] K :=
    PAdicHodge.finitePadicExtension_formallyEtale p K
  let θAlg : B →ₐ[ℚ_[p]] ℂ_[p] :=
    { ValuedFontaine.thetaQ ℂ_[p] p with
      commutes' := by
        intro y
        exact congrArg (fun h : ℚ_[p] →+* ℂ_[p] => h y)
          (thetaQ_padicToAInfInvertP p) }
  let e : (B ⧸ I) ≃ₐ[ℚ_[p]] ℂ_[p] :=
    Ideal.quotientKerAlgEquivOfSurjective (f := θAlg) (thetaQ_surjective p)
  let f : K →ₐ[ℚ_[p]] B ⧸ I :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p])
  change PAdicHodge.etaleCompletionLift I f (algebraMap ℚ_[p] K x) =
    padicToDeRhamPlus p x
  rw [(PAdicHodge.etaleCompletionLift I f).commutes]
  rfl

end
end LeanNTBench.PAdicHodge.Fontaine
