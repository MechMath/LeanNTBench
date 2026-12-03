import Common.PAdicHodge.FinitePadicDeRhamLift
import Common.PAdicHodge.FontaineScalarAction

/-! The actual finite p-adic subfield lift is fixed by its absolute Galois
group, using the uniqueness of formally etale lifts. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped NNReal
set_option maxHeartbeats 800000
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Reduction of the completed action is the original action on C_p. -/
theorem deRhamReduction_galois
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : ValuedFontaine.deRhamPlus ℂ_[p] p) :
    ValuedFontaine.deRhamReduction ℂ_[p] p
      (PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ x) =
    PAdicHodge.completedGaloisAut p K σ
      (ValuedFontaine.deRhamReduction ℂ_[p] p x) := by
  let I := RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p)
  let τ := PAdicHodge.completedGaloisValuedHom p K σ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (ValuedFontaine.deRhamProjection ℂ_[p] p 1 x)
  change RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p)
      (AdicCompletion.evalOneₐ I
        (ValuedFontaine.valuedAutomorphismDeRhamPlus ℂ_[p] p τ x)) =
    PAdicHodge.completedGaloisAut p K σ
      (RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p)
      (AdicCompletion.evalOneₐ I x))
  rw [← AdicCompletion.factorₐ_evalₐ_one,
    ← AdicCompletion.factorₐ_evalₐ_one]
  change (RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p))
      (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)
        (ValuedFontaine.deRhamProjection ℂ_[p] p 1
          (ValuedFontaine.valuedAutomorphismDeRhamPlusMap ℂ_[p] p τ x))) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlusMap_projection]
  rw [← ha, ValuedFontaine.valuedAutomorphismDeRhamLevel_mk]
  have ha' : AdicCompletion.evalₐ I 1 x = Ideal.Quotient.mk (I ^ 1) a := ha.symm
  rw [ha']
  simp only [Ideal.Quotient.factor_mk]
  change (RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p))
      (Ideal.Quotient.mk I
        (ValuedFontaine.valuedAutomorphismAInfInvertP ℂ_[p] p τ a)) =
    PAdicHodge.completedGaloisAut p K σ
      ((RingHom.kerLift (ValuedFontaine.thetaQ ℂ_[p] p))
        (Ideal.Quotient.mk I a))
  change ValuedFontaine.thetaQ ℂ_[p] p
    (ValuedFontaine.valuedAutomorphismAInfInvertP ℂ_[p] p τ a) =
      PAdicHodge.completedGaloisAut p K σ
        (ValuedFontaine.thetaQ ℂ_[p] p a)
  exact congrArg (fun h : ValuedFontaine.AInfInvertP ℂ_[p] p →+* ℂ_[p] => h a)
    (ValuedFontaine.thetaQ_valuedAutomorphismAInfInvertP ℂ_[p] p τ)

variable [FiniteDimensional ℚ_[p] K]

/-- The actual K-Galois action fixes the canonical finite K subfield of B_dR^+. -/
theorem galois_finitePadicDeRhamLift
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : K) :
    PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ
      (finitePadicDeRhamLift p K x) = finitePadicDeRhamLift p K x := by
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
  letI : Algebra ℚ_[p] (ValuedFontaine.deRhamPlus ℂ_[p] p) :=
    inferInstanceAs (Algebra ℚ_[p] (AdicCompletion I B))
  let g : K →ₐ[ℚ_[p]] ValuedFontaine.deRhamPlus ℂ_[p] p :=
    { toRingHom := (PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ).toRingHom.comp
        (finitePadicDeRhamLift p K)
      commutes' := by
        intro y
        change PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ
          (finitePadicDeRhamLift p K (algebraMap ℚ_[p] K y)) =
            padicToDeRhamPlus p y
        rw [finitePadicDeRhamLift_commutes, galois_padicToDeRhamPlus] }
  have hg : ((AdicCompletion.evalOneₐ I).restrictScalars ℚ_[p]).comp g = f := by
    apply AlgHom.ext
    intro y
    apply (RingHom.kerLift_injective (ValuedFontaine.thetaQ ℂ_[p] p))
    have hy := deRhamReduction_galois p K σ (finitePadicDeRhamLift p K y)
    rw [deRhamReduction_finitePadicDeRhamLift] at hy
    have hfix : PAdicHodge.completedGaloisAut p K σ (y : ℂ_[p]) = (y : ℂ_[p]) := by
      change PAdicHodge.completedGaloisAut p K σ (algebraMap K ℂ_[p] y) =
        algebraMap K ℂ_[p] y
      exact PAdicHodge.completedGaloisAut_algebraMap p K σ y
    rw [hfix] at hy
    change ValuedFontaine.deRhamReduction ℂ_[p] p (g y) = e (f y)
    change ValuedFontaine.deRhamReduction ℂ_[p] p
      (PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ
        (finitePadicDeRhamLift p K y)) = e (f y)
    rw [hy]
    simp only [f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      e.apply_symm_apply, IsScalarTower.toAlgHom_apply]
    change (y : ℂ_[p]) = algebraMap K ℂ_[p] y
    rfl
  have heq := PAdicHodge.etaleCompletionLift_unique I f g hg
  exact congrArg (fun h : K →ₐ[ℚ_[p]] ValuedFontaine.deRhamPlus ℂ_[p] p => h x) heq

end
end LeanNTBench.PAdicHodge.Fontaine
