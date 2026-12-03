import Common.PAdicHodge.CompletedClosureAction
import Common.PAdicHodge.CyclotomicLog

/-! The actual Galois action on the convergent cyclotomic logarithm.
The formulas use the constructed period and the action induced from C_p. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped BigOperators
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The action on rational Witt vectors fixes the canonical rational coefficients. -/
theorem galois_rationalToAInfInvertP
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (q : ℚ) :
    PAdicHodge.fontaineAInfInvertPGaloisHom p K σ (rationalToAInfInvertP p q) =
      rationalToAInfInvertP p q := by
  exact congrArg (fun f : ℚ →+* ValuedFontaine.AInfInvertP ℂ_[p] p => f q)
    (Subsingleton.elim
      ((PAdicHodge.fontaineAInfInvertPGaloisHom p K σ).toRingHom.comp
        (rationalToAInfInvertP p)) (rationalToAInfInvertP p))

/-- Each truncated logarithm transforms by applying the action to its argument. -/
theorem galois_cyclotomicLogPartial
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (n : ℕ) :
    PAdicHodge.fontaineAInfInvertPGaloisHom p K σ (cyclotomicLogPartial p n) =
      ∑ k ∈ Finset.range n,
        rationalToAInfInvertP p ((-1 : ℚ)^k / (k+1)) *
          (PAdicHodge.fontaineAInfInvertPGaloisHom p K σ
            (cyclotomicLogArgument p))^(k+1) := by
  simp [cyclotomicLogPartial, map_sum, map_mul, map_pow,
    galois_rationalToAInfInvertP p K]

/-- Every projection of the transformed period is the transformed finite log. -/
theorem galois_cyclotomicPeriod_projection
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (n : ℕ) :
    ValuedFontaine.deRhamProjection ℂ_[p] p n
      (PAdicHodge.fontaineDeRhamPlusGaloisHom p K σ (cyclotomicPeriod p)) =
    Ideal.Quotient.mk ((RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p))^n)
      (PAdicHodge.fontaineAInfInvertPGaloisHom p K σ
        (cyclotomicLogPartial p n)) := by
  change ValuedFontaine.deRhamProjection ℂ_[p] p n
      (ValuedFontaine.valuedAutomorphismDeRhamPlusMap ℂ_[p] p
        (PAdicHodge.completedGaloisValuedHom p K σ) (cyclotomicPeriod p)) = _
  rw [ValuedFontaine.valuedAutomorphismDeRhamPlusMap_projection,
    cyclotomicPeriod_projection]
  exact ValuedFontaine.valuedAutomorphismDeRhamLevel_mk ℂ_[p] p _ n _

end
end LeanNTBench.PAdicHodge.Fontaine
