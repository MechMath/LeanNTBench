import Common.PAdicHodge.CompletedClosureAction
import Common.PAdicHodge.CyclotomicPeriodInput
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! The cyclotomic character attached to the actual completed Galois action,
with its defining formula on the chosen root tower. -/
namespace LeanNTBench.PAdicHodge.Fontaine
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The actual cyclotomic character, valued in the units of Z_p. -/
def periodCyclotomicCharacter : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter ℂ_[p] p).comp (PAdicHodge.completedGaloisHom p K)

/-- The completed action raises each chosen p-power root to the exponent
specified by the cyclotomic character modulo its order. -/
theorem galois_cyclotomicRoot (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (n : ℕ) :
    PAdicHodge.completedGaloisAut p K σ (cyclotomicRoot p n) =
      cyclotomicRoot p n ^ ((periodCyclotomicCharacter p K σ).val.toZModPow n).val := by
  haveI : NeZero (p : ℂ_[p]) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  exact cyclotomicCharacter.spec p (PAdicHodge.completedGaloisAut p K σ)
    (cyclotomicRoot p n) (cyclotomicRoot_primitive p n).pow_eq_one

end
end LeanNTBench.PAdicHodge.Fontaine
