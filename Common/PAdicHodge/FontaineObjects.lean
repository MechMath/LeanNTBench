import Common.PAdicHodge.ValuedFontaineObjects
import Mathlib.NumberTheory.Padics.Complex

/-! The general Fontaine constructions instantiated at the actual completed
algebraic closure of Q_p. No openness, kernel or comparison result is assumed. -/
namespace LeanNTBench.PAdicHodge.Fontaine
open scoped NNReal
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance prime_value_ne_zero : Fact (Valued.v (p : ℂ_[p]) ≠ 0) := ⟨by
  rw [PadicComplex.valuation_p]
  exact one_div_ne_zero (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)⟩

instance prime_value_lt_one : Fact (Valued.v (p : ℂ_[p]) < 1) := ⟨by
  rw [PadicComplex.valuation_p]
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  simpa only [one_div] using inv_lt_one_of_one_lt₀ hp⟩

/-- The actual valuation integer ring of C_p. -/
abbrev Integers := ValuedFontaine.Integers ℂ_[p]

/-- The actual inverse Frobenius limit of O_Cp / p. -/
abbrev Tilt := ValuedFontaine.Tilt ℂ_[p] p

/-- Witt vectors with their weak/product topology inherited from the general construction. -/
abbrev AInf := ValuedFontaine.AInf ℂ_[p] p

/-- The constructed multiplicative untilt map. -/
abbrev sharp := ValuedFontaine.sharp ℂ_[p] p

/-- The constructed Fontaine theta ring homomorphism. -/
abbrev theta := ValuedFontaine.theta ℂ_[p] p

end
end LeanNTBench.PAdicHodge.Fontaine
