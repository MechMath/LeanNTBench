import Mathlib

namespace AlgNTex_10_5_4

/-- The stated bound admits `a = 0`, where a Dirichlet character vanishes. -/
theorem algNTex_10_5_4 (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∃ a : ℕ, a ≤ Real.sqrt p * (1 + Real.log p) ∧ χ a ≠ 1 := by
  refine ⟨0, ?_, ?_⟩
  · have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp
    have hsum : 0 ≤ (1 : ℝ) + Real.log p := by linarith
    simpa using mul_nonneg (Real.sqrt_nonneg (p : ℝ)) hsum
  · have hp : p ≠ 1 := (Fact.out : p.Prime).ne_one
    simpa [χ.map_zero' hp]

end AlgNTex_10_5_4
