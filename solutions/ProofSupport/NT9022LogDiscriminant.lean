import Mathlib

namespace NT9022ProofSupport

open NumberField

theorem delta_add_of_discr_eq
    (E : Type*) [Field E] [NumberField E]
    (K L : IntermediateField ℚ E)
    (hdiscr : discr (K ⊔ L :) =
      (discr K) ^ Module.finrank ℚ L * (discr L) ^ Module.finrank ℚ K)
    (hdeg : Module.finrank ℚ (K ⊔ L :) =
      Module.finrank ℚ K * Module.finrank ℚ L) :
    Real.log |(discr (K ⊔ L :) : ℝ)| / (Module.finrank ℚ (K ⊔ L :) : ℝ) =
      Real.log |(discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
      Real.log |(discr L : ℝ)| / (Module.finrank ℚ L : ℝ) := by
  have hm : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K).ne'
  have hn : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L).ne'
  have hK : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by
    exact_mod_cast NumberField.discr_ne_zero K)
  have hL : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by
    exact_mod_cast NumberField.discr_ne_zero L)
  have hcast : (discr (K ⊔ L :) : ℝ) =
      (discr K : ℝ) ^ Module.finrank ℚ L *
        (discr L : ℝ) ^ Module.finrank ℚ K := by
    exact_mod_cast hdiscr
  rw [hcast, abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hK)
    (pow_ne_zero _ hL), Real.log_pow, Real.log_pow, hdeg]
  push_cast
  field_simp

end NT9022ProofSupport
