import Mathlib

namespace AlgNTex_8_1_1b

/-- Algebraic integers with all conjugates bounded form a finite set. -/
theorem algNTex_8_1_1b (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (h_deg : Module.finrank ℚ K = n) (c : ℝ) (hc : 0 < c) :
    Set.Finite {α : K | IsIntegral ℤ α ∧ ∀ σ : K →+* ℂ, ‖σ α‖ ≤ c}:= by
  exact NumberField.Embeddings.finite_of_norm_le K ℂ c

end AlgNTex_8_1_1b
