import Mathlib

namespace AlgNTex_3_3_7

/-- Let $\alpha$ be an algebraic number.
    Show that there exists $m\in\mathbb{Z}$ and $m \ne 0$ such that $m\alpha$ is an algebraic integer. -/
theorem algNTex_3_3_7 (α : ℂ) (ha : IsAlgebraic ℚ α) :
    ∃ m : ℤ , (m ≠ 0) ∧ IsIntegral ℤ ((m : ℂ) * α):= by
  have haZ : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha
  obtain ⟨m, hm, hi⟩ := haZ.exists_integral_multiple
  refine ⟨m, hm, ?_⟩
  simpa [Algebra.smul_def] using hi

end AlgNTex_3_3_7
