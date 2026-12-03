import Mathlib

namespace AlgNTex_3_4_1

/-- Show that $\sum_{n=0}^{\infty}\frac{1}{a^{n!}}$ is transcendental for
    $a\in\mathbb{Z}$, $a\ge2.$ -/
theorem algNTex_3_4_1 (a : ℤ) (ha : 2 ≤ a) :
    Transcendental ℚ (∑' n : ℕ, (1 : ℝ) / (a : ℝ) ^ n.factorial) := by
  have hnat : 2 ≤ a.toNat := by omega
  have hcast : (a.toNat : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
  have ht : Transcendental ℤ (liouvilleNumber (a.toNat : ℝ)) :=
    transcendental_liouvilleNumber hnat
  have htQ : Transcendental ℚ (liouvilleNumber (a.toNat : ℝ)) := by
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).not.mp ht
  simpa [liouvilleNumber, hcast] using htQ

end AlgNTex_3_4_1
