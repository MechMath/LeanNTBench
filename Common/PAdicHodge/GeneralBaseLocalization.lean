import Common.PAdicHodge.GeneralIntegerMaps
import Mathlib.RingTheory.Localization.Finiteness

/-! Recover the actual base field by inverting p in its valuation integer
ring. This identifies the scalar localization needed for Cohen extensions. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]

/-- Inverting p in the actual norm integer ring recovers K. -/
instance baseFieldIsLocalization :
    IsLocalization.Away (p : baseIntegers K) K := by
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro y
    apply isUnit_iff_ne_zero.mpr
    obtain ⟨n, hn⟩ := y.property
    have he : (y : baseIntegers K) = (p : baseIntegers K)^n := hn.symm
    rw [he, map_pow, map_natCast]
    exact pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨⟨0, 1⟩, by simp⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (inv_pos.mpr (norm_pos_iff.mpr hx)) (Fact.out : ‖(p : K)‖ < 1)
    have hsmall : ‖x * (p : K)^n‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      have h := mul_lt_mul_of_pos_left hn (norm_pos_iff.mpr hx)
      simpa [hx] using h.le
    let a : baseIntegers K := ⟨x * (p : K)^n, hsmall⟩
    refine ⟨⟨a, ⟨(p : baseIntegers K)^n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change x * ((p : baseIntegers K)^n : K) = x * (p : K)^n
    rfl
  · intro x y hxy
    have he : x = y := Subtype.ext hxy
    exact ⟨1, by simpa using he⟩

end
end LeanNTBench.PAdicHodge.GeneralBase
