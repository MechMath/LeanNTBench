import Common.PAdicHodge.CyclotomicPeriodInput
import Common.PAdicHodge.FontainePeriodObjects

/-! The actual residue map is onto: compatible roots in the algebraically
closed field C_p give an untilt preimage of each integer. This identifies the
residue object needed to lift finite base fields into the period rings. -/
namespace LeanNTBench.PAdicHodge.Fontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]

private theorem integer_pth_root (a : Integers p) :
    ∃ b : Integers p, b^p = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) (Fact.out : p.Prime).pos
  have hv : Valued.v b ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (zero_le _) (Fact.out : p.Prime).ne_zero).mp
    rw [← map_pow, hb]
    exact a.property
  exact ⟨⟨b, hv⟩, Subtype.ext hb⟩

/-- A compatible tower of actual p-th roots of the chosen integer. -/
def integerRootTower (a : Integers p) : ℕ → Integers p
  | 0 => a
  | n+1 => (integer_pth_root p (integerRootTower a n)).choose

theorem integerRootTower_compatible (a : Integers p) (n : ℕ) :
    integerRootTower p a (n+1)^p = integerRootTower p a n :=
  (integer_pth_root p (integerRootTower p a n)).choose_spec

theorem integerRootTower_pow (a : Integers p) (n : ℕ) :
    integerRootTower p a n ^ (p^n) = a := by
  induction n with
  | zero => simp [integerRootTower]
  | succ n ih => rw [pow_succ', pow_mul, integerRootTower_compatible, ih]

/-- A concrete untilt preimage, constructed from the root tower modulo p. -/
def tiltPreimage (a : Integers p) : Tilt p :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers p)}) (integerRootTower p a n), by
    intro n
    rw [← map_pow, integerRootTower_compatible]⟩

@[simp]
theorem sharp_tiltPreimage (a : Integers p) : sharp p (tiltPreimage p a) = a := by
  apply Perfection.teichmuller_spec
  intro n
  exact ⟨integerRootTower p a n, rfl, by rw [integerRootTower_pow]; rfl⟩

/-- Surjectivity of the actual integer-valued Fontaine map. -/
theorem theta_surjective : Function.Surjective (theta p) := by
  intro a
  refine ⟨WittVector.teichmuller p (tiltPreimage p a), ?_⟩
  exact (ValuedFontaine.theta_teichmuller ℂ_[p] p _).trans (sharp_tiltPreimage p a)

/-- Inverting p makes the actual Fontaine map onto C_p. -/
theorem thetaQ_surjective : Function.Surjective (ValuedFontaine.thetaQ ℂ_[p] p) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hvx : 0 < (Valued.v x : ℝ≥0) := pos_iff_ne_zero.mpr (by simpa using hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (inv_pos.mpr (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx))
    (show ((Valued.v (p : ℂ_[p]) : ℝ≥0) : ℝ) < 1 from
      (Fact.out : Valued.v (p : ℂ_[p]) < 1))
  have hsmall : Valued.v ((p : ℂ_[p])^n * x) ≤ 1 := by
    rw [map_mul, map_pow]
    apply NNReal.coe_le_coe.mp
    push_cast
    have := (mul_lt_mul_of_pos_right hn (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx))
    simpa [ne_of_gt (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx)] using this.le
  let a : Integers p := ⟨(p : ℂ_[p])^n * x, hsmall⟩
  obtain ⟨w, hw⟩ := theta_surjective p a
  let f := ValuedFontaine.thetaQ ℂ_[p] p
  let j := algebraMap (AInf p) (ValuedFontaine.AInfInvertP ℂ_[p] p)
  let u : ValuedFontaine.AInfInvertP ℂ_[p] p := IsLocalization.Away.invSelf (p : AInf p)
  have hj (z : AInf p) : f (j z) = (theta p z : ℂ_[p]) := by
    change ValuedFontaine.thetaQ ℂ_[p] p (algebraMap (AInf p) _ z) = _
    unfold ValuedFontaine.thetaQ
    rw [IsLocalization.Away.lift_eq]
    rfl
  have hu : f u * (p : ℂ_[p]) = 1 := by
    have h := congrArg f (IsLocalization.Away.mul_invSelf
      (S := ValuedFontaine.AInfInvertP ℂ_[p] p) (p : AInf p))
    change f (j (p : AInf p) * u) = f 1 at h
    rw [map_mul, map_one, hj, map_natCast] at h
    exact (mul_comm _ _).trans h
  refine ⟨j w * u^n, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n (show (p : ℂ_[p]) ≠ 0 by
    exact_mod_cast (Fact.out : p.Prime).ne_zero))
  change f (j w * u^n) * (p : ℂ_[p])^n = x * (p : ℂ_[p])^n
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, hu, one_pow, mul_one, hj, hw]
  exact mul_comm _ _

end
end LeanNTBench.PAdicHodge.Fontaine
