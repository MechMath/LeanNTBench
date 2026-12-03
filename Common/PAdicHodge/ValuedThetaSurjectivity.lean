import Common.PAdicHodge.ValuedFontaineObjects
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Common.PAdicHodge.FontainePeriodObjects

/-! The actual residue map is onto: compatible roots in the algebraically
closed complete valued field C give an untilt preimage of each integer. This identifies the
residue object needed to lift finite base fields into the period rings. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 1000000
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

private theorem integer_pth_root (a : Integers C) :
    ∃ b : Integers C, b^p = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : C) (Fact.out : p.Prime).pos
  have hv : Valued.v b ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (zero_le _) (Fact.out : p.Prime).ne_zero).mp
    rw [← map_pow, hb]
    exact a.property
  exact ⟨⟨b, hv⟩, Subtype.ext hb⟩

/-- A compatible tower of actual p-th roots of the chosen integer. -/
def integerRootTower (a : Integers C) : ℕ → Integers C
  | 0 => a
  | n+1 => (integer_pth_root C p (integerRootTower a n)).choose

theorem integerRootTower_compatible (a : Integers C) (n : ℕ) :
    integerRootTower C p a (n+1)^p = integerRootTower C p a n :=
  (integer_pth_root C p (integerRootTower C p a n)).choose_spec

theorem integerRootTower_pow (a : Integers C) (n : ℕ) :
    integerRootTower C p a n ^ (p^n) = a := by
  induction n with
  | zero => simp [integerRootTower]
  | succ n ih => rw [pow_succ', pow_mul, integerRootTower_compatible, ih]

/-- A concrete untilt preimage, constructed from the root tower modulo p. -/
def tiltPreimage (a : Integers C) : Tilt C p :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (integerRootTower C p a n), by
    intro n
    rw [← map_pow, integerRootTower_compatible]⟩

@[simp]
theorem sharp_tiltPreimage (a : Integers C) : sharp C p (tiltPreimage C p a) = a := by
  apply Perfection.teichmuller_spec
  intro n
  exact ⟨integerRootTower C p a n, rfl, by rw [integerRootTower_pow]⟩

/-- Surjectivity of the actual integer-valued Fontaine map. -/
theorem theta_surjective : Function.Surjective (theta C p) := by
  intro a
  refine ⟨WittVector.teichmuller p (tiltPreimage C p a), ?_⟩
  exact (ValuedFontaine.theta_teichmuller C p _).trans (sharp_tiltPreimage C p a)

/-- Inverting p makes the actual Fontaine map onto C. -/
theorem thetaQ_surjective : Function.Surjective (ValuedFontaine.thetaQ C p) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hvx : 0 < (Valued.v x : ℝ≥0) := pos_iff_ne_zero.mpr (by simpa using hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (inv_pos.mpr (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx))
    (show ((Valued.v (p : C) : ℝ≥0) : ℝ) < 1 from
      (Fact.out : Valued.v (p : C) < 1))
  have hsmall : Valued.v ((p : C)^n * x) ≤ 1 := by
    rw [map_mul, map_pow]
    apply NNReal.coe_le_coe.mp
    push_cast
    have := (mul_lt_mul_of_pos_right hn (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx))
    simpa [ne_of_gt (show (0 : ℝ) < (Valued.v x : ℝ≥0) from hvx)] using this.le
  let a : Integers C := ⟨(p : C)^n * x, hsmall⟩
  obtain ⟨w, hw⟩ := theta_surjective C p a
  let f := ValuedFontaine.thetaQ C p
  let j := algebraMap (AInf C p) (ValuedFontaine.AInfInvertP C p)
  let u : ValuedFontaine.AInfInvertP C p := IsLocalization.Away.invSelf (p : AInf C p)
  have hj (z : AInf C p) : f (j z) = (theta C p z : C) := by
    change ValuedFontaine.thetaQ C p (algebraMap (AInf C p) _ z) = _
    unfold ValuedFontaine.thetaQ
    rw [IsLocalization.Away.lift_eq]
    rfl
  have hu : f u * (p : C) = 1 := by
    have h := congrArg f (IsLocalization.Away.mul_invSelf
      (S := ValuedFontaine.AInfInvertP C p) (p : AInf C p))
    change f (j (p : AInf C p) * u) = f 1 at h
    rw [map_mul, map_one, hj, map_natCast] at h
    exact (mul_comm _ _).trans h
  refine ⟨j w * u^n, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n (show (p : C) ≠ 0 by
    intro hp; exact (Fact.out : Valued.v (p : C) ≠ 0) (by simp [hp])))
  change f (j w * u^n) * (p : C)^n = x * (p : C)^n
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, hu, one_pow, mul_one, hj, hw]
  exact mul_comm _ _

end
end LeanNTBench.PAdicHodge.ValuedFontaine
