import Common.PAdicHodge.ValuedThetaSurjectivity
import solutions.ProofSupport.NT0133PeriodDomain
import Mathlib.RingTheory.WittVector.Complete

/-! A concrete, nonzero element in the kernel of Fontaine's actual theta map. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- The element `[p^flat] - p` of Fontaine's integral period ring. -/
def explicitThetaKernelElement : AInf C p :=
  WittVector.teichmuller p (tiltPreimage C p (p : Integers C)) - p

theorem theta_explicitThetaKernelElement :
    theta C p (explicitThetaKernelElement C p) = 0 := by
  simp [explicitThetaKernelElement, theta_teichmuller, sharp_tiltPreimage]

omit [IsAlgClosed C] in
private theorem sharp_zero : sharp C p 0 = 0 := by
  change (Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)})) 0 = 0
  exact map_zero _

theorem explicitThetaKernelElement_ne_zero :
    explicitThetaKernelElement C p ≠ 0 := by
  intro h
  have hcoeff := congrArg (WittVector.constantCoeff (p := p) (R := Tilt C p)) h
  have hflat : tiltPreimage C p (p : Integers C) = 0 := by
    simpa [explicitThetaKernelElement, map_sub, map_natCast,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero] using hcoeff
  have hp : (p : Integers C) = 0 := by
    calc
      (p : Integers C) = sharp C p (tiltPreimage C p (p : Integers C)) :=
        (sharp_tiltPreimage C p _).symm
      _ = sharp C p 0 := congrArg (sharp C p) hflat
      _ = 0 := sharp_zero C p
  exact (Fact.out : Valued.v (p : C) ≠ 0) (by simpa using congrArg Subtype.val hp)

/-- The explicit kernel element is primitive for the Witt-vector `p`-adic
filtration. This is stronger than nonvanishing after inverting `p`. -/
theorem explicitThetaKernelElement_not_mem_span_p :
    explicitThetaKernelElement C p ∉
      Ideal.span {(p : AInf C p)} := by
  intro hmem
  have hcoeff := (WittVector.mem_span_p_iff_coeff_zero_eq_zero
    (explicitThetaKernelElement C p)).mp hmem
  change (WittVector.constantCoeff (p := p) (R := Tilt C p))
    (explicitThetaKernelElement C p) = 0 at hcoeff
  have hflat : tiltPreimage C p (p : Integers C) = 0 := by
    simpa [explicitThetaKernelElement, map_sub, map_natCast,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero] using hcoeff
  have hp : (p : Integers C) = 0 := by
    calc
      (p : Integers C) = sharp C p (tiltPreimage C p (p : Integers C)) :=
        (sharp_tiltPreimage C p _).symm
      _ = sharp C p 0 := congrArg (sharp C p) hflat
      _ = 0 := sharp_zero C p
  exact (Fact.out : Valued.v (p : C) ≠ 0) (by simpa using congrArg Subtype.val hp)

/-- The same concrete element, now in the rational period ring. -/
def explicitThetaQKernelElement : AInfInvertP C p :=
  algebraMap (AInf C p) (AInfInvertP C p) (explicitThetaKernelElement C p)

theorem thetaQ_explicitThetaQKernelElement :
    thetaQ C p (explicitThetaQKernelElement C p) = 0 := by
  unfold explicitThetaQKernelElement thetaQ
  rw [IsLocalization.Away.lift_eq]
  simp [theta_explicitThetaKernelElement]

theorem explicitThetaQKernelElement_ne_zero :
    explicitThetaQKernelElement C p ≠ 0 := by
  have hj : Function.Injective
      (algebraMap (AInf C p) (AInfInvertP C p)) := by
    apply IsLocalization.injective (M := Submonoid.powers (p : AInf C p))
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))
  simpa [explicitThetaQKernelElement] using
    (hj.ne (explicitThetaKernelElement_ne_zero C p))

theorem explicitThetaQKernelElement_mem_ker :
    explicitThetaQKernelElement C p ∈ RingHom.ker (thetaQ C p) :=
  thetaQ_explicitThetaQKernelElement C p

end
end LeanNTBench.PAdicHodge.ValuedFontaine
