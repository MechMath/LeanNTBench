import solutions.ProofSupport.NT0133TiltReductionKernel

/-! The first `p`-adic division step for the actual Fontaine theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

/-- Every theta-kernel element admits one division step by `[p^flat]-p`,
with the remainder again in the theta kernel and divisible by `p`. -/
theorem thetaKernel_oneStep (w : AInf C p) (hw : theta C p w = 0) :
    ∃ u v : AInf C p,
      w = explicitThetaKernelElement C p * u + p * v ∧ theta C p v = 0 := by
  have hzero : PreTilt.coeff 0 (w.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta]
    change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})) (theta C p w) = 0
    simp [hw]
  have hker : w.coeff 0 ∈
      RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) := hzero
  rw [tiltReduction_ker_eq_span_pFlat C p] at hker
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hker
  let u : AInf C p := WittVector.teichmuller p a
  have hcoeff :
      (WittVector.constantCoeff (p := p) (R := Tilt C p))
        (w - explicitThetaKernelElement C p * u) = 0 := by
    simp [u, explicitThetaKernelElement, map_sub, map_mul,
      WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero, ha]
  have hmem : w - explicitThetaKernelElement C p * u ∈
      Ideal.span {(p : AInf C p)} :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hcoeff
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨u, v, ?_, ?_⟩
  · linear_combination hv
  · have htheta := congrArg (theta C p) hv
    simp only [map_sub, map_mul, map_natCast, hw,
      theta_explicitThetaKernelElement C p, zero_mul, sub_zero] at htheta
    have hp : (p : Integers C) ≠ 0 := by
      intro hz
      exact (Fact.out : Valued.v (p : C) ≠ 0)
        (by simpa using congrArg Subtype.val hz)
    exact (mul_eq_zero.mp htheta.symm).resolve_left hp

end
end LeanNTBench.PAdicHodge.ValuedFontaine
