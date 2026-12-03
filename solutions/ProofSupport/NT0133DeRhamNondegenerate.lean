import solutions.ProofSupport.NT0133ThetaPrincipal

/-! Nonvanishing of the actual theta generator in the de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

theorem explicitThetaQKernelElement_not_unit :
    ¬ IsUnit (explicitThetaQKernelElement C p) := by
  intro hu
  have hmap := hu.map (thetaQ C p)
  rw [thetaQ_explicitThetaQKernelElement C p] at hmap
  exact not_isUnit_zero hmap

theorem explicitThetaQKernelElement_pow_not_mem_next (n : ℕ) :
    (explicitThetaQKernelElement C p) ^ n ∉
      (RingHom.ker (thetaQ C p)) ^ (n + 1) := by
  intro hmem
  rw [thetaQ_ker_eq_span_explicit C p, Ideal.span_singleton_pow] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hx : explicitThetaQKernelElement C p ^ n ≠ 0 :=
    pow_ne_zero n (explicitThetaQKernelElement_ne_zero C p)
  have hunit : IsUnit (explicitThetaQKernelElement C p) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨u, ?_⟩
    have h := hu
    rw [pow_succ, mul_assoc] at h
    apply mul_left_cancel₀ hx
    calc
      explicitThetaQKernelElement C p ^ n *
          (explicitThetaQKernelElement C p * u) =
        explicitThetaQKernelElement C p ^ n := h.symm
      _ = explicitThetaQKernelElement C p ^ n * 1 := (mul_one _).symm
  exact explicitThetaQKernelElement_not_unit C p hunit

theorem completedThetaGenerator_pow_ne_zero (n : ℕ) :
    (toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n ≠ 0 := by
  intro hz
  have hproj := congrArg (deRhamProjection C p (n + 1)) hz
  have hmem : (explicitThetaQKernelElement C p) ^ n ∈
      (RingHom.ker (thetaQ C p)) ^ (n + 1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [deRhamProjection, toDeRhamPlus,
      AdicCompletion.evalₐ_of, map_pow] using hproj
  exact explicitThetaQKernelElement_pow_not_mem_next C p n hmem

theorem completedThetaGenerator_ne_zero :
    toDeRhamPlus C p (explicitThetaQKernelElement C p) ≠ 0 := by
  simpa only [pow_one] using completedThetaGenerator_pow_ne_zero C p 1

theorem nativeInvertedSubmonoid_no_zero :
    (0 : deRhamPlus C p) ∉ nativeInvertedSubmonoid C p := by
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have hpow (x : deRhamPlus C p) (hx : x ∈ nativeInvertedSubmonoid C p) :
      ∃ n : ℕ, Associated x (t ^ n) := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨1, ?_⟩
        simpa only [pow_one, t] using
          nt0133CompletedGeneratorsAssociated C p ⟨a, ha⟩
            ⟨explicitThetaQKernelElement C p,
              explicitThetaQKernelElement_mem_generators C p⟩
    | one => exact ⟨0, by simp [t]⟩
    | mul x y hx hy ihx ihy =>
        obtain ⟨n, hn⟩ := ihx
        obtain ⟨m, hm⟩ := ihy
        exact ⟨n + m, by simpa only [pow_add] using Associated.mul_mul hn hm⟩
  intro hz
  obtain ⟨n, hn⟩ := hpow 0 hz
  have hzero : t ^ n = 0 := (associated_zero_iff_eq_zero _).mp hn.symm
  exact (completedThetaGenerator_pow_ne_zero C p n) hzero

theorem deRhamGeneratorLocalization_nontrivial :
    Nontrivial (deRhamGeneratorLocalization C p) := by
  constructor
  refine ⟨0, 1, ?_⟩
  intro h
  have hmap :
      (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) 1 =
        (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) 0 := by
    simpa using h.symm
  obtain ⟨m, hm⟩ :=
    (IsLocalization.eq_iff_exists (nativeInvertedSubmonoid C p)
      (deRhamGeneratorLocalization C p)).mp hmap
  have hm0 : (m : deRhamPlus C p) = 0 := by simpa using hm
  exact nativeInvertedSubmonoid_no_zero C p (hm0 ▸ m.property)

end
end LeanNTBench.PAdicHodge.ValuedFontaine
