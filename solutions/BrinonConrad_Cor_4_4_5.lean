import Common.PAdicHodge.ValuedThetaSurjectivity
import Common.PAdicHodge.DeRhamFractionCandidate
import Common.PAdicHodge.GeneralPeriodObjects
import Mathlib

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/- Reused from NT0133PeriodDomain.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

instance nt0133TiltDomain : IsDomain (Tilt C p) := by
  exact @PreTilt.isDomain C _ (Valued.v : Valuation C ℝ≥0) (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers _) p _ _

instance nt0133AInfDomain : IsDomain (AInf C p) := inferInstance

instance nt0133AInfInvertPDomain : IsDomain (AInfInvertP C p) := by
  apply IsLocalization.isDomain_localization
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))

/-- Any two actual generators of the rational theta kernel differ by a unit. -/
theorem nt0133ThetaGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated a.val b.val := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  exact a.property.symm.trans b.property

/-- Their images in the theta-adic completion still differ by a unit. -/
theorem nt0133CompletedGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated (toDeRhamPlus C p a.val) (toDeRhamPlus C p b.val) := by
  obtain ⟨u, hu⟩ := nt0133ThetaGeneratorsAssociated C p a b
  exact ⟨u.map (toDeRhamPlus C p), by
    simpa only [Units.coe_map, map_mul] using congrArg (toDeRhamPlus C p) hu⟩

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- Reused from NT0133ThetaKernelElement.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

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

theorem explicitThetaQKernelElement_ne_zero : explicitThetaQKernelElement C p ≠ 0 := by
  have hj : Function.Injective (algebraMap (AInf C p) (AInfInvertP C p)) := by
    apply IsLocalization.injective (M := Submonoid.powers (p : AInf C p))
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))
  intro h
  apply explicitThetaKernelElement_ne_zero C p
  apply hj
  exact h.trans (map_zero _).symm

theorem explicitThetaQKernelElement_mem_ker :
    explicitThetaQKernelElement C p ∈ RingHom.ker (thetaQ C p) :=
  thetaQ_explicitThetaQKernelElement C p

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- Reused from NT0133TiltReductionKernel.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
local instance : Algebra (Integers C) C :=
  ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra

private def pRoot : Integers C := integerRootTower C p (p : Integers C) 1

private theorem pRoot_pow : pRoot C p ^ p = (p : Integers C) := by
  exact integerRootTower_compatible C p (p : Integers C) 0

private theorem pRoot_valuation_pow :
    Valued.v ((pRoot C p : Integers C) : C) ^ p = Valued.v (p : C) := by
  rw [← map_pow]
  exact congrArg (fun x : C => Valued.v x)
    (congrArg Subtype.val (pRoot_pow C p))

private theorem pRoot_valuation_gt_p :
    Valued.v (p : C) < Valued.v ((pRoot C p : Integers C) : C) := by
  have hpos : 0 < Valued.v ((pRoot C p : Integers C) : C) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have := pRoot_valuation_pow C p
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero] at this
    exact (Fact.out : Valued.v (p : C) ≠ 0) this.symm
  have hlt : Valued.v ((pRoot C p : Integers C) : C) < 1 := by
    apply lt_of_pow_lt_pow_left₀ p zero_le_one
    simpa [pRoot_valuation_pow C p] using
      (Fact.out : Valued.v (p : C) < 1)
  rw [← pRoot_valuation_pow C p]
  exact pow_lt_self_of_lt_one₀ hpos hlt (Fact.out : p.Prime).one_lt

theorem pFlat_coeff_one_ne_zero :
    PreTilt.coeff 1 (tiltPreimage C p (p : Integers C)) ≠ 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (pRoot C p) : ModP (Integers C) p) ≠ 0
  exact (ModP.v_p_lt_val
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mp
      (pRoot_valuation_gt_p C p)

theorem pFlat_valuation :
    Valued.v (tiltPreimage C p (p : Integers C) : Tilt C p) =
      Valued.v (p : C) := by
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p
    (tiltPreimage C p (p : Integers C)) = _
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p)
    (tiltPreimage C p (p : Integers C)) 1 (pFlat_coeff_one_ne_zero C p)
  rw [hval]
  change ModP.preVal C (Valued.v : Valuation C ℝ≥0) (Integers C) p
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (pRoot C p)) ^ p ^ 1 = _
  have hcoeff := pFlat_coeff_one_ne_zero C p
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (pRoot C p) : ModP (Integers C) p) ≠ 0 at hcoeff
  have hpre := @ModP.preVal_mk C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p (pRoot C p) hcoeff
  rw [hpre]
  simpa only [pow_one] using pRoot_valuation_pow C p

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
/-- Vanishing in `O_C/p` imposes the precise valuation bound needed for
divisibility by `p^flat` in the tilt. -/
theorem coeff_zero_val_le_p (x : Tilt C p)
    (hx : PreTilt.coeff 0 x = 0) :
    Valued.v x ≤ Valued.v (p : C) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Perfection.ext h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x n hn
  have hane : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) a :
      ModP (Integers C) p) ≠ 0 := ha ▸ hn
  have hpre := @ModP.preVal_mk C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p a hane
  have hvx : Valued.v x = Valued.v (a : C) ^ p ^ n := by
    change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x = _
    rw [hval, ← ha, hpre]
    rfl
  have hpow : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (a ^ p ^ n) :
      ModP (Integers C) p) = 0 := by
    rw [map_pow, ha]
    simpa only [PreTilt.coeff_def] using
      (Perfection.coeffMonoidHom_pow_p_pow_self x n).trans hx
  by_contra hle
  have hgt : Valued.v (p : C) < Valued.v x := lt_of_not_ge hle
  have hpowne : (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (a ^ p ^ n) : ModP (Integers C) p) ≠ 0 :=
    (ModP.v_p_lt_val
      (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mp
      (by
        change Valued.v (p : C) < Valued.v ((a : C) ^ p ^ n)
        rwa [map_pow, ← hvx])
  exact hpowne hpow

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem coeff_ne_zero_p_lt_val (x : Tilt C p)
    (hx : PreTilt.coeff 0 x ≠ 0) :
    Valued.v (p : C) < Valued.v x := by
  letI : Fact (¬ IsUnit (p : Integers C)) := prime_not_unit C p
  letI : Algebra (Integers C) C :=
    ((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra
  have hval := @PreTilt.valAux_eq C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x 0 hx
  have hgt := (ModP.v_p_lt_preVal
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))).mpr hx
  change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x > _
  rw [hval, pow_zero, pow_one]
  exact hgt

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem coeff_zero_iff_val_le_p (x : Tilt C p) :
    PreTilt.coeff 0 x = 0 ↔ Valued.v x ≤ Valued.v (p : C) := by
  refine ⟨coeff_zero_val_le_p C p x, fun hval => ?_⟩
  by_contra hcoeff
  exact (not_lt_of_ge hval) (coeff_ne_zero_p_lt_val C p x hcoeff)

theorem pFlat_coeff_zero :
    PreTilt.coeff 0 (tiltPreimage C p (p : Integers C)) = 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
    (p : Integers C) : ModP (Integers C) p) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem pFlat_span_le_reduction_ker :
    Ideal.span {tiltPreimage C p (p : Integers C)} ≤
      RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact pFlat_coeff_zero C p

theorem tiltReduction_surjective :
    Function.Surjective (PreTilt.coeff (O := Integers C) (p := p) 0) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨tiltPreimage C p a, rfl⟩

omit [CompleteSpace C] [IsAlgClosed C] [Fact (Valued.v (p : C) ≠ 0)] in
theorem tiltReduction_mem_ker_iff (x : Tilt C p) :
    x ∈ RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) ↔
      Valued.v x ≤ Valued.v (p : C) :=
  coeff_zero_iff_val_le_p C p x

omit [IsAlgClosed C] in
/-- The valuation of a tilt element equals the valuation of its untilt.
This supplies exact compatible lifts for division in the tilt. -/
theorem tilt_value_eq_sharp (x : Tilt C p) :
    Valued.v x = Valued.v ((sharp C p x : Integers C) : C) := by
  by_cases hx : x = 0
  · subst x
    change Valued.v (0 : Tilt C p) = Valued.v
      ((Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)}) 0 : Integers C) : C)
    simp
  · obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
      by_contra! hall
      exact hx (Perfection.ext hall)
    let y := ((frobeniusEquiv (Tilt C p) p).symm^[n]) x
    have hy : Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (sharp C p y) =
        PreTilt.coeff n x := by
      simp [sharp, y]
    have hv : Valuation.Integers (Valued.v : Valuation C ℝ≥0) (Integers C) :=
      Valuation.integer.integers _
    change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x = _
    rw [PreTilt.valAux_eq hv hn, ← hy, ModP.preVal_mk hv (hy.symm ▸ hn), ← map_pow]
    have hpow : sharp C p y ^ p ^ n = sharp C p x :=
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n
    rw [← map_pow, hpow]
    rfl

private def exactRoot (x : Tilt C p) (n : ℕ) : Integers C :=
  sharp C p (((frobeniusEquiv (Tilt C p) p).symm^[n]) x)

omit [IsAlgClosed C] in
private theorem exactRoot_pow (x : Tilt C p) (n : ℕ) :
    exactRoot C p x n ^ p ^ n = sharp C p x :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

omit [IsAlgClosed C] in
private theorem exactRoot_compatible (x : Tilt C p) (n : ℕ) :
    exactRoot C p x (n + 1) ^ p = exactRoot C p x n := by
  unfold exactRoot
  rw [Function.iterate_succ_apply']
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv (Tilt C p) p).apply_symm_apply _

omit [IsAlgClosed C] in
private theorem exactRoot_coeff (x : Tilt C p) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (exactRoot C p x n) =
      PreTilt.coeff n x := by
  simp [exactRoot, sharp]

omit [IsAlgClosed C] in
private theorem exactRoot_nonzero {x : Tilt C p} (hx : x ≠ 0) (n : ℕ) :
    exactRoot C p x n ≠ 0 := by
  intro hz
  have hpow := exactRoot_pow C p x n
  rw [hz, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hpow
  have hval := tilt_value_eq_sharp C p x
  rw [hpow.symm] at hval
  simp only [Subring.coe_zero, map_zero] at hval
  exact hx ((@PreTilt.map_eq_zero C _ (Valued.v : Valuation C ℝ≥0)
    (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
    p _ (prime_not_unit C p) x).mp hval)

omit [IsAlgClosed C] in
private theorem exactRoot_dvd_of_val_le {x t : Tilt C p}
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    exactRoot C p t n ∣ exactRoot C p x n := by
  have hpow : Valued.v ((exactRoot C p x n : Integers C) : C) ^ p ^ n ≤
      Valued.v ((exactRoot C p t n : Integers C) : C) ^ p ^ n := by
    rw [← map_pow, ← map_pow]
    change Valued.v (((exactRoot C p x n ^ p ^ n : Integers C) : C)) ≤
      Valued.v (((exactRoot C p t n ^ p ^ n : Integers C) : C))
    rw [exactRoot_pow, exactRoot_pow]
    simpa only [← tilt_value_eq_sharp C p] using hval
  have hroot := le_of_pow_le_pow_left₀
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero) (zero_le _) hpow
  exact (Valuation.integer.integers
    (Valued.v : Valuation C ℝ≥0)).le_iff_dvd.mp hroot

private def rootQuotient (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) : Integers C :=
  (exactRoot_dvd_of_val_le C p hval n).choose

omit [IsAlgClosed C] in
private theorem rootQuotient_spec (x t : Tilt C p)
    (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    exactRoot C p x n = exactRoot C p t n * rootQuotient C p x t hval n :=
  (exactRoot_dvd_of_val_le C p hval n).choose_spec

omit [IsAlgClosed C] in
private theorem rootQuotient_compatible (x t : Tilt C p)
    (ht : t ≠ 0) (hval : Valued.v x ≤ Valued.v t) (n : ℕ) :
    rootQuotient C p x t hval (n + 1) ^ p =
      rootQuotient C p x t hval n := by
  have hnext := congrArg (fun z : Integers C => z ^ p)
    (rootQuotient_spec C p x t hval (n + 1))
  change exactRoot C p x (n + 1) ^ p =
    (exactRoot C p t (n + 1) * rootQuotient C p x t hval (n + 1)) ^ p at hnext
  rw [mul_pow, exactRoot_compatible C p x n,
    exactRoot_compatible C p t n, rootQuotient_spec C p x t hval n] at hnext
  exact mul_left_cancel₀ (exactRoot_nonzero C p ht n) hnext.symm

omit [IsAlgClosed C] in
/-- The actual integral tilt is a valuation ring: a valuation inequality gives
a quotient constructed from exact compatible untilt root towers. -/
theorem tilt_dvd_of_val_le {x t : Tilt C p} (ht : t ≠ 0)
    (hval : Valued.v x ≤ Valued.v t) : t ∣ x := by
  let y : Tilt C p :=
    ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers C)})
      (rootQuotient C p x t hval n), by
      intro n
      rw [← map_pow, rootQuotient_compatible C p x t ht hval n]⟩
  refine ⟨y, ?_⟩
  apply Perfection.ext
  intro n
  change PreTilt.coeff n x = PreTilt.coeff n t * PreTilt.coeff n y
  rw [← exactRoot_coeff C p x n, ← exactRoot_coeff C p t n]
  change (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
    (exactRoot C p x n) =
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (exactRoot C p t n) *
    (Ideal.Quotient.mk (Ideal.span {(p : Integers C)}))
      (rootQuotient C p x t hval n)
  rw [← map_mul, ← rootQuotient_spec C p x t hval n]

theorem pFlat_ne_zero : tiltPreimage C p (p : Integers C) ≠ 0 := by
  intro hz
  have hcoeff := pFlat_coeff_one_ne_zero C p
  rw [hz, map_zero] at hcoeff
  exact hcoeff rfl

/-- The actual reduction kernel in the integral tilt is generated by the
compatible `p`-root tower. -/
theorem tiltReduction_ker_eq_span_pFlat :
    RingHom.ker (PreTilt.coeff (O := Integers C) (p := p) 0) =
      Ideal.span {tiltPreimage C p (p : Integers C)} := by
  apply le_antisymm
  · intro x hx
    have hval : Valued.v x ≤
        Valued.v (tiltPreimage C p (p : Integers C) : Tilt C p) := by
      rw [pFlat_valuation C p]
      exact (tiltReduction_mem_ker_iff C p x).mp hx
    exact Ideal.mem_span_singleton.mpr
      (tilt_dvd_of_val_le C p (pFlat_ne_zero C p) hval)
  · exact pFlat_span_le_reduction_ker C p

end
end LeanNTBench.PAdicHodge.ValuedFontaine

/- Reused from NT0133ThetaKernelLifting.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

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

/- Reused from NT0133ThetaPrincipal.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 500000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

private abbrev pIdeal : Ideal (AInf C p) := Ideal.span {(p : AInf C p)}
private abbrev thetaKernel : Ideal (AInf C p) := RingHom.ker (theta C p)

private def thetaKernelMul : AInf C p →ₗ[AInf C p] thetaKernel C p :=
  { toFun := fun u => ⟨explicitThetaKernelElement C p * u, by
      change theta C p (explicitThetaKernelElement C p * u) = 0
      simp [theta_explicitThetaKernelElement]
    ⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [mul_add]
    map_smul' := by
      intro a x
      apply Subtype.ext
      simp [mul_assoc, mul_comm] }

private instance thetaKernel_hausdorff :
    IsHausdorff (pIdeal C p) (thetaKernel C p) := by
  constructor
  intro x hx
  apply Subtype.ext
  haveI : IsHausdorff (pIdeal C p) (AInf C p) := inferInstance
  apply (IsHausdorff.haus (I := pIdeal C p)
    (inferInstance : IsHausdorff (pIdeal C p) (AInf C p)) (x : AInf C p))
  intro n
  have hmem : (x : AInf C p) ∈
      (pIdeal C p) ^ n • (⊤ : Submodule (AInf C p) (AInf C p)) := by
    have hxmem : x ∈ (pIdeal C p) ^ n •
        (⊤ : Submodule (AInf C p) (thetaKernel C p)) := by
      simpa only [SModEq.sub_mem, sub_zero] using hx n
    have hsub := (Submodule.mem_smul_top_iff
      (I := (pIdeal C p) ^ n)
      ((thetaKernel C p) : Submodule (AInf C p) (AInf C p)) x).mp hxmem
    exact (Submodule.smul_mono le_rfl le_top) hsub
  simpa only [SModEq.sub_mem, sub_zero] using hmem

private theorem thetaKernelMul_surjective_mod_p :
    Function.Surjective
      ((Submodule.mkQ ((pIdeal C p) •
        (⊤ : Submodule (AInf C p) (thetaKernel C p)))).comp
          (thetaKernelMul C p)) := by
  intro w
  obtain ⟨z, rfl⟩ :=
    (Submodule.Quotient.mk_surjective
      ((pIdeal C p) • (⊤ : Submodule (AInf C p) (thetaKernel C p)))) w
  obtain ⟨u, v, huv, hv⟩ := thetaKernel_oneStep C p z.val z.property
  refine ⟨u, ?_⟩
  apply (Submodule.Quotient.eq
    ((pIdeal C p) • (⊤ : Submodule (AInf C p) (thetaKernel C p)))).mpr
  rw [← neg_sub z (thetaKernelMul C p u)]
  apply Submodule.neg_mem
  change z - thetaKernelMul C p u ∈
    (pIdeal C p) • (⊤ : Submodule (AInf C p) (thetaKernel C p))
  apply (Submodule.mem_smul_top_iff
    (I := pIdeal C p)
    ((thetaKernel C p) : Submodule (AInf C p) (AInf C p)) _).mpr
  have hvker : v ∈ thetaKernel C p := hv
  have hp : (p : AInf C p) ∈ pIdeal C p := Ideal.mem_span_singleton_self _
  have hpv : (p : AInf C p) * v ∈
      (pIdeal C p) • ((thetaKernel C p) : Submodule (AInf C p) (AInf C p)) := by
    exact Submodule.smul_mem_smul hp hvker
  convert hpv using 1
  change (z : AInf C p) - explicitThetaKernelElement C p * u = (p : AInf C p) * v
  rw [huv]
  ring

theorem theta_ker_eq_span_explicit :
    RingHom.ker (theta C p) = Ideal.span {explicitThetaKernelElement C p} := by
  have hsurj : Function.Surjective (thetaKernelMul C p) :=
    surjective_of_mkQ_comp_surjective
      (I := pIdeal C p) (thetaKernelMul_surjective_mod_p C p)
  apply le_antisymm
  · intro w hw
    obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
    exact Ideal.mem_span_singleton.mpr ⟨u, (congrArg Subtype.val hu).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact theta_explicitThetaKernelElement C p

/-- After inverting `p`, the actual rational theta kernel is generated by
the image of the same explicit element. -/
theorem thetaQ_ker_eq_span_explicit :
    RingHom.ker (thetaQ C p) =
      Ideal.span {explicitThetaQKernelElement C p} := by
  let j := algebraMap (AInf C p) (AInfInvertP C p)
  have hj (w : AInf C p) : thetaQ C p (j w) = (theta C p w : C) := by
    change thetaQ C p (algebraMap (AInf C p) (AInfInvertP C p) w) = _
    unfold thetaQ
    rw [IsLocalization.Away.lift_eq]
    rfl
  apply le_antisymm
  · intro z hz
    let s := IsLocalization.Away.sec (p : AInf C p) z
    have hs : z * j ((p : AInf C p) ^ s.2) = j s.1 :=
      IsLocalization.Away.sec_spec (p : AInf C p) z
    have htheta := congrArg (thetaQ C p) hs
    rw [map_mul, hj, hj, hz, zero_mul] at htheta
    have hw : theta C p s.1 = 0 := by
      apply Subtype.ext
      simpa using htheta.symm
    have hker : s.1 ∈ Ideal.span {explicitThetaKernelElement C p} := by
      rw [← theta_ker_eq_span_explicit C p]
      exact hw
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hker
    have hunit : IsUnit (j ((p : AInf C p) ^ s.2)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (p : AInf C p)).pow s.2
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    apply Ideal.mem_span_singleton.mpr
    refine ⟨j u * v, ?_⟩
    have hzu : z * j ((p : AInf C p) ^ s.2) =
        explicitThetaQKernelElement C p * j u := by
      rw [hs, hu, map_mul]
      rfl
    calc
      z = z * (j ((p : AInf C p) ^ s.2) * v) := by rw [hv, mul_one]
      _ = (z * j ((p : AInf C p) ^ s.2)) * v := by ring
      _ = explicitThetaQKernelElement C p * (j u * v) := by rw [hzu]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact explicitThetaQKernelElement_mem_ker C p

theorem explicitThetaQKernelElement_mem_generators :
    explicitThetaQKernelElement C p ∈ thetaKernelGenerators C p :=
  thetaQ_ker_eq_span_explicit C p

theorem thetaKernelGenerators_nonempty :
    (thetaKernelGenerators C p).Nonempty :=
  ⟨explicitThetaQKernelElement C p,
    explicitThetaQKernelElement_mem_generators C p⟩

end
end LeanNTBench.PAdicHodge.ValuedFontaine
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

private instance : IsDomain (AInf C p) := inferInstance
private instance : IsDomain (AInfInvertP C p) := by
  apply IsLocalization.isDomain_localization
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))

private theorem explicitThetaKernelElement_prime :
    Prime (explicitThetaKernelElement C p) := by
  rw [← Ideal.span_singleton_prime (explicitThetaKernelElement_ne_zero C p),
    ← theta_ker_eq_span_explicit C p]
  exact RingHom.ker_isPrime (theta C p)

private theorem explicitThetaKernelElement_not_dvd_p :
    ¬ explicitThetaKernelElement C p ∣ (p : AInf C p) := by
  intro hdvd
  have hmem : (p : AInf C p) ∈ RingHom.ker (theta C p) := by
    rw [theta_ker_eq_span_explicit C p, Ideal.mem_span_singleton]
    exact hdvd
  rw [RingHom.mem_ker] at hmem
  have hp : (p : Integers C) = 0 := by simpa using hmem
  exact (Fact.out : Valued.v (p : C) ≠ 0) (by simpa using congrArg Subtype.val hp)

theorem thetaQ_pow_comap (j : ℕ) :
    ((RingHom.ker (thetaQ C p) ^ j).comap
      (algebraMap (AInf C p) (AInfInvertP C p))) =
      (RingHom.ker (theta C p)) ^ j := by
  let ξ := explicitThetaKernelElement C p
  let ξQ := explicitThetaQKernelElement C p
  rw [thetaQ_ker_eq_span_explicit C p, theta_ker_eq_span_explicit C p,
    Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hx
    change ξQ ^ j ∣ algebraMap (AInf C p) (AInfInvertP C p) x at hx
    obtain ⟨z, hz⟩ := hx
    let s := IsLocalization.Away.sec (p : AInf C p) z
    have hs : z * algebraMap (AInf C p) (AInfInvertP C p) ((p : AInf C p) ^ s.2) =
        algebraMap (AInf C p) (AInfInvertP C p) s.1 :=
      IsLocalization.Away.sec_spec (p : AInf C p) z
    have heq : algebraMap (AInf C p) (AInfInvertP C p)
        (ξ ^ j * s.1) = algebraMap (AInf C p) (AInfInvertP C p)
        (x * (p : AInf C p) ^ s.2) := by
      simp only [map_mul, map_pow]
      change ξQ ^ j * algebraMap _ _ s.1 =
        algebraMap _ _ x * (algebraMap _ _ (p : AInf C p)) ^ s.2
      calc
        ξQ ^ j * algebraMap _ _ s.1 =
            ξQ ^ j * (z * algebraMap _ _ ((p : AInf C p) ^ s.2)) := by rw [hs]
        _ = (ξQ ^ j * z) * algebraMap _ _ ((p : AInf C p) ^ s.2) := by ring
        _ = algebraMap _ _ x * algebraMap _ _ ((p : AInf C p) ^ s.2) := by rw [← hz]
        _ = algebraMap _ _ x * (algebraMap _ _ (p : AInf C p)) ^ s.2 := by rw [map_pow]
    have hinj : Function.Injective (algebraMap (AInf C p) (AInfInvertP C p)) := by
      apply IsLocalization.injective (M := Submonoid.powers (p : AInf C p))
      intro y hy
      obtain ⟨n, rfl⟩ := hy
      exact mem_nonZeroDivisors_of_ne_zero
        (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))
    have hdvd : ξ ^ j ∣ x * (p : AInf C p) ^ s.2 :=
      ⟨s.1, (hinj heq).symm⟩
    have hnot : ¬ ξ ∣ (p : AInf C p) ^ s.2 := by
      intro h
      exact explicitThetaKernelElement_not_dvd_p C p
        ((explicitThetaKernelElement_prime C p).dvd_of_dvd_pow h)
    rw [Ideal.mem_span_singleton]
    exact (explicitThetaKernelElement_prime C p).pow_dvd_of_dvd_mul_right j hnot hdvd
  · intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    rw [Ideal.mem_span_singleton] at hx
    change ξQ ^ j ∣ algebraMap (AInf C p) (AInfInvertP C p) x
    simpa only [ξQ, explicitThetaQKernelElement, map_pow] using
      map_dvd (algebraMap (AInf C p) (AInfInvertP C p)) hx


private theorem tilt_value_le_one (x : Tilt C p) : Valued.v x ≤ 1 := by
  rw [tilt_value_eq_sharp C p x]
  exact (sharp C p x).property

private theorem constantCoeff_explicitThetaKernelElement :
    WittVector.constantCoeff (p := p) (R := Tilt C p)
      (explicitThetaKernelElement C p) = tiltPreimage C p (p : Integers C) := by
  simp [explicitThetaKernelElement, map_sub, map_natCast,
    WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero]

private theorem p_dvd_of_mem_all_theta_powers (x : AInf C p)
    (hx : ∀ j : ℕ, x ∈ RingHom.ker (theta C p) ^ (j + 1)) :
    (p : AInf C p) ∣ x := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  let a := WittVector.constantCoeff (p := p) (R := Tilt C p) x
  by_contra ha
  have hva_pos : 0 < Valued.v a := pos_iff_ne_zero.2 (by
    intro hv
    have : a = 0 := by
      apply (@PreTilt.map_eq_zero C _ (Valued.v : Valuation C ℝ≥0)
        (Integers C) _
        (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
        (Valuation.integer.integers (Valued.v : Valuation C ℝ≥0))
        p _ (prime_not_unit C p) a).mp
      exact hv
    exact ha this)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hva_pos
    (show Valued.v (p : C) < 1 from Fact.out)
  have hmem := hx n
  rw [theta_ker_eq_span_explicit C p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hcoeff := congrArg (WittVector.constantCoeff (p := p) (R := Tilt C p)) hb
  have hva_le : Valued.v a ≤ Valued.v (p : C) ^ (n + 1) := by
    change Valued.v (WittVector.constantCoeff (p := p) (R := Tilt C p) x) ≤ _
    rw [hcoeff, map_mul, map_pow, constantCoeff_explicitThetaKernelElement C p,
      map_mul, map_pow, pFlat_valuation C p]
    simpa using mul_le_mul_left' (tilt_value_le_one C p
      (WittVector.constantCoeff (p := p) (R := Tilt C p) b))
      (Valued.v (p : C) ^ (n + 1))
  have hpow_le : Valued.v (p : C) ^ (n + 1) ≤ Valued.v (p : C) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (zero_le _) (le_of_lt (Fact.out : Valued.v (p : C) < 1))
  exact (not_lt_of_ge (hva_le.trans hpow_le)) hn

private theorem integral_theta_powers_iInf :
    (⨅ j : ℕ, (RingHom.ker (theta C p)) ^ (j + 1)) = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hxall : ∀ j : ℕ, x ∈ RingHom.ker (theta C p) ^ (j + 1) :=
      Ideal.mem_iInf.mp hx
    have hdiv : ∀ n : ℕ, ∃ y : AInf C p,
        x = (p : AInf C p) ^ n * y ∧
        ∀ j : ℕ, y ∈ RingHom.ker (theta C p) ^ (j + 1) := by
      intro n
      induction n with
      | zero => exact ⟨x, by simp, hxall⟩
      | succ n ih =>
          obtain ⟨y, hxy, hy⟩ := ih
          obtain ⟨z, hz⟩ := p_dvd_of_mem_all_theta_powers C p y hy
          refine ⟨z, ?_, ?_⟩
          · rw [hxy, hz, pow_succ]
            ring
          · intro j
            rw [theta_ker_eq_span_explicit C p, Ideal.span_singleton_pow,
              Ideal.mem_span_singleton]
            have hyj := hy j
            rw [theta_ker_eq_span_explicit C p, Ideal.span_singleton_pow,
              Ideal.mem_span_singleton] at hyj
            have hdvd : explicitThetaKernelElement C p ^ (j + 1) ∣
                (p : AInf C p) * z := by simpa [hz] using hyj
            have hnot : ¬ explicitThetaKernelElement C p ∣ (p : AInf C p) :=
              explicitThetaKernelElement_not_dvd_p C p
            exact (explicitThetaKernelElement_prime C p).pow_dvd_of_dvd_mul_left
              (j + 1) hnot hdvd
    have hpall : ∀ n : ℕ, x ∈ (Ideal.span {(p : AInf C p)}) ^ n := by
      intro n
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      obtain ⟨y, hxy, _⟩ := hdiv n
      exact ⟨y, hxy⟩
    haveI : IsHausdorff (Ideal.span {(p : AInf C p)}) (AInf C p) := inferInstance
    have hxzero := IsHausdorff.haus
      (I := Ideal.span {(p : AInf C p)})
      (M := AInf C p) inferInstance x
    rw [show x = 0 by
      apply hxzero
      intro n
      simpa only [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top] using hpall n]
    exact Submodule.zero_mem _
  · exact bot_le

private theorem rational_theta_powers_iInf :
    (⨅ j : ℕ, (RingHom.ker (thetaQ C p)) ^ (j + 1)) = ⊥ := by
  apply le_antisymm
  · intro z hz
    let s := IsLocalization.Away.sec (p : AInf C p) z
    have hs : z * algebraMap (AInf C p) (AInfInvertP C p) ((p : AInf C p) ^ s.2) =
        algebraMap (AInf C p) (AInfInvertP C p) s.1 :=
      IsLocalization.Away.sec_spec (p : AInf C p) z
    have hsall : ∀ j : ℕ, s.1 ∈ RingHom.ker (theta C p) ^ (j + 1) := by
      intro j
      rw [← thetaQ_pow_comap C p (j + 1), Ideal.mem_comap]
      rw [← hs]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_iInf.mp hz j)
    have hs0 : s.1 = 0 := by
      have : s.1 ∈ (⨅ j : ℕ, RingHom.ker (theta C p) ^ (j + 1)) :=
        Ideal.mem_iInf.mpr hsall
      rw [integral_theta_powers_iInf C p] at this
      exact this
    rw [hs0, map_zero] at hs
    have hu : IsUnit (algebraMap (AInf C p) (AInfInvertP C p)
        ((p : AInf C p) ^ s.2)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (p : AInf C p)).pow s.2
    exact (mul_eq_zero.mp hs).resolve_right hu.ne_zero
  · exact bot_le

end
end LeanNTBench.PAdicHodge.ValuedFontaine

namespace BrinonConrad_Cor_4_4_5.PAdicHodge.Section04
open scoped NNReal
open LeanNTBench.PAdicHodge.ValuedFontaine

/-- Brinon--Conrad Corollary 4.4.5: powers of the actual rational theta kernel
contract to the corresponding powers of the actual integral theta kernel;
both intersections of positive kernel powers vanish.

R, W(R), theta, W(R)[1/p] and thetaQ are constructed from the valuation integers
of C. No principal-kernel generator, separation, perfectness of an arbitrary R,
or arbitrary theta map is supplied as a hypothesis. The source's C_K is explicitly
generalized as in NT-0114 to a complete algebraically closed real-valued field C
with 0 < v(p) < 1. -/
theorem cor_4_4_5
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)] :
    (∀ j : ℕ, 1 ≤ j →
      ((RingHom.ker (thetaQ C p) ^ j).comap
        (algebraMap (AInf C p) (AInfInvertP C p))) = (RingHom.ker (theta C p)) ^ j) ∧
    (⨅ j : ℕ, (RingHom.ker (theta C p)) ^ (j + 1)) = ⊥ ∧
    (⨅ j : ℕ, (RingHom.ker (thetaQ C p)) ^ (j + 1)) = ⊥ := by
  exact ⟨fun j _ => thetaQ_pow_comap C p j,
    integral_theta_powers_iInf C p, rational_theta_powers_iInf C p⟩

end BrinonConrad_Cor_4_4_5.PAdicHodge.Section04
