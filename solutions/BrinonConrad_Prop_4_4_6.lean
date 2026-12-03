/- @problem
id:          NT-0148
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.4.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Prop_4_4_6.lean
status:      in-review
targets:     prop_4_4_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/158
upstream:
reviewed_by:
defects:
-/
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

/- Reused from NT0133DeRhamNondegenerate.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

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

/- Reused from NT0133CompletedLocal.lean (NT-0133 proof, with attribution retained). -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 500000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

theorem deRhamReduction_surjective :
    Function.Surjective (deRhamReduction C p) := by
  intro y
  obtain ⟨x, hx⟩ := thetaQ_surjective C p y
  exact ⟨toDeRhamPlus C p x,
    (deRhamReduction_toDeRhamPlus C p x).trans hx⟩

theorem deRhamReduction_ker_maximal :
    (RingHom.ker (deRhamReduction C p)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (deRhamReduction_surjective C p)

/-- The residue of the actual completed ring is the untilt field. -/
def deRhamResidueEquiv :
    deRhamPlus C p ⧸ RingHom.ker (deRhamReduction C p) ≃+* C :=
  (deRhamReduction C p).quotientKerEquivOfSurjective
    (deRhamReduction_surjective C p)

private theorem ker_evalOne_eq_mapped_ideal
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom =
      I.map (algebraMap R (AdicCompletion I R)) := by
  have heval : (AdicCompletion.eval I R 1).ker =
      I • (⊤ : Submodule R (AdicCompletion I R)) := by
    simpa using (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := 1) hI).symm
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ↔
    x ∈ (I.map (algebraMap R (AdicCompletion I R))).restrictScalars R
  rw [← Ideal.smul_top_eq_map, ← heval, LinearMap.mem_ker, RingHom.mem_ker]
  have hfac : Function.Injective
      (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)) := by
    change Function.Injective
      (Ideal.quotientEquivAlgOfEq R (pow_one I) :
        R ⧸ I ^ 1 →ₐ[R] R ⧸ I)
    exact (Ideal.quotientEquivAlgOfEq R (pow_one I)).injective
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  change (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp))
      ((AdicCompletion.evalₐ I 1) x) = 0 ↔ (AdicCompletion.eval I R 1) x = 0
  simp only [AdicCompletion.evalₐ, AlgHom.comp_apply]
  rw [← map_zero (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)), hfac.eq_iff]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp))
      ((AdicCompletion.eval I R 1) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R 1) x = 0
  exact hquot.eq_iff

theorem deRhamReduction_ker_eq_span_explicit :
    RingHom.ker (deRhamReduction C p) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := ker_evalOne_eq_mapped_ideal I hI
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  ext x
  have hinj : Function.Injective (RingHom.kerLift (thetaQ C p)) :=
    RingHom.kerLift_injective _
  change (RingHom.kerLift (thetaQ C p))
    (AdicCompletion.evalOneₐ I x) = 0 ↔
      x ∈ Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)}
  rw [← map_zero (RingHom.kerLift (thetaQ C p)), hinj.eq_iff]
  exact Ideal.ext_iff.mp (hker.trans hmap) x

theorem deRhamPlus_isAdicComplete :
    IsAdicComplete (RingHom.ker (deRhamReduction C p)) (deRhamPlus C p) := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hcomplete : IsAdicComplete
      (I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p))) (deRhamPlus C p) :=
    (IsAdicComplete.map_algebraMap_iff I (deRhamPlus C p)).2
      (AdicCompletion.isAdicComplete (M :=
      AInfInvertP C p) hI)
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmap, ← deRhamReduction_ker_eq_span_explicit C p] at hcomplete
  exact hcomplete

instance (priority := 100) deRhamPlus_isLocalRing : IsLocalRing (deRhamPlus C p) := by
  exact @isLocalRing_of_isAdicComplete_maximal (deRhamPlus C p) _
    (RingHom.ker (deRhamReduction C p))
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p)

theorem deRhamPlus_isUnit_iff_reduction_ne_zero (x : deRhamPlus C p) :
    IsUnit x ↔ deRhamReduction C p x ≠ 0 := by
  simpa [RingHom.mem_ker] using
    (@isUnit_iff_notMem_of_isAdicComplete_maximal (deRhamPlus C p) _
      (RingHom.ker (deRhamReduction C p))
      (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) x)

private theorem unit_pow_decomposition_of_complete_principal
    {R : Type*} [CommRing R] (m : Ideal R) [m.IsMaximal]
    [IsAdicComplete m R] (t : R) (hm : m = Ideal.span {t})
    {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = t ^ n * u := by
  classical
  have hsome : ∃ n : ℕ, x ∉ m ^ (n + 1) := by
    by_contra h
    push Not at h
    apply hx
    apply IsHausdorff.haus (I := m) (M := R) inferInstance x
    intro n
    have hxmem : x ∈ m ^ n := by
      cases n with
      | zero => simp
      | succ k => simpa only [Nat.succ_eq_add_one] using h k
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hxmem
  let n := Nat.find hsome
  have hn : x ∉ m ^ (n + 1) := Nat.find_spec hsome
  have hmem : x ∈ m ^ n := by
    cases hncase : Nat.find hsome with
    | zero => simp [n, hncase]
    | succ k =>
      have hk : x ∈ m ^ (k + 1) :=
        not_not.mp (Nat.find_min hsome (by simpa only [hncase] using Nat.lt_succ_self k))
      simpa only [n, hncase, Nat.succ_eq_add_one] using hk
  rw [hm, Ideal.span_singleton_pow] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have huunit : IsUnit u := by
    apply (isUnit_iff_notMem_of_isAdicComplete_maximal m u).2
    intro hum
    apply hn
    rw [hm, Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hm ▸ hum)
    refine ⟨v, ?_⟩
    calc
      x = t ^ n * u := hu
      _ = t ^ n * (t * v) := by rw [hv]
      _ = t ^ (n + 1) * v := by rw [pow_succ, mul_assoc]
  exact ⟨n, u, huunit, hu⟩

theorem deRhamPlus_unit_pow_decomposition {x : deRhamPlus C p} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : deRhamPlus C p), IsUnit u ∧
      x = (toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n * u := by
  let m := RingHom.ker (deRhamReduction C p)
  exact @unit_pow_decomposition_of_complete_principal (deRhamPlus C p) _ m
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) _
    (deRhamReduction_ker_eq_span_explicit C p) x hx

instance (priority := 100) deRhamPlus_isDomain : IsDomain (deRhamPlus C p) := by
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have ht (n : ℕ) : t ^ n ≠ 0 := completedThetaGenerator_pow_ne_zero C p n
  have hzero : NoZeroDivisors (deRhamPlus C p) := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha
    obtain ⟨k, v, hv, hbv⟩ := deRhamPlus_unit_pow_decomposition C p hb
    have hpowunit : t ^ (n + k) * (u * v) = 0 := by
      simpa [t, hau, hbv, pow_add, mul_comm, mul_left_comm, mul_assoc] using hab
    obtain ⟨w, hw⟩ := (hu.mul hv).exists_right_inv
    have hpowzero : t ^ (n + k) = 0 := by
      calc
        t ^ (n + k) = t ^ (n + k) * 1 := (mul_one _).symm
        _ = t ^ (n + k) * ((u * v) * w) := by rw [hw]
        _ = 0 := by rw [← mul_assoc, hpowunit, zero_mul]
    exact (ht (n + k) hpowzero).elim
  have hnontrivial : Nontrivial (deRhamPlus C p) := by
    exact ⟨⟨0, 1, by simpa only [pow_zero] using (ht 0).symm⟩⟩
  letI : NoZeroDivisors (deRhamPlus C p) := hzero
  letI : Nontrivial (deRhamPlus C p) := hnontrivial
  exact NoZeroDivisors.to_isDomain (deRhamPlus C p)

theorem deRhamPlus_isDiscreteValuationRing :
    IsDiscreteValuationRing (deRhamPlus C p) := by
  letI : IsLocalRing (deRhamPlus C p) := deRhamPlus_isLocalRing C p
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have hmax : IsLocalRing.maximalIdeal (deRhamPlus C p) = Ideal.span {t} := by
    calc
      IsLocalRing.maximalIdeal (deRhamPlus C p) =
          RingHom.ker (deRhamReduction C p) :=
        (IsLocalRing.eq_maximalIdeal (deRhamReduction_ker_maximal C p)).symm
      _ = Ideal.span {t} := deRhamReduction_ker_eq_span_explicit C p
  have ht : Irreducible t :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t
      (completedThetaGenerator_ne_zero C p) hmax
  have hfactor : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization
      (deRhamPlus C p) := by
    refine ⟨t, ht, ?_⟩
    intro x hx
    obtain ⟨n, u, hu, hxu⟩ := deRhamPlus_unit_pow_decomposition C p hx
    exact ⟨n, hxu ▸ associated_mul_unit_right (t ^ n) u hu⟩
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfactor

theorem nativeCompletedThetaGenerator_mem :
    toDeRhamPlus C p (explicitThetaQKernelElement C p) ∈
      nativeInvertedSubmonoid C p := by
  apply Submonoid.subset_closure
  exact ⟨explicitThetaQKernelElement C p,
    explicitThetaQKernelElement_mem_generators C p, rfl⟩

private theorem ker_eval_eq_mapped_pow
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  have heval : (AdicCompletion.eval I R n).ker =
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := n) hI).symm
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalₐ I n).toRingHom ↔
    x ∈ ((I.map (algebraMap R (AdicCompletion I R))) ^ n).restrictScalars R
  rw [← Ideal.map_pow, ← Ideal.smul_top_eq_map, ← heval,
    LinearMap.mem_ker, RingHom.mem_ker]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp))
      ((AdicCompletion.eval I R n) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R n) x = 0
  exact hquot.eq_iff

theorem deRhamProjectiveFiltration_eq_adic (n : ℕ) :
    deRhamProjectiveFiltration C p n = deRhamAdicFiltration C p n := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := ker_eval_eq_mapped_pow I hI n
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      RingHom.ker (deRhamReduction C p) := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simpa only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span,
      Set.image_singleton] using (deRhamReduction_ker_eq_span_explicit C p).symm
  change RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
    (RingHom.ker (deRhamReduction C p)) ^ n
  rw [hker, ← hmap]

theorem deRhamProjectiveFiltration_eq_span_explicit_pow (n : ℕ) :
    deRhamProjectiveFiltration C p n =
      Ideal.span {(toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n} := by
  rw [deRhamProjectiveFiltration_eq_adic C p n]
  change (RingHom.ker (deRhamReduction C p)) ^ n = _
  rw [deRhamReduction_ker_eq_span_explicit C p, Ideal.span_singleton_pow]

end
end LeanNTBench.PAdicHodge.ValuedFontaine

namespace BrinonConrad_Prop_4_4_6.PAdicHodge.Section04
open scoped NNReal
open LeanNTBench.PAdicHodge.ValuedFontaine

/-- The actual de Rham completion is a complete DVR with its stated reduction and projections. -/
theorem prop_4_4_6
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)] :
    ∃ hdom : IsDomain (deRhamPlus C p),
      letI := hdom
      ∃ hlocal : IsLocalRing (deRhamPlus C p),
      letI := hlocal
      IsDiscreteValuationRing (deRhamPlus C p) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal (deRhamPlus C p)) (deRhamPlus C p) ∧
      (∀ j : ℕ, RingHom.ker (deRhamProjection C p j) =
        (IsLocalRing.maximalIdeal (deRhamPlus C p)) ^ j) ∧
      (∀ u : AInfInvertP C p, Ideal.span {u} = RingHom.ker (thetaQ C p) →
        Ideal.span {toDeRhamPlus C p u} = IsLocalRing.maximalIdeal (deRhamPlus C p)) ∧
      (∃ e : IsLocalRing.ResidueField (deRhamPlus C p) ≃+* C,
        ∀ b : deRhamPlus C p,
          e (IsLocalRing.residue (deRhamPlus C p) b) = deRhamReduction C p b) := by
  refine ⟨deRhamPlus_isDomain C p, ?_⟩
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  refine ⟨deRhamPlus_isLocalRing C p, ?_⟩
  letI : IsLocalRing (deRhamPlus C p) := deRhamPlus_isLocalRing C p
  have hmax : IsLocalRing.maximalIdeal (deRhamPlus C p) =
      RingHom.ker (deRhamReduction C p) :=
    (IsLocalRing.eq_maximalIdeal (deRhamReduction_ker_maximal C p)).symm
  refine ⟨deRhamPlus_isDiscreteValuationRing C p, ?_, ?_, ?_, ?_⟩
  · rw [hmax]
    exact deRhamPlus_isAdicComplete C p
  · intro j
    change deRhamProjectiveFiltration C p j = _
    rw [hmax, deRhamProjectiveFiltration_eq_adic]
    rfl
  · intro u hu
    let a : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p} := ⟨u, hu.symm⟩
    let b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p} :=
      ⟨explicitThetaQKernelElement C p, explicitThetaQKernelElement_mem_generators C p⟩
    have hassoc := nt0133CompletedGeneratorsAssociated C p a b
    have hspan : Ideal.span {toDeRhamPlus C p u} =
        Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} :=
      Ideal.span_singleton_eq_span_singleton.mpr hassoc
    rw [hmax, deRhamReduction_ker_eq_span_explicit]
    exact hspan
  · let f := deRhamReduction C p
    letI : IsLocalHom f := IsLocalHom.of_surjective f (deRhamReduction_surjective C p)
    let eHom : IsLocalRing.ResidueField (deRhamPlus C p) →+* C :=
      IsLocalRing.ResidueField.lift f
    have heSurj : Function.Surjective eHom := by
      intro y
      obtain ⟨x, hx⟩ := deRhamReduction_surjective C p y
      exact ⟨IsLocalRing.residue (deRhamPlus C p) x, by simpa [eHom, f] using hx⟩
    let e : IsLocalRing.ResidueField (deRhamPlus C p) ≃+* C :=
      RingEquiv.ofBijective eHom ⟨eHom.injective, heSurj⟩
    refine ⟨e, ?_⟩
    intro x
    rfl

end BrinonConrad_Prop_4_4_6.PAdicHodge.Section04

