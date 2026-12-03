import solutions.ProofSupport.NT0133ThetaKernelElement

/-! Valuation facts for the concrete `p^flat` used in the theta kernel. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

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
