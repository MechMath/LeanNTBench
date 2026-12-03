import Mathlib

open Filter Asymptotics MeasureTheory
open scoped ArithmeticFunction BigOperators FourierTransform RealInnerProductSpace Complex

namespace Apostol_Ch13_Ex6

noncomputable section

private def expTail (x : ℝ) : ℂ :=
  Set.indicator (Set.Ioi 0) (fun x : ℝ => Complex.exp ((-2 : ℂ) * x)) x

private def expTailMoment (x : ℝ) : ℂ := (x : ℂ) * expTail x

private lemma expTail_integrable : Integrable expTail := by
  apply (integrableOn_exp_mul_complex_Ioi (a := -2) (by norm_num) 0).integrable_indicator
  exact measurableSet_Ioi

private lemma expTail_fourier (ξ : ℝ) :
    𝓕 expTail ξ = 1 / (2 + 2 * Real.pi * Complex.I * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) *
    expTail x) = _
  have hfun : (fun x : ℝ =>
      Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) * expTail x) =
      Set.indicator (Set.Ioi 0) (fun x : ℝ =>
        Complex.exp ((-2 - 2 * Real.pi * Complex.I * ξ) * x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioi 0
    · simp [expTail, hx, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [expTail, hx]
  rw [hfun, integral_indicator measurableSet_Ioi]
  rw [integral_exp_mul_complex_Ioi (by norm_num : (-2 - 2 * Real.pi * Complex.I * ξ).re < 0) 0]
  norm_num
  field_simp
  let z : ℂ := (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  rw [show -1 - (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
      -(1 + (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) by ring]
  rw [div_neg, neg_neg]

private lemma expTailMoment_integrable : Integrable expTailMoment := by
  have hgamma : IntegrableOn
      (fun x : ℝ => (-x).exp * (x : ℂ) ^ ((2 : ℂ) - 1)) (Set.Ioi 0) := by
    simpa using Complex.GammaIntegral_convergent (s := (2 : ℂ)) (by norm_num)
  have hgamma' : IntegrableOn
      (fun x : ℝ => (-x).exp * (x : ℂ) ^ ((2 : ℂ) - 1)) (Set.Ioi (2 * 0)) := by
    simpa using hgamma
  have hscale : IntegrableOn
      (fun x : ℝ => (-(2 * x)).exp * (2 * x : ℂ) ^ ((2 : ℂ) - 1)) (Set.Ioi 0) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => (-x).exp * (x : ℂ) ^ ((2 : ℂ) - 1)) 0 (a := 2) (by norm_num)).2 hgamma'
  have hscale' : IntegrableOn
      (fun x : ℝ => (1 / 2 : ℂ) * ((-(2 * x)).exp * (2 * x : ℂ) ^ ((2 : ℂ) - 1)))
      (Set.Ioi 0) := by
    change Integrable _ (volume.restrict (Set.Ioi 0))
    exact hscale.integrable.const_mul _
  have hq : IntegrableOn
      (fun x : ℝ => (x : ℂ) * Complex.exp ((-2 : ℂ) * x)) (Set.Ioi 0) := by
    refine hscale'.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Set.mem_Ioi] at hx
    norm_num
    ring
  have hq' : Integrable (Set.indicator (Set.Ioi 0)
      (fun x : ℝ => (x : ℂ) * Complex.exp ((-2 : ℂ) * x))) :=
    hq.integrable_indicator measurableSet_Ioi
  exact hq'.congr (ae_of_all _ fun x => by
    by_cases hx : x ∈ Set.Ioi 0
    · simp [expTailMoment, expTail, hx]
    · simp [expTailMoment, expTail, hx])

private lemma expTail_fourier_deriv :
    Integrable (fun x : ℝ => ‖x‖ * ‖expTail x‖) := by
  have hq : Integrable expTailMoment := expTailMoment_integrable
  convert hq.norm using 1 with x
  simp [expTailMoment]

private lemma expTail_scalarMoment_integrable :
    Integrable (fun x : ℝ => x • expTail x) := by
  convert expTailMoment_integrable using 1 with x

private lemma expTailMoment_fourier (ξ : ℝ) :
    𝓕 expTailMoment ξ = 1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2 := by
  have hden : (2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
  have hid : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) ξ :=
    (hasDerivAt_id ξ).ofReal_comp
  have hlin : HasDerivAt (fun w : ℝ => (2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * w)
      (2 * (Real.pi : ℂ) * Complex.I) ξ := by
    convert (hid.const_mul (2 * (Real.pi : ℂ) * Complex.I)).const_add 2 using 1
    <;> simp
  have hrecip : HasDerivAt
      (fun w : ℝ => 1 / (2 + 2 * (Real.pi : ℂ) * Complex.I * w))
      (-(2 * (Real.pi : ℂ) * Complex.I) /
        (2 + 2 * (Real.pi : ℂ) * Complex.I * ξ) ^ 2) ξ := by
    convert (hasDerivAt_const ξ (1 : ℂ)).div hlin hden using 1 <;> simp
  have hfourier := congrFun (Real.deriv_fourier expTail_integrable
    expTail_scalarMoment_integrable) ξ
  have hfun : (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • expTail x) =
      fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I) • expTailMoment x := by
    funext x
    simp [expTailMoment, smul_eq_mul]
    ring
  have hscaled : 𝓕 (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • expTail x) ξ =
      (-2 * (Real.pi : ℂ) * Complex.I) * 𝓕 expTailMoment ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    calc
      (∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * v * ξ) : ℂ) * Complex.I) *
          (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * expTail v)) =
          ∫ v : ℝ, (-2 * (Real.pi : ℂ) * Complex.I) *
            (Complex.exp ((↑(-2 * Real.pi * v * ξ) : ℂ) * Complex.I) * expTailMoment v) := by
          apply integral_congr_ae
          filter_upwards with v
          simp [expTailMoment]
          ring
      _ = (-2 * (Real.pi : ℂ) * Complex.I) *
          ∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * v * ξ) : ℂ) * Complex.I) * expTailMoment v :=
        MeasureTheory.integral_const_mul _ _
  rw [hscaled] at hfourier
  have hExpEq : 𝓕 expTail = fun w : ℝ => 1 /
      (2 + 2 * (Real.pi : ℂ) * Complex.I * w) := funext expTail_fourier
  rw [hExpEq, hrecip.deriv] at hfourier
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hden' : 1 + (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h
    apply hden
    rw [show (2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ξ =
      2 * (1 + (Real.pi : ℂ) * Complex.I * ξ) by ring, h]
    simp
  field_simp [hden, hden'] at hfourier ⊢
  linear_combination hfourier

private lemma expTailMoment_fourier_integrable : Integrable (𝓕 expTailMoment) := by
  rw [show 𝓕 expTailMoment = fun ξ : ℝ =>
      1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2 by
    funext ξ
    exact expTailMoment_fourier ξ]
  have hden (ξ : ℝ) : (2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
  have hcontBase : Continuous (fun ξ : ℝ =>
      (2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by fun_prop
  have hcontInv : Continuous (fun ξ : ℝ =>
      (2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹) :=
    hcontBase.inv₀ hden
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ => 1 / (2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2) := by
    apply (hcontInv.pow 2).aestronglyMeasurable.congr
    exact ae_of_all _ fun ξ => by simp [div_eq_mul_inv]
  have hpi : 1 ≤ Real.pi := by nlinarith [Real.one_le_pi_div_two]
  refine Integrable.mono' integrable_inv_one_add_sq hmeas ?_
  filter_upwards with ξ
  have hnorm : ‖1 / (2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2‖ =
      (4 + 4 * Real.pi ^ 2 * ξ ^ 2)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring_nf
  rw [hnorm]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2
    (by nlinarith [sq_nonneg ξ, sq_nonneg (Real.pi - 1), hpi])

private lemma expTailMoment_continuousAt (u : ℝ) : ContinuousAt expTailMoment u := by
  let q : ℝ → ℂ := fun x => (max x 0 : ℝ) * Complex.exp ((-2 : ℂ) * max x 0)
  have hq : Continuous q := by fun_prop [q]
  have hEq : q = expTailMoment := by
    funext x
    by_cases hx : 0 < x
    · simp [q, expTailMoment, expTail, Set.mem_Ioi.mpr hx, max_eq_left hx.le]
    · have hx' : x ≤ 0 := le_of_not_gt hx
      simp [q, expTailMoment, expTail, Set.mem_Ioi, hx', max_eq_right hx']
  rw [← hEq]
  exact hq.continuousAt

private lemma expTailMoment_inversion (u : ℝ) :
    (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * (ξ * u)) : ℂ) * Complex.I) *
      (1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2)) = expTailMoment u := by
  have h := expTailMoment_integrable.fourierInv_fourier_eq
    expTailMoment_fourier_integrable (expTailMoment_continuousAt u)
  have hF : 𝓕 expTailMoment = fun ξ : ℝ =>
      1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2 := by
    funext ξ
    exact expTailMoment_fourier ξ
  rw [hF, Real.fourierInv_eq'] at h
  have hInner (ξ : ℝ) : inner ℝ ξ u = ξ * u := by
    rw [show ξ = ξ • (1 : ℝ) by simp, real_inner_smul_left,
      show u = u • (1 : ℝ) by simp, real_inner_smul_right]
    simp
  simpa [hInner, smul_eq_mul] using h

private lemma positive_cpow_vertical (y : ℝ) (hy : 0 < y) (t : ℝ) :
    (y : ℂ) ^ (2 + (t : ℂ) * Complex.I) =
      (y : ℂ) ^ 2 * Complex.exp ((t * Real.log y : ℝ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [← Complex.ofReal_log hy.le]
  have hexp : (Real.log y : ℂ) * (2 + (t : ℂ) * Complex.I) =
      (2 * Real.log y : ℂ) + (t * Real.log y : ℂ) * Complex.I := by
    push_cast
    ring
  have hr : Real.exp (2 * Real.log y) = y ^ 2 := by
    rw [show 2 * Real.log y = Real.log y + Real.log y by ring,
      Real.exp_add, Real.exp_log hy]
    ring
  have hcast : (2 : ℂ) * (Real.log y : ℂ) = (2 * Real.log y : ℝ) := by
    push_cast
    ring
  have hlin : (t : ℂ) * (Real.log y : ℂ) = (t * Real.log y : ℝ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, hcast, ← Complex.ofReal_exp, hr, hlin]
  push_cast
  ring

/-- The principal-value vertical contour integral
`(1/2πi) ∫_{c-i∞}^{c+i∞} f(s) ds`.  Using `s = c + it`, `ds = i dt`, this is
`(1/2πi) ∫_{t∈ℝ} f(c + it) · i dt`. -/
noncomputable def verticalIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ t : ℝ, f (c + t * Complex.I) * Complex.I

theorem statement (y : ℝ) (hy : 0 < y) :
    verticalIntegral (fun s => (y : ℂ) ^ s / s ^ 2) 2
      = if y < 1 then 0 else (Real.log y : ℂ) := by
  let u := Real.log y
  let g : ℝ → ℂ := fun t =>
    (y : ℂ) ^ (2 + (t : ℂ) * Complex.I) /
      (2 + (t : ℂ) * Complex.I) ^ 2
  have hscale : (∫ t : ℝ, g t) =
      (2 * Real.pi : ℂ) * ∫ ξ : ℝ, g (2 * Real.pi * ξ) := by
    have hp : 0 < 2 * Real.pi := by positivity
    have h := MeasureTheory.Measure.integral_comp_mul_left g (2 * Real.pi)
    have habs : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ :=
      abs_of_pos (inv_pos.mpr hp)
    rw [habs] at h
    have hcoeff : (2 * Real.pi : ℝ)⁻¹ = Real.pi⁻¹ * (2 : ℝ)⁻¹ := by
      field_simp [Real.pi_ne_zero]
    rw [hcoeff] at h
    have h' : (∫ ξ : ℝ, g (2 * Real.pi * ξ)) =
        ((Real.pi⁻¹ * (2 : ℝ)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g t := by
      simpa only [smul_eq_mul] using h
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hp)
    have hcoeffC : ((Real.pi⁻¹ * (2 : ℝ)⁻¹ : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
      norm_cast
      field_simp [Real.pi_ne_zero]
    rw [hcoeffC] at h'
    calc
      (∫ t : ℝ, g t) = (2 * Real.pi : ℂ) *
          (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, g t) := by
        have hc : (2 * Real.pi : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) = 1 := by
          norm_cast
          field_simp [Real.pi_ne_zero]
        rw [← mul_assoc, hc, one_mul]
      _ = (2 * Real.pi : ℂ) * ∫ ξ : ℝ, g (2 * Real.pi * ξ) := by
        rw [← h']
  have hpoint (ξ : ℝ) : g (2 * Real.pi * ξ) =
      (y : ℂ) ^ 2 *
        (Complex.exp ((↑(2 * Real.pi * (ξ * u)) : ℂ) * Complex.I) *
          (1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2)) := by
    dsimp [g, u]
    rw [positive_cpow_vertical y hy]
    have hden : 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I =
        2 + 2 * Real.pi * Complex.I * (ξ : ℂ) := by
      push_cast
      ring
    rw [hden]
    congr 1
    · congr 1
      congr 1
      push_cast
      ring
  have hfourierInt : (∫ ξ : ℝ, g (2 * Real.pi * ξ)) =
      (y : ℂ) ^ 2 * expTailMoment u := by
    calc
      (∫ ξ : ℝ, g (2 * Real.pi * ξ)) =
          ∫ ξ : ℝ, (y : ℂ) ^ 2 *
            (Complex.exp ((↑(2 * Real.pi * (ξ * u)) : ℂ) * Complex.I) *
              (1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2)) := by
        apply integral_congr_ae
        exact ae_of_all _ hpoint
      _ = (y : ℂ) ^ 2 *
          ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * (ξ * u)) : ℂ) * Complex.I) *
            (1 / (2 + 2 * Real.pi * Complex.I * ξ) ^ 2) := by
        exact MeasureTheory.integral_const_mul _ _
      _ = (y : ℂ) ^ 2 * expTailMoment u := by
        rw [expTailMoment_inversion]
  have hpull : (∫ t : ℝ,
      ((y : ℂ) ^ (2 + (t : ℂ) * Complex.I) /
        (2 + (t : ℂ) * Complex.I) ^ 2) * Complex.I) =
      Complex.I * ∫ t : ℝ, g t := by
    rw [show (fun t : ℝ =>
        ((y : ℂ) ^ (2 + (t : ℂ) * Complex.I) /
          (2 + (t : ℂ) * Complex.I) ^ 2) * Complex.I) =
        fun t => Complex.I * g t by
          funext t
          simp [g, mul_comm]]
    exact MeasureTheory.integral_const_mul _ _
  have hcase : verticalIntegral (fun s => (y : ℂ) ^ s / s ^ 2) 2 =
      (y : ℂ) ^ 2 * expTailMoment u := by
    rw [verticalIntegral]
    change (1 / (2 * Real.pi * Complex.I)) *
      (∫ t : ℝ,
        ((y : ℂ) ^ (2 + (t : ℂ) * Complex.I) /
          (2 + (t : ℂ) * Complex.I) ^ 2) * Complex.I) = _
    rw [hpull, hscale, hfourierInt]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
    have hi : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hpi, hi]
  rw [hcase]
  have hlog : (Real.log y : ℂ) = (u : ℂ) := rfl
  by_cases hle : y < 1
  · have hu : u < 0 := Real.log_neg hy hle
    simp [hle, expTailMoment, expTail, u, Set.mem_Ioi, hu.le]
  · have hu : 0 ≤ u := Real.log_nonneg (le_of_not_gt hle)
    have hval : expTailMoment u = (u : ℂ) * Complex.exp ((-2 : ℂ) * u) := by
      by_cases hu0 : u = 0
      · simp [expTailMoment, expTail, u, hu0]
      · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        simp [expTailMoment, expTail, u, Set.mem_Ioi, hu']
    have hexp : Complex.exp ((-2 : ℂ) * u) = (y : ℂ)⁻¹ ^ 2 := by
      rw [show (-2 : ℂ) * (u : ℂ) = ((-2 * Real.log y : ℝ) : ℂ) by
        simp [u]]
      rw [← Complex.ofReal_exp]
      have hr : Real.exp (-2 * Real.log y) = y⁻¹ ^ 2 := by
        calc
          Real.exp (-2 * Real.log y) =
              (Real.exp (Real.log y + Real.log y))⁻¹ := by
                rw [show -2 * Real.log y = -(Real.log y + Real.log y) by ring,
                  Real.exp_neg]
          _ = (Real.exp (Real.log y) * Real.exp (Real.log y))⁻¹ := by
                rw [Real.exp_add]
          _ = y⁻¹ ^ 2 := by rw [Real.exp_log hy]; ring
      exact_mod_cast hr
    rw [hval, hexp]
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hpow : (y : ℂ) ^ 2 * (y : ℂ)⁻¹ ^ 2 = 1 := by
      field_simp [hyne]
    calc
      (y : ℂ) ^ 2 * ((u : ℂ) * (y : ℂ)⁻¹ ^ 2) =
          ((y : ℂ) ^ 2 * (y : ℂ)⁻¹ ^ 2) * (u : ℂ) := by ring
      _ = (u : ℂ) := by rw [hpow]; simp
      _ = (Real.log y : ℂ) := by simp [u]
      _ = if y < 1 then 0 else (Real.log y : ℂ) := by simp [hle]

end

end Apostol_Ch13_Ex6
