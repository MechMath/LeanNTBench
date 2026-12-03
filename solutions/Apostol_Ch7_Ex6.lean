/-
Adapted from facebookresearch/atlas-lean commit
02e016d68f8d743262f4017f1fc27b8e62618810, Apache-2.0.
Original Meta Platforms copyright headers follow in each section.
-/
import Mathlib


/- Source: Analysis/Complex/RectilinearCycle.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Finite rectilinear cycles

The explicit rectangle-residue calculation below was adapted from
`MathlibExt.Analysis.PerronKernel`; that module records its Apache-2.0 upstream
source and detailed provenance.

This file develops the finite integer combinations of oriented rectangle
boundaries needed for contour integration.  For the contour-existence and
Riesz-integral arguments, a rectilinear cycle is represented by a finite
integer combination of
oriented rectangle boundaries.  These boundaries are rectifiable, and
integer coefficients make reversal and cancellation of shared boundary
pieces algebraic.  A smooth-contour refinement is not claimed by this
abstraction.

The integral below is the Banach-valued boundary integral appearing in
Mathlib's rectangular Cauchy--Goursat theorem.  In particular, it is an
actual Bochner contour integral, not an unconstrained functional bundled with
the conclusion that it should satisfy.

This module supplies the finite-cycle and Cauchy--Goursat leaves.  The
geometric existence of a cycle separating a compact set from the complement
of an open neighborhood, and the resulting Riesz-integral independence, are
kept in later modules.
-/



open scoped Interval
open Set
namespace Complex

open Filter MeasureTheory Set intervalIntegral

attribute [-simp] Complex.ofReal_arctan

open Real in
/-- Scaled arctan integral, via FTC on `arctan (x / d)`. -/
theorem integral_div_add_sq {d a b : ℝ} (hc : d ≠ 0) :
    ∫ x : ℝ in a..b, d / (x ^ 2 + d ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) := by
  have hsq : (0 : ℝ) < d ^ 2 := sq_pos_iff.mpr hc
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => Real.arctan (x / d)) (d / (x ^ 2 + d ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x / d) (1 / d) x := by
      have h := (hasDerivAt_id (x : ℝ)).mul_const (d⁻¹ : ℝ)
      simpa [div_eq_mul_inv, one_mul] using h
    have h2 := h1.arctan
    have hval : 1 / (1 + (x / d) ^ 2) * (1 / d) = d / (x ^ 2 + d ^ 2) := by
      field_simp
      ring
    rw [hval] at h2
    exact h2
  have hderivfun : deriv (fun x => Real.arctan (x / d)) = fun x => d / (x ^ 2 + d ^ 2) :=
    funext fun x => (hderiv x).deriv
  have hdiff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun x => Real.arctan (x / d)) x :=
    fun x _ => (hderiv x).differentiableAt
  have hcont : ContinuousOn (fun x => d / (x ^ 2 + d ^ 2)) (uIcc a b) := by
    apply Continuous.continuousOn
    apply Continuous.div continuous_const (continuous_id.pow 2 |>.add continuous_const)
    intro x
    exact ne_of_gt (lt_of_lt_of_le hsq (le_add_of_nonneg_left (sq_nonneg x)))
  exact integral_deriv_eq_sub' _ hderivfun hdiff hcont

/-- Integral of an odd real function over a symmetric interval vanishes. -/
theorem odd_integral_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (T : ℝ) :
    ∫ x : ℝ in (-T)..T, f x = 0 := by
  have hcomp : ∫ x : ℝ in (-T)..T, f (-x) = ∫ x : ℝ in (-T)..T, f x := by
    have h := integral_comp_neg (a := -T) (b := T) (f := f)
    simp only [neg_neg] at h
    exact h
  have hodd' : ∫ x : ℝ in (-T)..T, f (-x) = -∫ x : ℝ in (-T)..T, f x := by
    simp only [hodd, intervalIntegral.integral_neg]
  linarith [hcomp, hodd']

open Real in
/-- Vertical side integral of `1/s`: `2 * arctan (T / c)`. -/
theorem vertical_side_one_div {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I) =
      (2 : ℂ) * Complex.ofReal (Real.arctan (T / c)) := by
  have hab : -T ≤ T := by linarith
  have hcont : Continuous (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) := by
    apply Continuous.div continuous_const
      (continuous_const.add (continuous_ofReal.mul continuous_const))
    intro y h
    apply hc
    have := congrArg Complex.re h
    simpa using this
  have hf : IntegrableOn (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) (Ioc (-T) T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcont.intervalIntegrable _ _)
  have hfi : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (c + y * Complex.I)) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf
  have hre_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I)).re =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hfi).symm
  have him_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I)).im =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hfi).symm
  have hre : ∀ y : ℝ, ((1 : ℂ) / (c + y * Complex.I)).re = c / (y ^ 2 + c ^ 2) := by
    intro y
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_add_mul_I]
    field_simp
    ring
  have him : ∀ y : ℝ, ((1 : ℂ) / (c + y * Complex.I)).im = -y / (y ^ 2 + c ^ 2) := by
    intro y
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.normSq_add_mul_I]
    field_simp
    ring
  apply Complex.ext
  · rw [hre_integral]
    simp only [hre, integral_div_add_sq hc]
    rw [show (-T) / c = -(T / c) by ring, arctan_neg]
    rw [Complex.mul_re]
    norm_num
    ring
  · rw [him_integral]
    simp_rw [him]
    have hodd : ∀ y : ℝ, -(-y) / ((-y) ^ 2 + c ^ 2) = -(-y / (y ^ 2 + c ^ 2)) := by
      intro y
      rw [show (-y) ^ 2 = y ^ 2 by ring]
      ring
    have h0 := odd_integral_eq_zero (f := fun y => -y / (y ^ 2 + c ^ 2)) hodd T
    rw [h0]
    rw [Complex.mul_im]
    norm_num

open Real in
/-- Bottom-minus-top of `1/s`: `2i·Δarctan` (log parts cancel). -/
theorem horiz_diff_one_div {a b T : ℝ} (hT : T ≠ 0) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      = 2 * Complex.I * (Real.arctan (b / T) - Real.arctan (a / T)) := by
  have hcb : ∀ x : ℝ, ((x : ℂ) + -T * Complex.I) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg Complex.im h
    simpa using this
  have hct : ∀ x : ℝ, ((x : ℂ) + T * Complex.I) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg Complex.im h
    simpa using this
  have hcontb : Continuous (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hcb
  have hcontt : Continuous (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hct
  have hfb : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontb.intervalIntegrable _ _)
  have hft : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontt.intervalIntegrable _ _)
  have hreb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * Complex.I)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.normSq_apply, Complex.add_im,
      Complex.mul_im, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, neg_zero]
    field_simp
    ring
  have hret : ∀ x : ℝ, ((1 : ℂ) / (x + T * Complex.I)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, Complex.add_im, Complex.mul_im, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have himb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * Complex.I)).im = T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.normSq_apply, one_mul, mul_one, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
    ring
  have himt : ∀ x : ℝ, ((1 : ℂ) / (x + T * Complex.I)).im = -T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [Complex.div_im]
    simp only [Complex.one_re, Complex.one_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.normSq_apply, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  have hifb : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + -T * Complex.I))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hfb
  have hift : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + T * Complex.I))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hft
  have hreb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hifb).symm
  have hret_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * Complex.I)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hift).symm
  have himb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hifb).symm
  have himt_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * Complex.I)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm hift).symm
  apply Complex.ext
  · simp only [Complex.sub_re]
    rw [hreb_integral, hret_integral]
    simp_rw [hreb, hret, sub_self]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      h2re, h2im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, mul_zero, zero_mul, sub_self]
  · simp only [Complex.sub_im]
    rw [himb_integral, himt_integral]
    simp_rw [himb, himt]
    have hneg : ∀ x : ℝ, -T / (x ^ 2 + T ^ 2) = -(T / (x ^ 2 + T ^ 2)) := by
      intro x
      ring
    simp_rw [hneg, intervalIntegral.integral_neg, integral_div_add_sq hT]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      h2re, h2im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, mul_zero, sub_self, mul_one]
    ring

open Real in
/-- Boundary integral of `1/s` over a rectangle containing `0`: `2πi`. -/
theorem boundary_rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I)))
      = 2 * Real.pi * Complex.I := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hbt : 0 < b / T := div_pos hb hT
  have hat : a / T < 0 := div_neg_of_neg_of_pos ha hT
  rw [horiz_diff_one_div (ne_of_gt hT) hab,
    vertical_side_one_div (ne_of_gt hb) hT.le,
    vertical_side_one_div (ne_of_lt ha) hT.le,
    show T / b = (b / T)⁻¹ by rw [inv_div],
    show T / a = (a / T)⁻¹ by rw [inv_div],
    arctan_inv_of_pos hbt, arctan_inv_of_neg hat]
  push_cast
  ring

open Real in
/-- Rectangle boundary of `1/s` with the pole outside (`0 < a`): vanishes. -/
theorem boundary_rect_one_div_outside {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I)))
      = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbt : 0 < b / T := div_pos hb hT
  have hat : 0 < a / T := div_pos ha hT
  rw [horiz_diff_one_div (ne_of_gt hT) hab,
    vertical_side_one_div (ne_of_gt hb) hT.le,
    vertical_side_one_div (ne_of_gt ha) hT.le,
    show T / b = (b / T)⁻¹ by rw [inv_div],
    show T / a = (a / T)⁻¹ by rw [inv_div],
    arctan_inv_of_pos hbt, arctan_inv_of_pos hat]
  push_cast
  ring

end Complex


/-- An axis-parallel rectangle, recorded by a pair of opposite corners.

The order of the corners determines the orientation of the displayed
boundary integral.  Degenerate rectangles are retained: their boundary
integral is zero and allowing them makes finite-chain operations cleaner. -/
structure RectilinearRectangle where
  first : ℂ
  second : ℂ

@[ext]
theorem RectilinearRectangle.ext {r s : RectilinearRectangle} (hfirst : r.first = s.first)
    (hsecond : r.second = s.second) : r = s := by
  cases r
  cases s
  simp_all

namespace RectilinearRectangle

/-- Axis-parallel rectangle specified by its real-coordinate bounds. -/
noncomputable def ofBounds (x₀ x₁ y₀ y₁ : ℝ) : RectilinearRectangle where
  first := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  second := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I

@[simp] theorem ofBounds_first_re (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).first.re = x₀ := by simp [ofBounds]

@[simp] theorem ofBounds_first_im (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).first.im = y₀ := by simp [ofBounds]

@[simp] theorem ofBounds_second_re (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).second.re = x₁ := by simp [ofBounds]

@[simp] theorem ofBounds_second_im (x₀ x₁ y₀ y₁ : ℝ) :
    (ofBounds x₀ x₁ y₀ y₁).second.im = y₁ := by simp [ofBounds]

/-- The closed rectangle determined by the two opposite corners. -/
def carrier (r : RectilinearRectangle) : Set ℂ :=
  Complex.Rectangle r.first r.second

theorem convex_carrier (r : RectilinearRectangle) : Convex ℝ r.carrier := by
  have h := convex_convexHull ℝ
    ([[r.first.re, r.second.re]] ×ℂ [[r.first.im, r.second.im]])
  rw [Complex.convexHull_reProdIm,
    (convex_uIcc r.first.re r.second.re).convexHull_eq,
    (convex_uIcc r.first.im r.second.im).convexHull_eq] at h
  exact h

/-- The Banach-valued integral over the displayed oriented boundary of a
rectangle. The corner order determines the sign; for increasing real and
imaginary coordinates this is the positive orientation. This is written in
exactly the form used by Mathlib's rectangular Cauchy--Goursat theorem. -/
noncomputable def boundaryIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) (f : ℂ → E) : E :=
  (∫ x : ℝ in r.first.re..r.second.re, f (x + r.first.im * Complex.I)) -
    (∫ x : ℝ in r.first.re..r.second.re, f (x + r.second.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in r.first.im..r.second.im, f (r.second.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in r.first.im..r.second.im, f (r.first.re + y * Complex.I))

/-- Banach-valued Cauchy--Goursat on a rectangle boundary. -/
theorem boundaryIntegral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f r.carrier) : r.boundaryIntegral f = 0 := by
  simpa only [boundaryIntegral, carrier, Complex.Rectangle] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f r.first r.second hf

/-- Horizontal gluing of two rectangle boundary integrals.  The common
horizontal side cancels and the two vertical integrals concatenate. -/
theorem boundaryIntegral_ofBounds_horizontal_concat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (x₀ x₁ y₀ y₁ y₂ : ℝ)
    (h₀ : Continuous fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
    (h₁ : Continuous fun y : ℝ ↦ f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) :
    (ofBounds x₀ x₁ y₀ y₂).boundaryIntegral f =
      (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f +
        (ofBounds x₀ x₁ y₁ y₂).boundaryIntegral f := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  have hright : (∫ y : ℝ in y₀..y₂, f ((x₁ : ℂ) + y * Complex.I)) =
      (∫ y : ℝ in y₀..y₁, f ((x₁ : ℂ) + y * Complex.I)) +
        ∫ y : ℝ in y₁..y₂, f ((x₁ : ℂ) + y * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.intervalIntegrable y₀ y₁) (h₁.intervalIntegrable y₁ y₂)).symm
  have hleft : (∫ y : ℝ in y₀..y₂, f ((x₀ : ℂ) + y * Complex.I)) =
      (∫ y : ℝ in y₀..y₁, f ((x₀ : ℂ) + y * Complex.I)) +
        ∫ y : ℝ in y₁..y₂, f ((x₀ : ℂ) + y * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₀.intervalIntegrable y₀ y₁) (h₀.intervalIntegrable y₁ y₂)).symm
  rw [hright, hleft]
  have hhorizontal (y : ℝ) :
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x : ℝ in x₀..x₁, f ((y : ℂ) * Complex.I + (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change f ((x : ℂ) + (y : ℂ) * Complex.I) =
      f ((y : ℂ) * Complex.I + (x : ℂ))
    rw [add_comm]
  simp_rw [hhorizontal]
  simp only [smul_add]
  abel_nf

/-- Vertical gluing of two rectangle boundary integrals.  The common vertical
side cancels and the two horizontal integrals concatenate. -/
theorem boundaryIntegral_ofBounds_vertical_concat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (x₀ x₁ x₂ y₀ y₁ : ℝ)
    (h₀ : Continuous fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * Complex.I))
    (h₁ : Continuous fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) :
    (ofBounds x₀ x₂ y₀ y₁).boundaryIntegral f =
      (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral f +
        (ofBounds x₁ x₂ y₀ y₁).boundaryIntegral f := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  have hbottom : (∫ x : ℝ in x₀..x₂,
      f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
        ∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₀ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₀.intervalIntegrable x₀ x₁) (h₀.intervalIntegrable x₁ x₂)).symm
  have htop : (∫ x : ℝ in x₀..x₂,
      f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) =
      (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) +
        ∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.intervalIntegrable x₀ x₁) (h₁.intervalIntegrable x₁ x₂)).symm
  rw [hbottom, htop]
  have hhorizontal (a b y : ℝ) :
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x : ℝ in a..b, f ((y : ℂ) * Complex.I + (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change f ((x : ℂ) + (y : ℂ) * Complex.I) =
      f ((y : ℂ) * Complex.I + (x : ℂ))
    rw [add_comm]
  simp_rw [hhorizontal]
  abel_nf

/-- The Cauchy kernel has zero boundary integral when its pole is outside
the closed rectangle. -/
theorem boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier
    (r : RectilinearRectangle) {w : ℂ} (hw : w ∉ r.carrier) :
    r.boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 := by
  apply r.boundaryIntegral_eq_zero
  intro z hz
  exact ((differentiableAt_id.sub_const w).inv
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))).differentiableWithinAt

theorem boundaryIntegral_congr_of_eqOn_carrier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (r : RectilinearRectangle) {f g : ℂ → E} (hfg : Set.EqOn f g r.carrier) :
    r.boundaryIntegral f = r.boundaryIntegral g := by
  have hbottom : (∫ x : ℝ in r.first.re..r.second.re,
      f (x + r.first.im * Complex.I)) =
      ∫ x : ℝ in r.first.re..r.second.re,
        g (x + r.first.im * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      x ∈ [[r.first.re, r.second.re]] ∧
        r.first.im ∈ [[r.first.im, r.second.im]] from ⟨hx, left_mem_uIcc⟩)
  have htop : (∫ x : ℝ in r.first.re..r.second.re,
      f (x + r.second.im * Complex.I)) =
      ∫ x : ℝ in r.first.re..r.second.re,
        g (x + r.second.im * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      x ∈ [[r.first.re, r.second.re]] ∧
        r.second.im ∈ [[r.first.im, r.second.im]] from ⟨hx, right_mem_uIcc⟩)
  have hright : (∫ y : ℝ in r.first.im..r.second.im,
      f (r.second.re + y * Complex.I)) =
      ∫ y : ℝ in r.first.im..r.second.im,
        g (r.second.re + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      r.second.re ∈ [[r.first.re, r.second.re]] ∧
        y ∈ [[r.first.im, r.second.im]] from ⟨right_mem_uIcc, hy⟩)
  have hleft : (∫ y : ℝ in r.first.im..r.second.im,
      f (r.first.re + y * Complex.I)) =
      ∫ y : ℝ in r.first.im..r.second.im,
        g (r.first.re + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply hfg
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm]
    simpa using (show
      r.first.re ∈ [[r.first.re, r.second.re]] ∧
        y ∈ [[r.first.im, r.second.im]] from ⟨left_mem_uIcc, hy⟩)
  simp only [boundaryIntegral]
  rw [hbottom, htop, hright, hleft]

/-- The boundary integral of the Cauchy kernel on a rectangle centered
vertically at the origin is its residue, provided the origin is strictly
between the two vertical sides. -/
theorem boundaryIntegral_ofBounds_inv_eq_two_pi_mul_I {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (ofBounds a b (-T) T).boundaryIntegral (fun z : ℂ ↦ z⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I := by
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im, Complex.ofReal_neg, smul_eq_mul]
  have hp := Complex.boundary_rect_one_div ha hb hT
  simp only [one_div] at hp
  linear_combination hp

/-- Translating the rectangle and pole by the same amount reduces the
Cauchy-kernel boundary integral to a pole at the origin. -/
theorem boundaryIntegral_ofBounds_inv_sub_eq_translate
    (x₀ x₁ y₀ y₁ : ℝ) (w : ℂ) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
      (ofBounds (x₀ - w.re) (x₁ - w.re) (y₀ - w.im) (y₁ - w.im)).boundaryIntegral
        (fun z : ℂ ↦ z⁻¹) := by
  have hpoint (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ =
        (((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
    congr 1
    apply Complex.ext <;> simp
  have hx (y : ℝ) :
      (∫ x : ℝ in x₀..x₁,
          (((x - w.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        ∫ x : ℝ in (x₀ - w.re)..(x₁ - w.re),
          ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
    simpa using intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) w.re
  have hy (x : ℝ) :
      (∫ y : ℝ in y₀..y₁,
          ((x : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)⁻¹) =
        ∫ y : ℝ in (y₀ - w.im)..(y₁ - w.im),
          ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
    simpa using intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) w.im
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  simp_rw [hpoint]
  rw [hx, hx, hy, hy]

/-- A positively oriented rectangle has Cauchy-kernel boundary integral
`2πi` at every point of its open interior. -/
theorem boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I
    {x₀ x₁ y₀ y₁ : ℝ} {w : ℂ}
    (hx₀ : x₀ < w.re) (hx₁ : w.re < x₁)
    (hy₀ : y₀ < w.im) (hy₁ : w.im < y₁) :
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I := by
  let T : ℝ := min (w.im - y₀) (y₁ - w.im)
  have hT : 0 < T := lt_min (sub_pos.2 hy₀) (sub_pos.2 hy₁)
  let y₀' : ℝ := w.im - T
  let y₁' : ℝ := w.im + T
  have hy₀le : y₀ ≤ y₀' := by
    dsimp [y₀', T]
    linarith [min_le_left (w.im - y₀) (y₁ - w.im)]
  have hy₀' : y₀' < w.im := by simp [y₀', hT]
  have hy₁le : y₁' ≤ y₁ := by
    dsimp [y₁', T]
    linarith [min_le_right (w.im - y₀) (y₁ - w.im)]
  have hy₁' : w.im < y₁' := by simp [y₁', hT]
  have hvertical (x : ℝ) (hx : x ≠ w.re) :
      Continuous fun y : ℝ ↦
        (((x : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ := by
    apply Continuous.inv₀ (by fun_prop)
    intro y h
    apply hx
    have hre := congrArg Complex.re h
    exact sub_eq_zero.mp (by simpa using hre)
  have hwlow : w ∉ (ofBounds x₀ x₁ y₀ y₀').carrier := by
    intro hw
    have hxorder : x₀ ≤ x₁ := hx₀.le.trans hx₁.le
    have hw' : w.re ∈ Icc x₀ x₁ ∧ w.im ∈ Icc y₀ y₀' := by
      simpa only [carrier, Complex.Rectangle, ofBounds_first_re, ofBounds_first_im,
        ofBounds_second_re, ofBounds_second_im, Complex.mem_reProdIm,
        uIcc_of_le hxorder, uIcc_of_le hy₀le] using hw
    exact (not_le_of_gt hy₀') hw'.2.2
  have hwup : w ∉ (ofBounds x₀ x₁ y₁' y₁).carrier := by
    intro hw
    have hxorder : x₀ ≤ x₁ := hx₀.le.trans hx₁.le
    have hw' : w.re ∈ Icc x₀ x₁ ∧ w.im ∈ Icc y₁' y₁ := by
      simpa only [carrier, Complex.Rectangle, ofBounds_first_re, ofBounds_first_im,
        ofBounds_second_re, ofBounds_second_im, Complex.mem_reProdIm,
        uIcc_of_le hxorder, uIcc_of_le hy₁le] using hw
    exact (not_le_of_gt hy₁') hw'.2.1
  have hlow :
      (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 :=
    boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier _ hwlow
  have hup :
      (ofBounds x₀ x₁ y₁' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) = 0 :=
    boundaryIntegral_inv_sub_eq_zero_of_not_mem_carrier _ hwup
  have hmid :
      (ofBounds x₀ x₁ y₀' y₁').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
        (2 * Real.pi : ℂ) * Complex.I := by
    rw [boundaryIntegral_ofBounds_inv_sub_eq_translate]
    simpa [y₀', y₁'] using
      boundaryIntegral_ofBounds_inv_eq_two_pi_mul_I
        (sub_neg.mpr hx₀) (sub_pos.mpr hx₁) hT
  calc
    (ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) =
        (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
          (ofBounds x₀ x₁ y₀' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) :=
      boundaryIntegral_ofBounds_horizontal_concat _ x₀ x₁ y₀ y₀' y₁
        (hvertical x₀ hx₀.ne) (hvertical x₁ hx₁.ne')
    _ = (ofBounds x₀ x₁ y₀ y₀').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
          ((ofBounds x₀ x₁ y₀' y₁').boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) +
            (ofBounds x₀ x₁ y₁' y₁).boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹)) := by
      rw [boundaryIntegral_ofBounds_horizontal_concat _ x₀ x₁ y₀' y₁' y₁
        (hvertical x₀ hx₀.ne) (hvertical x₁ hx₁.ne')]
    _ = (2 * Real.pi : ℂ) * Complex.I := by rw [hlow, hmid, hup, zero_add, add_zero]

end RectilinearRectangle

/-- A finite oriented rectilinear cycle, represented as an integer formal sum
of displayed oriented rectangle boundaries. Negative coefficients reverse
orientation. -/
abbrev RectilinearCycle := RectilinearRectangle →₀ ℤ

namespace RectilinearCycle

/-- The cycle consisting of one rectangle boundary with its displayed
corner-order orientation. -/
noncomputable def ofRectangle (r : RectilinearRectangle) : RectilinearCycle :=
  Finsupp.single r 1

/-- The Banach-valued contour integral of a finite rectilinear cycle. -/
noncomputable def integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ : RectilinearCycle) (f : ℂ → E) : E :=
  Γ.sum fun r n ↦ n • r.boundaryIntegral f

@[simp]
theorem integral_ofRectangle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (r : RectilinearRectangle) (f : ℂ → E) :
    integral (ofRectangle r) f = r.boundaryIntegral f := by
  simp [integral, ofRectangle]

@[simp]
theorem integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) :
    integral (0 : RectilinearCycle) f = 0 := by
  simp [integral]

/-- Contour integration is additive in the rectilinear cycle. -/
theorem integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ Λ : RectilinearCycle) (f : ℂ → E) :
    integral (Γ + Λ) f = integral Γ f + integral Λ f := by
  unfold integral
  apply Finsupp.sum_add_index'
  · intro r
    simp
  · intro r m n
    simp [add_zsmul]

/-- Reversing a rectilinear cycle negates its contour integral. -/
theorem integral_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ : RectilinearCycle) (f : ℂ → E) :
    integral (-Γ) f = -integral Γ f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add, neg_add_cancel, integral_zero]

/-- Contour integration turns subtraction of cycles into subtraction in the
Banach-space codomain. -/
theorem integral_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (Γ Λ : RectilinearCycle) (f : ℂ → E) :
    integral (Γ - Λ) f = integral Γ f - integral Λ f := by
  rw [sub_eq_add_neg, integral_add, integral_neg, sub_eq_add_neg]

/-- Contour integration against a fixed function, bundled as an additive
homomorphism in the rectilinear cycle. -/
noncomputable def integralAddHom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) : RectilinearCycle →+ E where
  toFun Γ := Γ.integral f
  map_zero' := integral_zero f
  map_add' Γ Λ := integral_add Γ Λ f

@[simp]
theorem integralAddHom_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E) (Γ : RectilinearCycle) :
    integralAddHom f Γ = Γ.integral f := rfl

/-- A rectangle filling is supported in `G` when every rectangle occurring
with nonzero coefficient is contained in `G`. -/
def FillingSupportedIn (Γ : RectilinearCycle) (G : Set ℂ) : Prop :=
  ∀ r ∈ Γ.support, r.carrier ⊆ G

theorem integral_congr_of_fillingSupportedIn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Γ : RectilinearCycle} {G : Set ℂ} {f g : ℂ → E}
    (hΓ : Γ.FillingSupportedIn G) (hfg : Set.EqOn f g G) :
    Γ.integral f = Γ.integral g := by
  unfold integral
  apply Finsupp.sum_congr
  intro r hr
  rw [r.boundaryIntegral_congr_of_eqOn_carrier (hfg.mono (hΓ r hr))]

/-- Cauchy--Goursat for a finite rectilinear cycle whose rectangle filling is
contained in the domain of differentiability. -/
theorem integral_eq_zero_of_fillingSupportedIn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Γ : RectilinearCycle} {G : Set ℂ} {f : ℂ → E}
    (hΓ : Γ.FillingSupportedIn G) (hf : DifferentiableOn ℂ f G) :
    Γ.integral f = 0 := by
  classical
  unfold integral
  calc
    Γ.sum (fun r n ↦ n • r.boundaryIntegral f) = Γ.sum (fun _ _ ↦ (0 : E)) := by
      apply Finsupp.sum_congr
      intro r hr
      rw [r.boundaryIntegral_eq_zero (hf.mono (hΓ r hr)), smul_zero]
    _ = 0 := by simp

/-- A present rectangular homology relation: the difference of two
cycles has a rectangle filling contained in `G`. -/
def HomologousIn (Γ Λ : RectilinearCycle) (G : Set ℂ) : Prop :=
  (Γ - Λ).FillingSupportedIn G

/-- Homologous rectilinear cycles have the same integral for a function
differentiable on the filling domain. -/
theorem integral_eq_of_homologousIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Γ Λ : RectilinearCycle}
    {G : Set ℂ} {f : ℂ → E} (hΓΛ : Γ.HomologousIn Λ G)
    (hf : DifferentiableOn ℂ f G) : Γ.integral f = Λ.integral f := by
  rw [← sub_eq_zero, ← integral_sub]
  exact integral_eq_zero_of_fillingSupportedIn hΓΛ hf

/-- The analytic index expression of a rectilinear cycle about `w`.

Lean's inverse is total, so the definition also has a value when `w` lies
on a presented rectangle boundary; no geometric winding-number claim is made
there. -/
noncomputable def index (Γ : RectilinearCycle) (w : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) * Complex.I)⁻¹ *
    Γ.integral (fun z : ℂ ↦ (z - w)⁻¹)

theorem index_add (Γ Λ : RectilinearCycle) (w : ℂ) :
    index (Γ + Λ) w = index Γ w + index Λ w := by
  simp [index, integral_add, mul_add]

theorem index_neg (Γ : RectilinearCycle) (w : ℂ) :
    index (-Γ) w = -index Γ w := by
  simp [index, integral_neg]

theorem index_sub (Γ Λ : RectilinearCycle) (w : ℂ) :
    index (Γ - Λ) w = index Γ w - index Λ w := by
  simp [index, integral_sub, mul_sub]

/-- Winding index at a fixed point, bundled as an additive homomorphism in
the rectilinear cycle. -/
noncomputable def indexAddHom (w : ℂ) : RectilinearCycle →+ ℂ where
  toFun Γ := Γ.index w
  map_zero' := by simp [index]
  map_add' Γ Λ := index_add Γ Λ w

@[simp]
theorem indexAddHom_apply (w : ℂ) (Γ : RectilinearCycle) :
    indexAddHom w Γ = Γ.index w := rfl

@[simp]
theorem index_ofRectangle (r : RectilinearRectangle) (w : ℂ) :
    index (ofRectangle r) w = ((2 * Real.pi : ℂ) * Complex.I)⁻¹ *
      r.boundaryIntegral (fun z : ℂ ↦ (z - w)⁻¹) := by
  simp [index]

/-- A rectangle has winding index zero about every point outside its closed
carrier. -/
theorem index_ofRectangle_eq_zero_of_not_mem_carrier
    (r : RectilinearRectangle) {w : ℂ} (hw : w ∉ r.carrier) :
    index (ofRectangle r) w = 0 := by
  rw [index_ofRectangle, r.boundaryIntegral_eq_zero]
  · simp
  · intro z hz
    exact ((differentiableAt_id.sub_const w).inv
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))).differentiableWithinAt

@[simp]
theorem index_zero (w : ℂ) : index (0 : RectilinearCycle) w = 0 := by
  simp [index]

end RectilinearCycle

/- Source: Analysis/PerronKernel.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Truncated Perron kernel

The truncated Perron kernel
`perronKernel y c T = (1/2π) ∫_{-T}^{T} y^{c+it}/(c+it) dt`, i.e.
`(1/2πi) ∫_{c-iT}^{c+iT} y^s/s ds` with `ds = i dt`, with the explicit
error bound toward the step function:
`‖K - ind‖ ≤ y^c/(π T |log y|)`. Proved by closing the contour left
(`y > 1`) or right (`y < 1`): the entire averaging operator `E1`
splits off the pole, Cauchy kills the entire part, and the `1/s`
rectangle gives the residue; side estimates plus the `U → ∞` limit
give the bound.

Mathematical and proof source: the Apache-2.0 file
`proofs/Cathedral/White/Infrastructure/PerronKernel.lean` in `jrgochan/prime`,
commit `dd04f61337fb020855c12a97558f66608ab2f969`. The exact source results are
`perron_kernel_gt_one` (lines 703–740), `perron_kernel_lt_one` (lines 845–884),
and the unified `perron_kernel_bound` (lines 894–905); the pinned source file's
SHA-256 is
`a6191587cf9ef800679d06dd7016af6173b30ff19cce866fe707e3b195b64391`.
The contour architecture was adapted from that source. This module is a
substantial original rewrite for MathlibExt; no external Lean source was copied
verbatim. “Schoenfeld shape” in the PR title describes the bound's later
analytic-number-theory use, not a claim that Schoenfeld's paper contains this
exact theorem.
-/

namespace PerronKernel

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-- Truncated Perron kernel as a real integral over the segment. -/
noncomputable def perronKernel (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T,
    (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)

/-- The kernel integrand is continuous when `0 < y` and `c ≠ 0`. -/
theorem continuous_perronKernel_integrand {y c : ℝ} (hy : 0 < y) (hc : c ≠ 0) :
    Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)) := by
  have hbase : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  have hexp : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I)) :=
    hexp.const_cpow (Or.inl hbase)
  have hden : ∀ t : ℝ, (c : ℂ) + t * Complex.I ≠ 0 := by
    intro t h
    apply hc
    have := congrArg Complex.re h
    simpa using this
  exact hnum.div hexp hden

/-! The following compatibility lemmas retain the established Perron-kernel
API while delegating the general interval and rectangle calculations to the
neutral complex-analysis layer. -/

open Real in
theorem integral_div_add_sq {d a b : ℝ} (hc : d ≠ 0) :
    ∫ x : ℝ in a..b, d / (x ^ 2 + d ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) :=
  Complex.integral_div_add_sq hc

theorem odd_integral_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (T : ℝ) :
    ∫ x : ℝ in (-T)..T, f x = 0 :=
  Complex.odd_integral_eq_zero hodd T

open Real in
theorem vertical_side_one_div {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * Complex.I) =
      ((2 * Real.arctan (T / c) : ℝ) : ℂ) :=
  by simpa only [Complex.ofReal_mul] using Complex.vertical_side_one_div hc hT

open Real in
theorem horiz_diff_one_div {a b T : ℝ} (hT : T ≠ 0) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I)) =
        2 * Complex.I * (Real.arctan (b / T) - Real.arctan (a / T)) :=
  Complex.horiz_diff_one_div hT hab

open Real in
theorem boundary_rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I))) =
        2 * Real.pi * Complex.I :=
  Complex.boundary_rect_one_div ha hb hT

open Real in
theorem boundary_rect_one_div_outside {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * Complex.I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * Complex.I))
      + Complex.I * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * Complex.I))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * Complex.I))) = 0 :=
  Complex.boundary_rect_one_div_outside ha hab hT

/-- `exp w - 1 = w * ∫_0^1 exp (t * w)`, by FTC. -/
theorem exp_sub_one_eq (w : ℂ) :
    Complex.exp w - 1 = w * ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * w) := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * w))
      (w * Complex.exp (t * w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
      have h := (hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const w
      simpa using h
    have h2 := h1.cexp
    simpa [mul_comm] using h2
  have hderivfun : deriv (fun t : ℝ => Complex.exp (t * w))
      = fun t : ℝ => w * Complex.exp (t * w) :=
    funext fun t => (hF t).deriv
  have hdiff : ∀ t ∈ uIcc (0:ℝ) 1,
      DifferentiableAt ℝ (fun t : ℝ => Complex.exp (t * w)) t :=
    fun t _ => (hF t).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => w * Complex.exp (t * w)) (uIcc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    apply Continuous.mul continuous_const
    apply Complex.continuous_exp.comp
    exact continuous_ofReal.mul_const w
  have hftc := integral_deriv_eq_sub' (fun t : ℝ => Complex.exp (t * w))
    hderivfun hdiff hcont
  calc
    _ = (fun t : ℝ => Complex.exp (t * w)) 1 -
        (fun t : ℝ => Complex.exp (t * w)) 0 := by simp
    _ = ∫ t : ℝ in (0:ℝ)..1, w * Complex.exp (t * w) := hftc.symm
    _ = w * ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * w) := by
      exact intervalIntegral.integral_const_mul w _

/-- Averaging operator: `E1 u = ∫_0^1 exp (t * u)`. -/
noncomputable def E1 (u : ℂ) : ℂ := ∫ t : ℝ in (0:ℝ)..1, Complex.exp (t * u)

/-- `E1 0 = 1`. -/
theorem E1_zero : E1 0 = 1 := by
  simp only [E1]
  simp

/-- `E1` agrees with the difference quotient off `0`. -/
theorem E1_eq_div (u : ℂ) (hu : u ≠ 0) : E1 u = (Complex.exp u - 1) / u := by
  have h := exp_sub_one_eq u
  simp only [E1]
  rw [eq_div_iff hu, mul_comm]
  exact h.symm

/-- `‖E1 v - 1‖ ≤ ‖v‖` for `‖v‖ ≤ 1`. -/
theorem E1_sub_one_le (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖E1 v - 1‖ ≤ ‖v‖ := by
  by_cases h0 : v = 0
  · simp [h0, E1_zero]
  · have h1 : E1 v - 1 = (Complex.exp v - 1 - v) / v := by
      rw [E1_eq_div v h0, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, one_mul]
    rw [h1, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
    calc ‖Complex.exp v - 1 - v‖ ≤ ‖v‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hv
      _ = ‖v‖ * ‖v‖ := by ring

/-- `E1` is continuous at `0`. -/
theorem E1_continuousAt_zero : ContinuousAt E1 0 := by
  rw [ContinuousAt, E1_zero]
  have hbound : ∀ᶠ v : ℂ in 𝓝 0, ‖E1 v - 1‖ ≤ ‖v‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with v hv
    apply E1_sub_one_le
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact le_of_lt hv
  have hnorm : Tendsto (fun v : ℂ => ‖v‖) (𝓝 0) (𝓝 0) := by
    have h := continuous_norm.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt] at h
    simpa using h
  have h := squeeze_zero_norm' hbound hnorm
  simpa using h.add_const (1 : ℂ)

/-- `E1` is continuous everywhere. -/
theorem E1_continuous : Continuous E1 := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · rw [hu]
    exact E1_continuousAt_zero
  · have heq : E1 =ᶠ[𝓝 u] fun v => (Complex.exp v - 1) / v := by
      filter_upwards [eventually_ne_nhds hu] with v hv using E1_eq_div v hv
    exact ContinuousAt.congr
      ((Complex.continuous_exp.sub continuous_const).continuousAt.div continuousAt_id hu)
      heq.symm

/-- Derivative of `E1` under the integral sign. -/
theorem E1_hasDerivAt (x₀ : ℂ) :
    HasDerivAt E1 (∫ t in (0:ℝ)..1, (t : ℂ) * Complex.exp ((t : ℂ) * x₀)) x₀ := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun x t => Complex.exp ((t : ℂ) * x))
    (F' := fun x t => (t : ℂ) * Complex.exp ((t : ℂ) * x))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (a := (0:ℝ)) (b := (1:ℝ))
    (bound := fun _ => Real.exp (‖x₀‖ + 1))
    (Metric.ball_mem_nhds x₀ (by norm_num))
    (Filter.Eventually.of_forall fun x =>
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable)
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 1)
    ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx => by
      have ht01 : 0 ≤ t ∧ t ≤ 1 := by
        rw [Set.mem_uIoc] at ht
        rcases ht with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> constructor <;> linarith
      have hx0 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hdist : dist x x₀ < 1 := Metric.mem_ball.mp hx
        have hle : ‖x‖ ≤ ‖x₀‖ + dist x x₀ := by
          rw [dist_eq_norm]
          calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
            _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        linarith
      have htn : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
        have h : ‖((t : ℝ) : ℂ)‖ = |t| := RCLike.norm_ofReal t
        rw [h, abs_of_nonneg ht01.1]
        exact ht01.2
      have hxt : ‖(t : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul]
        calc ‖(t : ℂ)‖ * ‖x‖ ≤ 1 * ‖x‖ :=
              mul_le_mul_of_nonneg_right htn (norm_nonneg _)
          _ = ‖x‖ := one_mul _
      calc ‖(t : ℂ) * Complex.exp ((t : ℂ) * x)‖
          = ‖(t : ℂ)‖ * ‖Complex.exp ((t : ℂ) * x)‖ := norm_mul _ _
        _ ≤ 1 * Real.exp (‖x₀‖ + 1) := by
            apply mul_le_mul htn _ (norm_nonneg _) zero_le_one
            calc ‖Complex.exp ((t : ℂ) * x)‖ ≤ Real.exp ‖(t : ℂ) * x‖ :=
                  Complex.norm_exp_le_exp_norm _
              _ ≤ Real.exp (‖x₀‖ + 1) := by
                  apply Real.exp_le_exp.mpr
                  calc ‖(t : ℂ) * x‖ ≤ ‖x‖ := hxt
                    _ ≤ ‖x₀‖ + 1 := hx0
        _ = Real.exp (‖x₀‖ + 1) := one_mul _)
    _root_.intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => by
      have h1 : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) x := by
        simpa using (hasDerivAt_id x).const_mul (t : ℂ)
      have h2 := h1.cexp
      simpa only [mul_comm (t : ℂ) (Complex.exp ((t : ℂ) * x))] using h2)
  have hE1 : E1 = fun x => ∫ t in (0:ℝ)..1, Complex.exp ((t : ℂ) * x) := rfl
  rw [hE1]
  exact key.2

/-- `E1` is differentiable everywhere. -/
theorem E1_differentiable : Differentiable ℂ E1 :=
  fun x₀ => (E1_hasDerivAt x₀).differentiableAt

/-- Entire extension of `(y^s - 1)/s` via the averaging operator. -/
noncomputable def perronRemainder (y : ℝ) (s : ℂ) : ℂ :=
  Real.log y * E1 (s * Real.log y)

/-- The remainder is entire in `s`: constant times `E1` of a linear map. -/
theorem perronRemainder_differentiable (y : ℝ) :
    Differentiable ℂ (perronRemainder y) := by
  have hEq : perronRemainder y
      = fun s => (Real.log y : ℂ) * E1 (s * (Real.log y : ℂ)) := rfl
  rw [hEq]
  intro s
  have hlin : DifferentiableAt ℂ (fun s : ℂ => s * (Real.log y : ℂ)) s :=
    differentiableAt_id.mul_const _
  exact (differentiableAt_const _).mul ((E1_differentiable _).comp s hlin)

/-- Agreement with the quotient off `0`. -/
theorem perronRemainder_eq_div {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    perronRemainder y s = ((y : ℂ) ^ s - 1) / s := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  have hcpow : (y : ℂ) ^ s = Complex.exp (s * Real.log y) := by
    rw [Complex.cpow_def_of_ne_zero hy' s, Complex.ofReal_log hy.le]
    congr 1
    ring
  by_cases hL : Real.log y = 0
  · have hy1 : y = 1 := by
      have h := Real.exp_log hy
      rw [hL, Real.exp_zero] at h
      exact h.symm
    simp only [perronRemainder, hL, Complex.ofReal_zero, zero_mul]
    rw [hy1]
    simp [Complex.one_cpow]
  · have hLc : (Real.log y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
    have hsL : s * Real.log y ≠ 0 := mul_ne_zero hs hLc
    simp only [perronRemainder, E1_eq_div _ hsL]
    rw [hcpow]
    field_simp

/-- Slope of the remainder at `0`, in integral form. -/
theorem perronRemainder_slope {y : ℝ} {h : ℂ} (hh : h ≠ 0) :
    (perronRemainder y h - perronRemainder y 0) / h
      = (Real.log y : ℂ) ^ 2 * ∫ t : ℝ in (0:ℝ)..1, t * E1 (t * h * Real.log y) := by
  have hg0 : perronRemainder y 0 = Real.log y := by
    simp [perronRemainder, E1_zero]
  have hexp1 : ∀ t : ℝ, Complex.exp (t * h * Real.log y) - 1
      = (t * h * Real.log y) * E1 (t * h * Real.log y) := by
    intro t
    by_cases hv : (t : ℂ) * h * Real.log y = 0
    · simp [hv]
    · rw [E1_eq_div _ hv, mul_div_cancel₀ _ hv]
  have h1 : (1 : ℂ) = ∫ t : ℝ in (0:ℝ)..1, 1 := by simp
  have hcont : Continuous (fun t : ℝ => Complex.exp (t * h * Real.log y)) :=
    Complex.continuous_exp.comp ((continuous_ofReal.mul_const h).mul_const _)
  have hdiff : perronRemainder y h - perronRemainder y 0
      = (Real.log y : ℂ) * ∫ t : ℝ in (0:ℝ)..1,
        (Complex.exp (t * h * Real.log y) - 1) := by
    have e0 : perronRemainder y 0 = (Real.log y : ℂ) * ∫ t : ℝ in (0:ℝ)..1, 1 := by
      rw [hg0, ← h1]
      ring
    rw [e0]
    simp only [perronRemainder, E1, ← mul_assoc]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
  rw [hdiff]
  simp_rw [hexp1]
  have hfac : ∀ t : ℝ, ((t : ℂ) * h * Real.log y) * E1 (t * h * Real.log y)
      = (h * Real.log y) * ((t : ℂ) * E1 (t * h * Real.log y)) := fun t => by ring
  simp_rw [hfac]
  have hInt :
      (∫ t : ℝ in (0:ℝ)..1,
        (h * Real.log y) * ((t : ℂ) * E1 (t * h * Real.log y))) =
        (h * Real.log y) *
          ∫ t : ℝ in (0:ℝ)..1, (t : ℂ) * E1 (t * h * Real.log y) := by
    exact intervalIntegral.integral_const_mul _ _
  rw [hInt]
  field_simp


/-- Norm of a positive real base to a complex power. -/
theorem norm_cpow_ofReal {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = Real.exp (s.re * Real.log y) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hy)
  rw [Complex.cpow_def_of_ne_zero hy' s, ← Complex.ofReal_log hy.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

/-- The kernel quotient as remainder plus pole part. -/
theorem cpow_div_eq_remainder_add {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    (y : ℂ) ^ s / s = perronRemainder y s + 1 / s := by
  rw [perronRemainder_eq_div hy hs, ← add_div, sub_add_cancel]

/-- Integral of `exp (L * x)` over `[a, b]`. -/
theorem integral_exp_mul {L a b : ℝ} (hL : L ≠ 0) :
    ∫ x : ℝ in a..b, Real.exp (L * x)
      = (Real.exp (L * b) - Real.exp (L * a)) / L := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (L * x) / L)
      (Real.exp (L * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => L * x) L x := by
      simpa using (hasDerivAt_id (x : ℝ)).const_mul L
    have h3 := h1.exp.div_const L
    have hval : Real.exp (L * x) * L / L = Real.exp (L * x) :=
      mul_div_cancel_right₀ _ hL
    rwa [hval] at h3
  have hderivfun : deriv (fun x => Real.exp (L * x) / L)
      = fun x => Real.exp (L * x) :=
    funext fun x => (hderiv x).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun x => Real.exp (L * x) / L) x :=
    fun x _ => (hderiv x).differentiableAt
  have hcont : ContinuousOn (fun x => Real.exp (L * x)) (Set.uIcc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have h := integral_deriv_eq_sub' (fun x => Real.exp (L * x) / L)
    hderivfun hdiff hcont
  rw [h]
  exact (sub_div _ _ _).symm

/-- Horizontal side bound for `y > 1`, uniform in the left endpoint. -/
theorem horiz_side_bound_gt_one {y U c T e : ℝ} (hy : 0 < y) (hy1 : 1 < y)
    (hU : 0 < U) (hc : 0 < c) (hT : 0 < T) (he : e = T ∨ e = -T) :
    ‖∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * c) / Real.log y / T := by
  have hL : 0 < Real.log y := Real.log_pos hy1
  have hab : -U ≤ c := le_of_lt ((neg_lt_zero.mpr hU).trans hc)
  have hpt : ∀ x : ℝ, ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * x) / T := by
    intro x
    have hre : ((x : ℂ) + (e : ℂ) * Complex.I).re = x := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have him : |(((x : ℂ) + (e : ℂ) * Complex.I).im)| = T := by
      have him' : ((x : ℂ) + (e : ℂ) * Complex.I).im = e := by
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      rw [him']
      rcases he with rfl | rfl
      · exact abs_of_pos hT
      · rw [abs_neg]; exact abs_of_pos hT
    have hTs : T ≤ ‖(x : ℂ) + (e : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [him] at h
    have hnorm : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) := by
      have h := norm_cpow_ofReal hy ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [hre, mul_comm x _] at h
    have e1 : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
        / ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) * (1 / ‖(x : ℂ) + (e : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * x) / T
        = Real.exp (Real.log y * x) * (1 / T) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le hT hTs
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun x => Real.exp (Real.log y * x) / T)
    hab (Filter.Eventually.of_forall fun x _ => hpt x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
      |>.intervalIntegrable _ _)
  have hval : ∫ x : ℝ in (-U)..c, Real.exp (Real.log y * x) / T
      = (Real.exp (Real.log y * c) - Real.exp (Real.log y * (-U)))
        / Real.log y / T := by
    have hfun : (fun x => Real.exp (Real.log y * x) / T)
        = fun x => (1 / T) * Real.exp (Real.log y * x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_exp_mul (ne_of_gt hL)]
    ring
  rw [hval] at hInt
  apply hInt.trans
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ hL.le
  exact sub_le_self _ (Real.exp_nonneg _)

/-- Vertical side bound at real part `d ≠ 0`. -/
theorem vert_side_bound {y d T : ℝ} (hy : 0 < y) (hd : d ≠ 0) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
      / ((d : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * d) / |d|) := by
  have hab : -T ≤ T := le_of_lt (neg_lt_self hT)
  have hpt : ∀ t : ℝ, ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
      / ((d : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * d) / |d| := by
    intro t
    have hre : ((d : ℂ) + (t : ℂ) * Complex.I).re = d := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have hds : |d| ≤ ‖(d : ℂ) + (t : ℂ) * Complex.I‖ := by
      have h := Complex.abs_re_le_norm ((d : ℂ) + (t : ℂ) * Complex.I)
      rwa [hre] at h
    have hnorm : ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * d) := by
      have h := norm_cpow_ofReal hy ((d : ℂ) + (t : ℂ) * Complex.I)
      rwa [hre, mul_comm d _] at h
    have e1 : ‖(y : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I)
        / ((d : ℂ) + (t : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * d) * (1 / ‖(d : ℂ) + (t : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * d) / |d|
        = Real.exp (Real.log y * d) * (1 / |d|) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le (abs_pos.mpr hd) hds
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun _ => Real.exp (Real.log y * d) / |d|)
    hab (Filter.Eventually.of_forall fun t _ => hpt t)
    (continuous_const.intervalIntegrable _ _)
  have hval : ∫ t : ℝ in (-T)..T, Real.exp (Real.log y * d) / |d|
      = 2 * T * (Real.exp (Real.log y * d) / |d|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hval] at hInt
  exact hInt

/-- Left-side corollary: `d = -U`. -/
theorem vert_side_bound_left {y U T : ℝ} (hy : 0 < y) (hU : 0 < U) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * (-U)) / U) := by
  have h := vert_side_bound (d := -U) hy (ne_of_lt (neg_lt_zero.mpr hU)) hT
  rwa [abs_neg, abs_of_pos hU] at h

/-- Right-side corollary: `d = U`. -/
theorem vert_side_bound_right {y U T : ℝ} (hy : 0 < y) (hU : 0 < U) (hT : 0 < T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * T * (Real.exp (Real.log y * U) / U) := by
  have h := vert_side_bound (d := U) hy (ne_of_gt hU) hT
  rwa [abs_of_pos hU] at h

/-- Rectangle identity for `y^s/s` with the pole inside (`y > 1` case). -/
theorem rect_identity_gt_one {y U c T : ℝ} (hy : 0 < y) (hU : 0 < U) (hc : 0 < c)
    (hT : 0 < T) :
    (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      + Complex.I * ((∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        - (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      = 2 * Real.pi * Complex.I := by
  have hbot : ∀ x : ℝ, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have htop : ∀ x : ℝ, ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have hright : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hc]
  have hleft : ∀ t : ℝ, (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hU]
  have hRcont : Continuous (perronRemainder y) :=
    (perronRemainder_differentiable y).continuous
  have hsplit_b : (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in (-U)..c, perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in (-U)..c, (1 : ℂ) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (hbot x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => hbot x)).intervalIntegrable _ _
  have hsplit_t : (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in (-U)..c, perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in (-U)..c, (1 : ℂ) / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (htop x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => htop x)).intervalIntegrable _ _
  have hsplit_r : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I)
          + 1 / ((c : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hright t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hright t)).intervalIntegrable _ _
  have hsplit_l : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          + 1 / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hleft t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hleft t)).intervalIntegrable _ _
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronRemainder y) (Complex.mk (-U) (-T)) (Complex.mk c T)
    ((perronRemainder_differentiable y).differentiableOn)
  have hR' : (∫ x : ℝ in (-U)..c,
          perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in (-U)..c,
          perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        - Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = 0 := hR
  have h1 := boundary_rect_one_div (a := -U) (b := c)
    (neg_lt_zero.mpr hU) hc hT
  rw [← Complex.ofReal_neg] at h1
  rw [hsplit_b, hsplit_t, hsplit_r, hsplit_l]
  simp only [smul_eq_mul] at hR'
  linear_combination hR' + h1

/-- Horizontal side bound over `[c, U]`, exact value (no sign hypothesis on `L`). -/
theorem horiz_side_bound_exact {y U c T e : ℝ} (hy : 0 < y)
    (hcU : c ≤ U) (hT : 0 < T) (he : e = T ∨ e = -T) (hL : Real.log y ≠ 0) :
    ‖∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T := by
  have hpt : ∀ x : ℝ, ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
      / ((x : ℂ) + (e : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log y * x) / T := by
    intro x
    have hre : ((x : ℂ) + (e : ℂ) * Complex.I).re = x := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    have him : |(((x : ℂ) + (e : ℂ) * Complex.I).im)| = T := by
      have him' : ((x : ℂ) + (e : ℂ) * Complex.I).im = e := by
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      rw [him']
      rcases he with rfl | rfl
      · exact abs_of_pos hT
      · rw [abs_neg]; exact abs_of_pos hT
    have hTs : T ≤ ‖(x : ℂ) + (e : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [him] at h
    have hnorm : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) := by
      have h := norm_cpow_ofReal hy ((x : ℂ) + (e : ℂ) * Complex.I)
      rwa [hre, mul_comm x _] at h
    have e1 : ‖(y : ℂ) ^ ((x : ℂ) + (e : ℂ) * Complex.I)
        / ((x : ℂ) + (e : ℂ) * Complex.I)‖
        = Real.exp (Real.log y * x) * (1 / ‖(x : ℂ) + (e : ℂ) * Complex.I‖) := by
      rw [norm_div, hnorm, div_eq_mul_one_div]
    have e2 : Real.exp (Real.log y * x) / T
        = Real.exp (Real.log y * x) * (1 / T) := div_eq_mul_one_div _ _
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact one_div_le_one_div_of_le hT hTs
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun x => Real.exp (Real.log y * x) / T)
    hcU (Filter.Eventually.of_forall fun x _ => hpt x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
      |>.intervalIntegrable _ _)
  have hval : ∫ x : ℝ in c..U, Real.exp (Real.log y * x) / T
      = (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T := by
    have hfun : (fun x => Real.exp (Real.log y * x) / T)
        = fun x => (1 / T) * Real.exp (Real.log y * x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul hL]
    ring
  rw [hval] at hInt
  exact hInt

/-- Rectangle identity for `y^s/s` with the pole outside (`y < 1` case). -/
theorem rect_identity_lt_one {y U c T : ℝ} (hy : 0 < y) (hcU : c < U) (hc : 0 < c)
    (hT : 0 < T) :
    (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      + Complex.I * ((∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        - (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)))
      = 0 := by
  have hU : 0 < U := lt_trans hc hcU
  have hbot : ∀ x : ℝ, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have htop : ∀ x : ℝ, ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h2
    linarith [hT]
  have hright : ∀ t : ℝ, (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hU]
  have hleft : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h2
    linarith [hc]
  have hRcont : Continuous (perronRemainder y) :=
    (perronRemainder_differentiable y).continuous
  have hsplit_b : (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in c..U, perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in c..U, (1 : ℂ) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (hbot x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => hbot x)).intervalIntegrable _ _
  have hsplit_t : (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
        / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in c..U, perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + (∫ x : ℝ in c..U, (1 : ℂ) / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) := by
    have hfun : (fun (x : ℝ) => (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        = fun (x : ℝ) => perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          + 1 / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) :=
      funext fun x => cpow_div_eq_remainder_add hy (htop x)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (Complex.continuous_ofReal.add
        (continuous_const.mul continuous_const)) (fun x => htop x)).intervalIntegrable _ _
  have hsplit_r : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          + 1 / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hright t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hright t)).intervalIntegrable _ _
  have hsplit_l : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t : ℝ in (-T)..T, perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun (t : ℝ) => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I))
        = fun (t : ℝ) => perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I)
          + 1 / ((c : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => cpow_div_eq_remainder_add hy (hleft t)
    rw [hfun, intervalIntegral.integral_add]
    · exact (hRcont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    · exact (Continuous.div continuous_const (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))
        (fun t => hleft t)).intervalIntegrable _ _
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronRemainder y) (Complex.mk c (-T)) (Complex.mk U T)
    ((perronRemainder_differentiable y).differentiableOn)
  have hR' : (∫ x : ℝ in c..U,
          perronRemainder y ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in c..U,
          perronRemainder y ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        - Complex.I • (∫ t : ℝ in (-T)..T,
          perronRemainder y ((c : ℂ) + (t : ℂ) * Complex.I))
        = 0 := hR
  have h1 := boundary_rect_one_div_outside (a := c) (b := U) hc hcU.le hT
  rw [← Complex.ofReal_neg] at h1
  rw [hsplit_b, hsplit_t, hsplit_r, hsplit_l]
  simp only [smul_eq_mul] at hR'
  linear_combination hR' + h1

/-- Truncated Perron bound for `y > 1`. -/
theorem perron_bound_gt_one {y c T : ℝ} (hy : 0 < y) (hy1 : 1 < y)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - 1‖ ≤ Real.exp (Real.log y * c) / Real.log y / T / Real.pi := by
  have hL : 0 < Real.log y := Real.log_pos hy1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2 : ‖(2:ℂ)‖ = 2 := by
    have hcast : (2:ℂ) = ((2:ℝ):ℂ) := by exact_mod_cast rfl
    rw [hcast]
    calc ‖((2:ℝ):ℂ)‖ = |(2:ℝ)| := RCLike.norm_ofReal 2
      _ = 2 := by norm_num
  have hpiN : ‖((Real.pi:ℝ):ℂ)‖ = Real.pi := by
    calc ‖((Real.pi:ℝ):ℂ)‖ = |Real.pi| := RCLike.norm_ofReal Real.pi
      _ = Real.pi := abs_of_pos Real.pi_pos
  have h2piN : ‖((2:ℂ) * Real.pi)‖ = 2 * Real.pi := by
    rw [norm_mul, h2, hpiN]
  have h2piI : ‖((2:ℂ) * Real.pi) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, h2piN, Complex.norm_I, mul_one]
  have hR : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = 2 * Real.pi * perronKernel y c T := by
    have hKdef : perronKernel y c T = (1 / (2 * Real.pi))
        * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)) := rfl
    have hpi : ((2:ℂ) * Real.pi) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hKdef, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have heqU : ∀ U : ℝ,
      (Real.exp (Real.log y * c) / Real.log y / T
        + Real.exp (Real.log y * c) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * (-U)) / U)) / (2 * Real.pi)
      = Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
    intro U; ring
  have hperU : ∀ U : ℝ, 1 ≤ U → ‖perronKernel y c T - 1‖
      ≤ Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
    intro U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hrect := rect_identity_gt_one hy hU hc hT
    have hRsmul : Complex.I
          * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / ((c : ℂ) + (t : ℂ) * Complex.I))
        = Complex.I * (2 * Real.pi * perronKernel y c T) := by rw [hR]
    have hKey : ((2:ℂ) * Real.pi * Complex.I) * (perronKernel y c T - 1)
        = ((∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
          + Complex.I * (∫ t : ℝ in (-T)..T,
            (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination hrect - hRsmul
    have hnorm : 2 * Real.pi * ‖perronKernel y c T - 1‖
        ≤ ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
      have h := congrArg (fun z : ℂ => ‖z‖) hKey
      change ‖2 * ↑Real.pi * Complex.I * (perronKernel y c T - 1)‖ = _ at h
      rw [norm_mul, h2piI] at h
      rw [h]
      have a : ‖((∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
            - (∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖
          ≤ ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
            + ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ :=
        norm_sub_le _ _
      have b : ‖Complex.I * (∫ t : ℝ in (-T)..T,
              (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (add_le_add a b)
    have hTle : ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
        ≤ Real.exp (Real.log y * c) / Real.log y / T :=
      horiz_side_bound_gt_one hy hy1 hU hc hT (Or.inl rfl)
    have hBle : ‖(∫ x : ℝ in (-U)..c, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
        ≤ Real.exp (Real.log y * c) / Real.log y / T :=
      horiz_side_bound_gt_one hy hy1 hU hc hT (Or.inr rfl)
    have hVle : ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 2 * T * (Real.exp (Real.log y * (-U)) / U) :=
      vert_side_bound_left hy hU hT
    have hdiv : ‖perronKernel y c T - 1‖
        ≤ (Real.exp (Real.log y * c) / Real.log y / T
          + Real.exp (Real.log y * c) / Real.log y / T
          + 2 * T * (Real.exp (Real.log y * (-U)) / U)) / (2 * Real.pi) := by
      rw [le_div_iff₀ h2pi, mul_comm]
      refine hnorm.trans ?_
      exact add_le_add (add_le_add hTle hBle) hVle
    rw [heqU U] at hdiv
    exact hdiv
  have hUL : Filter.Tendsto (fun U : ℝ => U * Real.log y) Filter.atTop
      Filter.atTop := by
    have h := Filter.Tendsto.const_mul_atTop hL (tendsto_id (x := Filter.atTop))
    have hform2 : (fun U : ℝ => U * Real.log y)
        = fun U => Real.log y * id U := by
      funext U; simp [mul_comm]
    rw [hform2]; exact h
  have hexp2 : Filter.Tendsto (fun U : ℝ => Real.exp (Real.log y * (-U)))
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun U : ℝ => Real.exp (-(U * Real.log y)))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hUL
    have hcongr : (fun U : ℝ => Real.exp (Real.log y * (-U)))
        = fun U => Real.exp (-(U * Real.log y)) := by
      funext U; congr 1; ring
    rw [hcongr]; exact hexp
  have hB2 : Filter.Tendsto (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / Real.pi)
      Filter.atTop (𝓝 0) := by
    have hform : (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / Real.pi)
        = fun U => (T / Real.pi) * Real.exp (Real.log y * (-U)) := by
      funext U; ring
    rw [hform]
    have hmul := Filter.Tendsto.const_mul (T / Real.pi) hexp2
    simpa using hmul
  have he0 : Filter.Tendsto
      (fun U : ℝ => T * Real.exp (Real.log y * (-U)) / (U * Real.pi))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB2
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hnn : 0 ≤ T * Real.exp (Real.log y * (-U)) / (U * Real.pi) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hform3 : T * Real.exp (Real.log y * (-U)) / (U * Real.pi)
        = (T * Real.exp (Real.log y * (-U)) / Real.pi) / U := by ring
    rw [hform3]
    apply div_le_self _ hU1
    positivity
  have hCg : Filter.Tendsto
      (fun U : ℝ => Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi))
      Filter.atTop
      (𝓝 (Real.exp (Real.log y * c) / Real.log y / T / Real.pi)) := by
    have h := (tendsto_const_nhds (x := Real.exp (Real.log y * c) / Real.log y / T
      / Real.pi)).add he0
    simpa using h
  have hCf : Filter.Tendsto (fun _ : ℝ => ‖perronKernel y c T - 1‖) Filter.atTop
      (𝓝 ‖perronKernel y c T - 1‖) := tendsto_const_nhds
  have hle : (fun _ : ℝ => ‖perronKernel y c T - 1‖) ≤ᶠ[Filter.atTop]
      (fun U : ℝ => Real.exp (Real.log y * c) / Real.log y / T / Real.pi
        + T * Real.exp (Real.log y * (-U)) / (U * Real.pi)) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    exact hperU U hU1
  exact le_of_tendsto_of_tendsto hCf hCg hle

/-- Truncated Perron bound for `y < 1`. -/
theorem perron_bound_lt_one {y c T : ℝ} (hy : 0 < y) (hylt : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T‖ ≤ Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
  have hL : Real.log y < 0 := Real.log_neg hy hylt
  have hLne : Real.log y ≠ 0 := ne_of_lt hL
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2 : ‖(2:ℂ)‖ = 2 := by
    have hcast : (2:ℂ) = ((2:ℝ):ℂ) := by exact_mod_cast rfl
    rw [hcast]
    calc ‖((2:ℝ):ℂ)‖ = |(2:ℝ)| := RCLike.norm_ofReal 2
      _ = 2 := by norm_num
  have hpiN : ‖((Real.pi:ℝ):ℂ)‖ = Real.pi := by
    calc ‖((Real.pi:ℝ):ℂ)‖ = |Real.pi| := RCLike.norm_ofReal Real.pi
      _ = Real.pi := abs_of_pos Real.pi_pos
  have h2piN : ‖((2:ℂ) * Real.pi)‖ = 2 * Real.pi := by
    rw [norm_mul, h2, hpiN]
  have h2piI : ‖((2:ℂ) * Real.pi) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, h2piN, Complex.norm_I, mul_one]
  have hR : (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        / ((c : ℂ) + (t : ℂ) * Complex.I))
      = 2 * Real.pi * perronKernel y c T := by
    have hKdef : perronKernel y c T = (1 / (2 * Real.pi))
        * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)) := rfl
    have hpi : ((2:ℂ) * Real.pi) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hKdef, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hperU : ∀ U : ℝ, max c 1 < U → ‖perronKernel y c T‖
      ≤ ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi) := by
    intro U hmaxU
    have hcU : c < U := lt_of_le_of_lt (le_max_left _ _) hmaxU
    have hU : 0 < U := lt_trans hc hcU
    have hrect := rect_identity_lt_one hy hcU hc hT
    have hRsmul : Complex.I
          * (∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / ((c : ℂ) + (t : ℂ) * Complex.I))
        = Complex.I * (2 * Real.pi * perronKernel y c T) := by rw [hR]
    have hKey : ((2:ℂ) * Real.pi * Complex.I) * perronKernel y c T
        = ((∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
          - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)))
          + Complex.I * (∫ t : ℝ in (-T)..T,
            (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination -hrect - hRsmul
    have hnorm : 2 * Real.pi * ‖perronKernel y c T‖
        ≤ ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
            / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
          + ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
      have h := congrArg (fun z : ℂ => ‖z‖) hKey
      change ‖2 * ↑Real.pi * Complex.I * perronKernel y c T‖ = _ at h
      rw [norm_mul, h2piI] at h
      rw [h]
      have a : ‖((∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
            - (∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)))‖
          ≤ ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
            + ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
              / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖ :=
        norm_sub_le _ _
      have b : ‖Complex.I * (∫ t : ℝ in (-T)..T,
              (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (add_le_add a b)
    have hBle : ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
        ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
          / Real.log y / T :=
      horiz_side_bound_exact hy hcU.le hT (Or.inr rfl) hLne
    have hTle : ‖(∫ x : ℝ in c..U, (y : ℂ) ^ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
          / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
        ≤ (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
          / Real.log y / T :=
      horiz_side_bound_exact hy hcU.le hT (Or.inl rfl) hLne
    have hVle : ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          / (((U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 2 * T * (Real.exp (Real.log y * U) / U) :=
      vert_side_bound_right hy hU hT
    have hdiv : ‖perronKernel y c T‖
        ≤ ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
          + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
          + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi) := by
      rw [le_div_iff₀ h2pi, mul_comm]
      refine hnorm.trans ?_
      exact add_le_add (add_le_add hBle hTle) hVle
    exact hdiv
  have hUL' : Filter.Tendsto (fun U : ℝ => (-Real.log y) * U) Filter.atTop
      Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hL) (tendsto_id (x := Filter.atTop))
  have hexpU : Filter.Tendsto (fun U : ℝ => Real.exp (Real.log y * U))
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto
        (fun U : ℝ => Real.exp (-((-Real.log y) * U))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hUL'
    have hcongr : (fun U : ℝ => Real.exp (Real.log y * U))
        = fun U => Real.exp (-((-Real.log y) * U)) := by
      funext U; congr 1; ring
    rw [hcongr]; exact hexp
  have hB : Filter.Tendsto
      (fun U : ℝ => (Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T) Filter.atTop
      (𝓝 ((0 - Real.exp (Real.log y * c)) / Real.log y / T)) :=
    ((hexpU.sub_const _).div_const _).div_const _
  have hbU : Filter.Tendsto (fun U : ℝ => 2 * T * Real.exp (Real.log y * U))
      Filter.atTop (𝓝 0) := by
    have hmul := Filter.Tendsto.const_mul (2 * T) hexpU
    simpa using hmul
  have hV : Filter.Tendsto (fun U : ℝ => 2 * T * (Real.exp (Real.log y * U) / U))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbU
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with U hU1
    have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
    have hnn : 0 ≤ 2 * T * (Real.exp (Real.log y * U) / U) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : Real.exp (Real.log y * U) / U ≤ Real.exp (Real.log y * U) :=
      div_le_self (Real.exp_nonneg _) hU1
    apply mul_le_mul_of_nonneg_left hle
    positivity
  have hg : Filter.Tendsto
      (fun U : ℝ => ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi)) Filter.atTop
      (𝓝 (((0 - Real.exp (Real.log y * c)) / Real.log y / T
        + (0 - Real.exp (Real.log y * c)) / Real.log y / T + 0) / (2 * Real.pi))) :=
    (((hB.add hB).add hV).div_const _)
  have hC0 : (((0 - Real.exp (Real.log y * c)) / Real.log y / T
        + (0 - Real.exp (Real.log y * c)) / Real.log y / T + 0) / (2 * Real.pi))
      = Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
    rw [abs_of_neg hL]
    ring
  rw [hC0] at hg
  have hCf : Filter.Tendsto (fun _ : ℝ => ‖perronKernel y c T‖) Filter.atTop
      (𝓝 ‖perronKernel y c T‖) := tendsto_const_nhds
  have hle : (fun _ : ℝ => ‖perronKernel y c T‖) ≤ᶠ[Filter.atTop]
      (fun U : ℝ => ((Real.exp (Real.log y * U) - Real.exp (Real.log y * c))
        / Real.log y / T
        + (Real.exp (Real.log y * U) - Real.exp (Real.log y * c)) / Real.log y / T
        + 2 * T * (Real.exp (Real.log y * U) / U)) / (2 * Real.pi)) := by
    filter_upwards [Filter.eventually_ge_atTop (max c 1 + 1)] with U hU
    have hmax : max c 1 < U := lt_of_lt_of_le (lt_add_one _) hU
    exact hperU U hmax
  exact le_of_tendsto_of_tendsto hCf hg hle

/-- Truncated Perron formula with explicit Schoenfeld-shape error bound. -/
theorem perron_bound {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - (if 1 < y then (1:ℂ) else 0)‖
      ≤ Real.exp (Real.log y * c) / |Real.log y| / T / Real.pi := by
  rcases lt_or_gt_of_ne hy1 with h | h
  · rw [if_neg (not_lt.mpr h.le), sub_zero]
    exact perron_bound_lt_one hy h hc hT
  · rw [if_pos h, abs_of_pos (Real.log_pos h)]
    exact perron_bound_gt_one hy h hc hT

end PerronKernel

/- Source: Analysis/LaplaceTransform/Basic.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# One-sided Laplace transform

This file defines the convergence predicate, the one-sided Laplace transform, and the
packaged `HasLaplace` relation, following Mathlib's `MellinConvergent` / `mellin` /
`HasMellin` pattern with the domain restricted to the open ray `Set.Ioi 0`.

This stage provides only the basic definitions; further API is out of scope.

## Main definitions

* `LaplaceConvergent`
* `laplace`
* `HasLaplace`
-/


open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Laplace convergence: the one-sided Laplace integrand is integrable on `Set.Ioi 0`.

ATLAS `NumberTheoryI` Definition 16.9 introduces the Laplace transform for real-valued
functions; here functions are complex-valued (or complex Banach-valued), and the source's
real-valued case is covered by coercion. -/
def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • f t) (Set.Ioi 0)

/-- One-sided Laplace transform, defined unconditionally as the set integral over
`Set.Ioi 0`; no convergence hypothesis is imposed here (see `LaplaceConvergent`). -/
noncomputable def laplace (f : ℝ → E) (s : ℂ) : E :=
  ∫ t : ℝ in Set.Ioi 0, Complex.exp (-s * (t : ℂ)) • f t

/-- `HasLaplace f s v` packages Laplace convergence at `s` with the value
`laplace f s`. -/
def HasLaplace (f : ℝ → E) (s : ℂ) (v : E) : Prop :=
  LaplaceConvergent f s ∧ laplace f s = v

/- Source: Analysis/LaplaceTransform/ExponentialBound.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Laplace convergence and holomorphy from exponential bounds

Let `f : ℝ → E` satisfy `‖f t‖ ≤ C * Real.exp (a * t)` for `t ≥ 0`.
This file shows Laplace convergence for `s.re > a` and holomorphy on
`{s | a < s.re}`. Measurability on `volume.restrict (Set.Ioi 0)` is an
explicit hypothesis: Lean's totalized integral would otherwise make the
Laplace integral vanish on the nonmeasurable branch, giving vacuous
holomorphy. Only the genuine measurable branch is proved here.

## ATLAS source correspondence

ATLAS item `NumberTheoryI:N320` (ATLAS Definition 16.9), defined in
`Atlas/NumberTheoryI/targets.yaml` (lines 2242--2248), with implementation/proof
context in `Atlas/NumberTheoryI/code/LaplaceTransform.lean` (lines 15--16) and
`Atlas/NumberTheoryI/code/PNT.lean` (lines 314--444). Authored by Muse Spark 1.3.

The motivating source is Andrew V. Sutherland, *18.785 Number Theory I*, Lecture 16,
[Lemma 16.10](https://math.mit.edu/classes/18.785/2021fa/LectureNotes16.pdf#page=6).
It invokes Definition 16.9: if a real-valued function has exponential growth
`h(t) = O(exp(c t))`, then its positive-ray Laplace transform is holomorphic on
`Re(s) > c`.  For `h(t) = ϑ(exp t)`, Lemma 16.7 supplies `h(t) = O(exp t)`,
giving holomorphy on `Re(s) > 1`.

Source-to-API map: ATLAS N320 is implemented by
`laplaceConvergent_of_isBigO_exp` (convergence for `a < s.re`) and
`differentiableOn_laplace_of_isBigO_exp` (holomorphy on `{s | a < s.re}`).
These two APIs together are not a literal full target; they are a corrected,
strengthened-premise formalization of N320's intended convergence/holomorphy
claim. Both carry the strengthened assumption `LocallyIntegrableOn f (Set.Ici 0)`,
which explicitly repairs the missing endpoint condition, since the source's
open-positive-ray (piecewise continuity on `ℝ_{>0}`) wording does not control the
singularity at zero. This is not a literal proof of the under-specified source
wording.

The public theorems below isolate and strengthen precisely that analytic step.

* `laplaceConvergent_of_norm_le_exp` replaces big-O notation by an explicit bound
  `‖f t‖ ≤ C exp(a t)` for `t ≥ 0` and proves convergence whenever `a < s.re`.
* `differentiableOn_laplace_of_norm_le_exp` proves holomorphy on the full half-plane
  `{s | a < s.re}` by dominated differentiation.
* `laplaceConvergent_of_isBigO_exp` and `differentiableOn_laplace_of_isBigO_exp`
  are the source-shaped endpoints: from `LocallyIntegrableOn f (Set.Ici 0)` and an
  eventual bound `f =O[atTop] exp (a * t)` they prove convergence and holomorphy.
  The `Ici 0` hypothesis does not restate the source: ATLAS's piecewise continuity
  on `ℝ_{>0}` does not supply near-zero integrability. The counterexample
  `f(t) = 1/t` is piecewise continuous (indeed continuous) on `ℝ_{>0}`, locally
  integrable on `(0, ∞)`, and `O(1)` at infinity, but not integrable at `0`, so
  the open-ray wording alone would be insufficient.

The Lean result allows Banach-space-valued functions `f : ℝ → E`, a genuine
generalization of the source's real-valued statement.  It explicitly assumes
`AEStronglyMeasurable f` on `Set.Ioi 0`, whereas the source's piecewise continuity
implies this measurability.  The positive ray and strict half-plane are unchanged.
The separate prime-sum identity in Lemma 16.10 is handled in `LaplaceTheta`; this module
provides its exponential-bound/holomorphy input.
-/


open MeasureTheory Set Real Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrableOn_mul_exp_neg_Ioi' {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-r * t))
      (Set.Ioi (0 : ℝ)) := by
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  apply integrable_of_isBigO_exp_neg hr2
  · exact (continuous_id.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).continuousOn
  · rw [Asymptotics.isBigO_iff]
    use 2 / r
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht (Real.exp_nonneg _))]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : t ≤ (2 / r) * Real.exp (r / 2 * t) :=
      calc t = (2 / r) * (r / 2 * t) := by field_simp
        _ ≤ (2 / r) * Real.exp (r / 2 * t) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [Real.add_one_le_exp (r / 2 * t)]
    calc t * Real.exp (-r * t)
        = t * (Real.exp (-(r / 2) * t) *
          Real.exp (-(r / 2) * t)) := by
          rw [← Real.exp_add]
          congr 1
          ring_nf
      _ ≤ (2 / r) * Real.exp (r / 2 * t) *
            (Real.exp (-(r / 2) * t) *
              Real.exp (-(r / 2) * t)) := by
          apply mul_le_mul_of_nonneg_right hle
          exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = (2 / r) * (Real.exp (r / 2 * t) *
            Real.exp (-(r / 2) * t)) *
            Real.exp (-(r / 2) * t) := by ring
      _ = 2 / r * Real.exp (-(r / 2) * t) := by
          rw [← Real.exp_add]
          simp only [neg_mul, add_neg_cancel, Real.exp_zero]
          ring

/-- Laplace convergence from an exponential norm bound. -/
theorem laplaceConvergent_of_norm_le_exp
    (f : ℝ → E) (a C : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent f s := by
  unfold LaplaceConvergent
  have hpos : 0 < s.re - a := sub_pos.mpr hs
  have hbound_int :
      IntegrableOn (fun t : ℝ => C * Real.exp (-(s.re - a) * t))
        (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hpos).const_mul C
  have hexp : AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • f t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hexp.smul hf
  apply Integrable.mono hbound_int hmeas
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro t ht
  simp only [Set.mem_Ioi] at ht
  rw [norm_smul, Complex.norm_exp]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by
    simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
  rw [hre]
  calc Real.exp (-s.re * t) * ‖f t‖
      ≤ Real.exp (-s.re * t) * (C * Real.exp (a * t)) :=
        mul_le_mul_of_nonneg_left (hbound t (le_of_lt ht))
          (Real.exp_nonneg _)
    _ = C * Real.exp (-(s.re - a) * t) := by
        rw [show -(s.re - a) * t = -s.re * t + a * t from by ring]
        rw [Real.exp_add]
        ring
    _ ≤ ‖C * Real.exp (-(s.re - a) * t)‖ := by
        rw [Real.norm_of_nonneg
          (mul_nonneg hC (Real.exp_nonneg _))]

/-- Laplace convergence from a source-shaped eventual exponential Big-O bound.

This is the first half of a corrected, strengthened-premise formalization of the
ATLAS N320 intended convergence claim: a locally integrable function with
`f =O[atTop] exp (a * t)` has a convergent Laplace transform for `a < s.re`.
The `LocallyIntegrableOn f (Set.Ici 0)` premise explicitly repairs the missing
endpoint condition: ATLAS's piecewise continuity on `ℝ_{>0}` does not supply
near-zero integrability (counterexample `f(t) = 1/t`); the tail is handled by the
asymptotic integrability API. This is not a literal proof of the under-specified
source wording. -/
theorem laplaceConvergent_of_isBigO_exp
    (f : ℝ → E) (a : ℝ)
    (hloc : LocallyIntegrableOn f (Set.Ici 0))
    (ho : f =O[Filter.atTop] (fun t : ℝ => Real.exp (a * t)))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent f s := by
  unfold LaplaceConvergent
  set r : ℝ := s.re - a with hr_def
  have hr : 0 < r := sub_pos.mpr hs
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp (-s * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hF_loc : LocallyIntegrableOn
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • f t) (Set.Ici 0) :=
    hloc.continuousOn_smul isClosed_Ici.isLocallyClosed hcont_exp.continuousOn
  have hg_ioi : IntegrableOn (fun t : ℝ => Real.exp (-r * t))
      (Set.Ioi (0 : ℝ)) :=
    exp_neg_integrableOn_Ioi 0 hr
  have htail : IntegrableAtFilter (fun t : ℝ => Real.exp (-r * t))
      Filter.atTop volume :=
    (integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp hg_ioi).1
  have hbig : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • f t)
      =O[Filter.atTop] (fun t : ℝ => Real.exp (-r * t)) := by
    rw [Asymptotics.isBigO_iff] at ho ⊢
    obtain ⟨C, hC⟩ := ho
    refine ⟨C, ?_⟩
    filter_upwards [hC] with t ht
    rw [norm_smul, Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by
      simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
    rw [hre]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s.re * t) * ‖f t‖
        ≤ Real.exp (-s.re * t) * (C * Real.exp (a * t)) :=
          mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
      _ = C * Real.exp (-r * t) := by
          rw [hr_def, show -((s.re - a)) * t = -s.re * t + a * t from by ring]
          rw [Real.exp_add]
          ring
  have hIci : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • f t)
      (Set.Ici (0 : ℝ)) :=
    hF_loc.integrableOn_of_isBigO_atTop hbig htail
  exact hIci.mono_set Set.Ioi_subset_Ici_self

/-- Holomorphy of the Laplace transform from an exponential bound. -/
theorem differentiableOn_laplace_of_norm_le_exp
    (f : ℝ → E) (a C : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (a * t))
    [CompleteSpace E] :
    DifferentiableOn ℂ (laplace f) {s | a < s.re} := by
  intro s₀ hs₀
  change a < s₀.re at hs₀
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ_def
  set δ := (s₀.re - a) / 2 with hδ_def
  set b := (s₀.re + a) / 2 with hb_def
  have hδ : 0 < δ := by
    simp only [hδ_def]
    linarith
  have hba : 0 < b - a := by
    simp only [hb_def]
    linarith
  have hball_re : ∀ z ∈ Metric.ball s₀ δ, b ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have habs_re : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hlt : |z.re - s₀.re| < δ := lt_of_le_of_lt habs_re hz
    have hmem := abs_lt.mp hlt
    simp only [hb_def, hδ_def] at hmem ⊢
    linarith [hmem.1, hmem.2]
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • f t) μ := by
    intro z
    have hexp : AEStronglyMeasurable
        (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      apply Continuous.aestronglyMeasurable
      exact Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)
    rw [hμ_def]
    exact hexp.smul hf
  have hF_int : Integrable
      (fun t : ℝ => Complex.exp (-s₀ * (t : ℂ)) • f t) μ := by
    have hconv := laplaceConvergent_of_norm_le_exp f a C hf hC hbound
      (show a < s₀.re from hs₀)
    unfold LaplaceConvergent at hconv
    rw [hμ_def]
    exact hconv
  have hmeas_deriv : AEStronglyMeasurable
      (fun t : ℝ => (-(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))) • f t)
      μ := by
    have hcont : Continuous
        (fun t : ℝ => (-(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))) :
          ℝ → ℂ) := by
      apply Continuous.mul
      · exact Complex.continuous_ofReal.neg
      · exact Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)
    rw [hμ_def]
    exact hcont.aestronglyMeasurable.smul hf
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun (s : ℂ) (t : ℝ) => Complex.exp (-s * (t : ℂ)) • f t)
    (F' := fun (s : ℂ) (t : ℝ) =>
      (-(t : ℂ) * Complex.exp (-s * (t : ℂ))) • f t)
    (bound := fun t : ℝ => C * |t| * Real.exp (-(b - a) * t))
    (s := Metric.ball s₀ δ)
    (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ hδ)
    (Filter.Eventually.of_forall (fun z => hmeas_F z))
    hF_int
    hmeas_deriv
    ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht z hz
    simp only [Set.mem_Ioi] at ht
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by
      simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
    rw [hre]
    have hht : ‖f t‖ ≤ C * Real.exp (a * t) := hbound t (le_of_lt ht)
    have hb : b ≤ z.re := hball_re z hz
    calc |t| * Real.exp (-z.re * t) * ‖f t‖
        ≤ |t| * Real.exp (-b * t) * ‖f t‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp_of_le
              (mul_le_mul_of_nonneg_right (neg_le_neg hb)
                (le_of_lt ht)))
            (abs_nonneg t)
      _ ≤ |t| * Real.exp (-b * t) * (C * Real.exp (a * t)) := by
          apply mul_le_mul_of_nonneg_left hht
          exact mul_nonneg (abs_nonneg t) (Real.exp_nonneg _)
      _ = C * |t| * Real.exp (-(b - a) * t) := by
          rw [show -(b - a) * t = -b * t + a * t from by ring]
          rw [Real.exp_add]
          ring
  · rw [hμ_def]
    change IntegrableOn
      (fun t : ℝ => C * |t| * Real.exp (-(b - a) * t))
      (Set.Ioi (0 : ℝ))
    have h1 : IntegrableOn
        (fun t : ℝ => C * (t * Real.exp (-(b - a) * t)))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_mul_exp_neg_Ioi' hba).const_mul C
    apply h1.congr_fun _ measurableSet_Ioi
    intro t ht
    simp only [Set.mem_Ioi] at ht
    change C * (t * Real.exp (-(b - a) * t)) =
      C * |t| * Real.exp (-(b - a) * t)
    rw [abs_of_pos ht]
    ring
  · apply ae_of_all
    intro t z _
    have h1 : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) z := by
      have hder := (hasDerivAt_neg (𝕜 := ℂ) z).mul_const (t : ℂ)
      simp only [neg_one_mul] at hder
      exact hder
    have h2 := h1.cexp.smul_const (f t)
    have heq : Complex.exp (-z * (t : ℂ)) * (-(t : ℂ)) =
        -(t : ℂ) * Complex.exp (-z * (t : ℂ)) := mul_comm _ _
    rw [heq] at h2
    exact h2

/-- Holomorphy of the Laplace transform from an eventual exponential Big-O bound.

This completes the source-shaped endpoint as a corrected, strengthened-premise
formalization of the ATLAS N320 intended holomorphy claim: with
`LocallyIntegrableOn f (Set.Ici 0)` explicitly repairing the missing endpoint
condition, an eventual bound `f =O[atTop] exp (a * t)` gives holomorphy on
`{s | a < s.re}`. ATLAS's piecewise continuity on `ℝ_{>0}` does not supply
near-zero integrability (counterexample `f(t) = 1/t`). The `Ici 0` hypothesis is
load-bearing: local integrability on the open ray plus an `atTop` bound would not
suffice. This is not a literal proof of the under-specified source wording. -/
theorem differentiableOn_laplace_of_isBigO_exp
    (f : ℝ → E) (a : ℝ)
    (hf : LocallyIntegrableOn f (Set.Ici 0))
    (hO : f =O[Filter.atTop] (fun t : ℝ => Real.exp (a * t)))
    [CompleteSpace E] :
    DifferentiableOn ℂ (laplace f) {s | a < s.re} := by
  intro s₀ hs₀
  change a < s₀.re at hs₀
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ_def
  set δ := (s₀.re - a) / 2 with hδ_def
  set b := (s₀.re + a) / 2 with hb_def
  have hδ : 0 < δ := by
    simp only [hδ_def]
    linarith
  have hab : a < b := by
    simp only [hb_def]
    linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hball_re : ∀ z ∈ Metric.ball s₀ δ, b ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have habs_re : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hlt : |z.re - s₀.re| < δ := lt_of_le_of_lt habs_re hz
    have hmem := abs_lt.mp hlt
    simp only [hb_def, hδ_def] at hmem ⊢
    linarith [hmem.1, hmem.2]
  have hfIoi : LocallyIntegrableOn f (Set.Ioi (0 : ℝ)) :=
    hf.mono_set Set.Ioi_subset_Ici_self
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • f t) μ := by
    intro z
    have hexp : AEStronglyMeasurable
        (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      apply Continuous.aestronglyMeasurable
      exact Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)
    rw [hμ_def]
    exact hexp.smul hfIoi.aestronglyMeasurable
  have hF_int : Integrable
      (fun t : ℝ => Complex.exp (-s₀ * (t : ℂ)) • f t) μ := by
    have hconv := laplaceConvergent_of_isBigO_exp f a hf hO
      (show a < s₀.re from hs₀)
    unfold LaplaceConvergent at hconv
    rw [hμ_def]
    exact hconv
  have hmeas_deriv : AEStronglyMeasurable
      (fun t : ℝ => (-(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))) • f t)
      μ := by
    have hcont : Continuous
        (fun t : ℝ => (-(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))) :
          ℝ → ℂ) := by
      apply Continuous.mul
      · exact Complex.continuous_ofReal.neg
      · exact Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)
    rw [hμ_def]
    exact hcont.aestronglyMeasurable.smul hfIoi.aestronglyMeasurable
  have hB_loc : LocallyIntegrableOn
      (fun t : ℝ => |t| * Real.exp (-b * t) * ‖f t‖) (Set.Ici 0) := by
    have hcont : ContinuousOn (fun t : ℝ => |t| * Real.exp (-b * t))
        (Set.Ici (0 : ℝ)) :=
      (continuous_abs.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).continuousOn
    exact hf.norm.continuousOn_mul hcont isClosed_Ici.isLocallyClosed
  have hcomp_int : IntegrableAtFilter
      (fun t : ℝ => t * Real.exp (-(b - a) * t)) Filter.atTop volume :=
    (integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp
      (integrableOn_mul_exp_neg_Ioi' hba)).1
  have hbig : (fun t : ℝ => |t| * Real.exp (-b * t) * ‖f t‖)
      =O[Filter.atTop]
      (fun t : ℝ => t * Real.exp (-(b - a) * t)) := by
    rw [Asymptotics.isBigO_iff] at hO ⊢
    obtain ⟨C, hC⟩ := hO
    refine ⟨C, ?_⟩
    filter_upwards [hC, Filter.eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at ht
    show ‖|t| * Real.exp (-b * t) * ‖f t‖‖ ≤
      C * ‖t * Real.exp (-(b - a) * t)‖
    have hnn : 0 ≤ |t| * Real.exp (-b * t) * ‖f t‖ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
        (norm_nonneg _)
    have hnn2 : 0 ≤ t * Real.exp (-(b - a) * t) :=
      mul_nonneg ht0 (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      Real.norm_eq_abs, abs_of_nonneg hnn2, abs_of_nonneg ht0]
    calc t * Real.exp (-b * t) * ‖f t‖
        ≤ t * Real.exp (-b * t) * (C * Real.exp (a * t)) :=
          mul_le_mul_of_nonneg_left ht
            (mul_nonneg ht0 (Real.exp_nonneg _))
      _ = C * (t * Real.exp (-(b - a) * t)) := by
          rw [show -(b - a) * t = -b * t + a * t from by ring]
          rw [Real.exp_add]
          ring
  have hbound_int : Integrable
      (fun t : ℝ => |t| * Real.exp (-b * t) * ‖f t‖) μ := by
    rw [hμ_def]
    exact (hB_loc.integrableOn_of_isBigO_atTop hbig hcomp_int).mono_set
      Set.Ioi_subset_Ici_self
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun (s : ℂ) (t : ℝ) => Complex.exp (-s * (t : ℂ)) • f t)
    (F' := fun (s : ℂ) (t : ℝ) =>
      (-(t : ℂ) * Complex.exp (-s * (t : ℂ))) • f t)
    (bound := fun t : ℝ => |t| * Real.exp (-b * t) * ‖f t‖)
    (s := Metric.ball s₀ δ)
    (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ hδ)
    (Filter.Eventually.of_forall (fun z => hmeas_F z))
    hF_int
    hmeas_deriv
    ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht z hz
    simp only [Set.mem_Ioi] at ht
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by
      simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
    rw [hre]
    have hb : b ≤ z.re := hball_re z hz
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp_of_le
          (mul_le_mul_of_nonneg_right (neg_le_neg hb) (le_of_lt ht)))
        (abs_nonneg t))
      (norm_nonneg _)
  · exact hbound_int
  · apply ae_of_all
    intro t z _
    have h1 : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) z := by
      have hder := (hasDerivAt_neg (𝕜 := ℂ) z).mul_const (t : ℂ)
      simp only [neg_one_mul] at hder
      exact hder
    have h2 := h1.cexp.smul_const (f t)
    have heq : Complex.exp (-z * (t : ℂ)) * (-(t : ℂ)) =
        -(t : ℂ) * Complex.exp (-z * (t : ℂ)) := mul_comm _ _
    rw [heq] at h2
    exact h2

/- Source: Analysis/LaplaceTransform/NewmanTauberian.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Newman's Tauberian theorem

Newman's analytic (Tauberian) theorem for a bounded measurable function whose Laplace
transform extends analytically to the closed right half-plane. Following D. J. Newman,
"Simple analytic proof of the prime number theorem", Amer. Math. Monthly 87 (1980)
693–696, in the form of D. Zagier, "Newman's short proof of the prime number theorem",
Amer. Math. Monthly 104 (1997) 705–708.
-/


open Filter MeasureTheory Set Topology

/-- Newman kernel `k_R(z) = (1 + z^2 / R^2) / z`. At `z = 0` this is junk (0). -/
private noncomputable def newman_kernel (R : ℝ) (z : ℂ) : ℂ :=
  (1 + z ^ 2 / (R : ℂ) ^ 2) / z

/-- Partial Laplace transform `g_T(z) = ∫ t in 0..T, exp(-z t) * f t`. -/
private noncomputable def newman_partial (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * f t

/-- Rectangle boundary expression in Mathlib Cauchy-Goursat shape. -/
private noncomputable def newman_rect (Φ : ℂ → ℂ) (a b R : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
    - (∫ x : ℝ in a..b, Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
    + Complex.I • (∫ y : ℝ in (-R)..R, Φ ((b : ℂ) + (y : ℂ) * Complex.I))
    - Complex.I • (∫ y : ℝ in (-R)..R, Φ ((a : ℂ) + (y : ℂ) * Complex.I))

/-- Right part of the split rectangle. -/
private noncomputable def newman_JR (Φ : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x : ℝ in (0 : ℝ)..R, Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
    - (∫ x : ℝ in (0 : ℝ)..R, Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
    + Complex.I • (∫ y : ℝ in (-R)..R, Φ ((R : ℂ) + (y : ℂ) * Complex.I))

/-- Left part of the split rectangle (at `Re z = -δ`). -/
private noncomputable def newman_JL (Φ : ℂ → ℂ) (δ R : ℝ) : ℂ :=
  (∫ x : ℝ in (-δ)..(0 : ℝ), Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
    - (∫ x : ℝ in (-δ)..(0 : ℝ), Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
    - Complex.I • (∫ y : ℝ in (-R)..R, Φ (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))

/-- Far-left part (at `Re z = -R`). -/
private noncomputable def newman_JF (Φ : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x : ℝ in (-R)..(0 : ℝ), Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
    - (∫ x : ℝ in (-R)..(0 : ℝ), Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
    - Complex.I • (∫ y : ℝ in (-R)..R, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))

/-- Kernel bound on horizontal sides. -/
private lemma newman_kernel_norm_horizontal (R x : ℝ) (hR : 0 < R) (s : ℝ)
    (hs : s = R ∨ s = -R) :
    ‖newman_kernel R ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 2 * |x| / R ^ 2 := by
  have hss : s ^ 2 = R ^ 2 := by
    rcases hs with rfl | rfl
    · ring
    · ring
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR
  have hs0 : s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact ne_of_gt hR
    · exact ne_of_lt (by linarith)
  set z : ℂ := (x : ℂ) + (s : ℂ) * Complex.I with hz
  have hsim : z.im = s := by simp [hz]
  have hz0 : z ≠ 0 := by
    intro h0
    apply hs0
    have hcon := congrArg Complex.im h0
    simpa [hsim] using hcon
  have hnormz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- Key identity: `R^2 + z^2 = x * (x + 2 * s * I)`, since `s^2 = R^2`.
  have hcast2 : ((s : ℂ)) ^ 2 = ((R : ℂ)) ^ 2 := by
    have h : ((s ^ 2 : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by rw [hss]
    push_cast at h
    exact h
  have h2 : ((R : ℝ) : ℂ) ^ 2 + z ^ 2
      = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * Complex.I) := by
    simp only [hz]
    linear_combination ((R : ℝ) : ℂ) ^ 2 * Complex.I_mul_I
      + (Complex.I * Complex.I) * hcast2
  have key : 1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2
      = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * Complex.I) / ((R : ℝ) : ℂ) ^ 2 := by
    have hR2 : ((R : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hRc
    field_simp
    linear_combination h2
  -- `‖x + 2 s I‖ ≤ 2 ‖z‖`, by comparing squares.
  have hsq : ‖(x : ℂ) + 2 * (s : ℂ) * Complex.I‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have e1 : ‖(x : ℂ) + 2 * (s : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + (2 * s) ^ 2 := by
      have hshape : (x : ℂ) + 2 * (s : ℂ) * Complex.I
          = (x : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hshape, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have e2 : (2 * ‖z‖) ^ 2 = 4 * (x ^ 2 + s ^ 2) := by
      have hzshape : z = (x : ℂ) + ((s : ℝ) : ℂ) * Complex.I := rfl
      rw [hzshape, Complex.norm_add_mul_I]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [e1, e2, hss]
    nlinarith [sq_nonneg x]
  have hle : ‖(x : ℂ) + 2 * (s : ℂ) * Complex.I‖ ≤ 2 * ‖z‖ := by
    have hnn : 0 ≤ (2 : ℝ) * ‖z‖ := by positivity
    have habs : |‖(x : ℂ) + 2 * (s : ℂ) * Complex.I‖| ≤ 2 * ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq hsq hnn
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  -- Divide through by `‖z‖`.
  have hR2pos : (0 : ℝ) < R ^ 2 := by positivity
  have hnormR2 : ‖((R : ℝ) : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow]
    simp [Complex.norm_real, abs_of_pos hR]
  unfold newman_kernel
  rw [key, norm_div, norm_div, hnormR2, norm_mul, Complex.norm_real,
    div_div, div_le_iff₀ (mul_pos hR2pos hnormz)]
  have hrw : 2 * |x| / R ^ 2 * (R ^ 2 * ‖z‖) = |x| * (2 * ‖z‖) := by
    field_simp
  rw [hrw]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg x)

/-- Kernel bound on vertical sides. -/
private lemma newman_kernel_norm_vertical (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hlo : R ≤ ‖z‖) (hhi : ‖z‖ ≤ 2 * R) :
    ‖newman_kernel R z‖ ≤ 3 / R := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hR2pos : (0 : ℝ) < R ^ 2 := by positivity
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlo
    linarith
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hRne
  have hR2 : ((R : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  have hnormR2 : ‖((R : ℝ) : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow]
    simp [Complex.norm_real, abs_of_pos hR]
  have hsplit : newman_kernel R z = 1 / z + z / ((R : ℝ) : ℂ) ^ 2 := by
    unfold newman_kernel
    field_simp
  have e1 : ‖(1 : ℂ) / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
  have e2 : ‖z / ((R : ℝ) : ℂ) ^ 2‖ = ‖z‖ / R ^ 2 := by
    rw [norm_div, hnormR2]
  have g1 : 1 / ‖z‖ ≤ 1 / R := one_div_le_one_div_of_le hR hlo
  have g2 : ‖z‖ / R ^ 2 ≤ 2 / R := by
    have hle : ‖z‖ / R ^ 2 ≤ (2 * R) / R ^ 2 :=
      (div_le_div_iff_of_pos_right hR2pos).mpr hhi
    have heq : (2 * R) / R ^ 2 = 2 / R := by
      field_simp
    rwa [heq] at hle
  calc ‖newman_kernel R z‖ = ‖(1 : ℂ) / z + z / ((R : ℝ) : ℂ) ^ 2‖ := by rw [hsplit]
    _ ≤ ‖(1 : ℂ) / z‖ + ‖z / ((R : ℝ) : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖z‖ + ‖z‖ / R ^ 2 := by rw [e1, e2]
    _ ≤ 1 / R + 2 / R := add_le_add g1 g2
    _ = 3 / R := by ring

/-- The partial transform is entire. -/
private lemma newman_partial_differentiable (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (T : ℝ) (hT : 0 ≤ T) :
    Differentiable ℂ (newman_partial f T) := by
  set fT : ℝ → ℂ := Set.indicator (Set.Ioc 0 T) f with hfT
  have hfTmeas : AEStronglyMeasurable fT (volume.restrict (Set.Ioi 0)) :=
    hfmeas.indicator measurableSet_Ioc
  -- Exponential bound for the truncated function, for every half-plane.
  have hbnd : ∀ a : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖fT t‖ ≤ (B * Real.exp (|a| * T)) * Real.exp (a * t) := by
    intro a t ht
    by_cases hmem : t ∈ Set.Ioc (0 : ℝ) T
    · have hft : ‖f t‖ ≤ B := hbound t ht
      have habs : |a * t| ≤ |a| * T := by
        rw [abs_mul, abs_of_pos hmem.1]
        exact mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg a)
      have hge : (0 : ℝ) ≤ |a| * T + a * t := by
        have hneg := neg_le_of_abs_le habs
        linarith
      have hexp_ge : (1 : ℝ) ≤ Real.exp (|a| * T + a * t) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hge
      have hrewrite : fT t = f t := by
        simp only [hfT]
        exact Set.indicator_of_mem hmem f
      rw [hrewrite]
      calc ‖f t‖ ≤ B := hft
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * Real.exp (|a| * T + a * t) :=
            mul_le_mul_of_nonneg_left hexp_ge hB
        _ = (B * Real.exp (|a| * T)) * Real.exp (a * t) := by
            rw [Real.exp_add]
            ring
    · have hzero : fT t = 0 := by
        simp only [hfT]
        exact Set.indicator_of_notMem hmem f
      rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg hB (Real.exp_nonneg _)) (Real.exp_nonneg _)
  -- The Laplace transform of the truncation is the partial transform.
  have heq : laplace fT = newman_partial f T := by
    funext z
    unfold laplace newman_partial
    have hpt : ∀ t : ℝ, Complex.exp (-z * (t : ℂ)) • fT t
        = Set.indicator (Set.Ioc 0 T)
          (fun t => Complex.exp (-z * (t : ℂ)) • f t) t := by
      intro t
      by_cases hmem : t ∈ Set.Ioc (0 : ℝ) T
      · simp only [hfT, Set.indicator_of_mem hmem]
      · simp only [hfT, Set.indicator_of_notMem hmem, smul_zero]
    rw [show (∫ t : ℝ in Set.Ioi 0, Complex.exp (-z * (t : ℂ)) • fT t)
          = ∫ t : ℝ in Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 T,
            Complex.exp (-z * (t : ℂ)) • f t from by
          simp_rw [hpt]
          exact MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hT]
    simp_rw [smul_eq_mul]
  rw [← heq]
  intro z
  have hkey := differentiableOn_laplace_of_norm_le_exp fT (z.re - 1)
    (B * Real.exp (|z.re - 1| * T)) hfTmeas
    (mul_nonneg hB (Real.exp_nonneg _)) (hbnd (z.re - 1))
  have hopen : IsOpen {s : ℂ | z.re - 1 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : z ∈ {s : ℂ | z.re - 1 < s.re} := by
    change z.re - 1 < z.re
    linarith
  exact hkey.differentiableAt (hopen.mem_nhds hmem)

/-- Laplace minus partial equals the tail integral. -/
private lemma newman_laplace_sub_partial_eq_tail (f : ℝ → ℂ)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : 0 < z.re) :
    G z - newman_partial f T z
      = ∫ t : ℝ in Set.Ioi T, Complex.exp (-z * (t : ℂ)) * f t ∧
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * f t) (Set.Ioi T) := by
  obtain ⟨hconv, hval⟩ := hG z hz
  have hIoc : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • f t)
      (Set.Ioc 0 T) :=
    hconv.mono_set Set.Ioc_subset_Ioi_self
  have hIoi : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • f t)
      (Set.Ioi T) :=
    hconv.mono_set (Set.Ioi_subset_Ioi hT)
  have hsplit : (∫ t : ℝ in Set.Ioc 0 T ∪ Set.Ioi T,
        Complex.exp (-z * (t : ℂ)) • f t)
      = (∫ t : ℝ in Set.Ioc 0 T, Complex.exp (-z * (t : ℂ)) • f t)
        + (∫ t : ℝ in Set.Ioi T, Complex.exp (-z * (t : ℂ)) • f t) :=
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hIoc hIoi
  have hlap : laplace f z
      = ∫ t : ℝ in Set.Ioi 0, Complex.exp (-z * (t : ℂ)) • f t := rfl
  have hGval : G z
      = (∫ t : ℝ in Set.Ioc 0 T, Complex.exp (-z * (t : ℂ)) • f t)
        + (∫ t : ℝ in Set.Ioi T, Complex.exp (-z * (t : ℂ)) • f t) := by
    rw [← hval, hlap, ← Set.Ioc_union_Ioi_eq_Ioi hT]
    exact hsplit
  have hpart : (∫ t : ℝ in Set.Ioc 0 T, Complex.exp (-z * (t : ℂ)) • f t)
      = newman_partial f T z := by
    unfold newman_partial
    rw [intervalIntegral.integral_of_le hT]
    simp_rw [smul_eq_mul]
  constructor
  · rw [hGval, hpart, add_sub_cancel_left]
    simp_rw [smul_eq_mul]
  · simpa only [smul_eq_mul] using hIoi

/-- Tail bound for `Re z > 0`. -/
private lemma newman_tail_bound (f : ℝ → ℂ) (B : ℝ)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : 0 < z.re) :
    ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖ ≤ B / z.re := by
  obtain ⟨htail_eq, _⟩ := newman_laplace_sub_partial_eq_tail f G hG T hT z hz
  have hneg : -z.re < 0 := by linarith
  have hg_int : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioi T) :=
    (integrableOn_exp_mul_Ioi hneg T).const_mul B
  -- Pointwise bound on the tail integrand.
  have hpt : ∀ t : ℝ, t ∈ Set.Ioi T →
      ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤ B * Real.exp (-z.re * t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_trans hT (le_of_lt ht)
    have h1 : ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
    rw [norm_mul, h1]
    calc Real.exp (-z.re * t) * ‖f t‖
        ≤ Real.exp (-z.re * t) * B :=
          mul_le_mul_of_nonneg_left (hbound t ht0) (Real.exp_nonneg _)
      _ = B * Real.exp (-z.re * t) := mul_comm _ _
  have hnorm_tail : ‖∫ t : ℝ in Set.Ioi T, Complex.exp (-z * (t : ℂ)) * f t‖
      ≤ B * Real.exp (-z.re * T) / z.re := by
    have hle := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi T))
      (f := fun t : ℝ => Complex.exp (-z * (t : ℂ)) * f t)
      (g := fun t : ℝ => B * Real.exp (-z.re * t))
      hg_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ (fun t ht => hpt t ht)))
    have hval : (∫ t : ℝ in Set.Ioi T, B * Real.exp (-z.re * t))
        = B * Real.exp (-z.re * T) / z.re := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg T]
      field_simp
    rw [hval] at hle
    exact hle
  -- Multiply by `‖exp (z * T)‖ = exp (z.re * T)`; the exponentials cancel.
  have hexpT : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [htail_eq, norm_mul, hexpT]
  calc ‖∫ t : ℝ in Set.Ioi T, Complex.exp (-z * (t : ℂ)) * f t‖ * Real.exp (z.re * T)
      ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right hnorm_tail (Real.exp_nonneg _)
    _ = B / z.re := by
        have hcancel : Real.exp (-z.re * T) * Real.exp (z.re * T) = 1 := by
          rw [← Real.exp_add]
          simp [add_comm]
        have hrw : (B * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T)
            = (B / z.re) * (Real.exp (-z.re * T) * Real.exp (z.re * T)) := by
          ring
        rw [hrw, hcancel, mul_one]

/-- Partial bound for `Re z < 0`. -/
private lemma newman_partial_bound_left (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : z.re < 0) :
    ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖ ≤ B / (-z.re) := by
  have hneg : (0 : ℝ) < -z.re := neg_pos.mpr hz
  have hcont : Continuous (fun t : ℝ => B * Real.exp (-z.re * t)) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hbound_int : IntervalIntegrable (fun t : ℝ => B * Real.exp (-z.re * t))
      volume 0 T :=
    hcont.intervalIntegrable 0 T
  -- Pointwise bound on the partial integrand.
  have hpt : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc 0 T →
      ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤ B * Real.exp (-z.re * t) := by
    apply ae_of_all
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht.1
    have h1 : ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
    rw [norm_mul, h1]
    calc Real.exp (-z.re * t) * ‖f t‖
        ≤ Real.exp (-z.re * t) * B :=
          mul_le_mul_of_nonneg_left (hbound t ht0) (Real.exp_nonneg _)
      _ = B * Real.exp (-z.re * t) := mul_comm _ _
  have h1 : ‖newman_partial f T z‖
      ≤ ∫ t : ℝ in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
    unfold newman_partial
    exact intervalIntegral.norm_integral_le_of_norm_le hT hpt hbound_int
  -- Evaluate the exponential integral by substitution.
  have hval : (∫ t : ℝ in (0 : ℝ)..T, B * Real.exp (-z.re * t))
      = B * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ (ne_of_gt hneg)]
    simp only [mul_zero, integral_exp, smul_eq_mul]
    rw [Real.exp_zero]
    ring
  rw [hval] at h1
  -- Multiply by `‖exp (z * T)‖ = exp (z.re * T)` and simplify.
  have hexpT : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hcancel : Real.exp (-z.re * T) * Real.exp (z.re * T) = 1 := by
    rw [← Real.exp_add]
    simp [add_comm]
  rw [norm_mul, hexpT]
  calc ‖newman_partial f T z‖ * Real.exp (z.re * T)
      ≤ (B * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = B * (1 - Real.exp (z.re * T)) / (-z.re) := by
        linear_combination B * hcancel / (-z.re)
    _ ≤ B / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hneg)
        calc B * (1 - Real.exp (z.re * T))
            ≤ B * 1 :=
              mul_le_mul_of_nonneg_left
                (sub_le_self 1 (le_of_lt (Real.exp_pos _))) hB
          _ = B := mul_one B

/-- A good `δ` from compactness. -/
private lemma newman_exists_delta (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G {s | 0 ≤ s.re}) (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z := by
  have hU : IsOpen {z : ℂ | AnalyticAt ℂ G z} := isOpen_analyticAt ℂ G
  set K0 : Set ℂ := Set.Icc 0 R ×ℂ Set.Icc (-R) R with hK0
  have hK0c : IsCompact K0 := isCompact_Icc.reProdIm isCompact_Icc
  have hK0U : K0 ⊆ {z | AnalyticAt ℂ G z} := by
    intro z hz
    rw [hK0, Complex.mem_reProdIm] at hz
    obtain ⟨hre, -⟩ := hz
    apply hG
    change (0 : ℝ) ≤ z.re
    exact (Set.mem_Icc.mp hre).1
  obtain ⟨δ0, hδ0, hsub⟩ := hK0c.exists_thickening_subset_open hU hK0U
  have hK0ne : K0.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hK0, Complex.mem_reProdIm]
    refine ⟨Set.mem_Icc.mpr ⟨le_rfl, hR.le⟩,
      Set.mem_Icc.mpr ⟨neg_nonpos.mpr hR.le, hR.le⟩⟩
  refine ⟨min (δ0 / 2) (R / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro z hz1 hz2 hz3
  apply hsub
  rw [Metric.mem_thickening_iff_infDist_lt hK0ne]
  -- The witness in `K0` closest in real part.
  set w : ℂ := ((max z.re 0 : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I with hw
  have hwK : w ∈ K0 := by
    rw [hK0, Complex.mem_reProdIm]
    constructor
    · have hre_w : w.re = max z.re 0 := by simp [hw]
      rw [hre_w]
      exact Set.mem_Icc.mpr ⟨le_max_right _ _,
        max_le hz2 hR.le⟩
    · have him_w : w.im = z.im := by simp [hw]
      rw [him_w]
      exact Set.mem_Icc.mpr ⟨by linarith [abs_le.mp hz3], by linarith [abs_le.mp hz3]⟩
  have hsub_eq : z - w = ((z.re - max z.re 0 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hw]
    · simp [hw]
  have hmax : |z.re - max z.re 0| ≤ min (δ0 / 2) (R / 2) := by
    rcases le_total 0 z.re with h | h
    · rw [max_eq_left h, sub_self, abs_zero]
      exact le_min (by linarith) (by linarith)
    · rw [max_eq_right h, sub_zero, abs_of_nonpos h]
      linarith
  have hdist : dist z w < δ0 := by
    rw [Complex.dist_eq, hsub_eq, Complex.norm_real]
    calc |z.re - max z.re 0| ≤ min (δ0 / 2) (R / 2) := hmax
      _ ≤ δ0 / 2 := min_le_left _ _
      _ < δ0 := by linarith
  calc Metric.infDist z K0 ≤ dist z w := Metric.infDist_le_dist_of_mem hwK
    _ < δ0 := hdist

/-- Helper: a continuous function on an open set is interval-integrable
along a segment landing in that set. -/
private lemma newman_comp_line_integrable (Ψ : ℂ → ℂ) (U : Set ℂ)
    (hΨ : ContinuousOn Ψ U) (L : ℝ → ℂ) (hL : Continuous L)
    (p q : ℝ) (hLU : ∀ t ∈ Set.uIcc p q, L t ∈ U) :
    IntervalIntegrable (fun t => Ψ (L t)) volume p q :=
  (hΨ.comp (hL.continuousOn.mono (Set.subset_univ _))
    (fun t ht => hLU t ht)).intervalIntegrable

/-- Helper: `c * (1 / L t)` is interval-integrable along a never-vanishing line. -/
private lemma newman_const_mul_line_integrable (c : ℂ) (L : ℝ → ℂ) (hL : Continuous L)
    (hL0 : ∀ t, L t ≠ 0) (p q : ℝ) :
    IntervalIntegrable (fun t => c * ((1 : ℂ) / L t)) volume p q :=
  ((continuous_const.mul (continuous_const.div hL hL0))).intervalIntegrable p q

/-- Rectangle Cauchy formula at the origin. -/
private lemma newman_rect_cauchy_zero (Φ : ℂ → ℂ) (a b R : ℝ)
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (U : Set ℂ) (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U)
    (hmem : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → z ∈ U) :
    newman_rect (fun z => Φ z / z) a b R = 2 * Real.pi * Complex.I * Φ 0 := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hRle : -R ≤ R := by linarith
  -- The origin lies in `U`.
  have h0U : (0 : ℂ) ∈ U :=
    hmem 0 (le_of_lt ha) (le_of_lt hb) (by simp [hR.le])
  have h0n : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds h0U
  have hΨ : DifferentiableOn ℂ (dslope Φ 0) U :=
    (Complex.differentiableOn_dslope h0n).mpr hΦ
  have hΨcont : ContinuousOn (dslope Φ 0) U := hΨ.continuousOn
  -- Cauchy-Goursat for `dslope Φ 0` on the closed rectangle.
  have hsub : (Set.Icc a b ×ℂ Set.Icc (-R) R) ⊆ U := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨hre, him⟩ := hz
    rw [Set.mem_Icc] at hre him
    exact hmem z hre.1 hre.2 (abs_le.mpr ⟨him.1, him.2⟩)
  have hH : DifferentiableOn ℂ (dslope Φ 0) (Set.Icc a b ×ℂ Set.Icc (-R) R) :=
    hΨ.mono hsub
  set zc : ℂ := ⟨a, -R⟩ with hzc
  set wc : ℂ := ⟨b, R⟩ with hwc
  have hre_zc : zc.re = a := rfl
  have him_zc : zc.im = -R := rfl
  have hre_wc : wc.re = b := rfl
  have him_wc : wc.im = R := rfl
  have H' : DifferentiableOn ℂ (dslope Φ 0)
      (Set.uIcc zc.re wc.re ×ℂ Set.uIcc zc.im wc.im) := by
    rw [hre_zc, hre_wc, him_zc, him_wc,
      Set.uIcc_of_le hab, Set.uIcc_of_le hRle]
    exact hH
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope Φ 0) zc wc H'
  rw [hre_zc, hre_wc, him_zc, him_wc] at hCG
  have hrect0 : newman_rect (dslope Φ 0) a b R = 0 := by
    unfold newman_rect
    exact hCG
  -- Splitting `Φ z / z` off the origin.
  have hdecomp : ∀ w : ℂ, w ≠ 0 →
      Φ w / w = dslope Φ 0 w + Φ 0 * (1 / w) := by
    intro w hw
    have hw0 : w - 0 ≠ 0 := by simpa using hw
    rw [dslope_of_ne Φ hw, slope_def_field, sub_zero]
    field_simp
    ring
  -- The four paths: continuity, nonvanishing, landing in `U`.
  have hhor_cont : ∀ s : ℝ,
      Continuous (fun t : ℝ => (t : ℂ) + ((s : ℝ) : ℂ) * Complex.I) := by
    intro s
    apply Continuous.add Complex.continuous_ofReal
    exact continuous_const.mul continuous_const
  have hver_cont : ∀ c : ℝ,
      Continuous (fun t : ℝ => (c : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
    intro c
    apply Continuous.add continuous_const
    exact Complex.continuous_ofReal.mul continuous_const
  have hhor0 : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ,
      (t : ℂ) + ((s : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro s hs t ht
    apply hs
    have hcon := congrArg Complex.im ht
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.zero_im] at hcon
    exact hcon
  have hver0 : ∀ c : ℝ, c ≠ 0 → ∀ t : ℝ,
      (c : ℂ) + ((t : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro c hc t ht
    apply hc
    have hcon := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      sub_self, add_zero, Complex.zero_re] at hcon
    exact hcon
  have hhorU : ∀ s : ℝ, |s| ≤ R → ∀ t ∈ Set.uIcc a b,
      ((t : ℂ) + ((s : ℝ) : ℂ) * Complex.I) ∈ U := by
    intro s hs t ht
    apply hmem
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_self, add_zero]
      have htI : t ∈ Set.Icc a b := by
        rw [← Set.uIcc_of_le hab]
        exact ht
      exact (Set.mem_Icc.mp htI).1
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_self, add_zero]
      have htI : t ∈ Set.Icc a b := by
        rw [← Set.uIcc_of_le hab]
        exact ht
      exact (Set.mem_Icc.mp htI).2
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      exact hs
  have hverU : ∀ c : ℝ, a ≤ c → c ≤ b → ∀ t ∈ Set.uIcc (-R) R,
      ((c : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ∈ U := by
    intro c hc1 hc2 t ht
    apply hmem
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_self, add_zero]
      exact hc1
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_self, add_zero]
      exact hc2
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      have htI : t ∈ Set.Icc (-R) R := by
        rw [← Set.uIcc_of_le hRle]
        exact ht
      have hmem' := Set.mem_Icc.mp htI
      exact abs_le.mpr ⟨hmem'.1, hmem'.2⟩
  -- The four split integral equations.
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hRne' : (R : ℝ) ≠ 0 := hR.ne'
  have hane : a ≠ 0 := ne_of_lt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have habsR : |(-R : ℝ)| ≤ R := by rw [abs_neg, abs_of_pos hR]
  have habsR' : |(R : ℝ)| ≤ R := by rw [abs_of_pos hR]
  have hintΨlo : IntervalIntegrable
      (fun x : ℝ => dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume a b :=
    newman_comp_line_integrable _ _ hΨcont _ (hhor_cont (-R)) a b
      (hhorU (-R) habsR)
  have hintklo : IntervalIntegrable
      (fun x : ℝ => Φ 0 * ((1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)))
      volume a b :=
    newman_const_mul_line_integrable _ _ (hhor_cont (-R)) (hhor0 (-R) hRne) a b
  have eLo : (∫ x : ℝ in a..b,
        (fun z => Φ z / z) ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in a..b, dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
        + Φ 0 * (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) := by
    have hmul : (∫ x : ℝ in a..b, Φ 0 *
        ((1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) =
        Φ 0 * ∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul, ← intervalIntegral.integral_add hintΨlo hintklo]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x _
    exact hdecomp _ (hhor0 (-R) hRne x)
  have hintΨhi : IntervalIntegrable
      (fun x : ℝ => dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume a b :=
    newman_comp_line_integrable _ _ hΨcont _ (hhor_cont R) a b
      (hhorU R habsR')
  have hintkhi : IntervalIntegrable
      (fun x : ℝ => Φ 0 * ((1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)))
      volume a b :=
    newman_const_mul_line_integrable _ _ (hhor_cont R) (hhor0 R hRne') a b
  have eHi : (∫ x : ℝ in a..b,
        (fun z => Φ z / z) ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      = (∫ x : ℝ in a..b, dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
        + Φ 0 * (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) := by
    have hmul : (∫ x : ℝ in a..b, Φ 0 *
        ((1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))) =
        Φ 0 * ∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul, ← intervalIntegral.integral_add hintΨhi hintkhi]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x _
    exact hdecomp _ (hhor0 R hRne' x)
  have hintΨrt : IntervalIntegrable
      (fun y : ℝ => dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hΨcont _ (hver_cont b) (-R) R
      (hverU b hab le_rfl)
  have hintkrt : IntervalIntegrable
      (fun y : ℝ => Φ 0 * ((1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I)))
      volume (-R) R :=
    newman_const_mul_line_integrable _ _ (hver_cont b) (hver0 b hbne) (-R) R
  have eRt : (∫ y : ℝ in (-R)..R,
        (fun z => Φ z / z) ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      = (∫ y : ℝ in (-R)..R, dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        + Φ 0 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I)) := by
    have hmul : (∫ y : ℝ in (-R)..R, Φ 0 *
        ((1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))) =
        Φ 0 * ∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul, ← intervalIntegral.integral_add hintΨrt hintkrt]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y _
    exact hdecomp _ (hver0 b hbne y)
  have hintΨlf : IntervalIntegrable
      (fun y : ℝ => dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hΨcont _ (hver_cont a) (-R) R
      (hverU a le_rfl hab)
  have hintklf : IntervalIntegrable
      (fun y : ℝ => Φ 0 * ((1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I)))
      volume (-R) R :=
    newman_const_mul_line_integrable _ _ (hver_cont a) (hver0 a hane) (-R) R
  have eLf : (∫ y : ℝ in (-R)..R,
        (fun z => Φ z / z) ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      = (∫ y : ℝ in (-R)..R, dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        + Φ 0 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I)) := by
    have hmul : (∫ y : ℝ in (-R)..R, Φ 0 *
        ((1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))) =
        Φ 0 * ∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul, ← intervalIntegral.integral_add hintΨlf hintklf]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y _
    exact hdecomp _ (hver0 a hane y)
  -- The `1 / z` rectangle is `2πi` (bridge to `PerronKernel`).
  have hperron := PerronKernel.boundary_rect_one_div ha hb hR
  rw [mul_sub] at hperron
  have hE : (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
        + Complex.I * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        - Complex.I * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        = 2 * Real.pi * Complex.I := by
    simp only [Complex.ofReal_neg]
    linear_combination hperron
  -- Assembly.
  have hΨeq : (∫ x : ℝ in a..b,
          dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in a..b,
          dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
        + Complex.I * (∫ y : ℝ in (-R)..R,
          dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        - Complex.I * (∫ y : ℝ in (-R)..R,
          dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
        = 0 := by
    unfold newman_rect at hrect0
    simpa only [smul_eq_mul] using hrect0
  unfold newman_rect
  rw [eLo, eHi, eRt, eLf]
  simp only [smul_eq_mul]
  linear_combination hΨeq + Φ 0 * hE

/-- Helper: continuity of horizontal lines. -/
private lemma newman_hor_cont (s : ℝ) :
    Continuous (fun t : ℝ => (t : ℂ) + ((s : ℝ) : ℂ) * Complex.I) := by
  apply Continuous.add Complex.continuous_ofReal
  exact continuous_const.mul continuous_const

/-- Helper: continuity of vertical lines. -/
private lemma newman_ver_cont (c : ℝ) :
    Continuous (fun t : ℝ => (c : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
  apply Continuous.add continuous_const
  exact Complex.continuous_ofReal.mul continuous_const

/-- Helper: horizontal lines with nonzero imaginary part avoid `0`. -/
private lemma newman_hor_ne (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    (t : ℂ) + ((s : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro ht
  apply hs
  have hcon := congrArg Complex.im ht
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    Complex.zero_im] at hcon
  exact hcon

/-- Helper: vertical lines with nonzero real part avoid `0`. -/
private lemma newman_ver_ne (c : ℝ) (hc : c ≠ 0) (t : ℝ) :
    (c : ℂ) + ((t : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro ht
  apply hc
  have hcon := congrArg Complex.re ht
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    sub_self, add_zero, Complex.zero_re] at hcon
  exact hcon

/-- Splitting the rectangle at `Re z = 0`. -/
private lemma newman_rect_split (Φ : ℂ → ℂ) (δ R : ℝ)
    (hlo : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume (-δ) 0)
    (hhi : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume (-δ) 0)
    (rlo : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume 0 R)
    (rhi : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume 0 R) :
    newman_rect Φ (-δ) R R = newman_JR Φ R + newman_JL Φ δ R := by
  unfold newman_rect newman_JR newman_JL
  rw [← intervalIntegral.integral_add_adjacent_intervals hlo rlo,
    ← intervalIntegral.integral_add_adjacent_intervals hhi rhi]
  abel

/-- Newman's integrand `F(z) = (G z - g_T z) * exp (z * T) * k_R z`. -/
private noncomputable def newman_F (f : ℝ → ℂ) (G : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  (G z - newman_partial f T z) * Complex.exp (z * (T : ℂ)) * newman_kernel R z

/-- The `G`-part `F_G(z) = G z * exp (z * T) * k_R z`. -/
private noncomputable def newman_FG (G : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  G z * Complex.exp (z * (T : ℂ)) * newman_kernel R z

/-- The `g_T`-part `F_T(z) = g_T z * exp (z * T) * k_R z`. -/
private noncomputable def newman_FT (f : ℝ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  newman_partial f T z * Complex.exp (z * (T : ℂ)) * newman_kernel R z

/-- Shifting the left side out to `-R`. -/
private lemma newman_left_shift (Ψ : ℂ → ℂ) (δ R : ℝ)
    (hδ : 0 < δ) (hδR : δ < R)
    (hΨ : DifferentiableOn ℂ Ψ {z | z ≠ 0}) :
    newman_JL Ψ δ R = newman_JF Ψ R := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hRne' : (R : ℝ) ≠ 0 := hR.ne'
  have hΨcont : ContinuousOn Ψ {z | z ≠ 0} := hΨ.continuousOn
  -- Cauchy-Goursat on `[-R, -δ] × [-R, R]`, which avoids `0`.
  have hsub : (Set.uIcc (-R) (-δ) ×ℂ Set.uIcc (-R) R) ⊆ {z | z ≠ 0} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨hre, -⟩ := hz
    rw [Set.uIcc_of_le (show -R ≤ -δ by linarith)] at hre
    have hle : z.re ≤ -δ := (Set.mem_Icc.mp hre).2
    intro h0
    rw [h0, Complex.zero_re] at hle
    linarith
  have H : DifferentiableOn ℂ Ψ (Set.uIcc (-R) (-δ) ×ℂ Set.uIcc (-R) R) :=
    hΨ.mono hsub
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ
    ((⟨-R, -R⟩ : ℂ)) ((⟨-δ, R⟩ : ℂ)) H
  -- Integrability for splitting the far-left horizontals at `-δ`.
  have i1 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume (-R) (-δ) :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-R) (-δ) (fun t _ => newman_hor_ne _ hRne t)
  have i2 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-δ) 0 (fun t _ => newman_hor_ne _ hRne t)
  have j1 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume (-R) (-δ) :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-R) (-δ) (fun t _ => newman_hor_ne _ hRne' t)
  have j2 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-δ) 0 (fun t _ => newman_hor_ne _ hRne' t)
  simp only [smul_eq_mul] at hCG
  unfold newman_JL newman_JF
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  linear_combination -hCG

/-- The contour identity. -/
private lemma newman_contour_identity (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (R δ T : ℝ) (hδ : 0 < δ) (hδR : δ < R) (hT : 0 ≤ T)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z) :
    2 * Real.pi * Complex.I * (G 0 - newman_partial f T 0)
      = newman_JR (newman_F f G T R) R + newman_JL (newman_FG G T R) δ R
        - newman_JF (newman_FT f T R) R := by
  have hR0 : (0 : ℝ) < R := lt_trans hδ hδR
  have hnegδ : -δ ≤ (0 : ℝ) := by linarith
  have hleδR : -δ ≤ R := by linarith
  have hR2ne : ((R : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast hR0.ne')
  set U : Set ℂ := {z | AnalyticAt ℂ G z} with hUdef
  have hUopen : IsOpen U := isOpen_analyticAt ℂ G
  have hmemU : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → z ∈ U :=
    fun z h1 h2 h3 => hmem z h1 h2 h3
  -- Differentiability of the pieces.
  have hgT : Differentiable ℂ (newman_partial f T) :=
    newman_partial_differentiable f B hfmeas hB hbound T hT
  have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (z * (T : ℂ))) :=
    Complex.differentiable_exp.comp (differentiable_id.mul_const _)
  have hpoly : Differentiable ℂ (fun z : ℂ => 1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2) :=
    Differentiable.add (differentiable_const _)
      ((differentiable_id.pow 2).div (differentiable_const _) (fun _ => hR2ne))
  have hk : DifferentiableOn ℂ (newman_kernel R) {z | z ≠ 0} := by
    unfold newman_kernel
    apply DifferentiableOn.div
    · exact (Differentiable.add (differentiable_const _)
        ((differentiable_id.pow 2).div (differentiable_const _)
          (fun _ => hR2ne))).differentiableOn
    · exact differentiable_id.differentiableOn
    · intro z hz
      exact hz
  have hk_cont : ContinuousOn (newman_kernel R) {z | z ≠ 0} := hk.continuousOn
  have hGdiff : DifferentiableOn ℂ G U := by
    intro z hz
    have hza : AnalyticAt ℂ G z := hz
    exact hza.differentiableAt.differentiableWithinAt
  -- Continuity of the three integrands.
  have hFcont : ContinuousOn (newman_F f G T R) (U ∩ {z | z ≠ 0}) := by
    unfold newman_F
    exact (((hGdiff.continuousOn.mono Set.inter_subset_left).sub
      (hgT.continuous.continuousOn.mono (Set.subset_univ _))).mul
      (hexp.continuous.continuousOn.mono (Set.subset_univ _))).mul
      (hk_cont.mono Set.inter_subset_right)
  have hFGcont : ContinuousOn (newman_FG G T R) (U ∩ {z | z ≠ 0}) := by
    unfold newman_FG
    exact ((hGdiff.continuousOn.mono Set.inter_subset_left).mul
      (hexp.continuous.continuousOn.mono (Set.subset_univ _))).mul
      (hk_cont.mono Set.inter_subset_right)
  have hFTcont : ContinuousOn (newman_FT f T R) {z | z ≠ 0} := by
    unfold newman_FT
    exact ((hgT.continuous.continuousOn).mul hexp.continuous.continuousOn).mul
      hk_cont
  -- `Φ` is differentiable on `U`; identify `Φ z / z` with `F z`.
  have hΦdiff : DifferentiableOn ℂ
      (fun z => (G z - newman_partial f T z) * Complex.exp (z * (T : ℂ)) *
        (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2)) U :=
    ((hGdiff.sub hgT.differentiableOn).mul hexp.differentiableOn).mul
      hpoly.differentiableOn
  have hΦF : (fun z => (G z - newman_partial f T z) * Complex.exp (z * (T : ℂ)) *
        (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2) / z)
      = newman_F f G T R := by
    funext z
    unfold newman_F newman_kernel
    rw [mul_div_assoc]
  have hΦ0 : (G 0 - newman_partial f T 0) * Complex.exp ((0 : ℂ) * (T : ℂ)) *
        (1 + (0 : ℂ) ^ 2 / ((R : ℝ) : ℂ) ^ 2)
      = G 0 - newman_partial f T 0 := by
    rw [zero_mul, Complex.exp_zero]
    simp
  have hN8 := newman_rect_cauchy_zero
    (fun z => (G z - newman_partial f T z) * Complex.exp (z * (T : ℂ)) *
      (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2)) (-δ) R R
    (by linarith) hR0 hR0 U hUopen hΦdiff hmemU
  rw [hΦF] at hN8
  change newman_rect (newman_F f G T R) (-δ) R R =
    2 * Real.pi * Complex.I *
      ((G 0 - newman_partial f T 0) * Complex.exp ((0 : ℂ) * (T : ℂ)) *
        (1 + (0 : ℂ) ^ 2 / ((R : ℝ) : ℂ) ^ 2)) at hN8
  rw [hΦ0] at hN8
  -- Segment membership.
  have hhor_seg : ∀ x s : ℝ, -δ ≤ x → x ≤ R → |s| = R →
      ((x : ℂ) + (s : ℂ) * Complex.I) ∈ U ∩ {z | z ≠ 0} := by
    intro x s h1 h2 hs
    have hre : ((x : ℂ) + (s : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hs
      linarith
    constructor
    · have e1 : -δ ≤ ((x : ℂ) + (s : ℂ) * Complex.I).re := by
        rw [hre]
        exact h1
      have e2 : ((x : ℂ) + (s : ℂ) * Complex.I).re ≤ R := by
        rw [hre]
        exact h2
      have e3 : |((x : ℂ) + (s : ℂ) * Complex.I).im| ≤ R := by
        rw [him, hs]
      exact hmemU _ e1 e2 e3
    · change ((x : ℂ) + (s : ℂ) * Complex.I) ≠ 0
      exact newman_hor_ne s hs0 x
  have hver_seg : ∀ y : ℝ, |y| ≤ R →
      (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ U ∩ {z | z ≠ 0} := by
    intro y hy
    have hre : (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -δ := by simp
    have him : (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hδ0 : (-δ : ℝ) ≠ 0 := ne_of_lt (by linarith)
    constructor
    · have e1 : -δ ≤ (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by
        rw [hre]
      have e2 : (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ≤ R := by
        rw [hre]
        linarith
      have e3 : |(((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).im| ≤ R := by
        rw [him]
        exact hy
      exact hmemU _ e1 e2 e3
    · change (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0
      exact newman_ver_ne (-δ) hδ0 y
  have hu_lo1 : ∀ t ∈ Set.uIcc (-δ) (0 : ℝ), -δ ≤ t ∧ t ≤ R := by
    intro t ht
    rw [Set.uIcc_of_le hnegδ] at ht
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp ht
    exact ⟨h1, le_trans h2 hR0.le⟩
  have hu_lo2 : ∀ t ∈ Set.uIcc (0 : ℝ) R, -δ ≤ t ∧ t ≤ R := by
    intro t ht
    rw [Set.uIcc_of_le hR0.le] at ht
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp ht
    exact ⟨le_trans hnegδ h1, h2⟩
  have hu_v : ∀ t ∈ Set.uIcc (-R) R, |t| ≤ R := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)] at ht
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp ht
    exact abs_le.mpr ⟨h1, h2⟩
  have habsRm : |(-R : ℝ)| = R := by rw [abs_neg, abs_of_pos hR0]
  have habsRp : |(R : ℝ)| = R := by rw [abs_of_pos hR0]
  -- Integrability battery.
  have intFlo1 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFlo2 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume 0 R :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      0 R (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo2 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFhi1 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFhi2 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume 0 R :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      0 R (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo2 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFGlo : IntervalIntegrable
      (fun x => newman_FG G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFGhi : IntervalIntegrable
      (fun x => newman_FG G T R ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFGv : IntervalIntegrable
      (fun y => newman_FG G T R (((-δ : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_ver_cont _)
      (-R) R (fun t ht => hver_seg t (hu_v t ht))
  have intFTlo : IntervalIntegrable
      (fun x => newman_FT f T R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact (hhor_seg t (-R) h1 h2 habsRm).2)
  have intFThi : IntervalIntegrable
      (fun x => newman_FT f T R ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact (hhor_seg t R h1 h2 habsRp).2)
  have intFTv : IntervalIntegrable
      (fun y => newman_FT f T R (((-δ : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_ver_cont _)
      (-R) R (fun t ht => (hver_seg t (hu_v t ht)).2)
  -- Split the rectangle, then `F = F_G - F_T` on the left part.
  have hN9 := newman_rect_split (newman_F f G T R) δ R
    intFlo1 intFhi1 intFlo2 intFhi2
  rw [hN9] at hN8
  have hFsub : newman_F f G T R = newman_FG G T R - newman_FT f T R := by
    funext z
    change (G z - newman_partial f T z) * Complex.exp (z * ((T : ℝ) : ℂ)) * newman_kernel R z
      = (G z * Complex.exp (z * ((T : ℝ) : ℂ)) * newman_kernel R z
        - newman_partial f T z * Complex.exp (z * ((T : ℝ) : ℂ)) * newman_kernel R z)
    ring
  have hJL : newman_JL (newman_F f G T R) δ R
      = newman_JL (newman_FG G T R) δ R - newman_JL (newman_FT f T R) δ R := by
    unfold newman_JL
    simp only [hFsub, Pi.sub_apply]
    rw [intervalIntegral.integral_sub intFGlo intFTlo,
      intervalIntegral.integral_sub intFGhi intFThi,
      intervalIntegral.integral_sub intFGv intFTv,
      smul_sub]
    abel
  rw [hJL] at hN8
  -- Move the `g_T` piece out to `-R`.
  have hFTdiff : DifferentiableOn ℂ (newman_FT f T R) {z | z ≠ 0} := by
    unfold newman_FT
    exact (hgT.mul hexp).differentiableOn.mul hk
  have hN10 := newman_left_shift (newman_FT f T R) δ R hδ hδR hFTdiff
  rw [hN10] at hN8
  linear_combination -hN8

/-- Bound for the right part `J_R(F)`. -/
private lemma newman_right_part_bound (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T) :
    ‖newman_JR (newman_F f G T R) R‖ ≤ 10 * B / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  -- Pointwise bound on the horizontal sides.
  have hhor : ∀ s : ℝ, s = R ∨ s = -R → ∀ x ∈ Set.uIoc (0 : ℝ) R,
      ‖newman_F f G T R ((x : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * B / R ^ 2 := by
    intro s hs x hx
    rw [Set.uIoc_of_le hR.le] at hx
    have hx0 : (0 : ℝ) < x := (Set.mem_Ioc.mp hx).1
    have hx0' : x ≠ 0 := ne_of_gt hx0
    set z : ℂ := (x : ℂ) + ((s : ℝ) : ℂ) * Complex.I with hz
    have hre : z.re = x := by simp [hz]
    have hN5 := newman_tail_bound f B hbound G hG T hT z (by rw [hre]; exact hx0)
    rw [hre] at hN5
    have hN1 := newman_kernel_norm_horizontal R x hR s hs
    have hxabs : |x| = x := abs_of_pos hx0
    have hprod : B / x * (2 * |x| / R ^ 2) = 2 * B / R ^ 2 := by
      rw [hxabs]
      field_simp
    have hF : ‖newman_F f G T R z‖
        = ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_F
      rw [norm_mul]
    rw [hF]
    calc ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / x) * (2 * |x| / R ^ 2) :=
          mul_le_mul hN5 hN1 (norm_nonneg _) (div_nonneg hB hx0.le)
      _ = 2 * B / R ^ 2 := hprod
  -- Pointwise bound on the right side.
  have hver : ∀ y ∈ Set.uIoc (-R) R,
      ‖newman_F f G T R (((R : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
        ≤ 3 * B / R ^ 2 := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨(Set.mem_Ioc.mp hy).1.le, (Set.mem_Ioc.mp hy).2⟩
    set z : ℂ := ((R : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I with hz
    have hre : z.re = R := by simp [hz]
    have hN5 := newman_tail_bound f B hbound G hG T hT z (by rw [hre]; exact hR)
    rw [hre] at hN5
    have hlo : R ≤ ‖z‖ := by
      calc R = |R| := (abs_of_pos hR).symm
        _ = |z.re| := by rw [hre]
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hhi : ‖z‖ ≤ 2 * R := by
      calc ‖z‖ ≤ ‖((R : ℝ) : ℂ)‖ + ‖((y : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |R| + |y| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one]
        _ ≤ R + R := by
            rw [abs_of_pos hR]
            exact add_le_add le_rfl hyR
        _ = 2 * R := by ring
    have hN2 := newman_kernel_norm_vertical R hR z hlo hhi
    have hprod : B / R * (3 / R) = 3 * B / R ^ 2 := by
      field_simp
    have hF : ‖newman_F f G T R z‖
        = ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_F
      rw [norm_mul]
    rw [hF]
    calc ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / R) * (3 / R) :=
          mul_le_mul hN5 hN2 (norm_nonneg _) (div_nonneg hB hR.le)
      _ = 3 * B / R ^ 2 := hprod
  -- The three integral bounds.
  have hlo_int : ‖∫ x : ℝ in (0 : ℝ)..R,
        newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor (-R) (Or.inr rfl))
    rw [sub_zero, abs_of_pos hR] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hhi_int : ‖∫ x : ℝ in (0 : ℝ)..R,
        newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor R (Or.inl rfl))
    rw [sub_zero, abs_of_pos hR] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hv_int : ‖∫ y : ℝ in (-R)..R,
        newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
        ≤ 6 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hver
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    have hfin : 3 * B / R ^ 2 * (2 * R) = 6 * B / R := by
      field_simp
      ring
    rwa [hfin] at h
  -- Assembly.
  have hJR : newman_JR (newman_F f G T R) R
      = (∫ x : ℝ in (0 : ℝ)..R,
          newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
        - (∫ x : ℝ in (0 : ℝ)..R,
          newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
        + Complex.I • (∫ y : ℝ in (-R)..R,
          newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)) := rfl
  have hsmul : ∀ X : ℂ, ‖Complex.I • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hJR]
  calc ‖(∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
          + Complex.I • (∫ y : ℝ in (-R)..R,
            newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖
        ≤ ‖(∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))‖
          + ‖Complex.I • (∫ y : ℝ in (-R)..R,
            newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖ :=
          norm_add_le _ _
      _ ≤ ((2 * B / R) + (2 * B / R)) + (6 * B / R) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add (add_le_add hlo_int hhi_int) hv_int)
      _ = 10 * B / R := by ring

/-- Bound for the far-left part `J_F(F_T)`. -/
private lemma newman_far_left_bound (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T) :
    ‖newman_JF (newman_FT f T R) R‖ ≤ 10 * B / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hC : (0 : ℝ) ≤ 2 * B / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg R)
  -- Pointwise bound on the horizontal sides; the endpoint `x = 0` uses
  -- `k_R(±R·I) = 0` since it is not covered by N6.
  have hhor : ∀ s : ℝ, s = R ∨ s = -R → ∀ x ∈ Set.uIoc (-R) 0,
      ‖newman_FT f T R ((x : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * B / R ^ 2 := by
    intro s hs x hx
    rw [Set.uIoc_of_le (by linarith : -R ≤ (0 : ℝ))] at hx
    obtain ⟨hxlo, hxhi⟩ := Set.mem_Ioc.mp hx
    set z : ℂ := (x : ℂ) + ((s : ℝ) : ℂ) * Complex.I with hz
    have hre : z.re = x := by simp [hz]
    have hF : ‖newman_FT f T R z‖
        = ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_FT
      rw [norm_mul]
    have hN1 := newman_kernel_norm_horizontal R x hR s hs
    by_cases hx0 : x = 0
    · subst hx0
      rw [abs_zero] at hN1
      have hk0 : ‖newman_kernel R z‖ = 0 := by
        have hle : ‖newman_kernel R z‖ ≤ 2 * 0 / R ^ 2 := hN1
        rw [show (2 : ℝ) * 0 / R ^ 2 = 0 from by ring] at hle
        exact le_antisymm hle (norm_nonneg _)
      rw [hF, hk0, mul_zero]
      exact hC
    · have hxneg : x < 0 := lt_of_le_of_ne hxhi hx0
      have hx0' : x ≠ 0 := ne_of_lt hxneg
      have hN6 := newman_partial_bound_left f B hB hbound T hT z
        (by rw [hre]; exact hxneg)
      rw [hre] at hN6
      have hxabs : |x| = -x := abs_of_neg hxneg
      have hprod : B / -x * (2 * |x| / R ^ 2) = 2 * B / R ^ 2 := by
        rw [hxabs]
        field_simp
      rw [hF]
      calc ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖ * ‖newman_kernel R z‖
          ≤ (B / -x) * (2 * |x| / R ^ 2) :=
            mul_le_mul hN6 hN1 (norm_nonneg _) (div_nonneg hB (neg_nonneg.mpr hxneg.le))
        _ = 2 * B / R ^ 2 := hprod
  -- Pointwise bound on the left side.
  have hver : ∀ y ∈ Set.uIoc (-R) R,
      ‖newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
        ≤ 3 * B / R ^ 2 := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨(Set.mem_Ioc.mp hy).1.le, (Set.mem_Ioc.mp hy).2⟩
    set z : ℂ := (((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I with hz
    have hre : z.re = -R := by simp [hz]
    have hnegR : z.re < 0 := by rw [hre]; linarith
    have hN6 := newman_partial_bound_left f B hB hbound T hT z hnegR
    have hRneg : -z.re = R := by rw [hre]; ring
    rw [hRneg] at hN6
    have hlo : R ≤ ‖z‖ := by
      calc R = |R| := (abs_of_pos hR).symm
        _ = |(-R : ℝ)| := by rw [abs_neg, abs_of_pos hR]
        _ = |z.re| := by rw [hre]
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hhi : ‖z‖ ≤ 2 * R := by
      calc ‖z‖ ≤ ‖(((-R : ℝ)) : ℂ)‖ + ‖((y : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |(-R : ℝ)| + |y| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one]
        _ ≤ R + R := by
            rw [abs_neg, abs_of_pos hR]
            exact add_le_add le_rfl hyR
        _ = 2 * R := by ring
    have hN2 := newman_kernel_norm_vertical R hR z hlo hhi
    have hprod : B / R * (3 / R) = 3 * B / R ^ 2 := by
      field_simp
    have hF : ‖newman_FT f T R z‖
        = ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_FT
      rw [norm_mul]
    rw [hF]
    calc ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / R) * (3 / R) :=
          mul_le_mul hN6 hN2 (norm_nonneg _) (div_nonneg hB hR.le)
      _ = 3 * B / R ^ 2 := hprod
  -- The three integral bounds.
  have hlo_int : ‖∫ x : ℝ in (-R)..(0 : ℝ),
        newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor (-R) (Or.inr rfl))
    have hlen : |(0 : ℝ) - -R| = R := by
      have hrr : ((0 : ℝ) - -R) = R := by ring
      rw [hrr]
      exact abs_of_pos hR
    rw [hlen] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hhi_int : ‖∫ x : ℝ in (-R)..(0 : ℝ),
        newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor R (Or.inl rfl))
    have hlen : |(0 : ℝ) - -R| = R := by
      have hrr : ((0 : ℝ) - -R) = R := by ring
      rw [hrr]
      exact abs_of_pos hR
    rw [hlen] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hv_int : ‖∫ y : ℝ in (-R)..R,
        newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
        ≤ 6 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hver
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    have hfin : 3 * B / R ^ 2 * (2 * R) = 6 * B / R := by
      field_simp
      ring
    rwa [hfin] at h
  -- Assembly.
  have hJF : newman_JF (newman_FT f T R) R
      = (∫ x : ℝ in (-R)..(0 : ℝ),
          newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
        - (∫ x : ℝ in (-R)..(0 : ℝ),
          newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in (-R)..R,
          newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)) := rfl
  have hsmul : ∀ X : ℂ, ‖Complex.I • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hJF]
  calc ‖(∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
          - Complex.I • (∫ y : ℝ in (-R)..R,
            newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖
        ≤ ‖(∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))‖
          + ‖Complex.I • (∫ y : ℝ in (-R)..R,
            newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ ≤ ((2 * B / R) + (2 * B / R)) + (6 * B / R) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add (add_le_add hlo_int hhi_int) hv_int)
      _ = 10 * B / R := by ring

/-- Auxiliary: the `J_L(F_G)` estimate for fixed `T`, given a uniform
bound `M` for `‖G * k_R‖` on the three short segments. -/
private lemma newman_JL_FG_bound_aux (G : ℂ → ℂ) (R δ M T : ℝ)
    (hδ : 0 < δ) (hδR : δ < R) (hT : 0 < T) (hM0 : 0 ≤ M)
    (hseg1 : ∀ x ∈ Set.Icc (-δ) 0,
      ‖G (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I)
        * newman_kernel R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I)‖ ≤ M)
    (hseg2 : ∀ x ∈ Set.Icc (-δ) 0,
      ‖G (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I)
        * newman_kernel R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I)‖ ≤ M)
    (hseg3 : ∀ y ∈ Set.Icc (-R) R,
      ‖G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)
        * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖ ≤ M) :
    ‖newman_JL (newman_FG G T R) δ R‖
      ≤ 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hnegδ : -δ ≤ (0 : ℝ) := neg_nonpos.mpr hδ.le
  have hRle : -R ≤ R := by linarith
  -- Norm of `F_G` in terms of `‖G * k_R‖`.
  have hFGnorm : ∀ z : ℂ, ‖newman_FG G T R z‖
      = ‖G z * newman_kernel R z‖ * Real.exp (z.re * T) := by
    intro z
    have e1 : ‖Complex.exp (z * ((T : ℝ) : ℂ))‖ = Real.exp (z.re * T) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [newman_FG, norm_mul, e1]
    ring
  -- The exponential majorant is interval-integrable.
  have hg_cont : Continuous (fun x : ℝ => M * Real.exp (T * x)) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hg_int : IntervalIntegrable (fun x : ℝ => M * Real.exp (T * x))
      volume (-δ) 0 :=
    hg_cont.intervalIntegrable _ _
  -- Exact value of the majorant integral.
  have hval : (∫ x : ℝ in (-δ)..(0 : ℝ), M * Real.exp (T * x))
      = M * (T⁻¹ * (1 - Real.exp (T * -δ))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ hT.ne', smul_eq_mul]
    simp only [mul_zero, integral_exp, Real.exp_zero]
  have hTδ : T * -δ = -δ * T := by ring
  have hfin : M * (T⁻¹ * (1 - Real.exp (-δ * T))) ≤ M / T := by
    have h1 : T⁻¹ * (1 - Real.exp (-δ * T)) ≤ T⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_nonneg _))
        (inv_nonneg.mpr hT.le)
    rw [mul_one] at h1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 hM0
  -- Estimate on one horizontal side.
  have hside : ∀ s : ℝ, s = R ∨ s = -R →
      (∀ x ∈ Set.Icc (-δ) 0,
        ‖G (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)
          * newman_kernel R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖ ≤ M) →
      ‖∫ x : ℝ in (-δ)..(0 : ℝ),
        newman_FG G T R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖ ≤ M / T := by
    intro s hs hseg
    have hpt : ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ioc (-δ) 0 →
        ‖newman_FG G T R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖
          ≤ M * Real.exp (T * x) := by
      apply ae_of_all
      intro x hx
      have hxI : x ∈ Set.Icc (-δ) 0 := Set.Ioc_subset_Icc_self hx
      have hre : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).re = x := by simp
      have h1 : ‖G (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)
          * newman_kernel R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)‖ ≤ M :=
        hseg x hxI
      rw [hFGnorm, hre, mul_comm x T]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    have h := intervalIntegral.norm_integral_le_of_norm_le hnegδ hpt hg_int
    rw [hval, hTδ] at h
    exact le_trans h hfin
  -- Estimate on the left side.
  have hleft : ‖∫ y : ℝ in (-R)..R,
        newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
        ≤ 2 * R * M * Real.exp (-δ * T) := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
          ≤ M * Real.exp (-δ * T) := by
      intro y hy
      rw [Set.uIoc_of_le hRle] at hy
      have hyI : y ∈ Set.Icc (-R) R := Set.Ioc_subset_Icc_self hy
      have hre : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).re = -δ := by
        simp
      have h1 : ‖G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)
          * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖ ≤ M :=
        hseg3 y hyI
      rw [hFGnorm, hre]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    calc ‖∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖
          ≤ M * Real.exp (-δ * T) * (2 * R) := h
        _ = 2 * R * M * Real.exp (-δ * T) := by ring
  -- Assembly.
  have hJL : newman_JL (newman_FG G T R) δ R
      = (∫ x : ℝ in (-δ)..(0 : ℝ),
          newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
        - (∫ x : ℝ in (-δ)..(0 : ℝ),
          newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in (-R)..R,
          newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)) := rfl
  have hsmul : ∀ X : ℂ, ‖Complex.I • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hJL]
  calc ‖(∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
          - Complex.I • (∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖
        ≤ ‖(∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
          - (∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))‖
          + ‖Complex.I • (∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ ≤ (M / T + M / T) + (2 * R * M * Real.exp (-δ * T)) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add
              (add_le_add (hside (-R) (Or.inr rfl) hseg1)
                (hside R (Or.inl rfl) hseg2))
              hleft)
      _ = 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by ring

/-- The uniform bound `M` for the left part, from compactness. -/
private lemma newman_left_part_bound (G : ℂ → ℂ) (R δ : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 < T →
      ‖newman_JL (newman_FG G T R) δ R‖
        ≤ 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hδne : (-δ : ℝ) ≠ 0 := ne_of_lt (by linarith : -δ < 0)
  have habsRm : |(-R : ℝ)| = R := by rw [abs_neg, abs_of_pos hR]
  have habsRp : |(R : ℝ)| = R := abs_of_pos hR
  -- `G` is continuous on its analyticity set; `k_R` is continuous off `0`.
  have hGcont : ContinuousOn G {z | AnalyticAt ℂ G z} := by
    intro z hz
    exact hz.continuousAt.continuousWithinAt
  have hR2ne : ((R : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast hR.ne')
  have hk : DifferentiableOn ℂ (newman_kernel R) {z | z ≠ 0} := by
    unfold newman_kernel
    apply DifferentiableOn.div
    · exact (Differentiable.add (differentiable_const _)
        ((differentiable_id.pow 2).div (differentiable_const _)
          (fun _ => hR2ne))).differentiableOn
    · exact differentiable_id.differentiableOn
    · intro z hz
      exact hz
  have hk_cont : ContinuousOn (newman_kernel R) {z | z ≠ 0} := hk.continuousOn
  -- The three segments land in the analyticity set.
  have hsegU : ∀ x ∈ Set.Icc (-δ) 0, ∀ s : ℝ, |s| = R →
      (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I) ∈ {z | AnalyticAt ℂ G z} := by
    intro x hx s hs
    obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
    have hre : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).re = x := by simp
    have him : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).im = s := by simp
    have e1 : -δ ≤ ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).re := by
      rw [hre]; exact hx1
    have e2 : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).re ≤ R := by
      rw [hre]; exact le_trans hx2 hR.le
    have e3 : |((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I)).im| ≤ R := by
      rw [him, hs]
    exact hmem _ e1 e2 e3
  have hvsegU : ∀ y ∈ Set.Icc (-R) R,
      ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)
        ∈ {z | AnalyticAt ℂ G z} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have hre : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).re = -δ := by simp
    have him : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).im = y := by simp
    have e1 : -δ ≤ (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).re := by
      rw [hre]
    have e2 : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).re ≤ R := by
      rw [hre]; linarith
    have e3 : |(((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)).im| ≤ R := by
      rw [him]; exact abs_le.mpr ⟨hy1, hy2⟩
    exact hmem _ e1 e2 e3
  -- Continuity of `G * k_R` along the three segments.
  have hc1 : ContinuousOn (fun x : ℝ =>
      G (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I)
        * newman_kernel R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * Complex.I))
      (Set.Icc (-δ) 0) := by
    exact ((hGcont.comp ((newman_hor_cont (-R)).continuousOn.mono (Set.subset_univ _))
      (fun x hx => hsegU x hx (-R) habsRm)).mul
      (hk_cont.comp ((newman_hor_cont (-R)).continuousOn.mono (Set.subset_univ _))
        (fun x _ => newman_hor_ne (-R) hRne x)))
  have hc2 : ContinuousOn (fun x : ℝ =>
      G (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I)
        * newman_kernel R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * Complex.I))
      (Set.Icc (-δ) 0) := by
    exact ((hGcont.comp ((newman_hor_cont R).continuousOn.mono (Set.subset_univ _))
      (fun x hx => hsegU x hx R habsRp)).mul
      (hk_cont.comp ((newman_hor_cont R).continuousOn.mono (Set.subset_univ _))
        (fun x _ => newman_hor_ne R hR.ne' x)))
  have hc3 : ContinuousOn (fun y : ℝ =>
      G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I)
        * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * Complex.I))
      (Set.Icc (-R) R) := by
    exact ((hGcont.comp ((newman_ver_cont (-δ)).continuousOn.mono (Set.subset_univ _))
      (fun y hy => hvsegU y hy)).mul
      (hk_cont.comp ((newman_ver_cont (-δ)).continuousOn.mono (Set.subset_univ _))
        (fun y _ => newman_ver_ne (-δ) hδne y)))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  have hM0 : (0 : ℝ) ≤ max C₁ (max C₂ (max C₃ 0)) := by
    have e1 : (0 : ℝ) ≤ max C₃ 0 := le_max_right _ _
    have e2 : max C₃ (0 : ℝ) ≤ max C₂ (max C₃ 0) := le_max_right _ _
    have e3 : max C₂ (max C₃ (0 : ℝ)) ≤ max C₁ (max C₂ (max C₃ 0)) :=
      le_max_right _ _
    exact le_trans e1 (le_trans e2 e3)
  have hC₁M : C₁ ≤ max C₁ (max C₂ (max C₃ 0)) := le_max_left _ _
  have hC₂M : C₂ ≤ max C₁ (max C₂ (max C₃ 0)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₃M : C₃ ≤ max C₁ (max C₂ (max C₃ 0)) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨max C₁ (max C₂ (max C₃ 0)), hM0, fun T hT => ?_⟩
  exact newman_JL_FG_bound_aux G R δ _ T hδ hδR hT hM0
    (fun x hx => le_trans (hC₁ x hx) hC₁M)
    (fun x hx => le_trans (hC₂ x hx) hC₂M)
    (fun y hy => le_trans (hC₃ y hy) hC₃M)

/-- The Newman estimate. -/
private lemma newman_newman_estimate (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG_analytic : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R : ℝ) (hR : 0 < R) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < R ∧ 0 ≤ M ∧ ∀ T : ℝ, 0 < T →
      2 * Real.pi * ‖G 0 - newman_partial f T 0‖
        ≤ 20 * B / R + 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by
  obtain ⟨δ, hδ, hδR, hmem⟩ := newman_exists_delta G hG_analytic R hR
  obtain ⟨M, hM0, hM⟩ := newman_left_part_bound G R δ hδ hδR hmem
  refine ⟨δ, M, hδ, hδR, hM0, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN11 := newman_contour_identity f B hfmeas hB hbound G R δ T hδ hδR hT0 hmem
  have h12 := newman_right_part_bound f B hB hbound G hG R T hR hT0
  have h13 := newman_far_left_bound f B hB hbound R T hR hT0
  have h14 := hM T hT
  have h2 : ‖(2 : ℂ)‖ = 2 := RCLike.norm_two
  have hnorm : ‖2 * Real.pi * Complex.I * (G 0 - newman_partial f T 0)‖
      = 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, h2, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [← hnorm, hN11]
  calc ‖newman_JR (newman_F f G T R) R + newman_JL (newman_FG G T R) δ R
          - newman_JF (newman_FT f T R) R‖
        ≤ ‖newman_JR (newman_F f G T R) R‖ + ‖newman_JL (newman_FG G T R) δ R‖
          + ‖newman_JF (newman_FT f T R) R‖ := by
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (10 * B / R) + (2 * M / T + 2 * R * M * Real.exp (-δ * T))
          + (10 * B / R) :=
          add_le_add (add_le_add h12 h14) h13
      _ = 20 * B / R + 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by ring

/-- Newman's Tauberian theorem: a bounded measurable function on the positive ray
whose Laplace transform extends analytically to the closed right half-plane has
convergent partial integrals tending to the value at zero. -/
theorem newman_tauberian (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG_analytic : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s)) :
    Filter.Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t)
      Filter.atTop (𝓝 (G 0)) := by
  -- The partial transform at `0` is the ordinary integral.
  have hpart0 : ∀ T : ℝ, newman_partial f T 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by
    intro T
    have heq : (fun t : ℝ => Complex.exp (-(0 : ℂ) * (t : ℂ)) * f t) = f := by
      funext t
      simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
    unfold newman_partial
    rw [heq]
  suffices hsuff : Filter.Tendsto (fun T : ℝ => newman_partial f T 0)
      Filter.atTop (𝓝 (G 0)) by
    exact Filter.Tendsto.congr hpart0 hsuff
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hπε : (0 : ℝ) < Real.pi * ε := mul_pos Real.pi_pos hε
  -- Choice of `R` making `20 * B / R < π * ε`.
  set R : ℝ := max 1 (20 * B / (Real.pi * ε) + 1) with hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBR : 20 * B / R < Real.pi * ε := by
    have hRge : 20 * B / (Real.pi * ε) + 1 ≤ R := le_max_right _ _
    rw [div_lt_iff₀ hR0]
    have h1 : Real.pi * ε * (20 * B / (Real.pi * ε) + 1)
        = 20 * B + Real.pi * ε := by
      rw [mul_add, mul_div_cancel₀ _ hπε.ne', mul_one]
    have h2 : Real.pi * ε * (20 * B / (Real.pi * ε) + 1) ≤ Real.pi * ε * R :=
      mul_le_mul_of_nonneg_left hRge hπε.le
    linarith
  obtain ⟨δ, M, hδ, hδR, hM0, hest⟩ :=
    newman_newman_estimate f B hfmeas hB hbound G hG_analytic hG R hR0
  -- The `M`-terms tend to `0`.
  have hlim1 : Filter.Tendsto (fun T : ℝ => 2 * M / T) Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun T : ℝ => (2 * M) * T⁻¹) Filter.atTop
        (𝓝 ((2 * M) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    have e : (fun T : ℝ => 2 * M / T) = fun T => (2 * M) * T⁻¹ :=
      funext fun T => div_eq_mul_inv _ _
    rw [e]
    exact h
  have hδT : Filter.Tendsto (fun T : ℝ => δ * T) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hδ tendsto_id
  have hexp0 : Filter.Tendsto (fun T : ℝ => Real.exp (-(δ * T))) Filter.atTop
      (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hδT
  have hlim2 : Filter.Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-δ * T))
      Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun T : ℝ => (2 * R * M) * Real.exp (-(δ * T)))
        Filter.atTop (𝓝 ((2 * R * M) * 0)) :=
      tendsto_const_nhds.mul hexp0
    rw [mul_zero] at h
    have e : (fun T : ℝ => 2 * R * M * Real.exp (-δ * T))
        = fun T => (2 * R * M) * Real.exp (-(δ * T)) := by
      funext T
      rw [neg_mul]
    rw [e]
    exact h
  have hlim : Filter.Tendsto
      (fun T : ℝ => 2 * M / T + 2 * R * M * Real.exp (-δ * T))
      Filter.atTop (𝓝 (0 + 0)) :=
    hlim1.add hlim2
  rw [add_zero] at hlim
  have hev := hlim.eventually_lt_const hπε
  have hev0 : ∀ᶠ T : ℝ in Filter.atTop, 0 < T := Filter.eventually_gt_atTop 0
  have hev2 := hev.and hev0
  rw [Filter.eventually_atTop] at hev2
  obtain ⟨N', hN'⟩ := hev2
  refine ⟨max N' 1, fun T hT => ?_⟩
  have hTN : T ≥ N' := le_trans (le_max_left _ _) hT
  have hTpos : (0 : ℝ) < T :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  obtain ⟨hlt, -⟩ := hN' T hTN
  have hestT := hest T hTpos
  have h3 : 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ < 2 * (Real.pi * ε) := by
    have h2 : 20 * B / R + (2 * M / T + 2 * R * M * Real.exp (-δ * T))
        < 2 * (Real.pi * ε) := by
      linarith [hBR, hlt]
    linarith [hestT, h2]
  have h4 : ‖G 0 - newman_partial f T 0‖ < ε := by
    by_contra hcon
    push Not at hcon
    have hle : 2 * Real.pi * ε ≤ 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ :=
      mul_le_mul_of_nonneg_left hcon (by linarith [Real.pi_pos])
    linarith [h3, hle]
  rw [dist_eq_norm, norm_sub_rev]
  exact h4

/- Source: Analysis/Asymptotics/MonotoneIntegralCriterion.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Integral criterion for asymptotic equivalence to the identity

This file proves a Tauberian-style criterion (ATLAS `NumberTheoryI` Lemma 16.8):
if `f : ℝ → ℝ` is nondecreasing on `[1, ∞)` and the integral
`x ↦ ∫ t in Set.Ioc 1 x, (f t - t) / t ^ 2` converges to a finite limit as
`x → ∞`, then `f x ~ x`.

The proof argues by contradiction on both sides. If `f x ≥ lam * x` for
arbitrarily large `x` (with `lam > 1`), monotonicity forces the integrand to
stay above an explicit positive constant on the whole interval
`[b, lam' * b]`, whose length is proportional to `b`; the resulting integral
lower bound contradicts the Cauchy property of the convergent integral.
The lower estimate is symmetric, using the interval `[mu * b, b]`.
-/


namespace Asymptotics

open Filter MeasureTheory Set Topology

/-- Cauchy-tail reformulation of convergence, used to control integral tails. -/
private lemma cauchy_of_tendsto {F : ℝ → ℝ} {L : ℝ}
    (hF : Tendsto F atTop (𝓝 L)) :
    ∀ c > 0, ∀ᶠ x in atTop, ∀ y, x ≤ y → |F y - F x| < c := by
  intro c hc
  rw [Metric.tendsto_atTop] at hF
  obtain ⟨N, hN⟩ := hF (c / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with x hx y hxy
  have h1 := hN x hx
  have h2 := hN y (le_trans hx hxy)
  rw [Real.dist_eq] at h1 h2
  linarith [abs_sub_le (F y) L (F x), abs_sub_comm L (F x), abs_sub_comm L (F y)]

/-- The integrand `(f t - t) / t ^ 2` is integrable over `Ioc a b` whenever
`1 ≤ a`, using monotonicity of `f` restricted to `[1, ∞)`. -/
private lemma integrableOn_g_Ioc (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1))
    (a b : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun t => (f t - t) / t ^ 2) (Ioc a b) := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hsub : Icc a b ⊆ Ici 1 := fun x hx => mem_Ici.mpr (le_trans ha hx.1)
  have h1 : IntegrableOn f (Icc a b) :=
    (hf.mono hsub).integrableOn_isCompact isCompact_Icc
  have h2 : (fun t => (f t - t) / t ^ 2) = fun t => (f t - t) * (1 / t ^ 2) := by
    ext t
    ring
  rw [h2]
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  exact (h1.sub
    (continuousOn_id.integrableOn_compact isCompact_Icc)).mul_continuousOn
    (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha0 hx.1))))
    isCompact_Icc

/-- Splitting a set integral over adjacent `Ioc` intervals. -/
private lemma integral_Ioc_split' {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hg1 : IntegrableOn g (Ioc a b))
    (hg2 : IntegrableOn g (Ioc b c)) :
    ∫ x in Ioc a c, g x = (∫ x in Ioc a b, g x) + (∫ x in Ioc b c, g x) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union
    (by rw [disjoint_left]; intro x hx1 hx2; exact lt_irrefl b (lt_of_lt_of_le hx2.1 hx1.2))
    measurableSet_Ioc hg1 hg2

/-- Integral of a constant over an `Ioc` interval. -/
private lemma integral_const_Ioc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Ioc a b, c = c * (b - a) := by
  simp only [setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ b - a)]

/-- Upper one-sided bound: eventually `f x < lam * x` for every `lam > 1`. -/
private lemma upper_bound_of_convergent_integral (f : ℝ → ℝ)
    (hf : MonotoneOn f (Ici 1)) {L : ℝ}
    (hL : Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2) atTop (𝓝 L))
    {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ x in atTop, f x < lam * x := by
  set c₀ := (lam - 1) ^ 2 / (lam + 1) ^ 2 with hc₀_def
  have hlam_sub_pos : 0 < lam - 1 := by linarith
  have hlam_add_pos : 0 < lam + 1 := by linarith
  have hc₀_pos : 0 < c₀ :=
    div_pos (sq_pos_of_pos hlam_sub_pos) (sq_pos_of_pos hlam_add_pos)
  set lam' := (lam + 1) / 2 with hlam'_def
  have hlam'_gt1 : 1 < lam' := by linarith
  have hlam'_lt_lam : lam' < lam := by linarith
  set g := fun t => (f t - t) / t ^ 2 with hg_def
  set F := fun x => ∫ t in Ioc 1 x, g t with hF_def
  have hcauchy := cauchy_of_tendsto hL c₀ hc₀_pos
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∃ᶠ x in atTop, lam * x ≤ f x :=
    hcon.mono (fun x hx => not_lt.mp hx)
  have h_combined := (hcauchy.and (eventually_ge_atTop 1)).and_frequently hfreq
  obtain ⟨_, ⟨⟨hb_cauchy, hb1⟩, hb_large⟩⟩ :=
    h_combined.forall_exists_of_atTop 0 |>.choose_spec
  set b := (h_combined.forall_exists_of_atTop 0).choose with hb_def
  have hb_pos : 0 < b := by linarith
  have hlam'b_ge_b : b ≤ lam' * b :=
    le_mul_of_one_le_left (le_of_lt hb_pos) (le_of_lt hlam'_gt1)
  have hint : IntegrableOn g (Ioc b (lam' * b)) :=
    integrableOn_g_Ioc f hf b (lam' * b) hb1
  have hconst_int :
      IntegrableOn (fun _ => (lam - 1) / (2 * lam' ^ 2 * b)) (Ioc b (lam' * b)) := by
    apply integrableOn_const (hs := ?_)
    exact ((measure_mono Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hpw : ∀ t ∈ Ioc b (lam' * b), (lam - 1) / (2 * lam' ^ 2 * b) ≤ g t := by
    intro t ht
    have htb : b < t := ht.1
    have htub : t ≤ lam' * b := ht.2
    have ht_pos : 0 < t := lt_trans hb_pos htb
    have hb_mem : b ∈ Ici (1 : ℝ) := mem_Ici.mpr hb1
    have ht_mem : t ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hb1 (le_of_lt htb))
    have hft : lam * b ≤ f t := le_trans hb_large (hf hb_mem ht_mem (le_of_lt htb))
    have h_num : (lam - 1) / 2 * b ≤ f t - t := by
      have hcalc : (lam - lam') * b = (lam - 1) / 2 * b := by rw [hlam'_def]; ring
      nlinarith
    have h_denom : t ^ 2 ≤ (lam' * b) ^ 2 := sq_le_sq' (by linarith) htub
    change (lam - 1) / (2 * lam' ^ 2 * b) ≤ (f t - t) / t ^ 2
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * lam' ^ 2 * b) (by positivity : 0 < t ^ 2)]
    calc (lam - 1) * t ^ 2 ≤ (lam - 1) * (lam' * b) ^ 2 :=
            mul_le_mul_of_nonneg_left h_denom (by linarith)
      _ = 2 * lam' ^ 2 * b * ((lam - 1) / 2 * b) := by ring
      _ ≤ 2 * lam' ^ 2 * b * (f t - t) :=
            mul_le_mul_of_nonneg_left h_num (by positivity)
      _ = (f t - t) * (2 * lam' ^ 2 * b) := by ring
  have h_lower :
      (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b) ≤
        ∫ t in Ioc b (lam' * b), g t := by
    calc (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b)
        = ∫ _ in Ioc b (lam' * b), (lam - 1) / (2 * lam' ^ 2 * b) := by
            rw [integral_const_Ioc hlam'b_ge_b]; ring
      _ ≤ ∫ t in Ioc b (lam' * b), g t :=
            setIntegral_mono_on hconst_int hint measurableSet_Ioc hpw
  have h_product : (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b) = c₀ := by
    rw [hlam'_def, hc₀_def]; field_simp; ring
  have h_integral_ge_c₀ : c₀ ≤ ∫ t in Ioc b (lam' * b), g t := by linarith
  have h_split : F (lam' * b) = F b + ∫ t in Ioc b (lam' * b), g t := by
    change ∫ t in Ioc 1 (lam' * b), g t =
      (∫ t in Ioc 1 b, g t) + ∫ t in Ioc b (lam' * b), g t
    exact integral_Ioc_split' hb1 hlam'b_ge_b
      (integrableOn_g_Ioc f hf 1 b le_rfl) hint
  have hcauchy_b := hb_cauchy (lam' * b) hlam'b_ge_b
  have h_tail_small : |∫ t in Ioc b (lam' * b), g t| < c₀ := by
    have heq : ∫ t in Ioc b (lam' * b), g t = F (lam' * b) - F b := by linarith
    rw [heq]; exact hcauchy_b
  have h_integral_nonneg : 0 ≤ ∫ t in Ioc b (lam' * b), g t :=
    le_trans (le_of_lt hc₀_pos) h_integral_ge_c₀
  linarith [abs_of_nonneg h_integral_nonneg]

/-- Lower one-sided bound: eventually `x / lam < f x` for every `lam > 1`. -/
private lemma lower_bound_of_convergent_integral (f : ℝ → ℝ)
    (hf : MonotoneOn f (Ici 1)) {L : ℝ}
    (hL : Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2) atTop (𝓝 L))
    {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ x in atTop, x / lam < f x := by
  set c₀ := (lam - 1) ^ 2 / (4 * lam ^ 2) with hc₀_def
  set mu := (lam + 1) / (2 * lam) with hmu_def
  have hlam_pos : 0 < lam := by linarith
  have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hmu_pos : 0 < mu := by positivity
  have hmu_lt1 : mu < 1 := by
    rw [hmu_def]; rw [div_lt_one (by positivity)]; linarith
  set g := fun t => (f t - t) / t ^ 2 with hg_def
  set F := fun x => ∫ t in Ioc 1 x, g t with hF_def
  have hcauchy := cauchy_of_tendsto hL c₀ hc₀_pos
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∃ᶠ x in atTop, f x ≤ x / lam :=
    hcon.mono (fun x hx => not_lt.mp hx)
  have hcauchy_mu : ∀ᶠ b in atTop, ∀ y, mu * b ≤ y → |F y - F (mu * b)| < c₀ := by
    have htend : Tendsto (fun b => mu * b) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone
        (fun a b hab => mul_le_mul_of_nonneg_left hab (le_of_lt hmu_pos))
        (fun b => ⟨b / mu, by
          rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hmu_pos)]⟩)
    exact htend.eventually hcauchy
  have h_combined := (hcauchy_mu.and (eventually_ge_atTop lam)).and_frequently hfreq
  obtain ⟨_, ⟨⟨hb_cauchy_mu, hb_lam⟩, hb_small⟩⟩ :=
    h_combined.forall_exists_of_atTop 0 |>.choose_spec
  set b := (h_combined.forall_exists_of_atTop 0).choose with hb_def_eq
  have hb_pos : 0 < b := by linarith
  have hmub_pos : 0 < mu * b := mul_pos hmu_pos hb_pos
  have hmub_le_b : mu * b ≤ b :=
    mul_le_of_le_one_left (le_of_lt hb_pos) (le_of_lt hmu_lt1)
  have hmub_ge1 : 1 ≤ mu * b := by
    have h1 : (1 : ℝ) ≤ (lam + 1) / 2 := by linarith
    have h2 : (lam + 1) / 2 = mu * lam := by rw [hmu_def]; field_simp
    calc (1 : ℝ) ≤ mu * lam := by linarith
      _ ≤ mu * b := mul_le_mul_of_nonneg_left hb_lam (le_of_lt hmu_pos)
  have hint : IntegrableOn g (Ioc (mu * b) b) :=
    integrableOn_g_Ioc f hf (mu * b) b hmub_ge1
  have hconst_int :
      IntegrableOn (fun _ => -((lam - 1) / (2 * lam * b))) (Ioc (mu * b) b) := by
    apply integrableOn_const (hs := ?_)
    exact ((measure_mono Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hpw : ∀ t ∈ Ioc (mu * b) b, g t ≤ -((lam - 1) / (2 * lam * b)) := by
    intro t ht
    have htl : mu * b < t := ht.1
    have htu : t ≤ b := ht.2
    have ht_pos : 0 < t := lt_trans hmub_pos htl
    have ht_mem : t ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hmub_ge1 (le_of_lt htl))
    have hb_mem : b ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hmub_ge1 hmub_le_b)
    have hft : f t ≤ b / lam := le_trans (hf ht_mem hb_mem htu) hb_small
    change (f t - t) / t ^ 2 ≤ -((lam - 1) / (2 * lam * b))
    rw [show -((lam - 1) / (2 * lam * b)) = -(lam - 1) / (2 * lam * b) from by ring]
    rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos)
      (mul_pos (mul_pos two_pos hlam_pos) hb_pos)]
    have h1 : (f t - t) * (2 * lam) ≤ -(b * (lam - 1)) := by
      have hft_sub : f t - t ≤ b / lam - mu * b := by linarith
      have heq : (b / lam - mu * b) * (2 * lam) = -(b * (lam - 1)) := by
        rw [hmu_def]; field_simp; ring
      nlinarith
    have h2 : (f t - t) * (2 * lam * b) ≤ -(lam - 1) * b ^ 2 := by
      nlinarith [sq_nonneg b]
    linarith [mul_le_mul_of_nonpos_left (sq_le_sq' (show -b ≤ t by linarith) htu)
              (show -(lam - 1) ≤ 0 by linarith)]
  have h_upper : ∫ t in Ioc (mu * b) b, g t ≤ -c₀ := by
    have h1 : ∫ t in Ioc (mu * b) b, g t ≤
        ∫ _ in Ioc (mu * b) b, -((lam - 1) / (2 * lam * b)) :=
      setIntegral_mono_on hint hconst_int measurableSet_Ioc hpw
    have h2 : ∫ _ in Ioc (mu * b) b, -((lam - 1) / (2 * lam * b)) =
        -((lam - 1) / (2 * lam * b)) * (b - mu * b) :=
      integral_const_Ioc hmub_le_b _
    have h3 : -((lam - 1) / (2 * lam * b)) * (b - mu * b) = -c₀ := by
      rw [hmu_def, hc₀_def]; field_simp; ring
    linarith
  have h_split : F b = F (mu * b) + ∫ t in Ioc (mu * b) b, g t := by
    change ∫ t in Ioc 1 b, g t =
      (∫ t in Ioc 1 (mu * b), g t) + ∫ t in Ioc (mu * b) b, g t
    exact integral_Ioc_split' hmub_ge1 hmub_le_b
      (integrableOn_g_Ioc f hf 1 (mu * b) le_rfl) hint
  have hcauchy_b := hb_cauchy_mu b hmub_le_b
  have h_eq : ∫ t in Ioc (mu * b) b, g t = F b - F (mu * b) := by linarith
  have h_tail : |∫ t in Ioc (mu * b) b, g t| < c₀ := by rw [h_eq]; exact hcauchy_b
  have h_nonpos : ∫ t in Ioc (mu * b) b, g t ≤ 0 := le_trans h_upper (by linarith)
  rw [abs_of_nonpos h_nonpos] at h_tail
  linarith

/-- Integral criterion for asymptotic equivalence to the identity (ATLAS
`NumberTheoryI` Lemma 16.8): a function nondecreasing on `[1, ∞)` whose
normalized deviation `(f t - t) / t ^ 2` has convergent integral over
`[1, x]` satisfies `f x ~ x`. Monotonicity below `1` is not needed. -/
theorem isEquivalent_id_of_monotoneOn_of_tendsto_integral_sub_div_sq
    (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1))
    (hconv : ∃ L : ℝ,
      Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2)
        atTop (𝓝 L)) :
    f ~[atTop] (fun x : ℝ => x) := by
  rw [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx; exact ne_of_gt hx)]
  obtain ⟨L, hL⟩ := hconv
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a ≤ 0
    · have h := lower_bound_of_convergent_integral f hf hL
        (show (1 : ℝ) < 2 by norm_num)
      filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
      have hfx_pos : 0 < f x := by linarith [show (0 : ℝ) < x / 2 by linarith]
      change a < f x / x
      calc a ≤ 0 := ha0
        _ < f x / x := div_pos hfx_pos hx
    · push Not at ha0
      have hlam : 1 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith
      have h := lower_bound_of_convergent_integral f hf hL hlam
      filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
      change a < f x / x
      rw [lt_div_iff₀ hx]
      have hxx : x / (1 / a) = a * x := by field_simp
      linarith
  · intro a ha
    have h := upper_bound_of_convergent_integral f hf hL ha
    filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
    change f x / x < a
    rw [div_lt_iff₀ hx]
    linarith

end Asymptotics

/- Source: NumberTheory/PrimeCounting/ResidueClassPsi.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The Chebyshev psi function in a residue class

This file defines the von Mangoldt sum over one residue class, using the same
inclusive real cutoff convention as `Chebyshev.psi`.
-/


namespace Chebyshev

/-- The von Mangoldt sum over positive integers at most `x` in the residue class `a`. -/
noncomputable def psiResidueClass {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

/-- The residue-class von Mangoldt sum vanishes below one. -/
theorem psiResidueClass_of_lt_one {q : ℕ} (a : ZMod q) {x : ℝ}
    (hx : x < 1) : psiResidueClass a x = 0 := by
  simp [psiResidueClass, Nat.floor_eq_zero.mpr hx]

end Chebyshev

/- Source: NumberTheory/PrimeCounting/WeakPNTArithmeticProgression.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



open Filter MeasureTheory Set Topology
open scoped Asymptotics

namespace Chebyshev

private theorem wpa_image_exp_Ioc (a b : ℝ) :
    Real.exp '' Set.Ioc a b = Set.Ioc (Real.exp a) (Real.exp b) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_strictMono hu.1, Real.exp_strictMono.le_iff_le.mpr hu.2⟩
  · intro hx
    have hx0 : 0 < x := (Real.exp_pos a).trans hx.1
    refine ⟨Real.log x, ⟨?_, ?_⟩, Real.exp_log hx0⟩
    · exact Real.exp_strictMono.lt_iff_lt.mp (by simpa [Real.exp_log hx0] using hx.1)
    · exact Real.exp_strictMono.le_iff_le.mp (by simpa [Real.exp_log hx0] using hx.2)

private theorem wpa_image_exp_Ioi (a : ℝ) :
    Real.exp '' Set.Ioi a = Set.Ioi (Real.exp a) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.exp_strictMono hu
  · intro hx
    have hx0 : 0 < x := (Real.exp_pos a).trans hx
    refine ⟨Real.log x, ?_, Real.exp_log hx0⟩
    exact Real.exp_strictMono.lt_iff_lt.mp (by simpa [Real.exp_log hx0] using hx)

private theorem wpa_integral_comp_exp_Ioi (g : ℝ → ℂ) (a : ℝ) :
    (∫ x : ℝ in Set.Ioi a, Real.exp x • g (Real.exp x)) =
      ∫ y : ℝ in Set.Ioi (Real.exp a), g y := by
  rw [← wpa_image_exp_Ioi a]
  exact (MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (Real.exp_strictMono.monotone.monotoneOn _) g).symm

/-- Nonnegativity of the residue-class psi function. -/
private lemma wpa_psiResidueClass_nonneg {q : ℕ} (b : ZMod q) (x : ℝ) :
    0 ≤ psiResidueClass b x := by
  unfold psiResidueClass
  exact Finset.sum_nonneg fun n _ =>
    ArithmeticFunction.vonMangoldt.residueClass_nonneg b n

/-- The residue-class psi function is bounded by the full psi function. -/
private lemma wpa_psiResidueClass_le_psi {q : ℕ} (b : ZMod q) (x : ℝ) :
    psiResidueClass b x ≤ psi x := by
  simp only [psiResidueClass, psi]
  exact Finset.sum_le_sum fun n _ =>
    ArithmeticFunction.vonMangoldt.residueClass_le b n

/-- Monotonicity of the residue-class psi function. -/
private lemma wpa_psiResidueClass_mono {q : ℕ} (b : ZMod q) :
    Monotone (psiResidueClass b) := by
  intro x y hxy
  simp only [psiResidueClass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ioc_subset_Ioc (by rfl) (by gcongr)
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt.residueClass_nonneg b n

/-- Linear upper bound for the residue-class psi function. -/
private lemma wpa_psiResidueClass_le_mul_self {q : ℕ} (b : ZMod q) {x : ℝ}
    (hx : 0 ≤ x) :
    psiResidueClass b x ≤ (Real.log 4 + 4) * x :=
  le_trans (wpa_psiResidueClass_le_psi b x) (psi_le_const_mul_self hx)

/-- The residue-class psi function at a natural number is a sum over `Icc 1 n`. -/
private lemma wpa_psiResidueClass_natCast_eq {q : ℕ} (b : ZMod q) (n : ℕ) :
    psiResidueClass b (n : ℝ)
      = ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt.residueClass b k := by
  simp only [psiResidueClass, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc]
  rfl

/-- The `Finset.range` sum in the Wanted statement equals `psiResidueClass`. -/
private lemma wpa_sum_range_ite_mod_eq {q a : ℕ} (ha_lt : a < q) (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1),
      if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
      = psiResidueClass (a : ZMod q) (M : ℝ) := by
  have key : ∀ n : ℕ, (if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
      = ArithmeticFunction.vonMangoldt.residueClass (a : ZMod q) n := by
    intro n
    have hiff : ((n : ZMod q) = (a : ZMod q)) ↔ (n % q = a) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha_lt]
    by_cases h : n % q = a
    · have hmem : n ∈ {n : ℕ | ((n : ZMod q) = (a : ZMod q))} := hiff.mpr h
      rw [if_pos h]
      exact (Set.indicator_of_mem hmem _).symm
    · have hmem : n ∉ {n : ℕ | ((n : ZMod q) = (a : ZMod q))} :=
        fun hm => h (hiff.mp hm)
      rw [if_neg h]
      exact (Set.indicator_of_notMem hmem _).symm
  have h0 : (if 0 % q = a then ArithmeticFunction.vonMangoldt 0 else 0) = 0 := by
    split_ifs with h
    · exact ArithmeticFunction.map_zero
    · rfl
  calc (∑ n ∈ Finset.range (M + 1),
          if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
      = ∑ n ∈ Finset.Icc 0 M,
          (if n % q = a then ArithmeticFunction.vonMangoldt n else 0) := by
        rw [Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]
    _ = (if 0 % q = a then ArithmeticFunction.vonMangoldt 0 else 0)
          + ∑ n ∈ Finset.Ioc 0 M,
            (if n % q = a then ArithmeticFunction.vonMangoldt n else 0) := by
        rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le M), Finset.sum_cons]
    _ = ∑ n ∈ Finset.Ioc 0 M,
          ArithmeticFunction.vonMangoldt.residueClass (a : ZMod q) n := by
        rw [h0, zero_add]
        exact Finset.sum_congr rfl (fun n _ => key n)
    _ = psiResidueClass (a : ZMod q) (M : ℝ) := by
        rw [psiResidueClass, Nat.floor_natCast]

/-- `LFunctionTrivChar₁` does not vanish on `re s ≥ 1`. -/
private lemma wpa_LFunctionTrivChar₁_ne_zero {q : ℕ} [NeZero q] {s : ℂ}
    (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hs1) hs)

/-- Laplace transform of a partial-sum function in exponential time. -/
private lemma wpa_hasLaplace_partialSum_exp (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k ≤ C * (n : ℝ))
    (s : ℂ) (hs : 1 < s.re) :
    HasLaplace (fun t : ℝ => ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ) : ℂ))
      s (LSeries (fun n => (f n : ℂ)) s / s) := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    norm_num at hs
  have hmono : Monotone (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k) := by
    intro t₁ t₂ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc le_rfl
        (Nat.floor_mono (Real.exp_le_exp.mpr h))
    · intro k _ _
      exact hf k
  have hb : ∀ t : ℝ, 0 ≤ t →
      ‖(((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ)) : ℂ)‖
        ≤ C * Real.exp (1 * t) := by
    intro t _
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => hf k)]
    calc (∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k)
        ≤ C * (⌊Real.exp t⌋₊ : ℝ) := hbound _
      _ ≤ C * Real.exp t := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact Nat.floor_le (le_of_lt (Real.exp_pos t))
      _ = C * Real.exp (1 * t) := by rw [one_mul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      hmono.measurable).aestronglyMeasurable
  have hconv : LaplaceConvergent
      (fun t : ℝ => ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ) : ℂ)) s :=
    laplaceConvergent_of_norm_le_exp _ 1 C hmeas hC hb hs
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards with n
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => hf k),
      Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.rpow_one]
    exact hbound n
  have hL := LSeries_eq_mul_integral_of_nonneg f zero_le_one hs hO hf
  have hchange := wpa_integral_comp_exp_Ioi
    (fun y : ℝ => (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (f k : ℂ)) *
      ((y : ℝ) : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hchange
  have hpt : ∀ u : ℝ, Complex.exp (-s * (u : ℂ))
        • ((((∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, f k : ℝ))) : ℂ)
      = Real.exp u •
        ((∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (f k : ℂ)) *
          (((Real.exp u : ℝ)) : ℂ) ^ (-(s + 1))) := by
    intro u
    have he : ((((Real.exp u : ℝ))) : ℂ) ≠ 0 := by
      exact_mod_cast Real.exp_ne_zero u
    have hlog : Complex.log ((((Real.exp u : ℝ))) : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_log (le_of_lt (Real.exp_pos u)), Real.log_exp]
    have hcpow : ((((Real.exp u : ℝ))) : ℂ) ^ (-(s + 1))
        = Complex.exp (-(s + 1) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero he, hlog]
      congr 1
      ring
    have hexp : ((((Real.exp u : ℝ))) : ℂ) = Complex.exp (u : ℂ) :=
      Complex.ofReal_exp u
    have e : Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))
        = Complex.exp (-s * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [Complex.ofReal_sum, RCLike.real_smul_eq_coe_mul, smul_eq_mul, hcpow,
      RCLike.ofReal_eq_complex_ofReal, hexp]
    linear_combination
      -(∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (f k : ℂ)) * e
  have hval : laplace
      (fun t : ℝ => ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ) : ℂ)) s
      = LSeries (fun n => (f n : ℂ)) s / s := by
    have hlap : laplace
          (fun t : ℝ => ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f k : ℝ) : ℂ)) s
        = ∫ u : ℝ in Set.Ioi 0, Real.exp u •
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (f k : ℂ)) *
            (((Real.exp u : ℝ)) : ℂ) ^ (-(s + 1))) := by
      unfold laplace
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun u _ => hpt u)
    rw [hlap, hchange, hL, mul_div_cancel_left₀ _ hs0]
  exact ⟨hconv, hval⟩

/-- The residue-class auxiliary function is analytic on `re s ≥ 1`. -/
private lemma wpa_analyticOnNhd_LFunctionResidueClassAux {q : ℕ} [NeZero q]
    (b : ZMod q) :
    AnalyticOnNhd ℂ (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b)
      {s | 1 ≤ s.re} := by
  classical
  have hT : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ q)
      Set.univ :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn.analyticOnNhd
      isOpen_univ
  have hT' : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ q)
      {s | 1 ≤ s.re} := hT.mono (Set.subset_univ _)
  have hTd : AnalyticOnNhd ℂ
      (deriv (DirichletCharacter.LFunctionTrivChar₁ q)) {s | 1 ≤ s.re} :=
    hT.deriv.mono (Set.subset_univ _)
  have hdivT : AnalyticOnNhd ℂ
      (fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
        DirichletCharacter.LFunctionTrivChar₁ q s) {s | 1 ≤ s.re} :=
    hTd.div hT' (fun x hx => wpa_LFunctionTrivChar₁_ne_zero hx)
  have hnegT : AnalyticOnNhd ℂ
      (fun s => -(deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
        DirichletCharacter.LFunctionTrivChar₁ q s)) {s | 1 ≤ s.re} :=
    hdivT.neg
  have hsum : AnalyticOnNhd ℂ
      (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
        fun s => ((χ b⁻¹ : ℂ) *
          deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s))
      {s | 1 ≤ s.re} := by
    apply Finset.analyticOnNhd_sum _ _
    intro χ hχ
    have hne : χ ≠ 1 := by
      simpa only [Finset.mem_compl, Finset.mem_singleton] using hχ
    have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
      (DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd
        isOpen_univ
    have hL' : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        {s | 1 ≤ s.re} := hL.mono (Set.subset_univ _)
    have hLd : AnalyticOnNhd ℂ
        (deriv (DirichletCharacter.LFunction χ)) {s | 1 ≤ s.re} :=
      hL.deriv.mono (Set.subset_univ _)
    have hdiv : AnalyticOnNhd ℂ
        (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s) {s | 1 ≤ s.re} :=
      hLd.div hL'
        (fun x hx =>
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hne) hx)
    have hmul : AnalyticOnNhd ℂ
        (fun s => (χ b⁻¹ : ℂ) *
          (deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s)) {s | 1 ≤ s.re} :=
      analyticOnNhd_const.mul hdiv
    simpa only [mul_div_assoc] using hmul
  have hcomb : AnalyticOnNhd ℂ
      ((fun _ => (q.totient : ℂ)⁻¹) *
        ((-(fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
          DirichletCharacter.LFunctionTrivChar₁ q s)) -
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
          fun s => ((χ b⁻¹ : ℂ) *
            deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s)))
      {s | 1 ≤ s.re} :=
    analyticOnNhd_const.mul (hnegT.sub hsum)
  have hEq : ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b =
      ((fun _ => (q.totient : ℂ)⁻¹) *
        ((-(fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
          DirichletCharacter.LFunctionTrivChar₁ q s)) -
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
          fun s => ((χ b⁻¹ : ℂ) *
            deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s))) := by
    unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
    funext s
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
      neg_div, mul_div_assoc]
    congr 2
    apply Finset.sum_congr
    · ext χ
      simp
    · intro χ hχ
      rfl
  exact hEq.symm ▸ hcomb

/-- The continuation of the Laplace transform of the error function. -/
private noncomputable def wpaPsiErrorCont {q : ℕ} [NeZero q] (b : ZMod q)
    (s : ℂ) : ℂ :=
  ((q.totient : ℂ) *
      ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b (s + 1) - 1) /
    (s + 1)

/-- Analyticity of the error continuation on `re s ≥ 0`. -/
private lemma wpa_analyticOnNhd_psiErrorCont {q : ℕ} [NeZero q] (b : ZMod q) :
    AnalyticOnNhd ℂ (wpaPsiErrorCont b) {s | 0 ≤ s.re} := by
  have hbase := wpa_analyticOnNhd_LFunctionResidueClassAux (q := q) b
  have hAnalytic : AnalyticOnNhd ℂ (fun s : ℂ => s + 1) {s | 0 ≤ s.re} :=
    analyticOnNhd_id.add analyticOnNhd_const
  have hMaps : Set.MapsTo (fun s : ℂ => s + 1) {s | 0 ≤ s.re}
      {s | 1 ≤ s.re} := by
    intro x hx
    change (1 : ℝ) ≤ ((fun s : ℂ => s + 1) x).re
    have hx' : (0 : ℝ) ≤ x.re := hx
    have hAdd : ((fun s : ℂ => s + 1) x).re = x.re + 1 := by simp
    linarith
  have hComp : AnalyticOnNhd ℂ
      (fun s : ℂ => (q.totient : ℂ) *
        ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b (s + 1))
      {s | 0 ≤ s.re} :=
    analyticOnNhd_const.mul (hbase.comp hAnalytic hMaps)
  have hSub : AnalyticOnNhd ℂ
      (fun s : ℂ => (q.totient : ℂ) *
        ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b (s + 1) - 1)
      {s | 0 ≤ s.re} :=
    hComp.sub analyticOnNhd_const
  have hNe : ∀ s ∈ {s : ℂ | 0 ≤ s.re}, (s + 1 : ℂ) ≠ 0 := by
    intro s hs h0
    change 0 ≤ s.re at hs
    have hZero : (s + 1).re = 0 := by simp [h0]
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hDiv := hSub.div hAnalytic hNe
  exact hDiv

/-- The normalized residue-class psi error function. -/
private noncomputable def wpaPsiError {q : ℕ} (b : ZMod q) (t : ℝ) : ℝ :=
  (q.totient : ℝ) * psiResidueClass b (Real.exp t) * Real.exp (-t) - 1

/-- Measurability of the normalized error function. -/
private lemma wpa_measurable_psiError {q : ℕ} (b : ZMod q) :
    Measurable (wpaPsiError b) := by
  unfold wpaPsiError
  exact ((measurable_const.mul ((wpa_psiResidueClass_mono b).measurable.comp
    Real.measurable_exp)).mul
    (Real.measurable_exp.comp measurable_neg)).sub_const 1

/-- Uniform bound for the normalized error function. -/
private lemma wpa_abs_psiError_le {q : ℕ} (b : ZMod q) (t : ℝ) :
    |wpaPsiError b t| ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
  have hnn : (0 : ℝ) ≤ psiResidueClass b (Real.exp t) :=
    wpa_psiResidueClass_nonneg b _
  have hle : psiResidueClass b (Real.exp t)
      ≤ (Real.log 4 + 4) * Real.exp t :=
    wpa_psiResidueClass_le_mul_self b (le_of_lt (Real.exp_pos t))
  have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_pos : (0 : ℝ) < Real.exp (-t) := Real.exp_pos _
  have hprod_nn : (0 : ℝ) ≤ (q.totient : ℝ) *
      psiResidueClass b (Real.exp t) * Real.exp (-t) :=
    mul_nonneg (mul_nonneg hphi_nn hnn) (le_of_lt hexp_pos)
  have hprod_le : (q.totient : ℝ) * psiResidueClass b (Real.exp t) *
      Real.exp (-t) ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
    calc (q.totient : ℝ) * psiResidueClass b (Real.exp t) * Real.exp (-t)
        ≤ ((q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp t)) *
          Real.exp (-t) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hexp_pos)
          exact mul_le_mul_of_nonneg_left hle hphi_nn
      _ = (q.totient : ℝ) * (Real.log 4 + 4) *
          (Real.exp t * Real.exp (-t)) := by ring
      _ = (q.totient : ℝ) * (Real.log 4 + 4) := by rw [hexp, mul_one]
  have hB_nn : (0 : ℝ) ≤ (q.totient : ℝ) * (Real.log 4 + 4) :=
    mul_nonneg hphi_nn (by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      linarith)
  rw [abs_le]
  unfold wpaPsiError
  constructor <;> linarith

/-- Laplace transform of the normalized error function. -/
private lemma wpa_hasLaplace_psiError {q : ℕ} [NeZero q] (b : ZMod q)
    (hb : IsUnit b) (s : ℂ) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      (wpaPsiErrorCont b s) := by
  have hs1 : (1 : ℝ) < (s + 1).re := by
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hlog_nn : (0 : ℝ) ≤ Real.log 4 :=
    Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  have hS := wpa_hasLaplace_partialSum_exp
    (ArithmeticFunction.vonMangoldt.residueClass b)
    (fun n => ArithmeticFunction.vonMangoldt.residueClass_nonneg b n)
    (Real.log 4 + 4) (by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      linarith)
    (fun n => by
      rw [← wpa_psiResidueClass_natCast_eq b n]
      exact wpa_psiResidueClass_le_mul_self b (Nat.cast_nonneg n))
    (s + 1) hs1
  obtain ⟨hSconv, hSval⟩ := hS
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    norm_num at hs
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hZero : (s + 1).re = 0 := by simp [h0]
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hphi : (q.totient : ℂ) ≠ 0 := by
    have hpos : 0 < q.totient :=
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast hpos.ne'
  have hNeg : (-s).re < 0 := by
    have hEq : (-s).re = -s.re := by simp
    linarith
  have hBaseInt := integrableOn_exp_mul_complex_Ioi hNeg 0
  have hEqFun2 : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • (1 : ℂ))
      = (fun t : ℝ => Complex.exp ((-s) * (t : ℂ))) := by
    funext t
    simp only [smul_eq_mul, mul_one, neg_mul]
  have h2 : IntegrableOn
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) • (1 : ℂ))
      (Set.Ioi 0) := by
    rw [hEqFun2]
    exact hBaseInt
  have hExpEq : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) *
      ((Real.exp (-t) : ℝ) : ℂ)
      = Complex.exp (-(s + 1) * (t : ℂ)) := by
    intro t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpsi : ∀ t : ℝ, psiResidueClass b (Real.exp t)
      = ∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b k := by
    intro t
    have e : Finset.Icc 1 ⌊Real.exp t⌋₊
        = Finset.Ioc 0 ⌊Real.exp t⌋₊ := by
      rw [← Finset.Icc_add_one_left_eq_Ioc]
      rfl
    rw [e, psiResidueClass]
  have hpsiC : ∀ t : ℝ, ((psiResidueClass b (Real.exp t) : ℝ) : ℂ)
      = ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ) :=
    fun t => congrArg _ (hpsi t)
  have hPoint : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) •
        ((wpaPsiError b t : ℝ) : ℂ)
      = (Complex.exp (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
        - (Complex.exp (-s * (t : ℂ)) • (1 : ℂ)) := by
    intro t
    have hE := hExpEq t
    simp only [wpaPsiError, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_natCast, hpsiC]
    linear_combination
      ((q.totient : ℂ) *
        ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)) * hE
  have hEqFun : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) •
        ((wpaPsiError b t : ℝ) : ℂ))
      = (fun t : ℝ => (Complex.exp (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
        - (Complex.exp (-s * (t : ℂ)) • (1 : ℂ))) := by
    funext t
    exact hPoint t
  have h1e : (fun t : ℝ => Complex.exp (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
      = (fun t : ℝ => (q.totient : ℂ) *
        (Complex.exp (-(s + 1) * (t : ℂ)) •
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ))) := by
    funext t
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have h1 : IntegrableOn (fun t : ℝ =>
      Complex.exp (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
      (Set.Ioi 0) := by
    rw [h1e]
    exact hSconv.const_mul _
  have hB : (0 : ℝ) ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
    have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
    have hle : (0 : ℝ) ≤ Real.log 4 + 4 := by linarith
    have := mul_nonneg hphi_nn hle
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖(((wpaPsiError b t : ℝ)) : ℂ)‖
        ≤ ((q.totient : ℝ) * (Real.log 4 + 4) + 1) * Real.exp (0 * t) := by
    intro t _
    rw [Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact wpa_abs_psiError_le b t
  have hmeasC : AEStronglyMeasurable
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (Complex.measurable_ofReal.comp
      (wpa_measurable_psiError b)).aestronglyMeasurable
  have hconv0 : LaplaceConvergent
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s :=
    laplaceConvergent_of_norm_le_exp _ 0 _ hmeasC hB hbound hs
  have hIntEq : (∫ t : ℝ in Set.Ioi 0,
        Complex.exp (-s * (t : ℂ)) • ((wpaPsiError b t : ℝ) : ℂ))
      = (∫ t : ℝ in Set.Ioi 0,
          Complex.exp (-(s + 1) * (t : ℂ)) •
            ((q.totient : ℂ) *
              ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
                ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
        - (∫ t : ℝ in Set.Ioi 0,
          Complex.exp (-s * (t : ℂ)) • (1 : ℂ)) := by
    rw [hEqFun]
    exact MeasureTheory.integral_sub h1 h2
  have hLap : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = (∫ t : ℝ in Set.Ioi 0,
        Complex.exp (-s * (t : ℂ)) • ((wpaPsiError b t : ℝ) : ℂ)) := rfl
  have hThetaInt : (∫ t : ℝ in Set.Ioi 0,
        Complex.exp (-(s + 1) * (t : ℂ)) •
          ((q.totient : ℂ) *
            ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
              ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ)))
      = (q.totient : ℂ) *
        (LSeries (fun n =>
          (ArithmeticFunction.vonMangoldt.residueClass b n : ℂ))
          (s + 1) / (s + 1)) := by
    have hSint : (∫ t : ℝ in Set.Ioi 0,
          Complex.exp (-(s + 1) * (t : ℂ)) •
            ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
              ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ))
        = LSeries (fun n =>
          (ArithmeticFunction.vonMangoldt.residueClass b n : ℂ)) (s + 1) /
          (s + 1) := hSval
    rw [h1e]
    have hmul : (∫ t : ℝ in Set.Ioi 0,
        (q.totient : ℂ) * (Complex.exp (-(s + 1) * (t : ℂ)) •
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ))) =
        (q.totient : ℂ) * ∫ t : ℝ in Set.Ioi 0,
          Complex.exp (-(s + 1) * (t : ℂ)) •
            ((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
              ArithmeticFunction.vonMangoldt.residueClass b k : ℝ) : ℂ) := by
      exact MeasureTheory.integral_const_mul _ _
    rw [hmul, hSint]
  have hRw : (∫ t : ℝ in Set.Ioi 0,
      Complex.exp (-s * (t : ℂ)) • (1 : ℂ)) = 1 / s := by
    have hEqInt : (∫ t : ℝ in Set.Ioi 0,
        Complex.exp (-s * (t : ℂ)) • (1 : ℂ))
        = (∫ t : ℝ in Set.Ioi 0, Complex.exp ((-s) * (t : ℂ))) := by
      congr 1
    have hConstBase := integral_exp_mul_complex_Ioi hNeg 0
    have hField : (-1 : ℂ) / (-s) = 1 / s := by field_simp
    have hRw0 : (∫ t : ℝ in Set.Ioi 0, Complex.exp ((-s) * (t : ℂ)))
        = (-1 : ℂ) / (-s) := by
      simpa using hConstBase
    rw [hEqInt, hRw0, hField]
  have hVal : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = (q.totient : ℂ) *
        (LSeries (fun n =>
          (ArithmeticFunction.vonMangoldt.residueClass b n : ℂ))
          (s + 1) / (s + 1)) - 1 / s := by
    rw [hLap, hIntEq, hThetaInt, hRw]
  have hmem : s + 1 ∈ {s : ℂ | 1 < s.re} := hs1
  have hAuxEq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (a := b) hb hmem
  have hAuxEq' : ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b
        (s + 1)
      = LSeries (fun n =>
        (ArithmeticFunction.vonMangoldt.residueClass b n : ℂ)) (s + 1)
        - (q.totient : ℂ)⁻¹ / ((s + 1) - 1) := hAuxEq
  have hFinal : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = wpaPsiErrorCont b s := by
    rw [hVal]
    unfold wpaPsiErrorCont
    rw [hAuxEq']
    have hsub : s + 1 - 1 = s := by ring
    rw [hsub]
    field_simp
    ring
  exact ⟨hconv0, hFinal⟩

/-- Convergence of the integral of the error function. -/
private lemma wpa_tendsto_integral_psiError {q : ℕ} [NeZero q] (b : ZMod q)
    (hb : IsUnit b) :
    ∃ L : ℝ, Filter.Tendsto
      (fun U : ℝ => ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u)
      Filter.atTop (nhds L) := by
  have hmeas : Measurable (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (wpa_measurable_psiError b)
  have hfmeas : AEStronglyMeasurable
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hmeas.aestronglyMeasurable
  have hB : (0 : ℝ) ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
    have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
    have hle : (0 : ℝ) ≤ Real.log 4 + 4 := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      linarith
    have := mul_nonneg hphi_nn hle
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖(((wpaPsiError b t : ℝ)) : ℂ)‖
        ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
    intro t _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact wpa_abs_psiError_le b t
  have hmain := newman_tauberian (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
    ((q.totient : ℝ) * (Real.log 4 + 4) + 1) hfmeas hB hbound
    (wpaPsiErrorCont b)
    (wpa_analyticOnNhd_psiErrorCont b)
    (fun s hs => wpa_hasLaplace_psiError b hb s hs)
  refine ⟨(wpaPsiErrorCont b 0).re, ?_⟩
  have hcast : ∀ U : ℝ,
      ((∫ u : ℝ in (0 : ℝ)..U, ((wpaPsiError b u : ℝ) : ℂ)).re)
        = ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u := by
    intro U
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have h2 := (Complex.continuous_re.tendsto
    (wpaPsiErrorCont b 0)).comp hmain
  have e : (fun U : ℝ => ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u)
      = Complex.re ∘ (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T,
        ((wpaPsiError b u : ℝ) : ℂ)) :=
    funext fun U => (hcast U).symm
  rw [e]
  exact h2

/-- Substitution `t = e^u` turns the Chebyshev-style integral into `∫ H`. -/
private lemma wpa_integral_psi_sub_div_sq_eq {q : ℕ} (b : ZMod q) (x : ℝ)
    (hx : 1 ≤ x) :
    ∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2
      = ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have himg : Set.Ioc 1 x = Real.exp '' Set.Ioc 0 (Real.log x) := by
    rw [wpa_image_exp_Ioc, Real.exp_zero, Real.exp_log hx0]
  have hpt : ∀ u : ℝ, |Real.exp u| • (((q.totient : ℝ) *
      psiResidueClass b (Real.exp u) - Real.exp u) / (Real.exp u) ^ 2)
      = wpaPsiError b u := by
    intro u
    have hne : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hexp : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_of_pos (Real.exp_pos u), smul_eq_mul]
    unfold wpaPsiError
    field_simp
    linear_combination
      (-((q.totient : ℝ) * psiResidueClass b (Real.exp u))) * hexp
  have hchange : (∫ t : ℝ in Real.exp '' Set.Ioc 0 (Real.log x),
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      = ∫ u : ℝ in Set.Ioc 0 (Real.log x),
        |Real.exp u| • (((q.totient : ℝ) * psiResidueClass b (Real.exp u) -
          Real.exp u) / (Real.exp u) ^ 2) :=
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      (Real.exp_injective.injOn) _
  have step1 : (∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      = ∫ u : ℝ in Set.Ioc 0 (Real.log x),
        |Real.exp u| • (((q.totient : ℝ) * psiResidueClass b (Real.exp u) -
          Real.exp u) / (Real.exp u) ^ 2) := by
    rw [himg]
    exact hchange
  have step2 : (∫ u : ℝ in Set.Ioc 0 (Real.log x),
        |Real.exp u| • (((q.totient : ℝ) * psiResidueClass b (Real.exp u) -
          Real.exp u) / (Real.exp u) ^ 2))
      = ∫ u : ℝ in Set.Ioc 0 (Real.log x), wpaPsiError b u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => hpt u)
  have step3 : (∫ u : ℝ in Set.Ioc 0 (Real.log x), wpaPsiError b u)
      = ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u :=
    (intervalIntegral.integral_of_le hlog).symm
  exact step1.trans (step2.trans step3)

/-- Convergence of the Chebyshev-style integral. -/
private lemma wpa_tendsto_integral_psi_sub_div_sq {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    ∃ L : ℝ, Filter.Tendsto
      (fun x => ∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      Filter.atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psiError b hb
  refine ⟨L, ?_⟩
  have hcomp : Filter.Tendsto
      (fun x : ℝ => ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u)
      Filter.atTop (𝓝 L) :=
    hL.comp Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have hev := h1.mono
    (fun x hx => (wpa_integral_psi_sub_div_sq_eq b x hx).symm)
  exact Filter.Tendsto.congr' hev hcomp

/-- The real-variable prime number theorem in a residue class for `ψ`. -/
public lemma tendsto_psiResidueClass_div_self {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    Filter.Tendsto (fun x : ℝ => psiResidueClass b x / x) Filter.atTop
      (nhds ((q.totient : ℝ)⁻¹)) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hphi_ne : (q.totient : ℝ) ≠ 0 := ne_of_gt hphi_pos
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psi_sub_div_sq b hb
  have hmono : MonotoneOn (fun x : ℝ => (q.totient : ℝ) * psiResidueClass b x)
      (Set.Ici 1) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (wpa_psiResidueClass_mono b hxy) (le_of_lt hphi_pos)
  have hisEq : (fun x : ℝ => (q.totient : ℝ) * psiResidueClass b x)
      ~[Filter.atTop] (fun x : ℝ => x) :=
    Asymptotics.isEquivalent_id_of_monotoneOn_of_tendsto_integral_sub_div_sq _
      hmono ⟨L, hL⟩
  have hlim1 : Filter.Tendsto
      (fun x : ℝ => ((q.totient : ℝ) * psiResidueClass b x) / x)
      Filter.atTop (nhds 1) := by
    have hz : ∀ᶠ x : ℝ in Filter.atTop, (fun x : ℝ => x) x ≠ 0 := by
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      exact ne_of_gt hx
    exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hisEq
  have e : (fun x : ℝ => psiResidueClass b x / x)
      = (fun x : ℝ => (q.totient : ℝ)⁻¹ *
        (((q.totient : ℝ) * psiResidueClass b x) / x)) := by
    funext x
    field_simp
  rw [e]
  have hmul := hlim1.const_mul ((q.totient : ℝ)⁻¹)
  simpa using hmul

/-- Mertens' theorem in arithmetic progressions: the reciprocal sum of the
von Mangoldt function over a reduced residue class equals `(log x) / φ(q)` up to
a bounded error. -/
public lemma exists_abs_sum_residueClass_div_sub_log_le {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
        Real.log x / (q.totient : ℝ)| ≤ C := by
  have hc0 : ArithmeticFunction.vonMangoldt.residueClass b 0 = 0 :=
    ArithmeticFunction.vonMangoldt.residueClass_apply_zero b
  have hφ : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hS : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
      ArithmeticFunction.vonMangoldt.residueClass b k = psiResidueClass b t := by
    intro t
    rw [psiResidueClass, Finset.Icc_eq_cons_Ioc (Nat.zero_le _),
      Finset.sum_cons, hc0, zero_add]
  have hdiff : ∀ x : ℝ, ∀ t ∈ Set.Icc 1 x,
      DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro x t ht
    rw [Set.mem_Icc] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact (hasDerivAt_inv ht0).differentiableAt
  have hint : ∀ x : ℝ,
      IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc 1 x) := by
    intro x
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro t ht
    rw [Set.mem_Icc] at ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hLHS : ∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, ((k : ℝ))⁻¹ *
      ArithmeticFunction.vonMangoldt.residueClass b k
      = ∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) := by
    intro N
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, hc0]
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    exact inv_mul_eq_div _ _
  have hmain : ∀ x : ℝ, x⁻¹ * psiResidueClass b x = psiResidueClass b x / x := by
    intro x
    exact inv_mul_eq_div _ _
  have hint2 : ∀ x : ℝ, (∫ t in Set.Ioc 1 x,
      deriv (fun t : ℝ => t⁻¹) t * psiResidueClass b t)
      = - ∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2 := by
    intro x
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t _
    change deriv (fun t : ℝ => t⁻¹) t * psiResidueClass b t =
      -(psiResidueClass b t / t ^ 2)
    rw [deriv_inv, neg_mul, inv_mul_eq_div]
  have habel : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))
      = psiResidueClass b x / x
        + ∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2 := by
    intro x hx
    have hA := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => t⁻¹)
      (ArithmeticFunction.vonMangoldt.residueClass b) hc0 x (hdiff x) (hint x)
    simp only [hS] at hA
    rw [hLHS, hmain, hint2, sub_neg_eq_add] at hA
    exact hA
  have he_int : ∀ x : ℝ, IntegrableOn
      (fun t => ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      (Set.Ioc 1 x) volume := by
    intro x
    have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine MeasureTheory.IntegrableOn.of_bound hfin ?_
      ((q.totient : ℝ) * (Real.log 4 + 4) + 1) ?_
    · have hψ : Measurable (fun t : ℝ => psiResidueClass b t) :=
        (wpa_psiResidueClass_mono b).measurable
      exact (((measurable_const.mul hψ).sub measurable_id).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Set.mem_Ioc] at ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht.1
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht1)
      have htnn : (0 : ℝ) ≤ t := le_trans zero_le_one ht1
      have hψnn : 0 ≤ psiResidueClass b t := wpa_psiResidueClass_nonneg b t
      have hψle : psiResidueClass b t ≤ (Real.log 4 + 4) * t :=
        wpa_psiResidueClass_le_mul_self b htnn
      have hKnn : (0 : ℝ) ≤ Real.log 4 + 4 := by
        have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
        linarith
      have hφnn : (0 : ℝ) ≤ (q.totient : ℝ) := le_of_lt hφ
      have hCnn : (0 : ℝ) ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 :=
        add_nonneg (mul_nonneg hφnn hKnn) zero_le_one
      have h2 : ((q.totient : ℝ) * (Real.log 4 + 4)) * t
          ≥ (q.totient : ℝ) * psiResidueClass b t := by
        have h := mul_le_mul_of_nonneg_left hψle hφnn
        rwa [mul_assoc]
      have h3 : (0 : ℝ) ≤ ((q.totient : ℝ) * (Real.log 4 + 4)) * t :=
        mul_nonneg (mul_nonneg hφnn hKnn) htnn
      have hnum : ‖(q.totient : ℝ) * psiResidueClass b t - t‖
          ≤ ((q.totient : ℝ) * (Real.log 4 + 4) + 1) * t := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [h2, h3, mul_nonneg hφnn hψnn, htnn]
      have ht2nn : (0 : ℝ) ≤ t ^ 2 := pow_nonneg htnn 2
      have ht2pos : (0 : ℝ) < t ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one ht1) 2
      have ht2le : t ≤ t ^ 2 := by
        calc t = t * 1 := (mul_one t).symm
          _ ≤ t * t := mul_le_mul_of_nonneg_left ht1 htnn
          _ = t ^ 2 := (sq t).symm
      calc ‖((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2‖
          = ‖(q.totient : ℝ) * psiResidueClass b t - t‖ / t ^ 2 := by
            simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg ht2nn]
        _ ≤ (((q.totient : ℝ) * (Real.log 4 + 4) + 1) * t) / t ^ 2 :=
            div_le_div_of_nonneg_right hnum ht2nn
        _ ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
            rw [div_le_iff₀ ht2pos]
            exact mul_le_mul_of_nonneg_left ht2le hCnn
  have hg_int : ∀ x : ℝ, IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) volume := by
    intro x
    have hIcc : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) volume := by
      apply ContinuousOn.integrableOn_Icc
      apply ContinuousOn.inv₀ continuous_id.continuousOn
      intro t ht
      rw [Set.mem_Icc] at ht
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hlog : ∀ x : ℝ, 1 ≤ x →
      (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹)
        = ((q.totient : ℝ))⁻¹ * Real.log x := by
    intro x hx
    have hbase : (∫ t in Set.Ioc 1 x, t⁻¹) = Real.log x := by
      rw [(intervalIntegral.integral_of_le hx).symm,
        integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hx), div_one]
    calc (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹)
        = ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x, t⁻¹ := by
          simp only [← smul_eq_mul]
          exact MeasureTheory.integral_const_mul _ _
      _ = ((q.totient : ℝ))⁻¹ * Real.log x := by rw [hbase]
  have hsplit : ∀ x : ℝ, 1 ≤ x →
      (∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2)
      = ((q.totient : ℝ))⁻¹ *
          (∫ t in Set.Ioc 1 x,
            ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
        + ((q.totient : ℝ))⁻¹ * Real.log x := by
    intro x hx
    have hφne : (q.totient : ℝ) ≠ 0 := ne_of_gt hφ
    have hpt : ∀ t : ℝ, psiResidueClass b t / t ^ 2
        = ((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
          + ((q.totient : ℝ))⁻¹ * t⁻¹ := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        ring
    have h1 : IntegrableOn
        (fun t => ((q.totient : ℝ))⁻¹ *
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
        (Set.Ioc 1 x) volume := (he_int x).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ))⁻¹ * t⁻¹)
        (Set.Ioc 1 x) volume := (hg_int x).const_mul _
    have hval : (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ *
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
        = ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2) := by
      simp only [← smul_eq_mul]
      exact MeasureTheory.integral_const_mul _ _
    calc (∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2)
        = ∫ t in Set.Ioc 1 x, (((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
            + ((q.totient : ℝ))⁻¹ * t⁻¹) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => hpt t)
      _ = (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
          + ∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹ :=
          MeasureTheory.integral_add h1 h2
      _ = ((q.totient : ℝ))⁻¹ *
            (∫ t in Set.Ioc 1 x,
              ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
          + ((q.totient : ℝ))⁻¹ * Real.log x := by
          rw [hval, hlog x hx]
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psi_sub_div_sq b hb
  have hPNT := tendsto_psiResidueClass_div_self b hb
  have hI : Filter.Tendsto
      (fun x => ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      Filter.atTop (nhds (((q.totient : ℝ))⁻¹ * L)) :=
    hL.const_mul _
  have hE : Filter.Tendsto
      (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))
        - Real.log x / (q.totient : ℝ))
      Filter.atTop
      (nhds (((q.totient : ℝ))⁻¹ + ((q.totient : ℝ))⁻¹ * L)) := by
    have hev : (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))
        - Real.log x / (q.totient : ℝ))
        =ᶠ[Filter.atTop] (fun x => psiResidueClass b x / x
          + ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
            ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [habel x hx, hsplit x hx]
      ring
    exact Filter.Tendsto.congr' hev.symm (hPNT.add hI)
  -- Uniform bound extraction: the error is convergent, hence bounded at infinity;
  -- on the compact head it is a finite sum plus a bounded log term.
  set M : ℝ := ((q.totient : ℝ))⁻¹ + ((q.totient : ℝ))⁻¹ * L with hM
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hE) 1 one_pos
  set X₁ : ℝ := max X₀ 1 with hX₁
  have hX₁ge : 1 ≤ X₁ := le_max_right _ _
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊X₁⌋₊,
    |ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)| with hS
  have hlogX₁ : 0 ≤ Real.log X₁ := Real.log_nonneg hX₁ge
  refine ⟨max (|M| + 1) (S + Real.log X₁ / (q.totient : ℝ)), fun x hx => ?_⟩
  have hφnn : 0 ≤ (q.totient : ℝ) := le_of_lt hφ
  by_cases hle : x ≤ X₁
  · -- Compact head: the finite sum grows monotonically and log is monotone.
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊X₁⌋₊ :=
      Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono hle)
    have hsum : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))| ≤ S :=
      calc |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))|
          ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            |ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => abs_nonneg _)
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hlog : |Real.log x| ≤ Real.log X₁ := by
      rw [abs_of_nonneg (Real.log_nonneg hx)]
      exact Real.log_le_log hxpos hle
    have hdiv : |Real.log x / (q.totient : ℝ)| ≤ Real.log X₁ / (q.totient : ℝ) := by
      rw [abs_div, abs_of_nonneg hφnn]
      exact div_le_div_of_nonneg_right hlog hφnn
    calc |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
            Real.log x / (q.totient : ℝ)|
        ≤ |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ))| +
          |Real.log x / (q.totient : ℝ)| := abs_sub _ _
      _ ≤ S + Real.log X₁ / (q.totient : ℝ) := add_le_add hsum hdiv
      _ ≤ max (|M| + 1) (S + Real.log X₁ / (q.totient : ℝ)) := le_max_right _ _
  · -- Tail: within distance 1 of the limit.
    have hlt : X₁ < x := lt_of_not_ge hle
    have hx₀ : x ≥ X₀ := le_trans (le_max_left _ _) (le_of_lt hlt)
    have h := hX₀ x hx₀
    rw [Real.dist_eq] at h
    calc |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
            Real.log x / (q.totient : ℝ)|
        ≤ |M| + 1 := by
          have htri : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
              ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
              Real.log x / (q.totient : ℝ)| - |M|
              ≤ |((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
                ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
                Real.log x / (q.totient : ℝ)) - M| :=
            abs_sub_abs_le_abs_sub _ _
          linarith [h]
      _ ≤ max (|M| + 1) (S + Real.log X₁ / (q.totient : ℝ)) := le_max_left _ _

end Chebyshev


namespace Chebyshev

/--
For a reduced residue class `a` modulo `q`, the average of the von Mangoldt function over
`n ≡ a (mod q)` tends to `1 / φ(q)`. Source: the proved theorem
`PrimeNumberTheoremAnd.WeakPNT_AP` in
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), revision
`be5e07e04cde20c5ceabf63759bd097a9c88173f`, and its use in
[arXiv:2608.24035](https://arxiv.org/abs/2608.24035). Lean preserves the source's natural
representative and half-open `Finset.range` normalization, while omitting the redundant assumption
`1 ≤ q`, which follows from `a < q`.

Proves `Wanted` entry `weakPNT_arithmeticProgression`.
-/
public theorem weakPNT_arithmeticProgression {q a : ℕ}
    (ha : Nat.Coprime a q) (ha_lt : a < q) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
            if n % q = a then ArithmeticFunction.vonMangoldt n else 0) / (N : ℝ))
      Filter.atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le a) ha_lt
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hqpos)
  have hb : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hpsi_div := tendsto_psiResidueClass_div_self (q := q) (a : ZMod q) hb
  have hseq : Filter.Tendsto
      (fun M : ℕ => psiResidueClass (a : ZMod q) (M : ℝ) / (M : ℝ))
      Filter.atTop (nhds (((Nat.totient q : ℝ))⁻¹)) :=
    hpsi_div.comp tendsto_natCast_atTop_atTop
  have hfrac : Filter.Tendsto (fun M : ℕ => ((M : ℝ) / ((M : ℝ) + 1)))
      Filter.atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hmul := hseq.mul hfrac
  have hlim : Filter.Tendsto
      (fun M : ℕ => (psiResidueClass (a : ZMod q) (M : ℝ) / (M : ℝ)) *
        ((M : ℝ) / ((M : ℝ) + 1)))
      Filter.atTop (nhds (1 / (Nat.totient q : ℝ))) := by
    rw [one_div]
    simpa using hmul
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  show (psiResidueClass (a : ZMod q) ↑M / ↑M) * (↑M / (↑M + 1))
    = (∑ n ∈ Finset.range (M + 1),
      if n % q = a then ArithmeticFunction.vonMangoldt n else 0) / (↑(M + 1))
  rw [wpa_sum_range_ite_mod_eq ha_lt M]
  have hM0 : ((M : ℝ)) ≠ 0 := by
    exact_mod_cast (by omega : M ≠ 0)
  have hM1 : ((M : ℝ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    exact ne_of_gt this
  push_cast
  field_simp

end Chebyshev

#print axioms Chebyshev.exists_abs_sum_residueClass_div_sub_log_le


/- NT-0066 proof layer: NT0066Finite. -/
section

open Finset

namespace NT0066Finite

noncomputable def primeLogSum {q : ℕ} (b : ZMod q) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N,
    (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / (n : ℝ)

noncomputable def primePowerSum {q : ℕ} (b : ZMod q) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N,
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ)

private theorem split_term {q : ℕ} (b : ZMod q) (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) =
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / (n : ℝ) +
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) := by
  split_ifs <;> simp

theorem residue_sum_eq_prime_add_power {q : ℕ} (b : ZMod q) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) =
      primeLogSum b N + primePowerSum b N := by
  simp only [primeLogSum, primePowerSum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => split_term b n

theorem primePower_summable {q : ℕ} (b : ZMod q) :
    Summable fun n : ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) :=
  ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div b

theorem primePower_tendsto {q : ℕ} (b : ZMod q) :
    Filter.Tendsto (primePowerSum b) Filter.atTop
      (nhds (∑' n : ℕ, (if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ))) := by
  have h := (primePower_summable b).hasSum.tendsto_sum_nat
  have heq (N : ℕ) : primePowerSum b N =
      ∑ n ∈ Finset.range (N + 1), (if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) := by
    have hs : Finset.Ioc 0 N = (Finset.range (N + 1)).erase 0 := by
      ext n
      simp only [Finset.mem_Ioc, mem_erase, Finset.mem_range]
      omega
    rw [primePowerSum, hs]
    symm
    rw [← sum_erase_add _ _ (Finset.mem_range.mpr (by omega : 0 < N + 1))]
    simp
  convert h.comp (Filter.tendsto_add_atTop_nat 1) using 1
  ext N
  exact heq N

theorem primePower_nonneg {q : ℕ} (b : ZMod q) (N : ℕ) :
    0 ≤ primePowerSum b N := by
  unfold primePowerSum
  exact sum_nonneg fun n _ => div_nonneg
    (by split_ifs <;> first | positivity |
      exact ArithmeticFunction.vonMangoldt.residueClass_nonneg b n) (Nat.cast_nonneg _)

theorem primePower_le_tsum {q : ℕ} (b : ZMod q) (N : ℕ) :
    primePowerSum b N ≤
      ∑' n : ℕ, (if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) := by
  apply (primePower_summable b).sum_le_tsum (s := Finset.Ioc 0 N)
  intro n _
  exact div_nonneg (by split_ifs <;> first | positivity |
    exact ArithmeticFunction.vonMangoldt.residueClass_nonneg b n) (Nat.cast_nonneg _)

theorem primeLog_bounded_of_residue_bounded {q : ℕ} (b : ZMod q) (c C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Ioc 0 N,
          ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
        c * Real.log N| ≤ C) :
    ∃ D : ℝ, ∀ N : ℕ, 1 ≤ N →
      |primeLogSum b N - c * Real.log N| ≤ D := by
  let P : ℝ := ∑' n : ℕ, (if n.Prime then 0 else
    ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ)
  refine ⟨C + P, fun N hN => ?_⟩
  have hsplit := residue_sum_eq_prime_add_power b N
  have hbound := h N hN
  rw [hsplit] at hbound
  calc
    |primeLogSum b N - c * Real.log N| =
        |(primeLogSum b N + primePowerSum b N - c * Real.log N) -
          primePowerSum b N| := by ring
    _ ≤ |primeLogSum b N + primePowerSum b N - c * Real.log N| +
          |primePowerSum b N| := abs_sub _ _
    _ ≤ C + P := by
      rw [abs_of_nonneg (primePower_nonneg b N)]
      exact add_le_add hbound (primePower_le_tsum b N)

theorem primeLog_bounded_of_residue_bounded_real {q : ℕ} (b : ZMod q) (c C : ℝ)
    (h : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ)) -
        c * Real.log x| ≤ C) :
    ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x →
      |primeLogSum b ⌊x⌋₊ - c * Real.log x| ≤ D := by
  let P : ℝ := ∑' n : ℕ, (if n.Prime then 0 else
    ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ)
  refine ⟨C + P, fun x hx => ?_⟩
  have hsplit := residue_sum_eq_prime_add_power b ⌊x⌋₊
  have hbound := h x hx
  rw [hsplit] at hbound
  calc
    |primeLogSum b ⌊x⌋₊ - c * Real.log x| =
        |(primeLogSum b ⌊x⌋₊ + primePowerSum b ⌊x⌋₊ - c * Real.log x) -
          primePowerSum b ⌊x⌋₊| := by ring
    _ ≤ |primeLogSum b ⌊x⌋₊ + primePowerSum b ⌊x⌋₊ - c * Real.log x| +
          |primePowerSum b ⌊x⌋₊| := abs_sub _ _
    _ ≤ C + P := by
      rw [abs_of_nonneg (primePower_nonneg b ⌊x⌋₊)]
      exact add_le_add hbound (primePower_le_tsum b ⌊x⌋₊)

theorem primeLog_eq_filtered {q h : ℕ} (N : ℕ) :
    primeLogSum (h : ZMod q) N =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % q = h % q),
        Real.log p / (p : ℝ) := by
  unfold primeLogSum
  rw [sum_filter]
  have hs : Finset.Ioc 0 N = (Finset.range (N + 1)).erase 0 := by
    ext n
    simp only [Finset.mem_Ioc, mem_erase, Finset.mem_range]
    omega
  rw [hs]
  have hzero : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  conv_rhs => rw [← sum_erase_add _ _ hzero]
  simp only [Nat.not_prime_zero, false_and, ↓reduceIte, add_zero]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp only [hp, ↓reduceIte, and_true]
    by_cases hc : n % q = h % q
    · have hz : (n : ZMod q) = (h : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' n h q).mpr hc
      simp [hc, ArithmeticFunction.vonMangoldt.residueClass, hz,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · have hz : (n : ZMod q) ≠ (h : ZMod q) :=
        fun he => hc ((ZMod.natCast_eq_natCast_iff' n h q).mp he)
      simp [hc, ArithmeticFunction.vonMangoldt.residueClass, hz]
  · simp [hp]

end NT0066Finite
end


/- NT-0066 proof layer: NT0066Abel. -/
section

open Finset MeasureTheory Real

namespace NT0066Abel

private theorem sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf1 : f 1 = 0) :
    ∑ n ∈ Finset.Ioc 1 N, f n = ∑ n ∈ Finset.Ioc 0 N, f n := by
  rw [(by rfl : Finset.Ioc 0 N = Finset.Icc 1 N), ← add_sum_Ioc_eq_sum_Icc hN]
  simpa

private theorem sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Finset.Ioc 1 N, f n = ∑ n ∈ Finset.Icc 0 N, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hN hf1, ← add_sum_Ioc_eq_sum_Icc (by omega)]
  simpa [hf0]

theorem reciprocal_log_abel {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n / Real.log n =
      (∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n) / Real.log x +
        ∫ t in 2..x, (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) /
          (t * Real.log t ^ 2) := by
  let g : ℕ → ℝ := fun n => if n < 2 then 0 else f n
  trans ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind))
      (by simp [g]) (by simp [g])]
    refine sum_congr rfl fun n hn => ?_
    have : ¬ n ≤ 1 := by simp only [Finset.mem_Ioc] at hn; omega
    simp [g, this, div_eq_mul_inv, mul_comm]
  rw [sum_mul_eq_sub_integral_mul₁ g (f := fun n => (Real.log n)⁻¹)
    (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv,
      ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind))
        (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      have : ¬ n ≤ 1 := by simp only [Finset.mem_Ioc] at hn; omega
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht => ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind))
        (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn => ?_
      have : ¬ n ≤ 1 := by simp only [Finset.mem_Ioc] at hn; omega
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext y; rw [deriv_inv_log]
    have : Real.log t ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

end NT0066Abel
end


/- NT-0066 proof layer: NT0066Transfer. -/
section

open Finset

namespace NT0066Transfer

noncomputable def primeCoeff (q h : ℕ) (n : ℕ) : ℝ :=
  if n.Prime ∧ n % q = h % q then Real.log n / (n : ℝ) else 0

noncomputable def primeRecip (q h N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % q = h % q),
    (1 : ℝ) / p

theorem primeCoeff_sum (q h N : ℕ) :
    (∑ n ∈ Finset.Ioc 1 N, primeCoeff q h n) =
      NT0066Finite.primeLogSum (h : ZMod q) N := by
  rw [NT0066Finite.primeLog_eq_filtered]
  simp only [primeCoeff, sum_filter]
  have hs : Finset.Ioc 1 N = ((Finset.range (N + 1)).erase 0).erase 1 := by
    ext n
    simp only [Finset.mem_Ioc, mem_erase, Finset.mem_range]
    omega
  rw [hs]
  have hzero : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  by_cases hN : 1 ≤ N
  · have hone : 1 ∈ (Finset.range (N + 1)).erase 0 := by
      simp only [mem_erase, Finset.mem_range]
      omega
    conv_rhs => rw [← sum_erase_add _ _ hzero]
    simp only [Nat.not_prime_zero, false_and, ↓reduceIte, add_zero]
    conv_rhs => rw [← sum_erase_add _ _ hone]
    simp only [Nat.not_prime_one, false_and, ↓reduceIte, add_zero]
  · have : N = 0 := by omega
    subst N
    simp

theorem primeCoeff_div_log_sum (q h N : ℕ) :
    (∑ n ∈ Finset.Ioc 1 N, primeCoeff q h n / Real.log n) =
      primeRecip q h N := by
  unfold primeRecip
  rw [sum_filter]
  have hs : Finset.Ioc 1 N = ((Finset.range (N + 1)).erase 0).erase 1 := by
    ext n
    simp only [Finset.mem_Ioc, mem_erase, Finset.mem_range]
    omega
  rw [hs]
  have hzero : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  by_cases hN : 1 ≤ N
  · have hone : 1 ∈ (Finset.range (N + 1)).erase 0 := by
      simp only [mem_erase, Finset.mem_range]
      omega
    conv_rhs => rw [← sum_erase_add _ _ hzero]
    simp only [Nat.not_prime_zero, false_and, ↓reduceIte, add_zero]
    conv_rhs => rw [← sum_erase_add _ _ hone]
    simp only [Nat.not_prime_one, false_and, ↓reduceIte, add_zero]
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime ∧ n % q = h % q
    · have hlog : Real.log (n : ℝ) ≠ 0 := by
        exact Real.log_ne_zero_of_pos_of_ne_one
          (by exact_mod_cast hp.1.pos) (by exact_mod_cast hp.1.ne_one)
      simp only [primeCoeff]
      rw [if_pos hp]
      rw [if_pos hp]
      change Real.log (n : ℝ) / (n : ℝ) / Real.log n = (1 : ℝ) / n
      field_simp
    · simp [primeCoeff, hp]
  · have : N = 0 := by omega
    subst N
    simp

theorem primeRecip_abel (q h : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    primeRecip q h ⌊x⌋₊ =
      NT0066Finite.primeLogSum (h : ZMod q) ⌊x⌋₊ / Real.log x +
        ∫ t in 2..x,
          NT0066Finite.primeLogSum (h : ZMod q) ⌊t⌋₊ /
            (t * Real.log t ^ 2) := by
  rw [← primeCoeff_div_log_sum, NT0066Abel.reciprocal_log_abel hx]
  simp_rw [primeCoeff_sum]

end NT0066Transfer
end


/- NT-0066 proof layer: NT0066Analytic. -/
section

open Filter Asymptotics MeasureTheory Real

namespace NT0066Analytic

theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => c / (t * Real.log t ^ 2)) (Set.Ioi x) := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply Integrable.const_mul
  refine integrableOn_Ioi_deriv_of_nonneg' ?_ ?_
    tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have hlog : Real.log t ≠ 0 := by simp; grind
    have hd : DifferentiableAt ℝ (fun t => -(Real.log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert hd.hasDerivAt using 1
    simp [deriv_inv_log]
    field_simp
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    have ht0 : 0 < t := by linarith
    exact one_div_nonneg.mpr (mul_nonneg ht0.le (sq_nonneg _))

theorem integral_const_div_mul_log_sq {x c : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * Real.log t ^ 2) = c / Real.log x := by
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
      (f := fun x => -c / Real.log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
  · grind
  · intro t ht
    simp only [Set.mem_Ici] at ht
    convert HasDerivAt.fun_div (hasDerivAt_const t (-c))
      (hasDerivAt_log (by linarith)) (by simp; grind) using 1
    · ring
  · convert tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t => Real.log (Real.log t)) x = 1 / (x * Real.log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field_simp

theorem integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * Real.log t) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t => Real.log (Real.log t))]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    exact (deriv_log_log (by linarith)).symm
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := fun t => 1 / (t * Real.log t))
    · refine fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : Real.log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

theorem error_second_bound {E C : ℝ → ℝ} {B : ℝ}
    (hE : ∀ t : ℝ, 2 ≤ t → |E t| ≤ B)
    (hInt : ∀ x : ℝ, 2 ≤ x →
      IntegrableOn (fun t => E t / (t * Real.log t ^ 2)) (Set.Ioi x))
    (hdef : ∀ x : ℝ, 2 ≤ x →
      C x = E x / Real.log x -
        ∫ t in Set.Ioi x, E t / (t * Real.log t ^ 2)) :
    C =O[atTop] (fun x => 1 / Real.log x) := by
  apply IsBigO.of_bound (2 * B)
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hupper : (∫ t in Set.Ioi x, E t / (t * Real.log t ^ 2)) ≤ B / Real.log x := by
    rw [← integral_const_div_mul_log_sq hx]
    apply setIntegral_mono_on (hInt x hx)
      (integrable_const_div_mul_log_sq B hx) measurableSet_Ioi
    · intro t ht
      have ht2 : 2 ≤ t := by have := Set.mem_Ioi.mp ht; linarith
      have htpos : 0 < t := by linarith
      have htlog : 0 < Real.log t := Real.log_pos (by linarith)
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hE t ht2))
        (mul_nonneg htpos.le (sq_nonneg _))
  have hlower : -(B / Real.log x) ≤
      ∫ t in Set.Ioi x, E t / (t * Real.log t ^ 2) := by
    rw [← neg_div, ← integral_const_div_mul_log_sq hx]
    apply setIntegral_mono_on (integrable_const_div_mul_log_sq (-B) hx)
      (hInt x hx) measurableSet_Ioi
    intro t ht
    have ht2 : 2 ≤ t := by have := Set.mem_Ioi.mp ht; linarith
    have htpos : 0 < t := by linarith
    exact div_le_div_of_nonneg_right (neg_le_of_abs_le (hE t ht2))
      (mul_nonneg htpos.le (sq_nonneg _))
  rw [hdef x hx]
  simp only [norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_pos (one_div_pos.mpr hlog)]
  have hEd := hE x hx
  rw [abs_le] at hEd ⊢
  have hlowE : -(B / Real.log x) ≤ E x / Real.log x := by
    simpa only [neg_div] using div_le_div_of_nonneg_right hEd.1 hlog.le
  have hupE : E x / Real.log x ≤ B / Real.log x :=
    div_le_div_of_nonneg_right hEd.2 hlog.le
  have hscale : 2 * B * (1 / Real.log x) = 2 * (B / Real.log x) := by
    field_simp
  rw [hscale]
  constructor <;> linarith

theorem integrable_error_tail {E : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hMeas : Measurable E)
    (hE : ∀ t : ℝ, 2 ≤ t → |E t| ≤ B)
    {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t => E t / (t * Real.log t ^ 2)) (Set.Ioi x) := by
  apply Integrable.mono (integrable_const_div_mul_log_sq B hx)
  · exact (hMeas.div (measurable_id.mul (measurable_log.pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := by have := Set.mem_Ioi.mp ht; linarith
    have ht0 : 0 < t := by linarith
    have hlog : 0 < Real.log t := Real.log_pos (by linarith)
    simp only [norm_div, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos ht0, abs_of_pos hlog, abs_of_nonneg hB]
    have hden : 0 ≤ t * Real.log t ^ 2 :=
      mul_nonneg ht0.le (sq_nonneg _)
    exact div_le_div_of_nonneg_right (hE t ht2) hden

theorem second_mertens_of_first (S T : ℝ → ℝ) (c B : ℝ)
    (hB : 0 ≤ B)
    (hMeas : Measurable (fun t => S t - c * Real.log t))
    (hE : ∀ t : ℝ, 2 ≤ t → |S t - c * Real.log t| ≤ B)
    (hAbel : ∀ x : ℝ, 2 ≤ x →
      T x = S x / Real.log x +
        ∫ t in 2..x, S t / (t * Real.log t ^ 2)) :
    ∃ A : ℝ,
      (fun x => T x - c * Real.log (Real.log x) - A)
        =O[atTop] (fun x => 1 / Real.log x) := by
  let E : ℝ → ℝ := fun t => S t - c * Real.log t
  have hInt (x : ℝ) (hx : 2 ≤ x) :
      IntegrableOn (fun t => E t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_error_tail hB hMeas hE hx
  let A : ℝ := c - c * Real.log (Real.log 2) +
    ∫ t in Set.Ioi 2, E t / (t * Real.log t ^ 2)
  refine ⟨A, error_second_bound hE hInt ?_⟩
  intro x hx
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hsplit :
      (∫ t in 2..x, E t / (t * Real.log t ^ 2)) -
        (∫ t in Set.Ioi 2, E t / (t * Real.log t ^ 2)) =
          -∫ t in Set.Ioi x, E t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_interval_add_Ioi (hInt 2 (by norm_num)) (hInt x hx)]
    ring
  have hsum : ∀ t : ℝ, 2 ≤ t →
      S t / (t * Real.log t ^ 2) =
        c * (1 / (t * Real.log t)) + E t / (t * Real.log t ^ 2) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have htlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    dsimp [E]
    field_simp
    ring
  have hI : ∫ t in 2..x, S t / (t * Real.log t ^ 2) =
      c * (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∫ t in 2..x, E t / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_congr (fun t ht => hsum t (by
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht; exact ht.1))]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, integral_one_div_mul_log hx]
    · exact (ContinuousOn.intervalIntegrable fun t ht =>
        ContinuousAt.continuousWithinAt (by
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
          have htlog : Real.log t ≠ 0 := by simp; grind
          fun_prop (disch := grind))).const_mul c
    · exact (intervalIntegrable_iff.mpr <| by
        rw [Set.uIoc_of_le hx]
        exact (hInt 2 (by norm_num)).mono (by grind) (by rfl))
  rw [hAbel x hx, hI]
  dsimp [E, A] at *
  have hfrac : S x / Real.log x = c + (S x - c * Real.log x) / Real.log x := by
    field_simp
    ring
  rw [hfrac]
  linear_combination hsplit

end NT0066Analytic
end


/- NT-0066 proof layer: NT0066Core. -/
section

open Filter Asymptotics

namespace NT0066Core

theorem result (h k : ℕ) (hk : 0 < k) (hhk : Nat.Coprime h k) :
    ∃ A : ℝ,
      (fun x : ℕ =>
          NT0066Transfer.primeRecip k h x
            - (1 / (Nat.totient k : ℝ)) * Real.log (Real.log x)
            - A)
        =O[atTop] (fun x : ℕ => 1 / Real.log x) := by
  let b : ZMod k := h
  let c : ℝ := 1 / (Nat.totient k : ℝ)
  haveI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hb : IsUnit b := by
    rw [ZMod.isUnit_iff_coprime]
    exact hhk
  obtain ⟨C, hC⟩ :=
    Chebyshev.exists_abs_sum_residueClass_div_sub_log_le b hb
  obtain ⟨B, hB⟩ :=
    NT0066Finite.primeLog_bounded_of_residue_bounded_real b c C (by
      intro x hx
      simpa [c, div_eq_mul_inv, mul_comm] using hC x hx)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have herr : ∀ t : ℝ, 2 ≤ t →
      |NT0066Finite.primeLogSum b ⌊t⌋₊ - c * Real.log t| ≤ max B 0 := by
    intro t ht
    exact (hB t (by linarith)).trans (le_max_left _ _)
  have hmeas : Measurable (fun t : ℝ =>
      NT0066Finite.primeLogSum b ⌊t⌋₊ - c * Real.log t) := by
    apply Measurable.sub
    · fun_prop
    · fun_prop
  obtain ⟨A, hA⟩ := NT0066Analytic.second_mertens_of_first
    (fun t : ℝ => NT0066Finite.primeLogSum b ⌊t⌋₊)
    (fun t : ℝ => NT0066Transfer.primeRecip k h ⌊t⌋₊)
    c (max B 0) hB0 hmeas herr (fun x hx => NT0066Transfer.primeRecip_abel k h hx)
  refine ⟨A, ?_⟩
  have hcomp := hA.comp_tendsto tendsto_natCast_atTop_atTop
  convert hcomp using 1 <;> ext x <;> simp [b, c]

end NT0066Core

end


/- @problem
id:          NT-0066
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch7_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/75
upstream:
reviewed_by:
defects:
-/



open Filter Asymptotics

namespace Apostol_Ch7_Ex6

/-- `∑_{p ≤ x, p ≡ h (mod k)} 1/p`, the sum of reciprocals of the primes `p ≤ x`
that are congruent to `h` modulo `k`. -/
noncomputable def sumReciprPrimeCongr (k h x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % k = h % k),
    (1 : ℝ) / p

/-- **Apostol Ch. 7, Ex. 6.**
If `(h, k) = 1` and `k > 0`, there is a constant `A` (depending on `h` and `k`)
such that, for `x ≥ 2`,
`∑_{p ≤ x, p ≡ h (mod k)} 1/p = (1/φ(k)) · log log x + A + O(1/log x)`.

Formalized: there exists `A : ℝ` such that the function
`x ↦ (∑_{p ≤ x, p ≡ h} 1/p) − (1/φ(k)) · log log x − A` is `O(1/log x)` as
`x → ∞`. -/
theorem statement (h k : ℕ) (hk : 0 < k) (hhk : Nat.Coprime h k) :
    ∃ A : ℝ,
      (fun x : ℕ =>
          sumReciprPrimeCongr k h x
            - (1 / (Nat.totient k : ℝ)) * Real.log (Real.log x)
            - A)
        =O[atTop] (fun x : ℕ => 1 / Real.log x) := by
  obtain ⟨A, hA⟩ := NT0066Core.result h k hk hhk
  exact ⟨A, hA⟩

end Apostol_Ch7_Ex6

#print axioms Apostol_Ch7_Ex6.statement
