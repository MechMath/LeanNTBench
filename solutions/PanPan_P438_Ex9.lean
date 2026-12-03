/- @problem
id:          NT-0379
book:        PanPan
source:      Pan & Pan, Foundations of Analytic Number Theory, P438.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/PanPan_P438_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/388
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- Standalone reference proof. The supporting arguments below were developed for
   NT-0379 and are kept in this solution file, in dependency order. -/


/- Support section: NT0379BallFourier. -/

/-!
Analytic components of the three-dimensional lattice-ball Fourier argument.
The radial expression below is the Fourier transform of the Euclidean ball at a
nonzero frequency; its identification with the measure integral is a separate step.
-/

namespace NT0379BallFourier

open scoped BigOperators

noncomputable section

/-- Squared Euclidean norm of an integer frequency. -/
def sqNorm (p : (ℤ × ℤ) × ℤ) : ℝ :=
  (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

theorem sqNorm_nonneg (p : (ℤ × ℤ) × ℤ) : 0 ≤ sqNorm p := by
  unfold sqNorm
  positivity

/-- The explicit radial Fourier expression for a three-dimensional ball.
The parameter `s` is the squared frequency norm. -/
def ballCoefficient (R s : ℝ) : ℝ :=
  -(R / (Real.pi * s)) * Real.cos (2 * Real.pi * R * Real.sqrt s) +
    Real.sin (2 * Real.pi * R * Real.sqrt s) /
      (2 * Real.pi ^ 2 * s * Real.sqrt s)

theorem ballCoefficient_bound {R s : ℝ} (hR : 1 ≤ R) (hs : 1 ≤ s) :
    |ballCoefficient R s| ≤ R / (Real.pi * s) +
      1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := by
  unfold ballCoefficient
  calc
    |-(R / (Real.pi * s)) * Real.cos (2 * Real.pi * R * Real.sqrt s) +
        Real.sin (2 * Real.pi * R * Real.sqrt s) /
          (2 * Real.pi ^ 2 * s * Real.sqrt s)|
      ≤ |-(R / (Real.pi * s)) * Real.cos (2 * Real.pi * R * Real.sqrt s)| +
          |Real.sin (2 * Real.pi * R * Real.sqrt s) /
            (2 * Real.pi ^ 2 * s * Real.sqrt s)| := abs_add_le _ _
    _ ≤ R / (Real.pi * s) +
          1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hcos := Real.abs_cos_le_one (2 * Real.pi * R * Real.sqrt s)
      have hsin := Real.abs_sin_le_one (2 * Real.pi * R * Real.sqrt s)
      have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith)
      rw [abs_mul, abs_div, abs_neg, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ R),
        abs_of_nonneg (by positivity : 0 ≤ Real.pi * s),
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 * s * Real.sqrt s)]
      apply add_le_add
      · exact mul_le_of_le_one_right (by positivity) hcos
      · exact div_le_div_of_nonneg_right hsin (by positivity)

/-- A compact radial tent transition across the sphere of squared radius `x`. -/
def innerTent (x δ q : ℝ) : ℝ :=
  max 0 (min 1 ((x - q) / δ))

def outerTent (x δ q : ℝ) : ℝ :=
  max 0 (min 1 ((x + δ - q) / δ))

theorem innerTent_nonneg (x δ q : ℝ) : 0 ≤ innerTent x δ q :=
  le_max_left _ _

theorem innerTent_le_one (x δ q : ℝ) : innerTent x δ q ≤ 1 := by
  unfold innerTent
  exact max_le (by norm_num) (min_le_left _ _)

theorem outerTent_nonneg (x δ q : ℝ) : 0 ≤ outerTent x δ q :=
  le_max_left _ _

theorem outerTent_le_one (x δ q : ℝ) : outerTent x δ q ≤ 1 := by
  unfold outerTent
  exact max_le (by norm_num) (min_le_left _ _)

theorem innerTent_le_indicator {x δ q : ℝ} (hδ : 0 < δ) :
    innerTent x δ q ≤ if q ≤ x then 1 else 0 := by
  split_ifs with h
  · exact innerTent_le_one _ _ _
  · have hq : x - q < 0 := by linarith
    have hdiv : (x - q) / δ < 0 := div_neg_of_neg_of_pos hq hδ
    simp [innerTent, min_eq_right (by linarith : (x - q) / δ ≤ 1),
      max_eq_left hdiv.le]

theorem indicator_le_outerTent {x δ q : ℝ} (hδ : 0 < δ) :
    (if q ≤ x then (1 : ℝ) else 0) ≤ outerTent x δ q := by
  split_ifs with h
  · have hdiv : 1 ≤ (x + δ - q) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    simp [outerTent, min_eq_left hdiv]
  · exact outerTent_nonneg _ _ _

theorem innerTent_eq_one {x δ q : ℝ} (hδ : 0 < δ) (hq : q ≤ x - δ) :
    innerTent x δ q = 1 := by
  have hdiv : 1 ≤ (x - q) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  simp [innerTent, min_eq_left hdiv]

theorem outerTent_eq_zero {x δ q : ℝ} (hδ : 0 < δ) (hq : x + δ ≤ q) :
    outerTent x δ q = 0 := by
  have hdiv : (x + δ - q) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [outerTent, min_eq_right (by linarith : (x + δ - q) / δ ≤ 1),
    max_eq_left hdiv]

theorem tent_sandwich {x δ q : ℝ} (hδ : 0 < δ) :
    innerTent x δ q ≤ (if q ≤ x then (1 : ℝ) else 0) ∧
    (if q ≤ x then (1 : ℝ) else 0) ≤ outerTent x δ q :=
  ⟨innerTent_le_indicator hδ, indicator_le_outerTent hδ⟩

/-- The pointwise tent comparison summed over any finite lattice region. -/
theorem finite_lattice_sandwich (S : Finset ((ℤ × ℤ) × ℤ))
    {x δ : ℝ} (hδ : 0 < δ) :
    (∑ p ∈ S, innerTent x δ (sqNorm p)) ≤
      (∑ p ∈ S, if sqNorm p ≤ x then (1 : ℝ) else 0) ∧
    (∑ p ∈ S, if sqNorm p ≤ x then (1 : ℝ) else 0) ≤
      (∑ p ∈ S, outerTent x δ (sqNorm p)) := by
  constructor
  · exact Finset.sum_le_sum (fun p _ => (tent_sandwich (q := sqNorm p) hδ).1)
  · exact Finset.sum_le_sum (fun p _ => (tent_sandwich (q := sqNorm p) hδ).2)

end
end NT0379BallFourier

/- Support section: NT0379Poisson. -/

namespace NT0379Poisson

open MeasureTheory NT0379BallFourier
open scoped BigOperators

noncomputable section

/-- A second average of the inner radial tent. -/
def innerSmooth (x δ q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..δ, innerTent (x - t) δ q / δ

/-- A second average of the outer radial tent. -/
def outerSmooth (x δ q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..δ, outerTent (x + t) δ q / δ

private theorem inner_continuous (x δ q : ℝ) :
    Continuous (fun t : ℝ => innerTent (x - t) δ q / δ) := by
  unfold innerTent
  fun_prop

private theorem outer_continuous (x δ q : ℝ) :
    Continuous (fun t : ℝ => outerTent (x + t) δ q / δ) := by
  unfold outerTent
  fun_prop

theorem innerSmooth_nonneg {x δ q : ℝ} (hδ : 0 < δ) :
    0 ≤ innerSmooth x δ q := by
  unfold innerSmooth
  apply intervalIntegral.integral_nonneg_of_forall hδ.le
  intro t
  exact div_nonneg (innerTent_nonneg _ _ _) hδ.le

theorem outerSmooth_nonneg {x δ q : ℝ} (hδ : 0 < δ) :
    0 ≤ outerSmooth x δ q := by
  unfold outerSmooth
  apply intervalIntegral.integral_nonneg_of_forall hδ.le
  intro t
  exact div_nonneg (outerTent_nonneg _ _ _) hδ.le

theorem innerSmooth_le_indicator {x δ q : ℝ} (hδ : 0 < δ) :
    innerSmooth x δ q ≤ if q ≤ x then 1 else 0 := by
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) δ) :
      innerTent (x - t) δ q / δ ≤ (if q ≤ x then (1 : ℝ) else 0) / δ := by
    have ht0 : 0 ≤ t := ht.1
    split_ifs with hq
    · exact div_le_div_of_nonneg_right (innerTent_le_one _ _ _) hδ.le
    · have hqx : x - t < q := by linarith
      rw [show innerTent (x - t) δ q = 0 from by
        have hneg : (x - t - q) / δ < 0 :=
          div_neg_of_neg_of_pos (by linarith) hδ
        simp [innerTent, min_eq_right (by linarith :
          (x - t - q) / δ ≤ 1), max_eq_left hneg.le]]
  unfold innerSmooth
  have hint := (inner_continuous x δ q).intervalIntegrable (μ := volume) (0 : ℝ) δ
  have hconst : IntervalIntegrable (fun _ : ℝ =>
      (if q ≤ x then (1 : ℝ) else 0) / δ) volume 0 δ := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hδ.le hint hconst hbound
  convert hmono using 1 <;>
    simp [intervalIntegral.integral_const, div_eq_mul_inv, hδ.ne']

theorem indicator_le_outerSmooth {x δ q : ℝ} (hδ : 0 < δ) :
    (if q ≤ x then (1 : ℝ) else 0) ≤ outerSmooth x δ q := by
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) δ) :
      (if q ≤ x then (1 : ℝ) else 0) / δ ≤ outerTent (x + t) δ q / δ := by
    split_ifs with hq
    · have hqt : q ≤ x + t := by linarith [ht.1]
      have h := indicator_le_outerTent (x := x + t) (δ := δ) (q := q) hδ
      simp only [if_pos hqt] at h
      exact div_le_div_of_nonneg_right h hδ.le
    · simpa using div_nonneg (outerTent_nonneg _ _ _) hδ.le
  unfold outerSmooth
  have hint := (outer_continuous x δ q).intervalIntegrable (μ := volume) (0 : ℝ) δ
  have hconst : IntervalIntegrable (fun _ : ℝ =>
      (if q ≤ x then (1 : ℝ) else 0) / δ) volume 0 δ := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hδ.le hconst hint hbound
  convert hmono using 1 <;>
    simp [intervalIntegral.integral_const, div_eq_mul_inv, hδ.ne']

theorem innerSmooth_eq_one {x δ q : ℝ} (hδ : 0 < δ)
    (hq : q ≤ x - 2 * δ) : innerSmooth x δ q = 1 := by
  unfold innerSmooth
  rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (1 : ℝ) / δ) (by
    intro t ht
    rw [Set.uIcc_of_le hδ.le] at ht
    change innerTent (x - t) δ q / δ = 1 / δ
    rw [innerTent_eq_one hδ (by linarith [ht.2])])]
  simp [intervalIntegral.integral_const, div_eq_mul_inv, hδ.ne']

theorem innerSmooth_eq_zero {x δ q : ℝ} (hδ : 0 < δ)
    (hq : x ≤ q) : innerSmooth x δ q = 0 := by
  unfold innerSmooth
  rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (by
    intro t ht
    rw [Set.uIcc_of_le hδ.le] at ht
    change innerTent (x - t) δ q / δ = 0
    have hdiv : (x - t - q) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hδ.le
    simp [innerTent, min_eq_right (by linarith : (x - t - q) / δ ≤ 1),
      max_eq_left hdiv])]
  simp

theorem outerSmooth_eq_zero {x δ q : ℝ} (hδ : 0 < δ)
    (hq : x + 2 * δ ≤ q) : outerSmooth x δ q = 0 := by
  unfold outerSmooth
  rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (by
    intro t ht
    rw [Set.uIcc_of_le hδ.le] at ht
    change outerTent (x + t) δ q / δ = 0
    rw [outerTent_eq_zero hδ (by linarith [ht.2])]
    simp)]
  simp

theorem outerSmooth_le_one {x δ q : ℝ} (hδ : 0 < δ) :
    outerSmooth x δ q ≤ 1 := by
  unfold outerSmooth
  have hint := (outer_continuous x δ q).intervalIntegrable (μ := volume) (0 : ℝ) δ
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / δ) volume 0 δ :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hδ.le hint hconst (by
    intro t _
    exact div_le_div_of_nonneg_right (outerTent_le_one _ _ _) hδ.le)
  convert hmono using 1
  simp [intervalIntegral.integral_const, div_eq_mul_inv, hδ.ne']

theorem inner_boundary_error {x δ q : ℝ} (hδ : 0 < δ) :
    (if q ≤ x then (1 : ℝ) else 0) - innerSmooth x δ q ≤
      if x - 2 * δ < q ∧ q ≤ x then 1 else 0 := by
  by_cases hq : q ≤ x - 2 * δ
  · have hinner := innerSmooth_eq_one hδ hq
    have hqx : q ≤ x := by linarith
    simp [hinner, hqx, not_lt.mpr hq]
  · by_cases hqx : q ≤ x
    · have hnonneg := innerSmooth_nonneg (x := x) (δ := δ) (q := q) hδ
      have hcond : x - 2 * δ < q ∧ q ≤ x := ⟨lt_of_not_ge hq, hqx⟩
      simp only [if_pos hqx, if_pos hcond]
      linarith
    · have hzero := innerSmooth_eq_zero hδ (le_of_lt (lt_of_not_ge hqx))
      simp [hzero, hqx]

theorem outer_boundary_error {x δ q : ℝ} (hδ : 0 < δ) :
    outerSmooth x δ q - (if q ≤ x then (1 : ℝ) else 0) ≤
      if x < q ∧ q < x + 2 * δ then 1 else 0 := by
  by_cases hqx : q ≤ x
  · have hupper := outerSmooth_le_one (x := x) (δ := δ) (q := q) hδ
    have hcond : ¬(x < q ∧ q < x + 2 * δ) := fun h => (not_lt.mpr hqx) h.1
    simp only [if_pos hqx, if_neg hcond]
    linarith
  · by_cases hq : x + 2 * δ ≤ q
    · have hzero := outerSmooth_eq_zero hδ hq
      simp [hzero, hqx, not_lt.mpr hq]
    · have hupper := outerSmooth_le_one (x := x) (δ := δ) (q := q) hδ
      have hcond : x < q ∧ q < x + 2 * δ :=
        ⟨lt_of_not_ge hqx, lt_of_not_ge hq⟩
      simp only [if_neg hqx, if_pos hcond]
      linarith

theorem finite_lattice_boundary_error (S : Finset ((ℤ × ℤ) × ℤ))
    {x δ : ℝ} (hδ : 0 < δ) :
    (∑ p ∈ S, ((if sqNorm p ≤ x then (1 : ℝ) else 0) -
      innerSmooth x δ (sqNorm p))) ≤
      ∑ p ∈ S, if x - 2 * δ < sqNorm p ∧ sqNorm p ≤ x then (1 : ℝ) else 0 := by
  exact Finset.sum_le_sum (fun p _ => inner_boundary_error hδ)

theorem finite_lattice_outer_boundary_error (S : Finset ((ℤ × ℤ) × ℤ))
    {x δ : ℝ} (hδ : 0 < δ) :
    (∑ p ∈ S, (outerSmooth x δ (sqNorm p) -
      (if sqNorm p ≤ x then (1 : ℝ) else 0))) ≤
      ∑ p ∈ S, if x < sqNorm p ∧ sqNorm p < x + 2 * δ then (1 : ℝ) else 0 := by
  exact Finset.sum_le_sum (fun p _ => outer_boundary_error hδ)

theorem finite_lattice_sandwich (S : Finset ((ℤ × ℤ) × ℤ))
    {x δ : ℝ} (hδ : 0 < δ) :
    (∑ p ∈ S, innerSmooth x δ (sqNorm p)) ≤
      (∑ p ∈ S, if sqNorm p ≤ x then (1 : ℝ) else 0) ∧
    (∑ p ∈ S, if sqNorm p ≤ x then (1 : ℝ) else 0) ≤
      (∑ p ∈ S, outerSmooth x δ (sqNorm p)) := by
  constructor
  · exact Finset.sum_le_sum (fun p _ => innerSmooth_le_indicator hδ)
  · exact Finset.sum_le_sum (fun p _ => indicator_le_outerSmooth hδ)

end
end NT0379Poisson

/- Support section: NT0379CubeTiling. -/

namespace NT0379CubeTiling

open MeasureTheory Set
open scoped Pointwise
open UnitAddTorus

abbrev Vec := Fin 3 → ℝ
abbrev Lattice := Fin 3 → ℤ

instance : VAdd Lattice Vec where
  vadd n x := fun i => (n i : ℝ) + x i

instance : AddAction Lattice Vec where
  zero_vadd := by
    intro x
    funext i
    change (((0 : Lattice) i : ℝ) + x i) = x i
    simp
  add_vadd := by
    intro m n x
    funext i
    change (((m i + n i : ℤ) : ℝ) + x i) = (m i : ℝ) + ((n i : ℝ) + x i)
    push_cast
    ring

instance : MeasurableConstVAdd Lattice Vec where
  measurable_const_vadd n := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.add (measurable_pi_apply i)

instance : VAddInvariantMeasure Lattice Vec (volume : Measure Vec) where
  measure_preimage_vadd n {s} hs := by
    have hp : MeasurePreserving (fun x : Vec => n +ᵥ x) := by
      convert MeasureTheory.volume_preserving_pi
        (fun i : Fin 3 => measurePreserving_add_left volume (n i : ℝ)) using 1
    exact hp.measure_preimage hs.nullMeasurableSet

def cube : Set Vec := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

def tile (n : Lattice) : Set Vec :=
  {x | ∀ i, x i ∈ Ioc (n i : ℝ) ((n i : ℝ) + 1)}

theorem tile_cover : (⋃ n : Lattice, tile n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, tile, mem_setOf_eq]
  have hi (i : Fin 3) : ∃ n : ℤ, x i ∈ Ioc (n : ℝ) ((n : ℝ) + 1) := by
    have h : x i ∈ ⋃ n : ℤ, Ioc ((0 : ℝ) + n) (0 + n + 1) := by
      rw [iUnion_Ioc_add_intCast]
      trivial
    simpa only [mem_iUnion, zero_add] using h
  choose n hn using hi
  exact ⟨n, hn⟩

theorem tile_pairwise : Pairwise (fun m n : Lattice => Disjoint (tile m) (tile n)) := by
  intro m n hmn
  apply disjoint_left.mpr
  intro x hxm hxn
  have ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
    by_contra h
    push Not at h
    exact hmn (funext h)
  exact (Set.disjoint_left.mp (pairwise_disjoint_Ioc_intCast ℝ hi)) (hxm i) (hxn i)

theorem tile_eq_vadd (n : Lattice) : tile n = n +ᵥ cube := by
  ext x
  simp only [tile, cube, mem_setOf_eq, mem_vadd_set_iff_neg_vadd_mem]
  constructor
  · intro hx i
    have h := hx i
    simp only [mem_Ioc] at h ⊢
    change 0 < (((-n) i : ℝ) + x i) ∧ (((-n) i : ℝ) + x i) ≤ 1
    simp only [Pi.neg_apply, Int.cast_neg] at *
    constructor <;> linarith
  · intro hx i
    have h := hx i
    simp only [mem_Ioc] at h ⊢
    change 0 < (((-n) i : ℝ) + x i) ∧ (((-n) i : ℝ) + x i) ≤ 1 at h
    simp only [Pi.neg_apply, Int.cast_neg] at h
    constructor <;> linarith

theorem cube_fundamental : IsAddFundamentalDomain Lattice cube (volume : Measure Vec) := by
  refine IsAddFundamentalDomain.mk' ?_ ?_
  · exact (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)).nullMeasurableSet
  · intro x
    have hx : ∃ n : Lattice, x ∈ tile n := by
      have h : x ∈ ⋃ n : Lattice, tile n := tile_cover.symm ▸ mem_univ x
      simpa using h
    obtain ⟨n, hn⟩ := hx
    refine ⟨-n, ?_, ?_⟩
    · have h : x ∈ n +ᵥ cube := (tile_eq_vadd n) ▸ hn
      simpa [mem_vadd_set_iff_neg_vadd_mem] using h
    · intro m hm
      have hxm : x ∈ tile (-m) := by
        rw [tile_eq_vadd]
        simpa [mem_vadd_set_iff_neg_vadd_mem] using hm
      have hxn : x ∈ tile n := hn
      have h : -m = n := by
        by_contra hne
        exact (Set.disjoint_left.mp (tile_pairwise hne)) hxm hxn
      simpa using congrArg Neg.neg h

theorem integral_eq_tsum_cube (f : Vec → ℂ) (hf : Integrable f) :
    (∫ x, f x) = ∑' n : Lattice, ∫ x in cube, f (n +ᵥ x) := by
  exact cube_fundamental.integral_eq_tsum'' f hf

theorem integral_eq_sum_cube (f : Vec → ℂ) (hf : Integrable f)
    (S : Finset Lattice)
    (hzero : ∀ n ∉ S, ∀ x ∈ cube, f (n +ᵥ x) = 0) :
    (∫ x, f x) = ∑ n ∈ S, ∫ x in cube, f (n +ᵥ x) := by
  rw [integral_eq_tsum_cube f hf]
  rw [tsum_eq_sum (s := S) (fun n hn => by
    calc
      (∫ x in cube, f (n +ᵥ x)) = ∫ x in cube, (0 : ℂ) := by
        apply setIntegral_congr_fun
          (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
        intro x hx
        exact hzero n hn x hx
      _ = 0 := by simp)]

def modOne (x : Vec) : UnitAddTorus (Fin 3) := fun i => (x i : UnitAddCircle)

theorem mFourier_modOne_vadd (k n : Lattice) (x : Vec) :
    mFourier (-k) (modOne (n +ᵥ x)) = mFourier (-k) (modOne x) := by
  congr 1
  funext i
  change (((n i : ℝ) + x i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hn : ((n i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n i, by simp⟩
  simp [hn]

theorem fourier_weighted_integral_eq_sum_cube
    (f : Vec → ℂ) (k : Lattice)
    (hf : Integrable (fun x => mFourier (-k) (modOne x) * f x))
    (S : Finset Lattice)
    (hzero : ∀ n ∉ S, ∀ x ∈ cube, f (n +ᵥ x) = 0) :
    (∫ x, mFourier (-k) (modOne x) * f x) =
      ∑ n ∈ S, ∫ x in cube, mFourier (-k) (modOne x) * f (n +ᵥ x) := by
  rw [integral_eq_sum_cube _ hf S]
  apply Finset.sum_congr rfl
  intro n hn
  apply setIntegral_congr_fun
    (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
  intro x hx
  dsimp only
  rw [mFourier_modOne_vadd]
  · intro n hn x hx
    simp [hzero n hn x hx]

end NT0379CubeTiling

/- Support section: NT0379Periodization. -/

/-!
Finite periodization on the unit cube, followed by the multivariate Fourier
reconstruction theorem.  The finite set of relevant translates may depend on
the compact support of the function being periodized.
-/

namespace NT0379Periodization

open MeasureTheory UnitAddTorus
open scoped BigOperators

noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Lattice := Fin 3 → ℤ
abbrev Torus := UnitAddTorus (Fin 3)

def cube : Set Vec := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

def modOne (x : Vec) : Torus := fun i => (x i : UnitAddCircle)

theorem modOne_add_lattice (x : Vec) (n : Lattice) :
    modOne (fun i => x i + n i) = modOne x := by
  funext i
  change ((x i + (n i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hn : ((n i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n i, by simp⟩
  simp [hn]

theorem coefficient_of_finite_periodization
    (F : C(Torus, ℂ)) (f : Vec → ℂ) (S : Finset Lattice) (k : Lattice)
    (hF : ∀ x ∈ cube, F (modOne x) = ∑ n ∈ S, f (fun i => x i + n i))
    (hInt : ∀ n ∈ S, IntegrableOn
      (fun x : Vec => mFourier (-k) (modOne x) *
        f (fun i => x i + n i)) cube) :
    mFourierCoeff F k =
      ∑ n ∈ S, ∫ x in cube,
        mFourier (-k) (modOne x) * f (fun i => x i + n i) := by
  rw [mFourierCoeff_eq_integral F k (fun _ => 0)]
  have hcube : {x : Vec | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} = cube := by
    ext x
    simp [cube]
  rw [hcube]
  simp only [smul_eq_mul]
  have hcube_meas : MeasurableSet cube := by
    exact MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  calc
    (∫ x in cube, mFourier (-k) (modOne x) * F (modOne x)) =
        ∫ x in cube, ∑ n ∈ S,
          mFourier (-k) (modOne x) * f (fun i => x i + n i) := by
          apply setIntegral_congr_fun hcube_meas
          intro x hx
          dsimp only
          rw [hF x hx, Finset.mul_sum]
    _ = ∑ n ∈ S, ∫ x in cube,
          mFourier (-k) (modOne x) * f (fun i => x i + n i) := by
          apply integral_finset_sum
          intro n hn
          exact hInt n hn

theorem reconstruct_at_zero (F : C(Torus, ℂ))
    (hCoeff : Summable (mFourierCoeff F)) :
    (∑' n : Lattice, mFourierCoeff F n) = F 0 := by
  have h := hasSum_mFourier_series_apply_of_summable hCoeff (0 : Torus)
  simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply,
    fourier_eval_zero, Finset.prod_const_one] at h
  simpa using h.tsum_eq

theorem poisson_of_coefficients (F : C(Torus, ℂ)) (fhat : Lattice → ℂ)
    (hCoeff : ∀ n, mFourierCoeff F n = fhat n)
    (hSum : Summable fhat) :
    (∑' n, fhat n) = F 0 := by
  have heq : mFourierCoeff F = fhat := funext hCoeff
  have hc : Summable (mFourierCoeff F) := heq.symm ▸ hSum
  simpa only [heq] using reconstruct_at_zero F hc

/-- The analytic interface for periodizing a compactly supported function on
`ℝ³`.  The finite translate set is the one meeting the chosen unit cube;
`hTile` is the corresponding finite cube tiling identity for each frequency. -/
theorem poisson_of_finite_periodization
    (F : C(Torus, ℂ)) (f : Vec → ℂ) (S : Finset Lattice)
    (fhat : Lattice → ℂ)
    (hF : ∀ x ∈ cube, F (modOne x) = ∑ n ∈ S, f (fun i => x i + n i))
    (hInt : ∀ k n, n ∈ S → IntegrableOn
      (fun x : Vec => mFourier (-k) (modOne x) *
        f (fun i => x i + n i)) cube)
    (hTile : ∀ k,
      (∑ n ∈ S, ∫ x in cube,
        mFourier (-k) (modOne x) * f (fun i => x i + n i)) = fhat k)
    (hZero : F 0 = ∑ n ∈ S, f (fun i => (n i : ℝ)))
    (hSum : Summable fhat) :
    (∑' k, fhat k) = ∑ n ∈ S, f (fun i => (n i : ℝ)) := by
  have hc (k : Lattice) : mFourierCoeff F k = fhat k :=
    (coefficient_of_finite_periodization F f S k hF (hInt k)).trans (hTile k)
  rw [poisson_of_coefficients F fhat hc hSum, hZero]

end
end NT0379Periodization

/- Support section: NT0379TorusLift. -/

namespace NT0379TorusLift

open MeasureTheory UnitAddTorus Set Function Topology Filter TopologicalSpace
open scoped BigOperators

noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Lattice := Fin 3 → ℤ
abbrev Torus := UnitAddTorus (Fin 3)

def castVec (n : Lattice) : Vec := fun i => (n i : ℝ)

theorem continuous_modOne : Continuous NT0379Periodization.modOne := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_apply i)


def translate (f : C(Vec, ℂ)) (n : Lattice) : C(Vec, ℂ) :=
  f.comp ⟨fun x => x + castVec n, continuous_id.add (continuous_pi fun _ => continuous_const)⟩

lemma tendsto_castVec_cofinite :
    Tendsto castVec cofinite (cocompact Vec) := by
  unfold castVec
  convert Tendsto.pi_map_coprodᵢ (fun _ : Fin 3 => Int.tendsto_coe_cofinite)
  · rw [coprodᵢ_cofinite]
  · rw [coprodᵢ_cocompact]

lemma finite_active (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (K : Compacts Vec) : {n : Lattice | ∃ x : K, translate f n x ≠ 0}.Finite := by
  let D : Set Vec := Set.image (fun p : Vec × Vec => p.1 - p.2) (tsupport f ×ˢ (K : Set Vec))
  have hD : IsCompact D := (hf.prod K.isCompact).image (continuous_fst.sub continuous_snd)
  have hpre : (castVec ⁻¹' D).Finite :=
    tendsto_cofinite_cocompact_iff.mp tendsto_castVec_cofinite D hD
  apply hpre.subset
  intro n hn
  obtain ⟨x, hx⟩ := hn
  change f ((x : Vec) + castVec n) ≠ 0 at hx
  have hmem : (x : Vec) + castVec n ∈ tsupport f := subset_tsupport f hx
  change castVec n ∈ D
  refine ⟨⟨(x : Vec) + castVec n, x⟩, ⟨hmem, x.property⟩, ?_⟩
  dsimp
  abel

lemma summable_translate (f : C(Vec, ℂ)) (hf : HasCompactSupport f) :
    Summable (translate f) := by
  apply ContinuousMap.summable_of_locally_summable_norm
  intro K
  refine summable_of_hasFiniteSupport ?_
  apply (finite_active f hf K).subset
  intro n hn
  simp only [mem_support] at hn ⊢
  by_contra h
  have hzero : (translate f n).restrict K = 0 := by
    ext x
    have hx : translate f n x = 0 := by
      by_contra hne
      exact h ⟨x, hne⟩
    simpa using hx
  simp [hzero] at hn

def periodicSum (f : C(Vec, ℂ)) : C(Vec, ℂ) := ∑' n : Lattice, translate f n

theorem periodicSum_apply (f : C(Vec, ℂ)) (hf : HasCompactSupport f) (x : Vec) :
    periodicSum f x = ∑' n : Lattice, f (x + castVec n) := by
  simpa only [periodicSum, translate, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    using (ContinuousMap.tsum_apply (summable_translate f hf) x).symm

theorem periodicSum_periodic (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (m : Lattice) (x : Vec) :
    periodicSum f (x + castVec m) = periodicSum f x := by
  rw [periodicSum_apply f hf, periodicSum_apply f hf]
  have h : (fun n : Lattice => f ((x + castVec m) + castVec n)) =
      (fun n : Lattice => f (x + castVec n)) ∘ Equiv.addLeft m := by
    funext n
    congr 1
    funext i
    simp [castVec, add_assoc]
  rw [h]
  simpa only [Function.comp_def] using
    ((Equiv.addLeft m).tsum_eq (fun n : Lattice => f (x + castVec n)))

theorem modOne_surjective : Surjective NT0379Periodization.modOne := by
  intro t
  have hi (i : Fin 3) : ∃ x : ℝ, (x : UnitAddCircle) = t i :=
    QuotientAddGroup.mk_surjective (t i)
  choose x hx using hi
  exact ⟨x, funext hx⟩

theorem modOne_isQuotientMap : IsQuotientMap NT0379Periodization.modOne := by
  have h : IsOpenQuotientMap (Pi.map (fun _ : Fin 3 =>
      (QuotientAddGroup.mk : ℝ → UnitAddCircle))) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  convert h.isQuotientMap using 1

theorem modOne_eq_iff (x y : Vec) :
    NT0379Periodization.modOne y = NT0379Periodization.modOne x ↔
      ∃ m : Lattice, y = x + castVec m := by
  constructor
  · intro h
    have hi (i : Fin 3) : ∃ m : ℤ, (m : ℝ) = y i - x i := by
      have heq : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub]
        exact sub_eq_zero.mpr (congrFun h i)
      simpa only [AddCircle.coe_eq_zero_iff, zsmul_one] using heq
    choose m hm using hi
    refine ⟨m, ?_⟩
    funext i
    have := hm i
    simp only [Pi.add_apply, castVec] 
    linarith
  · rintro ⟨m, rfl⟩
    exact NT0379Periodization.modOne_add_lattice x m

theorem periodicSum_eq_of_modOne_eq (f : C(Vec, ℂ))
    (hf : HasCompactSupport f) {x y : Vec}
    (h : NT0379Periodization.modOne y = NT0379Periodization.modOne x) :
    periodicSum f y = periodicSum f x := by
  obtain ⟨m, rfl⟩ := (modOne_eq_iff x y).mp h
  exact periodicSum_periodic f hf m x

def torusLift (f : C(Vec, ℂ)) (hf : HasCompactSupport f) : C(Torus, ℂ) where
  toFun t := periodicSum f (Classical.choose (modOne_surjective t))
  continuous_toFun := by
    apply modOne_isQuotientMap.continuous_iff.mpr
    have hcomp : (fun t : Torus => periodicSum f (Classical.choose (modOne_surjective t))) ∘
        NT0379Periodization.modOne = periodicSum f := by
      funext x
      apply periodicSum_eq_of_modOne_eq f hf
      exact (Classical.choose_spec (modOne_surjective _))
    rw [hcomp]
    exact (periodicSum f).continuous

theorem torusLift_apply (f : C(Vec, ℂ)) (hf : HasCompactSupport f) (x : Vec) :
    torusLift f hf (NT0379Periodization.modOne x) =
      ∑' n : Lattice, f (x + castVec n) := by
  change periodicSum f (Classical.choose (modOne_surjective _)) = _
  rw [periodicSum_eq_of_modOne_eq f hf
    (Classical.choose_spec (modOne_surjective _)), periodicSum_apply f hf]

def closedCube : Set Vec := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

theorem closedCube_compact : IsCompact closedCube := by
  convert (isCompact_univ_pi (fun _ : Fin 3 =>
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))) using 1
  ext x
  simp [closedCube, Set.pi]

def closedCubeCompact : Compacts Vec := ⟨closedCube, closedCube_compact⟩

def activeSet (f : C(Vec, ℂ)) (hf : HasCompactSupport f) : Finset Lattice :=
  (finite_active f hf closedCubeCompact).toFinset

theorem activeSet_zero (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (n : Lattice) (hn : n ∉ activeSet f hf) (x : Vec) (hx : x ∈ closedCube) :
    f (x + castVec n) = 0 := by
  by_contra hne
  apply hn
  simp only [activeSet, Set.Finite.mem_toFinset]
  exact ⟨⟨x, hx⟩, hne⟩

theorem torusLift_apply_cube (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (x : Vec) (hx : x ∈ NT0379Periodization.cube) :
    torusLift f hf (NT0379Periodization.modOne x) =
      ∑ n ∈ activeSet f hf, f (x + castVec n) := by
  rw [torusLift_apply f hf]
  apply tsum_eq_sum
  intro n hn
  apply activeSet_zero f hf n hn x
  intro i
  exact ⟨(hx i).1.le, (hx i).2⟩

theorem torusLift_zero (f : C(Vec, ℂ)) (hf : HasCompactSupport f) :
    torusLift f hf 0 = ∑ n ∈ activeSet f hf, f (castVec n) := by
  have h0 : NT0379Periodization.modOne (0 : Vec) = 0 := rfl
  rw [← h0, torusLift_apply f hf]
  simp only [zero_add]
  apply tsum_eq_sum
  intro n hn
  simpa only [zero_add] using activeSet_zero f hf n hn 0 (by
    simp [closedCube])



theorem weighted_integrable (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (k : Lattice) : Integrable
      (fun x : Vec => mFourier (-k) (NT0379Periodization.modOne x) * f x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (mFourier (-k)).continuous.comp continuous_modOne |>.mul f.continuous
  · exact hf.mul_left

theorem weighted_integrableOn_translate (f : C(Vec, ℂ)) (k n : Lattice) :
    IntegrableOn
      (fun x : Vec => mFourier (-k) (NT0379Periodization.modOne x) *
        f (x + castVec n)) NT0379Periodization.cube := by
  apply ContinuousOn.integrableOn_of_subset_isCompact
    (K := closedCube) (s := NT0379Periodization.cube)
  · apply Continuous.continuousOn
    exact ((mFourier (-k)).continuous.comp continuous_modOne).mul
      (f.continuous.comp (continuous_id.add (continuous_pi fun _ => continuous_const)))
  · exact closedCube_compact
  · exact MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  · intro x hx i
    exact ⟨(hx i).1.le, (hx i).2⟩
  · exact ((measure_mono (by intro x hx i; exact ⟨(hx i).1.le, (hx i).2⟩)).trans_lt
      closedCube_compact.measure_lt_top).ne



theorem weighted_integral_eq_finite_sum
    (f : C(Vec, ℂ)) (hf : HasCompactSupport f) (k : Lattice) :
    (∫ x, mFourier (-k) (NT0379Periodization.modOne x) * f x) =
      ∑ n ∈ activeSet f hf, ∫ x in NT0379Periodization.cube,
        mFourier (-k) (NT0379Periodization.modOne x) * f (x + castVec n) := by
  have h := NT0379CubeTiling.fourier_weighted_integral_eq_sum_cube
    f k (weighted_integrable f hf k) (activeSet f hf) (by
      intro n hn x hx
      have hz := activeSet_zero f hf n hn x (by
        intro i
        exact ⟨(hx i).1.le, (hx i).2⟩)
      rw [show n +ᵥ x = x + castVec n from by
        funext i
        change (n i : ℝ) + x i = x i + (n i : ℝ)
        ring]
      exact hz)
  calc
    (∫ x, mFourier (-k) (NT0379Periodization.modOne x) * f x) =
        ∑ n ∈ activeSet f hf, ∫ x in NT0379Periodization.cube,
          mFourier (-k) (NT0379Periodization.modOne x) * f (n +ᵥ x) := by
            exact h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      apply setIntegral_congr_fun
        (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
      intro x hx
      dsimp only
      rw [show n +ᵥ x = x + castVec n from by
        funext i
        change (n i : ℝ) + x i = x i + (n i : ℝ)
        ring]


theorem poisson_compactSupport
    (f : C(Vec, ℂ)) (hf : HasCompactSupport f) (fhat : Lattice → ℂ)
    (hInt : ∀ k n, n ∈ activeSet f hf → IntegrableOn
      (fun x : Vec => mFourier (-k) (NT0379Periodization.modOne x) *
        f (x + castVec n)) NT0379Periodization.cube)
    (hTile : ∀ k,
      (∑ n ∈ activeSet f hf, ∫ x in NT0379Periodization.cube,
        mFourier (-k) (NT0379Periodization.modOne x) *
          f (x + castVec n)) = fhat k)
    (hSum : Summable fhat) :
    (∑' k, fhat k) = ∑ n ∈ activeSet f hf, f (castVec n) := by
  apply NT0379Periodization.poisson_of_finite_periodization
    (torusLift f hf) f (activeSet f hf) fhat
  · exact torusLift_apply_cube f hf
  · exact hInt
  · exact hTile
  · exact torusLift_zero f hf
  · exact hSum


def latticeFourier (f : Vec → ℂ) (k : Lattice) : ℂ :=
  ∫ x, mFourier (-k) (NT0379Periodization.modOne x) * f x

/-- Poisson summation on `ℝ³` for a continuous compactly supported function,
with the Fourier transform normalized by the torus characters used above. -/
theorem poisson_compactSupport_integral
    (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (hSum : Summable (latticeFourier f)) :
    (∑' k : Lattice, latticeFourier f k) =
      ∑ n ∈ activeSet f hf, f (castVec n) := by
  apply poisson_compactSupport f hf (latticeFourier f)
  · intro k n hn
    exact weighted_integrableOn_translate f k n
  · intro k
    exact (weighted_integral_eq_finite_sum f hf k).symm
  · exact hSum

/-- The finite lattice sum can equivalently be written as a `tsum`; compact
support makes only the members of `activeSet` contribute. -/
theorem lattice_tsum_eq_activeSet_sum (f : C(Vec, ℂ))
    (hf : HasCompactSupport f) :
    (∑' n : Lattice, f (castVec n)) =
      ∑ n ∈ activeSet f hf, f (castVec n) := by
  apply tsum_eq_sum
  intro n hn
  simpa only [zero_add] using activeSet_zero f hf n hn 0 (by
    simp [closedCube])

theorem poisson_compactSupport_tsum
    (f : C(Vec, ℂ)) (hf : HasCompactSupport f)
    (hSum : Summable (latticeFourier f)) :
    (∑' k : Lattice, latticeFourier f k) =
      ∑' n : Lattice, f (castVec n) := by
  rw [poisson_compactSupport_integral f hf hSum,
    lattice_tsum_eq_activeSet_sum f hf]

end
end NT0379TorusLift

/- Support section: NT0379BallIntegral. -/

namespace NT0379BallIntegral

open MeasureTheory intervalIntegral

noncomputable section

/-- An antiderivative of the cosine-weighted cross-sectional area. -/
private def primitive (R k t : ℝ) : ℝ :=
  Real.pi * ((R ^ 2 - t ^ 2) * Real.sin (k * t) / k -
    2 * t * Real.cos (k * t) / k ^ 2 +
    2 * Real.sin (k * t) / k ^ 3)

private theorem primitive_hasDerivAt (R k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (primitive R k)
      (Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t)) t := by
  unfold primitive
  convert ((((((hasDerivAt_const t (R ^ 2)).sub
    ((hasDerivAt_id t).pow 2)).mul
    (Real.hasDerivAt_sin (k * t) |>.comp t ((hasDerivAt_const t k).mul (hasDerivAt_id t)))).div_const k).sub
    ((((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).mul
      (Real.hasDerivAt_cos (k * t) |>.comp t ((hasDerivAt_const t k).mul (hasDerivAt_id t)))).div_const (k ^ 2))).add
    (((hasDerivAt_const t (2 : ℝ)).mul
      (Real.hasDerivAt_sin (k * t) |>.comp t ((hasDerivAt_const t k).mul (hasDerivAt_id t)))).div_const (k ^ 3))).const_mul Real.pi using 1 <;>
    simp only [Function.comp_apply, id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at *
    <;> field_simp <;> ring

theorem integral_cross_section_cos (R k : ℝ) (hk : k ≠ 0) :
    (∫ t in -R..R, Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t)) =
      -(4 * Real.pi * R * Real.cos (k * R)) / k ^ 2 +
        (4 * Real.pi * Real.sin (k * R)) / k ^ 3 := by
  have hderiv : deriv (primitive R k) = fun t =>
      Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t) := by
    funext t
    exact (primitive_hasDerivAt R k t hk).deriv
  have hFTC := integral_deriv_eq_sub' (a := -R) (b := R) (primitive R k) hderiv
    (fun t ht => (primitive_hasDerivAt R k t hk).differentiableAt)
    (by fun_prop)
  rw [hFTC]
  simp only [primitive, Real.sin_neg, Real.cos_neg, mul_neg, neg_mul]
  field_simp
  ring

theorem integral_cross_section_eq_coefficient (R s : ℝ) (hs : 0 < s) :
    (∫ t in -R..R,
      Real.pi * (R ^ 2 - t ^ 2) *
        Real.cos (2 * Real.pi * Real.sqrt s * t)) =
      NT0379BallFourier.ballCoefficient R s := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  rw [integral_cross_section_cos R (2 * Real.pi * Real.sqrt s)
    (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hsqrt)]
  unfold NT0379BallFourier.ballCoefficient
  have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  field_simp
  ring_nf
  rw [← hsq]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)]
  ring

theorem integral_cross_section_sin (R k : ℝ) :
    (∫ t in -R..R, Real.pi * (R ^ 2 - t ^ 2) * Real.sin (k * t)) = 0 := by
  let f : ℝ → ℝ := fun t => Real.pi * (R ^ 2 - t ^ 2) * Real.sin (k * t)
  have hodd : ∀ t, f (-t) = -f t := by
    intro t
    dsimp [f]
    rw [mul_neg, Real.sin_neg]
    ring
  have hsymm := integral_comp_neg (f := f) (a := -R) (b := R)
  simp only [neg_neg] at hsymm
  have hneg : (∫ t in -R..R, f (-t)) = -(∫ t in -R..R, f t) := by
    simp_rw [hodd]
    exact integral_neg
  rw [hneg] at hsymm
  dsimp [f] at hsymm ⊢
  linarith

theorem integral_complex_disk_const (r c : ℝ) (hr : 0 ≤ r) :
    (∫ z : ℂ in Metric.closedBall 0 r, c) = Real.pi * r ^ 2 * c := by
  rw [MeasureTheory.integral_const]
  simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    Complex.volume_closedBall]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [← NNReal.coe_real_pi]
  exact Or.inl (mul_comm _ _)

theorem integral_transverse_slice (R t c : ℝ) (ht : t ^ 2 ≤ R ^ 2) :
    (∫ z : ℂ, if t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 then c else 0) =
      Real.pi * (R ^ 2 - t ^ 2) * c := by
  have hrad : 0 ≤ R ^ 2 - t ^ 2 := sub_nonneg.mpr ht
  have hset : {z : ℂ | t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2} =
      Metric.closedBall 0 (Real.sqrt (R ^ 2 - t ^ 2)) := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hz
      have hsq : ‖z‖ ^ 2 ≤ R ^ 2 - t ^ 2 := by linarith
      nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (R ^ 2 - t ^ 2), norm_nonneg z]
    · intro hz
      nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (R ^ 2 - t ^ 2), norm_nonneg z]
  have hfun : (fun z : ℂ => if t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 then c else 0) =
      Set.indicator (Metric.closedBall 0 (Real.sqrt (R ^ 2 - t ^ 2))) (fun _ => c) := by
    funext z
    rw [← hset]
    simp [Set.indicator]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_closedBall,
    integral_complex_disk_const _ c (Real.sqrt_nonneg _), Real.sq_sqrt hrad]

theorem integral_transverse_slice_all (R t c : ℝ) :
    (∫ z : ℂ, if t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 then c else 0) =
      if t ^ 2 ≤ R ^ 2 then Real.pi * (R ^ 2 - t ^ 2) * c else 0 := by
  split_ifs with ht
  · exact integral_transverse_slice R t c ht
  · have hzero : (fun z : ℂ => if t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 then c else 0) =
        fun _ => 0 := by
      funext z
      have hz : ¬t ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_nonneg ‖z‖]
      simp [hz]
    rw [hzero]
    simp

theorem integral_axis_ball_cos (R k : ℝ)
    (h : Integrable (fun p : ℝ × ℂ =>
      if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.cos (k * p.1) else 0)
      (volume.prod volume)) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.cos (k * p.1) else 0)
        ∂(volume.prod volume)) =
      ∫ t : ℝ, if t ^ 2 ≤ R ^ 2 then
        Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t) else 0 := by
  rw [MeasureTheory.integral_prod _ h]
  simp_rw [integral_transverse_slice_all]

theorem integral_piecewise_cos (R k : ℝ) (hR : 0 ≤ R) :
    (∫ t : ℝ, if t ^ 2 ≤ R ^ 2 then
      Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t) else 0) =
      ∫ t in -R..R, Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t) := by
  have hset : {t : ℝ | t ^ 2 ≤ R ^ 2} = Set.Icc (-R) R := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨hl, hu⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (by linarith : 0 ≤ R + t))]
  have hfun : (fun t : ℝ => if t ^ 2 ≤ R ^ 2 then
      Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t) else 0) =
      Set.indicator (Set.Icc (-R) R)
        (fun t => Real.pi * (R ^ 2 - t ^ 2) * Real.cos (k * t)) := by
    funext t
    rw [← hset]
    simp [Set.indicator]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (integral_of_le (by linarith : -R ≤ R)).symm

theorem integral_axis_ball_eq_coefficient (R s : ℝ) (hR : 0 ≤ R) (hs : 0 < s)
    (h : Integrable (fun p : ℝ × ℂ =>
      if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Real.cos (2 * Real.pi * Real.sqrt s * p.1) else 0)
      (volume.prod volume)) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Real.cos (2 * Real.pi * Real.sqrt s * p.1) else 0)
        ∂(volume.prod volume)) =
      NT0379BallFourier.ballCoefficient R s := by
  rw [integral_axis_ball_cos R (2 * Real.pi * Real.sqrt s) h,
    integral_piecewise_cos R (2 * Real.pi * Real.sqrt s) hR,
    integral_cross_section_eq_coefficient R s hs]

theorem axis_ball_cos_integrable (R k : ℝ) (hR : 0 ≤ R) :
    Integrable (fun p : ℝ × ℂ =>
      if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.cos (k * p.1) else 0)
      (volume.prod volume) := by
  let s : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  have hsclosed : IsClosed s := by
    dsimp [s]
    exact isClosed_le (by fun_prop : Continuous fun p : ℝ × ℂ =>
      p.1 ^ 2 + ‖p.2‖ ^ 2) continuous_const
  have hscompact : IsCompact s := by
    apply ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
      hsclosed
    intro p hp
    have h := hp
    dsimp [s] at h
    simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
    have ht : p.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
    have hz : ‖p.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg p.1]
    have hta : |p.1| ≤ R := by
      simpa [abs_of_nonneg hR] using
        ((sq_le_sq (a := p.1) (b := R)).mp ht)
    have hza : ‖p.2‖ ≤ R := by
      simpa [abs_of_nonneg (norm_nonneg p.2), abs_of_nonneg hR] using
        ((sq_le_sq (a := ‖p.2‖) (b := R)).mp hz)
    exact ⟨(abs_le.mp hta), hza⟩
  have hcont : Continuous (fun p : ℝ × ℂ => Real.cos (k * p.1)) := by fun_prop
  have hint := (hcont.continuousOn.integrableOn_compact hscompact
    (μ := volume.prod volume)).integrable_indicator hsclosed.measurableSet
  convert hint using 1

theorem integral_axis_ball_cos_eq_coefficient (R s : ℝ)
    (hR : 0 ≤ R) (hs : 0 < s) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Real.cos (2 * Real.pi * Real.sqrt s * p.1) else 0)
        ∂(volume.prod volume)) =
      NT0379BallFourier.ballCoefficient R s := by
  exact integral_axis_ball_eq_coefficient R s hR hs
    (axis_ball_cos_integrable R (2 * Real.pi * Real.sqrt s) hR)

end
end NT0379BallIntegral

/- Support section: NT0379BallRotation. -/

namespace NT0379BallRotation

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

private theorem axis_sin_integrable (R k : ℝ) (hR : 0 ≤ R) :
    Integrable (fun p : ℝ × ℂ =>
      if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0)
      (volume.prod volume) := by
  let s : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  have hsclosed : IsClosed s := by
    dsimp [s]
    exact isClosed_le (by fun_prop : Continuous fun p : ℝ × ℂ =>
      p.1 ^ 2 + ‖p.2‖ ^ 2) continuous_const
  have hscompact : IsCompact s := by
    apply ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset hsclosed
    intro p hp
    have h := hp
    dsimp [s] at h
    simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
    have ht : p.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
    have hz : ‖p.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg p.1]
    have hta : |p.1| ≤ R := by
      simpa [abs_of_nonneg hR] using ((sq_le_sq (a := p.1) (b := R)).mp ht)
    have hza : ‖p.2‖ ≤ R := by
      simpa [abs_of_nonneg (norm_nonneg p.2), abs_of_nonneg hR] using
        ((sq_le_sq (a := ‖p.2‖) (b := R)).mp hz)
    exact ⟨abs_le.mp hta, hza⟩
  have hcont : Continuous (fun p : ℝ × ℂ => Real.sin (k * p.1)) := by fun_prop
  have hint := (hcont.continuousOn.integrableOn_compact hscompact
    (μ := volume.prod volume)).integrable_indicator hsclosed.measurableSet
  convert hint using 1

theorem integral_axis_ball_sin (R k : ℝ) (hR : 0 ≤ R) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0)
        ∂(volume.prod volume)) = 0 := by
  rw [MeasureTheory.integral_prod _ (axis_sin_integrable R k hR)]
  simp_rw [NT0379BallIntegral.integral_transverse_slice_all]
  have hset : {t : ℝ | t ^ 2 ≤ R ^ 2} = Set.Icc (-R) R := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨hl, hu⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (by linarith : 0 ≤ R + t))]
  have hfun : (fun t : ℝ => if t ^ 2 ≤ R ^ 2 then
      Real.pi * (R ^ 2 - t ^ 2) * Real.sin (k * t) else 0) =
      Set.indicator (Set.Icc (-R) R)
        (fun t => Real.pi * (R ^ 2 - t ^ 2) * Real.sin (k * t)) := by
    funext t
    rw [← hset]
    simp [Set.indicator]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [(intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm]
  exact NT0379BallIntegral.integral_cross_section_sin R k

theorem integral_axis_ball_complex (R s : ℝ) (hR : 0 ≤ R) (hs : 0 < s) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Complex.exp (-((2 * Real.pi * Real.sqrt s * p.1 : ℝ) : ℂ) * Complex.I)
       else 0) ∂(volume.prod volume)) =
      (NT0379BallFourier.ballCoefficient R s : ℂ) := by
  let k : ℝ := 2 * Real.pi * Real.sqrt s
  have hc := NT0379BallIntegral.axis_ball_cos_integrable R k hR
  have hsin := axis_sin_integrable R k hR
  have hcosC : Integrable (fun p : ℝ × ℂ =>
      ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.cos (k * p.1) else 0 : ℝ) : ℂ))
      (volume.prod volume) := hc.ofReal
  have hsinC : Integrable (fun p : ℝ × ℂ =>
      ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0 : ℝ) : ℂ))
      (volume.prod volume) := hsin.ofReal
  have hfun : (fun p : ℝ × ℂ =>
      if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Complex.exp (-((k * p.1 : ℝ) : ℂ) * Complex.I) else 0) =
      (fun p => ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Real.cos (k * p.1) else 0 : ℝ) : ℂ) -
        ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
          Real.sin (k * p.1) else 0 : ℝ) : ℂ) * Complex.I) := by
    funext p
    split_ifs with hp
    · simpa using (Complex.cos_sub_sin_I (k * p.1)).symm
    · simp
  change (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Complex.exp (-((k * p.1 : ℝ) : ℂ) * Complex.I) else 0)
        ∂(volume.prod volume)) = _
  rw [hfun, integral_sub hcosC (hsinC.mul_const _)]
  have hmul := MeasureTheory.integral_mul_const (μ := volume.prod volume) Complex.I
    (fun p : ℝ × ℂ =>
      ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0 : ℝ) : ℂ))
  have hsint : (∫ p : ℝ × ℂ,
      (((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0 : ℝ) : ℂ) *
        Complex.I) ∂(volume.prod volume)) = 0 := by
    calc
      _ = (∫ p : ℝ × ℂ,
          ((if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.sin (k * p.1) else 0 : ℝ) : ℂ)
            ∂(volume.prod volume)) * Complex.I := hmul
      _ = 0 := by
        rw [integral_complex_ofReal, integral_axis_ball_sin R k hR]
        simp
  rw [hsint]
  simp only [sub_zero]
  exact_mod_cast NT0379BallIntegral.integral_axis_ball_cos_eq_coefficient R s hR hs

private abbrev E := WithLp 2 (ℝ × ℂ)

private theorem norm_sq_coordinates (x : E) :
    ‖x‖ ^ 2 = (WithLp.ofLp x).1 ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem axis_inner (s : ℝ) (x : E) :
    ⟪WithLp.toLp 2 (s, (0 : ℂ)), x⟫_ℝ = s * (WithLp.ofLp x).1 := by
  rw [WithLp.prod_inner_apply]
  simp
  calc
    ⟪s, (WithLp.ofLp x).1⟫_ℝ =
        ⟪s • (1 : ℝ), (WithLp.ofLp x).1 • (1 : ℝ)⟫_ℝ := by simp
    _ = s * (WithLp.ofLp x).1 := by
      rw [real_inner_smul_left, real_inner_smul_right]
      simp

private theorem integral_axis_euclidean (R s : ℝ) (hR : 0 ≤ R) (hs : 0 < s) :
    (∫ x : E, if ‖x‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪WithLp.toLp 2 (Real.sqrt s, (0 : ℂ)), x⟫_ℝ : ℝ) : ℂ) *
        Complex.I) else 0) = (NT0379BallFourier.ballCoefficient R s : ℂ) := by
  let g : E → ℂ := fun x => if ‖x‖ ^ 2 ≤ R ^ 2 then
    Complex.exp (-((2 * Real.pi * ⟪WithLp.toLp 2 (Real.sqrt s, (0 : ℂ)), x⟫_ℝ : ℝ) : ℂ) *
      Complex.I) else 0
  have hmp := WithLp.volume_preserving_toLp ℝ ℂ
  have hme := (MeasurableEquiv.toLp 2 (ℝ × ℂ)).measurableEmbedding
  have hchange := hmp.integral_comp hme g
  change (∫ x : E, g x) = _
  rw [← hchange]
  change (∫ p : ℝ × ℂ, g (WithLp.toLp 2 p) ∂(volume.prod volume)) = _
  rw [← integral_axis_ball_complex R s hR hs]
  congr 1
  funext p
  change (if ‖WithLp.toLp 2 p‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi *
        ⟪WithLp.toLp 2 (Real.sqrt s, (0 : ℂ)), WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) *
        Complex.I) else 0) = _
  rw [axis_inner, norm_sq_coordinates]
  simp [mul_assoc]

theorem integral_ball_frequency (R : ℝ) (q : E) (hR : 0 ≤ R) (hq : q ≠ 0) :
    (∫ x : E, if ‖x‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪q, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
      else 0) = NT0379BallFourier.ballCoefficient R (‖q‖ ^ 2) := by
  let w : E := WithLp.toLp 2 (‖q‖, (0 : ℂ))
  have hw : ‖w‖ = ‖q‖ := by simp [w, WithLp.norm_toLp_fst]
  let T : E ≃ₗᵢ[ℝ] E :=
    Submodule.reflection (ℝ ∙ (q - w))ᗮ
  have hTq : T q = w := Submodule.reflection_sub hw.symm
  have hs : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hsqrt : Real.sqrt (‖q‖ ^ 2) = ‖q‖ := Real.sqrt_sq_eq_abs _ |>.trans (abs_of_nonneg (norm_nonneg q))
  have haxis := integral_axis_euclidean R (‖q‖ ^ 2) hR hs
  have hmap := (LinearIsometryEquiv.measurePreserving T).integral_comp
    T.toHomeomorph.measurableEmbedding
    (fun x : E => if ‖x‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪q, x⟫_ℝ : ℝ) : ℂ) * Complex.I) else 0)
  rw [← hmap]
  rw [← haxis]
  congr 1
  funext x
  have hinner : ⟪q, T x⟫_ℝ = ⟪w, x⟫_ℝ := by
    calc
      _ = ⟪T q, T (T x)⟫_ℝ := (T.inner_map_map q (T x)).symm
      _ = ⟪w, x⟫_ℝ := by
        rw [hTq]
        change ⟪w, Submodule.reflection (ℝ ∙ (q - w))ᗮ
          (Submodule.reflection (ℝ ∙ (q - w))ᗮ x)⟫_ℝ = _
        rw [Submodule.reflection_reflection]
  simp only [T.norm_map, hinner, hsqrt]
  rfl

theorem integral_ball_frequency_coordinates (R a : ℝ) (b : ℂ)
    (hR : 0 ≤ R) (hab : 0 < a ^ 2 + ‖b‖ ^ 2) :
    (∫ p : ℝ × ℂ,
      (if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
        Complex.exp (-((2 * Real.pi *
          ⟪WithLp.toLp 2 (a, b), WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) * Complex.I)
        else 0) ∂(volume.prod volume)) =
      NT0379BallFourier.ballCoefficient R (a ^ 2 + ‖b‖ ^ 2) := by
  let q : E := WithLp.toLp 2 (a, b)
  have hnorm : ‖q‖ ^ 2 = a ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_sq_coordinates]
  have hq : q ≠ 0 := by
    intro h
    have : ‖q‖ ^ 2 = 0 := by rw [h]; simp
    linarith
  have hmain := integral_ball_frequency R q hR hq
  rw [hnorm] at hmain
  have hmp := WithLp.volume_preserving_toLp ℝ ℂ
  have hme := (MeasurableEquiv.toLp 2 (ℝ × ℂ)).measurableEmbedding
  have hchange := hmp.integral_comp hme
    (fun x : E => if ‖x‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪q, x⟫_ℝ : ℝ) : ℂ) * Complex.I) else 0)
  rw [← hchange] at hmain
  change (∫ p : ℝ × ℂ,
    (if ‖WithLp.toLp 2 p‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪q, WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) *
        Complex.I) else 0) ∂(volume.prod volume)) = _ at hmain
  convert hmain using 1
  congr 1
  funext p
  rw [norm_sq_coordinates]

end
end NT0379BallRotation

/- Support section: NT0379SmoothedDecay. -/

namespace NT0379SmoothedDecay

open MeasureTheory NT0379BallFourier NT0379Poisson
noncomputable section

/-- The coefficient obtained by averaging the exact ball coefficient twice in squared radius. -/
def innerCoefficient (x δ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..δ, ∫ u in (0 : ℝ)..δ,
    ballCoefficient (Real.sqrt (x - t - u)) s / δ ^ 2

/-- The outer counterpart uses the same two squared-radius averages. -/
def outerCoefficient (x δ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..δ, ∫ u in (0 : ℝ)..δ,
    ballCoefficient (Real.sqrt (x + t + u)) s / δ ^ 2

private theorem coefficient_continuous (s : ℝ) :
    Continuous (fun r : ℝ => ballCoefficient (Real.sqrt r) s) := by
  unfold ballCoefficient
  fun_prop

private theorem inner_integrand_continuous (x δ s t : ℝ) :
    Continuous (fun u : ℝ => ballCoefficient (Real.sqrt (x - t - u)) s / δ ^ 2) := by
  exact ((coefficient_continuous s).comp (by fun_prop)).div_const _

private theorem outer_integrand_continuous (x δ s t : ℝ) :
    Continuous (fun u : ℝ => ballCoefficient (Real.sqrt (x + t + u)) s / δ ^ 2) := by
  exact ((coefficient_continuous s).comp (by fun_prop)).div_const _

/-- A bounded real function remains bounded after a normalized double interval average. -/
theorem double_average_bound {δ M : ℝ} (hδ : 0 < δ)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) δ, ∀ u ∈ Set.Icc (0 : ℝ) δ, |f t u| ≤ M) :
    |∫ t in (0 : ℝ)..δ, ∫ u in (0 : ℝ)..δ, f t u / δ ^ 2| ≤ M := by
  have hδsq : 0 < δ ^ 2 := by positivity
  have hinner (t : ℝ) (ht' : t ∈ Set.Icc (0 : ℝ) δ) :
      |∫ u in (0 : ℝ)..δ, f t u / δ ^ 2| ≤ M / δ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => f t u / δ ^ 2) (C := M / δ ^ 2) (by
        intro u hu
        have hu : u ∈ Set.Icc (0 : ℝ) δ := by
          have hu' : u ∈ Set.uIcc (0 : ℝ) δ := Set.uIoc_subset_uIcc hu
          simpa [Set.uIcc_of_le hδ.le] using hu'
        simpa [Real.norm_eq_abs, abs_div, abs_of_pos hδsq] using
          (div_le_div_of_nonneg_right (hf t ht' u hu) hδsq.le))
    simpa [Real.norm_eq_abs, abs_of_pos hδ, div_eq_mul_inv,
      pow_two, mul_assoc, hδ.ne'] using hb
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => ∫ u in (0 : ℝ)..δ, f t u / δ ^ 2) (C := M / δ) (by
      intro t ht'
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        have h : t ∈ Set.uIcc (0 : ℝ) δ := Set.uIoc_subset_uIcc ht'
        simpa [Set.uIcc_of_le hδ.le] using h
      change |∫ u in (0 : ℝ)..δ, f t u / δ ^ 2| ≤ M / δ
      exact hinner t ht')
  simpa [Real.norm_eq_abs, abs_of_pos hδ, div_eq_mul_inv, hδ.ne'] using hb

private theorem coefficient_bound_of_radius {R T s : ℝ}
    (hR : 1 ≤ R) (hRT : R ≤ T) (hs : 1 ≤ s) :
    |ballCoefficient R s| ≤
      T / (Real.pi * s) + 1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := by
  calc
    _ ≤ R / (Real.pi * s) + 1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) :=
      ballCoefficient_bound hR hs
    _ ≤ _ := by gcongr

theorem innerCoefficient_bound {x δ s : ℝ}
    (hδ : 0 < δ) (hx : 1 + 2 * δ ≤ x) (hs : 1 ≤ s) :
    |innerCoefficient x δ s| ≤
      Real.sqrt x / (Real.pi * s) +
        1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := by
  unfold innerCoefficient
  apply double_average_bound hδ
  intro t ht u hu
  have hr : 1 ≤ x - t - u := by
    linarith [ht.2, hu.2]
  have hru : x - t - u ≤ x := by linarith [ht.1, hu.1]
  have hsqrt : 1 ≤ Real.sqrt (x - t - u) := by
    simpa using Real.sqrt_le_sqrt hr
  exact coefficient_bound_of_radius hsqrt (Real.sqrt_le_sqrt hru) hs

theorem outerCoefficient_bound {x δ s : ℝ}
    (hδ : 0 < δ) (hx : 1 ≤ x) (hs : 1 ≤ s) :
    |outerCoefficient x δ s| ≤
      Real.sqrt (x + 2 * δ) / (Real.pi * s) +
        1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := by
  unfold outerCoefficient
  apply double_average_bound hδ
  intro t ht u hu
  have hr : 1 ≤ x + t + u := by
    linarith [ht.1, hu.1]
  have hru : x + t + u ≤ x + 2 * δ := by linarith [ht.2, hu.2]
  have hsqrt : 1 ≤ Real.sqrt (x + t + u) := by
    simpa using Real.sqrt_le_sqrt hr
  exact coefficient_bound_of_radius hsqrt (Real.sqrt_le_sqrt hru) hs

theorem innerCoefficient_low {x δ s : ℝ}
    (hδ : 0 < δ) (hx : 1 + 2 * δ ≤ x) (hs : 1 ≤ s) :
    |innerCoefficient x δ s| ≤
      (Real.sqrt x / Real.pi + 1 / (2 * Real.pi ^ 2)) / s := by
  have h := innerCoefficient_bound hδ hx hs
  have hsqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  calc
    _ ≤ Real.sqrt x / (Real.pi * s) +
        1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := h
    _ ≤ Real.sqrt x / (Real.pi * s) + 1 / (2 * Real.pi ^ 2 * s) := by
      apply add_le_add_right
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi ^ 2 * s by positivity)
        (sub_nonneg.mpr hsqrt)]
    _ = _ := by ring

theorem outerCoefficient_low {x δ s : ℝ}
    (hδ : 0 < δ) (hx : 1 ≤ x) (hs : 1 ≤ s) :
    |outerCoefficient x δ s| ≤
      (Real.sqrt (x + 2 * δ) / Real.pi + 1 / (2 * Real.pi ^ 2)) / s := by
  have h := outerCoefficient_bound hδ hx hs
  have hsqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  calc
    _ ≤ Real.sqrt (x + 2 * δ) / (Real.pi * s) +
        1 / (2 * Real.pi ^ 2 * s * Real.sqrt s) := h
    _ ≤ Real.sqrt (x + 2 * δ) / (Real.pi * s) + 1 / (2 * Real.pi ^ 2 * s) := by
      apply add_le_add_right
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi ^ 2 * s by positivity)
        (sub_nonneg.mpr hsqrt)]
    _ = _ := by ring


end
end NT0379SmoothedDecay

/- Support section: NT0379SmoothedDecayDerivative. -/

namespace NT0379SmoothedDecay

open NT0379BallFourier NT0379Poisson MeasureTheory
noncomputable section

def radialB (R k : ℝ) : ℝ :=
  4 * Real.pi * (Real.sin (k * R) - k * R * Real.cos (k * R)) / k ^ 3

def radialF (R k : ℝ) : ℝ :=
  8 * Real.pi / k ^ 3 *
    (-R ^ 2 * Real.sin (k * R) - 3 * R * Real.cos (k * R) / k +
      3 * Real.sin (k * R) / k ^ 2)

def radialH (R k : ℝ) : ℝ :=
  16 * Real.pi / k ^ 3 *
    (R ^ 3 * Real.cos (k * R) / k - 6 * R ^ 2 * Real.sin (k * R) / k ^ 2 -
      15 * R * Real.cos (k * R) / k ^ 3 + 15 * Real.sin (k * R) / k ^ 4)

theorem radialF_deriv (R k : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun r => radialF r k) (2 * R * radialB R k) R := by
  have hsin : HasDerivAt (fun r => Real.sin (k * r))
      (Real.cos (k * R) * k) R := by
    convert (Real.hasDerivAt_sin (k * R)).comp R
      ((hasDerivAt_id R).const_mul k) using 1 <;> ring
  have hcos : HasDerivAt (fun r => Real.cos (k * r))
      (-Real.sin (k * R) * k) R := by
    convert (Real.hasDerivAt_cos (k * R)).comp R
      ((hasDerivAt_id R).const_mul k) using 1 <;> ring
  have hpow : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
    convert (hasDerivAt_id R).pow 2 using 1 <;> simp [id_eq] <;> ring
  have hfirst := (hpow.mul hsin).neg
  have hsecond := (((hasDerivAt_id R).mul hcos).const_mul (3 : ℝ)).div_const k
  have hthird := (hsin.const_mul (3 : ℝ)).div_const (k ^ 2)
  have hinside := (hfirst.sub hsecond).add hthird
  have hfull := hinside.const_mul (8 * Real.pi / k ^ 3)
  unfold radialF radialB
  convert hfull using 1
  · ext r; simp [id_eq, hk]; ring
  · simp only [id_eq]
    field_simp [hk]
    ring

theorem radialH_deriv (R k : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun r => radialH r k) (2 * R * radialF R k) R := by
  have hsin : HasDerivAt (fun r => Real.sin (k * r))
      (Real.cos (k * R) * k) R := by
    convert (Real.hasDerivAt_sin (k * R)).comp R
      ((hasDerivAt_id R).const_mul k) using 1 <;> ring
  have hcos : HasDerivAt (fun r => Real.cos (k * r))
      (-Real.sin (k * R) * k) R := by
    convert (Real.hasDerivAt_cos (k * R)).comp R
      ((hasDerivAt_id R).const_mul k) using 1 <;> ring
  have hpow2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
    convert (hasDerivAt_id R).pow 2 using 1 <;> simp [id_eq]
  have hpow3 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * R ^ 2) R := by
    convert (hasDerivAt_id R).pow 3 using 1 <;> simp [id_eq]
  have hfirst := ((hpow3.mul hcos).div_const k)
  have hsecond := (((hpow2.mul hsin).const_mul (6 : ℝ)).div_const (k ^ 2))
  have hthird := ((((hasDerivAt_id R).mul hcos).const_mul (15 : ℝ)).div_const (k ^ 3))
  have hfourth := ((hsin.const_mul (15 : ℝ)).div_const (k ^ 4))
  have hinside := ((hfirst.sub hsecond).sub hthird).add hfourth
  have hfull := hinside.const_mul (16 * Real.pi / k ^ 3)
  unfold radialH radialF
  convert hfull using 1
  · ext r; simp [id_eq, hk]; ring
  · simp only [id_eq]
    field_simp [hk]
    ring

theorem radialF_sq_deriv {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    HasDerivAt (fun v => radialF (Real.sqrt v) k)
      (radialB (Real.sqrt r) k) r := by
  have hsqrt : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  convert (radialF_deriv (Real.sqrt r) k hk).comp r
    (Real.hasDerivAt_sqrt hr.ne') using 1
  · field_simp [hsqrt]

theorem radialH_sq_deriv {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    HasDerivAt (fun v => radialH (Real.sqrt v) k)
      (radialF (Real.sqrt r) k) r := by
  have hsqrt : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  convert (radialH_deriv (Real.sqrt r) k hk).comp r
    (Real.hasDerivAt_sqrt hr.ne') using 1
  · field_simp [hsqrt]

theorem radialB_eq_ballCoefficient {R s : ℝ} (hs : 0 < s) :
    radialB R (2 * Real.pi * Real.sqrt s) =
      NT0379BallFourier.ballCoefficient R s := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  unfold radialB NT0379BallFourier.ballCoefficient
  field_simp [hpi, hs.ne', hsqrt]
  rw [Real.sq_sqrt hs.le]
  ring

theorem integral_radialB_sq {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    (∫ r in a..b, radialB (Real.sqrt r) k) =
      radialF (Real.sqrt b) k - radialF (Real.sqrt a) k := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    apply radialF_sq_deriv _ hk
    have hmin : 0 < min a b := lt_min ha hb
    exact hmin.trans_le (by simpa [Set.uIcc] using hr.1)
  · unfold radialB
    exact ((by fun_prop : Continuous fun r =>
      4 * Real.pi * (Real.sin (k * Real.sqrt r) - k * Real.sqrt r *
        Real.cos (k * Real.sqrt r)) / k ^ 3).continuousOn).intervalIntegrable

theorem integral_radialF_sq {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    (∫ r in a..b, radialF (Real.sqrt r) k) =
      radialH (Real.sqrt b) k - radialH (Real.sqrt a) k := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    apply radialH_sq_deriv _ hk
    have hmin : 0 < min a b := lt_min ha hb
    exact hmin.trans_le (by simpa [Set.uIcc] using hr.1)
  · unfold radialF
    exact ((by fun_prop : Continuous fun r =>
      8 * Real.pi / k ^ 3 * (-Real.sqrt r ^ 2 * Real.sin (k * Real.sqrt r) -
        3 * Real.sqrt r * Real.cos (k * Real.sqrt r) / k +
        3 * Real.sin (k * Real.sqrt r) / k ^ 2)).continuousOn).intervalIntegrable

theorem outerCoefficient_eq_corners {x δ s : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hs : 0 < s) :
    outerCoefficient x δ s =
      (radialH (Real.sqrt (x + 2 * δ)) (2 * Real.pi * Real.sqrt s) -
        2 * radialH (Real.sqrt (x + δ)) (2 * Real.pi * Real.sqrt s) +
        radialH (Real.sqrt x) (2 * Real.pi * Real.sqrt s)) / δ ^ 2 := by
  let k := 2 * Real.pi * Real.sqrt s
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (ne_of_gt (Real.sqrt_pos.2 hs))
  have h1 : 0 < x + δ := by linarith
  have h2 : 0 < x + 2 * δ := by linarith
  unfold outerCoefficient
  simp_rw [← radialB_eq_ballCoefficient hs]
  have hu (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) δ) :
      (∫ u in (0 : ℝ)..δ, radialB (Real.sqrt (x + t + u)) k / δ ^ 2) =
        (radialF (Real.sqrt (x + t + δ)) k - radialF (Real.sqrt (x + t)) k) / δ ^ 2 := by
    rw [intervalIntegral.integral_div]
    rw [show (fun u => radialB (Real.sqrt (x + t + u)) k) =
      fun u => radialB (Real.sqrt (u + (x + t))) k by funext u; congr 2 <;> ring]
    change (∫ u in (0 : ℝ)..δ, radialB (Real.sqrt (u + (x + t))) k) / δ ^ 2 = _
    rw [intervalIntegral.integral_comp_add_right
      (f := fun r => radialB (Real.sqrt r) k) (x + t)]
    rw [integral_radialB_sq]
    · ring_nf
    · have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      linarith [ht'.1]
    · have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      linarith [ht'.1]
    · exact hk
  rw [intervalIntegral.integral_congr hu]
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub]
  rw [show (fun t => radialF (Real.sqrt (x + t + δ)) k) =
    fun t => radialF (Real.sqrt (t + (x + δ))) k by funext t; congr 2 <;> ring]
  rw [show (fun t => radialF (Real.sqrt (x + t)) k) =
    fun t => radialF (Real.sqrt (t + x)) k by funext t; congr 2 <;> ring]
  rw [intervalIntegral.integral_comp_add_right
    (f := fun r => radialF (Real.sqrt r) k) (x + δ)]
  rw [intervalIntegral.integral_comp_add_right
    (f := fun r => radialF (Real.sqrt r) k) x]
  simp only [zero_add]
  rw [show δ + (x + δ) = x + 2 * δ by ring,
    show δ + x = x + δ by ring]
  rw [integral_radialF_sq h1 h2 hk, integral_radialF_sq hx h1 hk]
  dsimp [k]
  ring
  all_goals
    apply Continuous.intervalIntegrable
    unfold radialF
    fun_prop

theorem radialH_abs_le {R k : ℝ} (hR : 1 ≤ R) (hk : 1 ≤ k) :
    |radialH R k| ≤ 592 * Real.pi * R ^ 3 / k ^ 4 := by
  have hR0 : 0 ≤ R := by linarith
  have hk0 : 0 < k := by linarith
  have hsin := Real.abs_sin_le_one (k * R)
  have hcos := Real.abs_cos_le_one (k * R)
  have h1 : |R ^ 3 * Real.cos (k * R) / k| ≤ R ^ 3 / k := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ 3), abs_of_pos hk0]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hcos) hk0.le
  have h2 : |6 * R ^ 2 * Real.sin (k * R) / k ^ 2| ≤ 6 * R ^ 2 / k ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (6 : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ R ^ 2), abs_of_pos (by positivity : 0 < k ^ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hsin) (by positivity)
  have h3 : |15 * R * Real.cos (k * R) / k ^ 3| ≤ 15 * R / k ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (15 : ℝ)),
      abs_of_nonneg hR0, abs_of_pos (by positivity : 0 < k ^ 3)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hcos) (by positivity)
  have h4 : |15 * Real.sin (k * R) / k ^ 4| ≤ 15 / k ^ 4 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (15 : ℝ)),
      abs_of_pos (by positivity : 0 < k ^ 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hsin) (by positivity)
  have hbound : |R ^ 3 * Real.cos (k * R) / k -
      6 * R ^ 2 * Real.sin (k * R) / k ^ 2 -
      15 * R * Real.cos (k * R) / k ^ 3 +
      15 * Real.sin (k * R) / k ^ 4| ≤
      R ^ 3 / k + 6 * R ^ 2 / k ^ 2 + 15 * R / k ^ 3 + 15 / k ^ 4 := by
    have ha := abs_sub_le (R ^ 3 * Real.cos (k * R) / k) 0
      (6 * R ^ 2 * Real.sin (k * R) / k ^ 2)
    have hb := abs_sub_le
      (R ^ 3 * Real.cos (k * R) / k -
        6 * R ^ 2 * Real.sin (k * R) / k ^ 2) 0
      (15 * R * Real.cos (k * R) / k ^ 3)
    have hc := abs_add_le
      (R ^ 3 * Real.cos (k * R) / k -
        6 * R ^ 2 * Real.sin (k * R) / k ^ 2 -
        15 * R * Real.cos (k * R) / k ^ 3)
      (15 * Real.sin (k * R) / k ^ 4)
    simp only [sub_zero, zero_sub, abs_neg] at ha hb
    linarith
  have hpoly : R ^ 3 / k + 6 * R ^ 2 / k ^ 2 +
      15 * R / k ^ 3 + 15 / k ^ 4 ≤ 37 * R ^ 3 / k := by
    have hR2 : R ^ 2 ≤ R ^ 3 := by nlinarith [mul_nonneg (pow_nonneg hR0 2) (sub_nonneg.mpr hR)]
    have hR1 : R ≤ R ^ 3 := by nlinarith [sq_nonneg (R - 1)]
    have hR3 : 1 ≤ R ^ 3 := by nlinarith [sq_nonneg (R - 1)]
    have hk2 : 1 / k ^ 2 ≤ 1 / k := by
      apply one_div_le_one_div_of_le hk0
      nlinarith [mul_nonneg (show 0 ≤ k by positivity) (sub_nonneg.mpr hk)]
    have hk3 : 1 / k ^ 3 ≤ 1 / k := by
      apply one_div_le_one_div_of_le hk0
      nlinarith [mul_nonneg (show 0 ≤ k ^ 2 by positivity) (sub_nonneg.mpr hk)]
    have hk4 : 1 / k ^ 4 ≤ 1 / k := by
      apply one_div_le_one_div_of_le hk0
      nlinarith [mul_nonneg (show 0 ≤ k ^ 3 by positivity) (sub_nonneg.mpr hk)]
    have hp1 : R ^ 2 / k ^ 2 ≤ R ^ 3 / k := by
      calc
        _ ≤ R ^ 3 / k ^ 2 := by gcongr
        _ ≤ R ^ 3 / k := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ R ^ 3)
    have hp2 : R / k ^ 3 ≤ R ^ 3 / k := by
      calc
        _ ≤ R ^ 3 / k ^ 3 := by gcongr
        _ ≤ R ^ 3 / k := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hk3 (by positivity : 0 ≤ R ^ 3)
    have hp3 : 1 / k ^ 4 ≤ R ^ 3 / k := by
      calc
        _ ≤ R ^ 3 / k ^ 4 := by gcongr
        _ ≤ R ^ 3 / k := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hk4 (by positivity : 0 ≤ R ^ 3)
    calc
      _ = R ^ 3 / k + 6 * (R ^ 2 / k ^ 2) +
          15 * (R / k ^ 3) + 15 * (1 / k ^ 4) := by ring
      _ ≤ R ^ 3 / k + 6 * (R ^ 3 / k) +
          15 * (R ^ 3 / k) + 15 * (R ^ 3 / k) := by gcongr
      _ = _ := by ring
  unfold radialH
  rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (16 : ℝ) * Real.pi),
    abs_of_pos (by positivity : 0 < k ^ 3)]
  calc
    _ ≤ (16 * Real.pi) / k ^ 3 *
      (R ^ 3 / k + 6 * R ^ 2 / k ^ 2 + 15 * R / k ^ 3 + 15 / k ^ 4) := by
      gcongr
    _ ≤ (16 * Real.pi) / k ^ 3 * (37 * R ^ 3 / k) := by gcongr
    _ = _ := by ring

theorem radialH_abs_le_of_radius {R T k : ℝ}
    (hR : 1 ≤ R) (hRT : R ≤ T) (hk : 1 ≤ k) :
    |radialH R k| ≤ 592 * Real.pi * T ^ 3 / k ^ 4 := by
  have hpow : R ^ 3 ≤ T ^ 3 := by gcongr
  exact (radialH_abs_le hR hk).trans (by gcongr)

theorem outerCoefficient_high {x δ s : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ) (hs : 1 ≤ s) :
    |outerCoefficient x δ s| ≤
      148 * Real.sqrt (x + 2 * δ) ^ 3 /
        (Real.pi ^ 3 * δ ^ 2 * s ^ 2) := by
  let k := 2 * Real.pi * Real.sqrt s
  let T := Real.sqrt (x + 2 * δ)
  have hk : 1 ≤ k := by
    have hsqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
    have hpi : 3 < Real.pi := Real.pi_gt_three
    dsimp [k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ Real.pi by positivity)]
  have hT : 1 ≤ T := by
    dsimp [T]
    have hx' : 1 ≤ x + 2 * δ := by linarith
    simpa using Real.sqrt_le_sqrt hx'
  have h0 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have h1 : 1 ≤ Real.sqrt (x + δ) := by
    have h : 1 ≤ x + δ := by linarith
    simpa using Real.sqrt_le_sqrt h
  have h0T : Real.sqrt x ≤ T := by
    change Real.sqrt x ≤ Real.sqrt (x + 2 * δ)
    exact Real.sqrt_le_sqrt (by linarith)
  have h1T : Real.sqrt (x + δ) ≤ T := by
    change Real.sqrt (x + δ) ≤ Real.sqrt (x + 2 * δ)
    exact Real.sqrt_le_sqrt (by linarith)
  have hH0 := radialH_abs_le_of_radius h0 h0T hk
  have hH1 := radialH_abs_le_of_radius h1 h1T hk
  have hH2 := radialH_abs_le_of_radius hT le_rfl hk
  let C := 592 * Real.pi * T ^ 3 / k ^ 4
  have hcorners : |radialH T k - 2 * radialH (Real.sqrt (x + δ)) k +
      radialH (Real.sqrt x) k| ≤ 4 * C := by
    have ha := abs_sub_le (radialH T k) 0
      (2 * radialH (Real.sqrt (x + δ)) k)
    have hb := abs_add_le
      (radialH T k - 2 * radialH (Real.sqrt (x + δ)) k)
      (radialH (Real.sqrt x) k)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
    dsimp [C] at *
    linarith
  rw [outerCoefficient_eq_corners (by linarith) hδ (by linarith)]
  change |(radialH T k - 2 * radialH (Real.sqrt (x + δ)) k +
    radialH (Real.sqrt x) k) / δ ^ 2| ≤ _
  rw [abs_div, abs_of_pos (by positivity : 0 < δ ^ 2)]
  have hdiv : |radialH T k - 2 * radialH (Real.sqrt (x + δ)) k +
      radialH (Real.sqrt x) k| / δ ^ 2 ≤ 4 * C / δ ^ 2 :=
    div_le_div_of_nonneg_right hcorners (by positivity)
  calc
    _ ≤ 4 * C / δ ^ 2 := hdiv
    _ = _ := by
      dsimp [C, k, T]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith : 0 < s))
      field_simp [hpi, hδ.ne', hsqrt]
      have hpow : Real.sqrt s ^ 4 = s ^ 2 := by
        calc
          _ = (Real.sqrt s ^ 2) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ s)]
      rw [hpow]
      ring

theorem innerCoefficient_eq_corners {x δ s : ℝ}
    (hx : 2 * δ < x) (hδ : 0 < δ) (hs : 0 < s) :
    innerCoefficient x δ s =
      (radialH (Real.sqrt x) (2 * Real.pi * Real.sqrt s) -
        2 * radialH (Real.sqrt (x - δ)) (2 * Real.pi * Real.sqrt s) +
        radialH (Real.sqrt (x - 2 * δ)) (2 * Real.pi * Real.sqrt s)) / δ ^ 2 := by
  let k := 2 * Real.pi * Real.sqrt s
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (ne_of_gt (Real.sqrt_pos.2 hs))
  have h0 : 0 < x - 2 * δ := by linarith
  have h1 : 0 < x - δ := by linarith
  have hx0 : 0 < x := by linarith
  unfold innerCoefficient
  simp_rw [← radialB_eq_ballCoefficient hs]
  have hu (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) δ) :
      (∫ u in (0 : ℝ)..δ, radialB (Real.sqrt (x - t - u)) k / δ ^ 2) =
        (radialF (Real.sqrt (x - t)) k - radialF (Real.sqrt (x - t - δ)) k) / δ ^ 2 := by
    rw [intervalIntegral.integral_div]
    rw [show (fun u => radialB (Real.sqrt (x - t - u)) k) =
      fun u => radialB (Real.sqrt ((x - t) - u)) k by funext u; congr 2 <;> ring]
    change (∫ u in (0 : ℝ)..δ, radialB (Real.sqrt ((x - t) - u)) k) / δ ^ 2 = _
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun r => radialB (Real.sqrt r) k) (x - t)]
    rw [integral_radialB_sq]
    · ring
    · have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      linarith [ht'.2]
    · have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      linarith [ht'.2]
    · exact hk
  rw [intervalIntegral.integral_congr hu]
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub]
  rw [show (fun t => radialF (Real.sqrt (x - t)) k) =
    fun t => radialF (Real.sqrt (x - t)) k by rfl]
  rw [show (fun t => radialF (Real.sqrt (x - t - δ)) k) =
    fun t => radialF (Real.sqrt ((x - δ) - t)) k by funext t; congr 2 <;> ring]
  rw [intervalIntegral.integral_comp_sub_left
    (f := fun r => radialF (Real.sqrt r) k) x]
  rw [intervalIntegral.integral_comp_sub_left
    (f := fun r => radialF (Real.sqrt r) k) (x - δ)]
  simp only [sub_zero]
  rw [show x - δ - δ = x - 2 * δ by ring]
  rw [integral_radialF_sq h1 hx0 hk, integral_radialF_sq h0 h1 hk]
  dsimp [k]
  ring
  all_goals
    apply Continuous.intervalIntegrable
    unfold radialF
    fun_prop

theorem innerCoefficient_high {x δ s : ℝ}
    (hx : 1 + 2 * δ ≤ x) (hδ : 0 < δ) (hs : 1 ≤ s) :
    |innerCoefficient x δ s| ≤
      148 * Real.sqrt x ^ 3 / (Real.pi ^ 3 * δ ^ 2 * s ^ 2) := by
  let k := 2 * Real.pi * Real.sqrt s
  let T := Real.sqrt x
  have hk : 1 ≤ k := by
    have hsqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
    have hpi : 3 < Real.pi := Real.pi_gt_three
    dsimp [k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ Real.pi by positivity)]
  have hT : 1 ≤ T := by
    dsimp [T]
    have hx' : 1 ≤ x := by linarith
    simpa using Real.sqrt_le_sqrt hx'
  have h1 : 1 ≤ Real.sqrt (x - δ) := by
    have h : 1 ≤ x - δ := by linarith
    simpa using Real.sqrt_le_sqrt h
  have h0 : 1 ≤ Real.sqrt (x - 2 * δ) := by
    have h : 1 ≤ x - 2 * δ := by linarith
    simpa using Real.sqrt_le_sqrt h
  have h1T : Real.sqrt (x - δ) ≤ T := by
    change Real.sqrt (x - δ) ≤ Real.sqrt x
    exact Real.sqrt_le_sqrt (by linarith)
  have h0T : Real.sqrt (x - 2 * δ) ≤ T := by
    change Real.sqrt (x - 2 * δ) ≤ Real.sqrt x
    exact Real.sqrt_le_sqrt (by linarith)
  have hH2 := radialH_abs_le_of_radius hT le_rfl hk
  have hH1 := radialH_abs_le_of_radius h1 h1T hk
  have hH0 := radialH_abs_le_of_radius h0 h0T hk
  let C := 592 * Real.pi * T ^ 3 / k ^ 4
  have hcorners : |radialH T k - 2 * radialH (Real.sqrt (x - δ)) k +
      radialH (Real.sqrt (x - 2 * δ)) k| ≤ 4 * C := by
    have ha := abs_sub_le (radialH T k) 0
      (2 * radialH (Real.sqrt (x - δ)) k)
    have hb := abs_add_le
      (radialH T k - 2 * radialH (Real.sqrt (x - δ)) k)
      (radialH (Real.sqrt (x - 2 * δ)) k)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
    dsimp [C] at *
    linarith
  rw [innerCoefficient_eq_corners (by linarith) hδ (by linarith)]
  change |(radialH T k - 2 * radialH (Real.sqrt (x - δ)) k +
    radialH (Real.sqrt (x - 2 * δ)) k) / δ ^ 2| ≤ _
  rw [abs_div, abs_of_pos (by positivity : 0 < δ ^ 2)]
  have hdiv : |radialH T k - 2 * radialH (Real.sqrt (x - δ)) k +
      radialH (Real.sqrt (x - 2 * δ)) k| / δ ^ 2 ≤ 4 * C / δ ^ 2 :=
    div_le_div_of_nonneg_right hcorners (by positivity)
  calc
    _ ≤ 4 * C / δ ^ 2 := hdiv
    _ = _ := by
      dsimp [C, k, T]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith : 0 < s))
      field_simp [hpi, hδ.ne', hsqrt]
      have hpow : Real.sqrt s ^ 4 = s ^ 2 := by
        calc
          _ = (Real.sqrt s ^ 2) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ s)]
      rw [hpow]
      ring

theorem innerTent_eq_indicator_average {y δ q : ℝ} (hδ : 0 < δ) :
    innerTent y δ q =
      ∫ u in (0 : ℝ)..δ, (if q ≤ y - u then (1 : ℝ) else 0) / δ := by
  by_cases hlo : q ≤ y - δ
  · have hpoint (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) δ) :
        (if q ≤ y - u then (1 : ℝ) else 0) / δ = 1 / δ := by
      rw [Set.uIcc_of_le hδ.le] at hu
      have hu' : u ≤ δ := hu.2
      simp [show q ≤ y - u by linarith]
    rw [intervalIntegral.integral_congr hpoint]
    rw [innerTent_eq_one hδ hlo]
    simp [intervalIntegral.integral_const, hδ.ne']
  · by_cases hhi : y < q
    · have hpoint (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) δ) :
          (if q ≤ y - u then (1 : ℝ) else 0) / δ = 0 := by
        rw [Set.uIcc_of_le hδ.le] at hu
        have hu' : 0 ≤ u := hu.1
        simp [show ¬ q ≤ y - u by linarith]
      rw [intervalIntegral.integral_congr hpoint]
      have hz : innerTent y δ q = 0 := by
        unfold innerTent
        have : (y - q) / δ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        simp [min_eq_right (by linarith : (y - q) / δ ≤ 1), max_eq_left this]
      rw [hz]
      simp
    · have hmid : y - q ∈ Set.Icc (0 : ℝ) δ := by
        constructor <;> linarith
      have hi := intervalIntegral.integral_indicator (μ := volume)
        (f := fun _ : ℝ => (1 : ℝ) / δ) hmid
      have hfun : (fun u : ℝ => (if q ≤ y - u then (1 : ℝ) else 0) / δ) =
          fun u => Set.indicator {u : ℝ | u ≤ y - q} (fun _ => (1 : ℝ) / δ) u := by
        funext u
        by_cases h : u ≤ y - q
        · have hq : q ≤ y - u := by linarith
          simp [h, hq]
        · have hq : ¬ q ≤ y - u := by linarith
          simp [h, hq]
      rw [hfun, hi]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      have hpos : 0 ≤ (y - q) / δ :=
        div_nonneg (sub_nonneg.mpr (le_of_not_gt hhi)) hδ.le
      have hone : (y - q) / δ ≤ 1 := by
        apply (div_le_one hδ).2
        linarith
      simp only [innerTent, min_eq_right hone, max_eq_right hpos]
      field_simp
      ring

theorem outerTent_eq_indicator_average {y δ q : ℝ} (hδ : 0 < δ) :
    outerTent y δ q =
      ∫ u in (0 : ℝ)..δ, (if q ≤ y + u then (1 : ℝ) else 0) / δ := by
  by_cases hlo : q ≤ y
  · have hpoint (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) δ) :
        (if q ≤ y + u then (1 : ℝ) else 0) / δ = 1 / δ := by
      rw [Set.uIcc_of_le hδ.le] at hu
      have hu' : 0 ≤ u := hu.1
      simp [show q ≤ y + u by linarith]
    rw [intervalIntegral.integral_congr hpoint]
    have hone : outerTent y δ q = 1 := by
      unfold outerTent
      have : 1 ≤ (y + δ - q) / δ := by
        apply (le_div_iff₀ hδ).2
        linarith
      simp [min_eq_left this]
    rw [hone]
    simp [intervalIntegral.integral_const, hδ.ne']
  · by_cases hhi : y + δ < q
    · have hpoint (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) δ) :
          (if q ≤ y + u then (1 : ℝ) else 0) / δ = 0 := by
        rw [Set.uIcc_of_le hδ.le] at hu
        have hu' : u ≤ δ := hu.2
        simp [show ¬ q ≤ y + u by linarith]
      rw [intervalIntegral.integral_congr hpoint,
        outerTent_eq_zero hδ (le_of_lt hhi)]
      simp
    · have hmid : q - y ∈ Set.Icc (0 : ℝ) δ := by
        constructor <;> linarith
      have hfun : (fun u : ℝ => (if q ≤ y + u then (1 : ℝ) else 0) / δ) =
          fun u => Set.indicator {u : ℝ | q - y ≤ u} (fun _ => (1 : ℝ) / δ) u := by
        funext u
        by_cases h : q - y ≤ u
        · have h' : q ≤ u + y := by linarith
          rw [if_pos (by linarith : q ≤ y + u)]
          simp [h']
        · have h' : ¬ q ≤ u + y := by linarith
          rw [if_neg (by linarith : ¬ q ≤ y + u)]
          simp [h']
      rw [hfun]
      have htotal : (∫ u in (0 : ℝ)..δ, (1 : ℝ) / δ) = 1 := by
        simp [intervalIntegral.integral_const, hδ.ne']
      have hleft := intervalIntegral.integral_indicator (μ := volume)
        (f := fun _ : ℝ => (1 : ℝ) / δ) hmid
      have hcomp :
          (∫ u in (0 : ℝ)..δ,
            Set.indicator {u : ℝ | q - y ≤ u} (fun _ => (1 : ℝ) / δ) u) =
          (∫ u in (0 : ℝ)..δ, (1 : ℝ) / δ -
            Set.indicator {u : ℝ | u ≤ q - y} (fun _ => (1 : ℝ) / δ) u) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (q - y)] with u hu _
        by_cases h : u < q - y
        · have hnot : ¬ q - y ≤ u := not_le.mpr h
          have hle : u ≤ q - y := h.le
          have hlt : ¬ q ≤ u + y := by linarith
          simp [hnot, hle, hlt]
        · have hge : q - y ≤ u := le_of_not_gt h
          have hnle : ¬ u ≤ q - y := fun hle => hu (le_antisymm hle hge)
          have hqy : q ≤ u + y := by linarith
          simp [hge, hnle, hqy]
      have htarget : (∫ u in (0 : ℝ)..δ,
          Set.indicator {u : ℝ | q - y ≤ u} (fun _ => (1 : ℝ) / δ) u) =
          ∫ u in (q - y)..δ, (1 : ℝ) / δ := by
        have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / δ)
            volume (0 : ℝ) δ := intervalIntegrable_const
        have hi : IntervalIntegrable
            (Set.indicator {u : ℝ | u ≤ q - y} (fun _ : ℝ => (1 : ℝ) / δ))
            volume (0 : ℝ) δ := by
          apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1 hc).indicator
            measurableSet_Iic
        rw [hcomp, intervalIntegral.integral_sub
          hc hi, hleft]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_const (a := (0 : ℝ)) (b := q - y))
          (intervalIntegrable_const (a := q - y) (b := δ))]
        ring
      rw [htarget]
      simp [intervalIntegral.integral_const, outerTent, hδ.ne']
      have hpos : 0 ≤ (y + δ - q) / δ :=
        div_nonneg (sub_nonneg.mpr (le_of_not_gt hhi)) hδ.le
      have hone : (y + δ - q) / δ ≤ 1 := by
        apply (div_le_one hδ).2
        linarith
      rw [min_eq_right hone, max_eq_right hpos]
      field_simp
      ring

theorem innerSmooth_eq_double_indicator {x δ q : ℝ} (hδ : 0 < δ) :
    innerSmooth x δ q =
      ∫ t in (0 : ℝ)..δ, ∫ u in (0 : ℝ)..δ,
        (if q ≤ x - t - u then (1 : ℝ) else 0) / δ ^ 2 := by
  unfold innerSmooth
  simp_rw [innerTent_eq_indicator_average hδ]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem outerSmooth_eq_double_indicator {x δ q : ℝ} (hδ : 0 < δ) :
    outerSmooth x δ q =
      ∫ t in (0 : ℝ)..δ, ∫ u in (0 : ℝ)..δ,
        (if q ≤ x + t + u then (1 : ℝ) else 0) / δ ^ 2 := by
  unfold outerSmooth
  simp_rw [outerTent_eq_indicator_average hδ]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem integral_interval_swap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (f : ℝ → α → ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) δ)).prod μ)) :
    (∫ t in (0 : ℝ)..δ, ∫ y, f t y ∂μ) =
      ∫ y, (∫ t in (0 : ℝ)..δ, f t y) ∂μ := by
  simp only [intervalIntegral.integral_of_le hδ]
  exact integral_integral_swap hf

theorem integrable_interval_kernel_of_bounded_support
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : ℝ → α → ℂ) {δ C : ℝ} (K : Set α)
    (hK : μ K ≠ ⊤)
    (hf : Measurable (Function.uncurry f))
    (hC : ∀ t y, ‖f t y‖ ≤ C)
    (hSupport : ∀ t y, y ∉ K → f t y = 0) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) δ)).prod μ) := by
  let ν : Measure (ℝ × α) := (volume.restrict (Set.Ioc (0 : ℝ) δ)).prod μ
  have hfin : ν (Set.univ ×ˢ K) ≠ ⊤ := by
    dsimp [ν]
    rw [Measure.prod_prod]
    have hinterval : volume.restrict (Set.Ioc (0 : ℝ) δ) Set.univ ≠ ⊤ :=
      measure_ne_top _ _
    exact ENNReal.mul_ne_top hinterval hK
  have hInt : IntegrableOn (Function.uncurry f) (Set.univ ×ˢ K) ν := by
    apply ν.integrableOn_of_bounded hfin hf.aestronglyMeasurable
    filter_upwards with p
    exact hC p.1 p.2
  apply (integrableOn_iff_integrable_of_support_subset (μ := ν) (s := Set.univ ×ˢ K) ?_).mp hInt
  intro p hp
  simp only [Set.mem_prod, Set.mem_univ, true_and]
  by_contra hnot
  exact hp (hSupport p.1 p.2 hnot)

theorem integral_ball_average_swap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {x δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ y, ‖phase y‖ ≤ 1)
    (hK : μ {y | q y ≤ x + δ} ≠ ⊤) :
    (∫ t in (0 : ℝ)..δ, ∫ y,
      if q y ≤ x + t then phase y / (δ : ℂ) else 0 ∂μ) =
      ∫ y, (∫ t in (0 : ℝ)..δ,
        if q y ≤ x + t then phase y / (δ : ℂ) else 0) ∂μ := by
  let f : ℝ → α → ℂ := fun t y =>
    if t ∈ Set.Icc (0 : ℝ) δ then
      if q y ≤ x + t then phase y / (δ : ℂ) else 0 else 0
  have hf : Measurable (Function.uncurry f) := by
    dsimp [f]
    have ht : MeasurableSet {p : ℝ × α | p.1 ∈ Set.Icc (0 : ℝ) δ} :=
      measurableSet_Icc.preimage measurable_fst
    have hb : MeasurableSet {p : ℝ × α | q p.2 ≤ x + p.1} :=
      measurableSet_le (hq.comp measurable_snd) (measurable_const.add measurable_fst)
    exact (hphase.comp measurable_snd).div_const _ |>.ite hb measurable_const |>.ite ht measurable_const
  have hbound (t : ℝ) (y : α) : ‖f t y‖ ≤ 1 / δ := by
    dsimp [f]
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact (div_le_div_of_nonneg_right (hphaseNorm y) hδ.le)
    all_goals
      simp
      positivity
  have hsupport (t : ℝ) (y : α) (hy : y ∉ {y | q y ≤ x + δ}) :
      f t y = 0 := by
    dsimp [f]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) δ
    · have hqy : ¬ q y ≤ x + t := by
        intro h
        exact hy (by dsimp; linarith [ht.2])
      simp [ht, hqy]
    · simp [ht]
  have hint := integrable_interval_kernel_of_bounded_support μ f (δ := δ)
    {y | q y ≤ x + δ} hK hf hbound hsupport
  have hswap := integral_interval_swap μ f hδ.le hint
  calc
    _ = ∫ t in (0 : ℝ)..δ, ∫ y, f t y ∂μ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      apply integral_congr_ae
      filter_upwards with y
      simp [f, ht'.1, ht'.2]
    _ = ∫ y, (∫ t in (0 : ℝ)..δ, f t y) ∂μ := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      simp [f, ht'.1, ht'.2]

theorem integral_ball_average_swap_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {x δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ y, ‖phase y‖ ≤ 1)
    (hK : μ {y | q y ≤ x} ≠ ⊤) :
    (∫ t in (0 : ℝ)..δ, ∫ y,
      if q y ≤ x - t then phase y / (δ : ℂ) else 0 ∂μ) =
      ∫ y, (∫ t in (0 : ℝ)..δ,
        if q y ≤ x - t then phase y / (δ : ℂ) else 0) ∂μ := by
  let f : ℝ → α → ℂ := fun t y =>
    if t ∈ Set.Icc (0 : ℝ) δ then
      if q y ≤ x - t then phase y / (δ : ℂ) else 0 else 0
  have hf : Measurable (Function.uncurry f) := by
    dsimp [f]
    have ht : MeasurableSet {p : ℝ × α | p.1 ∈ Set.Icc (0 : ℝ) δ} :=
      measurableSet_Icc.preimage measurable_fst
    have hb : MeasurableSet {p : ℝ × α | q p.2 ≤ x - p.1} :=
      measurableSet_le (hq.comp measurable_snd) (measurable_const.sub measurable_fst)
    exact (hphase.comp measurable_snd).div_const _ |>.ite hb measurable_const |>.ite ht measurable_const
  have hbound (t : ℝ) (y : α) : ‖f t y‖ ≤ 1 / δ := by
    dsimp [f]
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (hphaseNorm y) hδ.le
    all_goals simp; positivity
  have hsupport (t : ℝ) (y : α) (hy : y ∉ {y | q y ≤ x}) : f t y = 0 := by
    dsimp [f]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) δ
    · have hqy : ¬ q y ≤ x - t := by
        intro h
        exact hy (by dsimp; linarith [ht.1])
      simp [ht, hqy]
    · simp [ht]
  have hint := integrable_interval_kernel_of_bounded_support μ f (δ := δ)
    {y | q y ≤ x} hK hf hbound hsupport
  have hswap := integral_interval_swap μ f hδ.le hint
  calc
    _ = ∫ t in (0 : ℝ)..δ, ∫ y, f t y ∂μ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      apply integral_congr_ae
      filter_upwards with y
      simp [f, ht'.1, ht'.2]
    _ = ∫ y, (∫ t in (0 : ℝ)..δ, f t y) ∂μ := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      simp [f, ht'.1, ht'.2]

theorem interval_phase_outerTent {phase : ℂ} {y δ q : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..δ,
      if q ≤ y + u then phase / (δ : ℂ) else 0) =
      phase * (outerTent y δ q : ℂ) := by
  rw [outerTent_eq_indicator_average hδ]
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ u in (0 : ℝ)..δ,
        phase * (((if q ≤ y + u then (1 : ℝ) else 0) / δ : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u _
      by_cases h : q ≤ y + u
      · simp [h]
        field_simp
      · simp [h]
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem interval_phase_innerTent {phase : ℂ} {y δ q : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..δ,
      if q ≤ y - u then phase / (δ : ℂ) else 0) =
      phase * (innerTent y δ q : ℂ) := by
  rw [innerTent_eq_indicator_average hδ]
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ u in (0 : ℝ)..δ,
        phase * (((if q ≤ y - u then (1 : ℝ) else 0) / δ : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u _
      by_cases h : q ≤ y - u
      · simp [h]
        field_simp
      · simp [h]
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem integral_weight_average_swap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (w : ℝ → α → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (K : Set α) (hK : μ K ≠ ⊤)
    (hphase : Measurable phase) (hw : Measurable (Function.uncurry w))
    (hphaseNorm : ∀ y, ‖phase y‖ ≤ 1)
    (hwNorm : ∀ t y, |w t y| ≤ 1)
    (hwSupport : ∀ t ∈ Set.Icc (0 : ℝ) δ, ∀ y ∉ K, w t y = 0) :
    (∫ t in (0 : ℝ)..δ, ∫ y,
      phase y * (w t y : ℂ) / (δ : ℂ) ∂μ) =
      ∫ y, (∫ t in (0 : ℝ)..δ,
        phase y * (w t y : ℂ) / (δ : ℂ)) ∂μ := by
  let f : ℝ → α → ℂ := fun t y =>
    if t ∈ Set.Icc (0 : ℝ) δ then phase y * (w t y : ℂ) / (δ : ℂ) else 0
  have hf : Measurable (Function.uncurry f) := by
    dsimp [f]
    have ht : MeasurableSet {p : ℝ × α | p.1 ∈ Set.Icc (0 : ℝ) δ} :=
      measurableSet_Icc.preimage measurable_fst
    exact ((hphase.comp measurable_snd).mul
      (Complex.measurable_ofReal.comp hw)).div_const _ |>.ite ht measurable_const
  have hbound (t : ℝ) (y : α) : ‖f t y‖ ≤ 1 / δ := by
    dsimp [f]
    split_ifs
    · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
      apply div_le_div_of_nonneg_right _ hδ.le
      exact (mul_le_mul (hphaseNorm y) (hwNorm t y)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · simp
      positivity
  have hsupport (t : ℝ) (y : α) (hy : y ∉ K) : f t y = 0 := by
    dsimp [f]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) δ
    · simp [ht, hwSupport t ht y hy]
    · simp [ht]
  have hint := integrable_interval_kernel_of_bounded_support μ f (δ := δ)
    K hK hf hbound hsupport
  have hswap := integral_interval_swap μ f hδ.le hint
  calc
    _ = ∫ t in (0 : ℝ)..δ, ∫ y, f t y ∂μ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      apply integral_congr_ae
      filter_upwards with y
      simp [f, ht'.1, ht'.2]
    _ = ∫ y, (∫ t in (0 : ℝ)..δ, f t y) ∂μ := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
        simpa [Set.uIcc_of_le hδ.le] using ht
      simp [f, ht'.1, ht'.2]

theorem integral_phase_outerTent {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {y δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ z, ‖phase z‖ ≤ 1)
    (hK : μ {z | q z ≤ y + δ} ≠ ⊤) :
    (∫ z, phase z * (outerTent y δ (q z) : ℂ) ∂μ) =
      ∫ u in (0 : ℝ)..δ, ∫ z,
        if q z ≤ y + u then phase z / (δ : ℂ) else 0 ∂μ := by
  rw [integral_ball_average_swap μ phase q hδ hphase hq hphaseNorm hK]
  apply integral_congr_ae
  filter_upwards with z
  exact (interval_phase_outerTent (phase := phase z) (y := y) (δ := δ)
    (q := q z) hδ).symm

theorem integral_phase_innerTent {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {y δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ z, ‖phase z‖ ≤ 1)
    (hK : μ {z | q z ≤ y} ≠ ⊤) :
    (∫ z, phase z * (innerTent y δ (q z) : ℂ) ∂μ) =
      ∫ u in (0 : ℝ)..δ, ∫ z,
        if q z ≤ y - u then phase z / (δ : ℂ) else 0 ∂μ := by
  rw [integral_ball_average_swap_sub μ phase q hδ hphase hq hphaseNorm hK]
  apply integral_congr_ae
  filter_upwards with z
  exact (interval_phase_innerTent (phase := phase z) (y := y) (δ := δ)
    (q := q z) hδ).symm

theorem interval_phase_outerSmooth {phase : ℂ} {x δ q : ℝ} :
    (∫ t in (0 : ℝ)..δ,
      phase * (outerTent (x + t) δ q : ℂ) / (δ : ℂ)) =
      phase * (outerSmooth x δ q : ℂ) := by
  unfold outerSmooth
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in (0 : ℝ)..δ,
        phase * ((outerTent (x + t) δ q / δ : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      push_cast
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem interval_phase_innerSmooth {phase : ℂ} {x δ q : ℝ} :
    (∫ t in (0 : ℝ)..δ,
      phase * (innerTent (x - t) δ q : ℂ) / (δ : ℂ)) =
      phase * (innerSmooth x δ q : ℂ) := by
  unfold innerSmooth
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in (0 : ℝ)..δ,
        phase * ((innerTent (x - t) δ q / δ : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      push_cast
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem integral_phase_outerSmooth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {x δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ z, ‖phase z‖ ≤ 1)
    (hK : μ {z | q z ≤ x + 2 * δ} ≠ ⊤) :
    (∫ z, phase z * (outerSmooth x δ (q z) : ℂ) ∂μ) =
      ∫ t in (0 : ℝ)..δ,
        (∫ z, phase z * (outerTent (x + t) δ (q z) : ℂ) ∂μ) / (δ : ℂ) := by
  let w : ℝ → α → ℝ := fun t z => outerTent (x + t) δ (q z)
  have hw : Measurable (Function.uncurry w) := by
    dsimp [w, outerTent]
    fun_prop
  have hwNorm (t : ℝ) (z : α) : |w t z| ≤ 1 := by
    rw [abs_of_nonneg (outerTent_nonneg _ _ _)]
    exact outerTent_le_one _ _ _
  have hwSupport (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) δ)
      (z : α) (hz : z ∉ {z | q z ≤ x + 2 * δ}) : w t z = 0 := by
    dsimp [w]
    apply outerTent_eq_zero hδ
    have hq' : x + 2 * δ < q z := lt_of_not_ge hz
    linarith [ht.2]
  have hswap := integral_weight_average_swap μ phase w hδ
    {z | q z ≤ x + 2 * δ} hK hphase hw hphaseNorm hwNorm hwSupport
  calc
    _ = ∫ z, (∫ t in (0 : ℝ)..δ,
        phase z * (w t z : ℂ) / (δ : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact (interval_phase_outerSmooth (phase := phase z)
        (x := x) (δ := δ) (q := q z)).symm
    _ = ∫ t in (0 : ℝ)..δ, ∫ z,
        phase z * (w t z : ℂ) / (δ : ℂ) ∂μ := hswap.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [w]
      exact integral_div _ _

theorem integral_phase_innerSmooth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (phase : α → ℂ) (q : α → ℝ)
    {x δ : ℝ} (hδ : 0 < δ)
    (hphase : Measurable phase) (hq : Measurable q)
    (hphaseNorm : ∀ z, ‖phase z‖ ≤ 1)
    (hK : μ {z | q z ≤ x} ≠ ⊤) :
    (∫ z, phase z * (innerSmooth x δ (q z) : ℂ) ∂μ) =
      ∫ t in (0 : ℝ)..δ,
        (∫ z, phase z * (innerTent (x - t) δ (q z) : ℂ) ∂μ) / (δ : ℂ) := by
  let w : ℝ → α → ℝ := fun t z => innerTent (x - t) δ (q z)
  have hw : Measurable (Function.uncurry w) := by
    dsimp [w, innerTent]
    fun_prop
  have hwNorm (t : ℝ) (z : α) : |w t z| ≤ 1 := by
    rw [abs_of_nonneg (innerTent_nonneg _ _ _)]
    exact innerTent_le_one _ _ _
  have hwSupport (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) δ)
      (z : α) (hz : z ∉ {z | q z ≤ x}) : w t z = 0 := by
    dsimp [w]
    have hq : ¬ q z ≤ x - t := by
      intro h
      exact hz (by dsimp; linarith [ht.1])
    have hle := innerTent_le_indicator (x := x - t) (δ := δ) (q := q z) hδ
    simp only [if_neg hq] at hle
    exact le_antisymm hle (innerTent_nonneg _ _ _)
  have hswap := integral_weight_average_swap μ phase w hδ
    {z | q z ≤ x} hK hphase hw hphaseNorm hwNorm hwSupport
  calc
    _ = ∫ z, (∫ t in (0 : ℝ)..δ,
        phase z * (w t z : ℂ) / (δ : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact (interval_phase_innerSmooth (phase := phase z)
        (x := x) (δ := δ) (q := q z)).symm
    _ = ∫ t in (0 : ℝ)..δ, ∫ z,
        phase z * (w t z : ℂ) / (δ : ℂ) ∂μ := hswap.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [w]
      exact integral_div _ _

end
end NT0379SmoothedDecay

/- Support section: NT0379Frequency. -/

namespace NT0379Frequency

open scoped BigOperators
noncomputable section

/-- The integer cube of `ℓ∞` radius `N`, represented as nested products. -/
def cube (N : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem card_int_interval (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  have h := Int.card_Icc_of_le (-(N : ℤ)) (N : ℤ) (by omega)
  omega

theorem card_cube (N : ℕ) : (cube N).card = (2 * N + 1) ^ 3 := by
  simp only [cube, Finset.card_product, card_int_interval]
  ring

theorem cube_mono {M N : ℕ} (hMN : M ≤ N) : cube M ⊆ cube N := by
  intro p hp
  simp only [cube, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  constructor
  · constructor <;> omega
  · constructor <;> omega

/-- One `ℓ∞` shell of the integer lattice. -/
def shell (N : ℕ) : Finset ((ℤ × ℤ) × ℤ) := cube (N + 1) \ cube N

theorem card_shell (N : ℕ) :
    (shell N).card = 24 * N ^ 2 + 48 * N + 26 := by
  have hsub := cube_mono (Nat.le_succ N)
  have hd := Finset.card_sdiff (s := cube N) (t := cube (N + 1))
  rw [Finset.inter_eq_left.mpr hsub] at hd
  change (shell N).card = (cube (N + 1)).card - (cube N).card at hd
  rw [card_cube, card_cube] at hd
  have hle : (2 * N + 1) ^ 3 ≤ (2 * (N + 1) + 1) ^ 3 := by gcongr; omega
  have hpoly : (2 * (N + 1) + 1) ^ 3 =
      (2 * N + 1) ^ 3 + (24 * N ^ 2 + 48 * N + 26) := by ring
  omega

theorem card_shell_le (N : ℕ) : (shell N).card ≤ 26 * (N + 1) ^ 2 := by
  rw [card_shell]
  nlinarith [sq_nonneg (N : ℤ)]

def sqNorm (p : (ℤ × ℤ) × ℤ) : ℝ :=
  (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

theorem shell_sqNorm_lower (N : ℕ) {p : (ℤ × ℤ) × ℤ}
    (hp : p ∈ shell N) : (((N + 1 : ℕ) : ℝ) ^ 2) ≤ sqNorm p := by
  have hnot : p ∉ cube N := (Finset.mem_sdiff.mp hp).2
  have hcoord : p.1.1 < -(N : ℤ) ∨ (N : ℤ) < p.1.1 ∨
      p.1.2 < -(N : ℤ) ∨ (N : ℤ) < p.1.2 ∨
      p.2 < -(N : ℤ) ∨ (N : ℤ) < p.2 := by
    simp only [cube, Finset.mem_product, Finset.mem_Icc] at hnot
    omega
  have hu (z : ℤ) (hz : z < -(N : ℤ) ∨ (N : ℤ) < z) :
      (((N + 1 : ℕ) : ℝ) ^ 2) ≤ (z : ℝ) ^ 2 := by
    have h1 : z ≤ -(N : ℤ) - 1 ∨ (N : ℤ) + 1 ≤ z := by omega
    rcases h1 with h1 | h1
    · have h1R : (z : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by
        have hcast : (z : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast h1
        push_cast at *
        linarith
      nlinarith [sq_nonneg ((z : ℝ) + ((N + 1 : ℕ) : ℝ))]
    · have h1R : ((N + 1 : ℕ) : ℝ) ≤ z := by
        have hcast : (N : ℝ) + 1 ≤ z := by exact_mod_cast h1
        push_cast at *
        linarith
      nlinarith [sq_nonneg ((z : ℝ) - ((N + 1 : ℕ) : ℝ))]
  unfold sqNorm
  rcases hcoord with h | h | h | h | h | h
  · nlinarith [hu _ (Or.inl h), sq_nonneg (p.1.2 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hu _ (Or.inr h), sq_nonneg (p.1.2 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hu _ (Or.inl h), sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hu _ (Or.inr h), sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hu _ (Or.inl h), sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]
  · nlinarith [hu _ (Or.inr h), sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]

/-- The sum over inverse-square radial weights in an `ℓ∞` cube grows at most linearly.
This is the frequency-shell estimate needed after three-dimensional Poisson summation. -/
theorem sum_shell_inv_sq_le (N : ℕ) :
    ∑ _p ∈ shell N, (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 26 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((shell N).card : ℝ) ≤ 26 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_shell_le N
  have hp : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  simp only [one_div]
  calc
    ((shell N).card : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (26 * ((N + 1 : ℕ) : ℝ) ^ 2) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hp.le)
    _ = 26 := by field_simp

theorem sum_shell_radial_inv_sq_le (N : ℕ) :
    ∑ p ∈ shell N, (1 : ℝ) / sqNorm p ≤ 26 := by
  have hpoint (p : (ℤ × ℤ) × ℤ) (hp : p ∈ shell N) :
      (1 : ℝ) / sqNorm p ≤ 1 / (((N + 1 : ℕ) : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact shell_sqNorm_lower N hp
  exact (Finset.sum_le_sum hpoint).trans (sum_shell_inv_sq_le N)

theorem cube_zero : cube 0 = {((0, 0), 0)} := by
  ext p
  simp [cube]

theorem sum_cube_radial_inv_sq_le (N : ℕ) :
    ∑ p ∈ cube N, (1 : ℝ) / sqNorm p ≤ 26 * (N : ℝ) := by
  induction N with
  | zero =>
      simp [cube_zero, sqNorm]
  | succ N ih =>
      have hsplit := Finset.sum_sdiff (s₁ := cube N) (s₂ := cube (N + 1))
        (f := fun p => (1 : ℝ) / sqNorm p) (cube_mono (Nat.le_succ N))
      have hshell : ∑ p ∈ shell N, (1 : ℝ) / sqNorm p ≤ 26 :=
        sum_shell_radial_inv_sq_le N
      change (∑ p ∈ shell N, (1 : ℝ) / sqNorm p) +
          (∑ p ∈ cube N, (1 : ℝ) / sqNorm p) =
          ∑ p ∈ cube (N + 1), (1 : ℝ) / sqNorm p at hsplit
      rw [← hsplit]
      push_cast
      linarith

/-- The twice-smoothed frequency tail decays quadratically on each shell. -/
theorem sum_shell_radial_inv_four_le (N : ℕ) :
    ∑ p ∈ shell N, (1 : ℝ) / (sqNorm p) ^ 2 ≤
      26 / (((N + 1 : ℕ) : ℝ) ^ 2) := by
  have hpoint (p : (ℤ × ℤ) × ℤ) (hp : p ∈ shell N) :
      (1 : ℝ) / (sqNorm p) ^ 2 ≤
        1 / ((((N + 1 : ℕ) : ℝ) ^ 2) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (shell_sqNorm_lower N hp) 2
  have hcard : ((shell N).card : ℝ) ≤ 26 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_shell_le N
  calc
    _ ≤ ∑ _p ∈ shell N, (1 : ℝ) / ((((N + 1 : ℕ) : ℝ) ^ 2) ^ 2) :=
      Finset.sum_le_sum hpoint
    _ = ((shell N).card : ℝ) /
        ((((N + 1 : ℕ) : ℝ) ^ 2) ^ 2) := by simp [div_eq_mul_inv]
    _ ≤ (26 * ((N + 1 : ℕ) : ℝ) ^ 2) /
        ((((N + 1 : ℕ) : ℝ) ^ 2) ^ 2) := by
      gcongr
    _ = _ := by
      have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      field_simp

private theorem inv_succ_sq_le_inv_diff (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1R : (0 : ℝ) < N + 1 := by positivity
  push_cast
  rw [div_le_iff₀ (pow_pos hN1R 2)]
  field_simp
  nlinarith

theorem sum_cube_radial_inv_four_tail_le {K N : ℕ}
    (hK : 1 ≤ K) (hKN : K ≤ N) :
    (∑ p ∈ cube N, (1 : ℝ) / (sqNorm p) ^ 2) -
      (∑ p ∈ cube K, (1 : ℝ) / (sqNorm p) ^ 2) ≤
      26 / (K : ℝ) - 26 / (N : ℝ) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
      have hsplit := Finset.sum_sdiff (s₁ := cube N) (s₂ := cube (N + 1))
        (f := fun p => (1 : ℝ) / (sqNorm p) ^ 2) (cube_mono (Nat.le_succ N))
      change (∑ p ∈ shell N, (1 : ℝ) / (sqNorm p) ^ 2) +
          (∑ p ∈ cube N, (1 : ℝ) / (sqNorm p) ^ 2) =
          ∑ p ∈ cube (N + 1), (1 : ℝ) / (sqNorm p) ^ 2 at hsplit
      have hN : 1 ≤ N := hK.trans hKN
      have htail := sum_shell_radial_inv_four_le N
      have hinv := inv_succ_sq_le_inv_diff N hN
      have htail' : 26 / (((N + 1 : ℕ) : ℝ) ^ 2) ≤
          26 / (N : ℝ) - 26 / ((N + 1 : ℕ) : ℝ) := by
        convert mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 26) using 1 <;>
          ring
      change (∑ p ∈ cube (N + 1), (1 : ℝ) / (sqNorm p) ^ 2) -
        (∑ p ∈ cube K, (1 : ℝ) / (sqNorm p) ^ 2) ≤
        26 / (K : ℝ) - 26 / ((N + 1 : ℕ) : ℝ)
      linarith

theorem sum_cube_radial_inv_four_tail_simple {K N : ℕ}
    (hK : 1 ≤ K) (hKN : K ≤ N) :
    (∑ p ∈ cube N, (1 : ℝ) / (sqNorm p) ^ 2) -
      (∑ p ∈ cube K, (1 : ℝ) / (sqNorm p) ^ 2) ≤
      26 / (K : ℝ) := by
  have h := sum_cube_radial_inv_four_tail_le hK hKN
  have hN : (0 : ℝ) ≤ 26 / (N : ℝ) := by positivity
  linarith

theorem low_frequency_bound {K : ℕ} {f : (ℤ × ℤ) × ℤ → ℂ} {A : ℝ}
    (hA : 0 ≤ A)
    (hf : ∀ p, ‖f p‖ ≤ A / sqNorm p) :
    (∑ p ∈ cube K, ‖f p‖) ≤ 26 * A * (K : ℝ) := by
  calc
    _ ≤ ∑ p ∈ cube K, A / sqNorm p := Finset.sum_le_sum (fun p _ => hf p)
    _ = A * (∑ p ∈ cube K, (1 : ℝ) / sqNorm p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ A * (26 * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_cube_radial_inv_sq_le K) hA
    _ = _ := by ring

theorem high_frequency_bound {K N : ℕ} {f : (ℤ × ℤ) × ℤ → ℂ} {B : ℝ}
    (hK : 1 ≤ K) (hKN : K ≤ N) (hB : 0 ≤ B)
    (hf : ∀ p, ‖f p‖ ≤ B / (sqNorm p) ^ 2) :
    (∑ p ∈ cube N \ cube K, ‖f p‖) ≤ 26 * B / (K : ℝ) := by
  have hweight := Finset.sum_sdiff (s₁ := cube K) (s₂ := cube N)
    (f := fun p => (1 : ℝ) / (sqNorm p) ^ 2) (cube_mono hKN)
  have htail := sum_cube_radial_inv_four_tail_simple hK hKN
  have htail' : (∑ p ∈ cube N \ cube K, (1 : ℝ) / (sqNorm p) ^ 2) ≤
      26 / (K : ℝ) := by linarith
  calc
    _ ≤ ∑ p ∈ cube N \ cube K, B / (sqNorm p) ^ 2 :=
      Finset.sum_le_sum (fun p _ => hf p)
    _ = B * (∑ p ∈ cube N \ cube K, (1 : ℝ) / (sqNorm p) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ B * (26 / (K : ℝ)) := mul_le_mul_of_nonneg_left htail' hB
    _ = _ := by ring

theorem low_high_frequency_bound {K N : ℕ} {f : (ℤ × ℤ) × ℤ → ℂ}
    {A B : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlo : ∀ p, ‖f p‖ ≤ A / sqNorm p)
    (hhi : ∀ p, ‖f p‖ ≤ B / (sqNorm p) ^ 2) :
    (∑ p ∈ cube N, ‖f p‖) ≤
      26 * A * (K : ℝ) + 26 * B / (K : ℝ) := by
  have hsplit := Finset.sum_sdiff (s₁ := cube K) (s₂ := cube N)
    (f := fun p => ‖f p‖) (cube_mono hKN)
  have hlo' := low_frequency_bound (K := K) hA hlo
  have hhi' := high_frequency_bound (K := K) (N := N) hK hKN hB hhi
  linarith


end
end NT0379Frequency

/- Support section: NT0379FinalAssembly. -/

namespace NT0379FinalAssembly

open NT0379Frequency MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem finite_subset_cube (S : Finset ((ℤ × ℤ) × ℤ)) :
    ∃ N : ℕ, S ⊆ cube N := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨N, hN⟩ := ih
    let M := N + p.1.1.natAbs + p.1.2.natAbs + p.2.natAbs
    refine ⟨M, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp only [cube, Finset.mem_product, Finset.mem_Icc]
      dsimp [M]
      omega
    · exact cube_mono (by dsimp [M]; omega) (hN hq)

theorem radial_inv_four_summable :
    Summable (fun p : (ℤ × ℤ) × ℤ => (1 : ℝ) / sqNorm p ^ 2) := by
  apply summable_of_sum_le (fun p => by positivity) (c :=
    (∑ p ∈ cube 1, (1 : ℝ) / sqNorm p ^ 2) + 26)
  intro S
  obtain ⟨N, hS⟩ := finite_subset_cube S
  let N' := max N 1
  have hSN : S ⊆ cube N' := hS.trans (cube_mono (by dsimp [N']; omega))
  have hsum : (∑ p ∈ S, (1 : ℝ) / sqNorm p ^ 2) ≤
      ∑ p ∈ cube N', (1 : ℝ) / sqNorm p ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSN (by intros; positivity)
  have htail := sum_cube_radial_inv_four_tail_simple
    (K := 1) (N := N') (by omega) (by dsimp [N']; omega)
  norm_num at htail
  simp only [one_div] at hsum ⊢
  linarith

theorem summable_of_radial_four_bound (f : ((ℤ × ℤ) × ℤ) → ℂ)
    (B : ℝ)
    (hf : ∀ p, ‖f p‖ ≤ B / sqNorm p ^ 2) : Summable f := by
  have hg : Summable (fun p : (ℤ × ℤ) × ℤ => B / sqNorm p ^ 2) := by
    simpa [div_eq_mul_inv] using radial_inv_four_summable.mul_left B
  exact Summable.of_norm_bounded hg hf

theorem total_frequency_bound
    (f : ((ℤ × ℤ) × ℤ) → ℂ) (A B : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlo : ∀ p, ‖f p‖ ≤ A / sqNorm p)
    (hhi : ∀ p, ‖f p‖ ≤ B / sqNorm p ^ 2) :
    (∑' p, ‖f p‖) ≤ 26 * A * (K : ℝ) + 26 * B / (K : ℝ) := by
  have hsum : Summable (fun p => ‖f p‖) :=
    (summable_of_radial_four_bound f B hhi).norm
  apply hsum.tsum_le_of_sum_le
  intro S
  obtain ⟨N, hSN⟩ := finite_subset_cube S
  let N' := max N K
  have hSN' : S ⊆ cube N' := hSN.trans (cube_mono (by dsimp [N']; omega))
  have hnonneg (p : (ℤ × ℤ) × ℤ) : 0 ≤ ‖f p‖ := norm_nonneg _
  calc
    (∑ p ∈ S, ‖f p‖) ≤ ∑ p ∈ cube N', ‖f p‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hSN' (by intros; positivity)
    _ ≤ 26 * A * (K : ℝ) + 26 * B / (K : ℝ) :=
      low_high_frequency_bound hK (by dsimp [N']; omega) hA hB hlo hhi

theorem sqNorm_ge_one_of_ne_zero {p : (ℤ × ℤ) × ℤ}
    (hp : p ≠ ((0, 0), 0)) : 1 ≤ sqNorm p := by
  have hcoord : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h₁, h₂, h₃⟩
    exact hp (by cases p with | mk a b => cases a; simp_all)
  have hsq (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hz)
  unfold sqNorm
  rcases hcoord with h | h | h
  · nlinarith [hsq _ h, sq_nonneg (p.1.2 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hsq _ h, sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  · nlinarith [hsq _ h, sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]

def innerModes (x δ : ℝ) (p : (ℤ × ℤ) × ℤ) : ℂ :=
  if p = ((0, 0), 0) then 0 else
    (NT0379SmoothedDecay.innerCoefficient x δ (sqNorm p) : ℂ)

def outerModes (x δ : ℝ) (p : (ℤ × ℤ) × ℤ) : ℂ :=
  if p = ((0, 0), 0) then 0 else
    (NT0379SmoothedDecay.outerCoefficient x δ (sqNorm p) : ℂ)

theorem innerModes_low {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) (p : (ℤ × ℤ) × ℤ) :
    ‖innerModes x δ p‖ ≤
      (Real.sqrt x / Real.pi + 1 / (2 * Real.pi ^ 2)) / sqNorm p := by
  by_cases hp : p = ((0, 0), 0)
  · subst p
    simp [innerModes, sqNorm]
  · have hs := sqNorm_ge_one_of_ne_zero hp
    simpa [innerModes, hp, Complex.norm_real, Real.norm_eq_abs,
      NT0379BallFourier.sqNorm] using
      NT0379SmoothedDecay.innerCoefficient_low hδ hx hs

theorem innerModes_high {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) (p : (ℤ × ℤ) × ℤ) :
    ‖innerModes x δ p‖ ≤
      148 * Real.sqrt x ^ 3 / (Real.pi ^ 3 * δ ^ 2 * sqNorm p ^ 2) := by
  by_cases hp : p = ((0, 0), 0)
  · subst p
    simp [innerModes, sqNorm]
  · have hs := sqNorm_ge_one_of_ne_zero hp
    simpa [innerModes, hp, Complex.norm_real, Real.norm_eq_abs,
      NT0379BallFourier.sqNorm] using
      NT0379SmoothedDecay.innerCoefficient_high hx hδ hs

theorem outerModes_low {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) (p : (ℤ × ℤ) × ℤ) :
    ‖outerModes x δ p‖ ≤
      (Real.sqrt (x + 2 * δ) / Real.pi + 1 / (2 * Real.pi ^ 2)) / sqNorm p := by
  by_cases hp : p = ((0, 0), 0)
  · subst p
    simp [outerModes, sqNorm]
  · have hs := sqNorm_ge_one_of_ne_zero hp
    simpa [outerModes, hp, Complex.norm_real, Real.norm_eq_abs,
      NT0379BallFourier.sqNorm] using
      NT0379SmoothedDecay.outerCoefficient_low hδ hx hs

theorem outerModes_high {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) (p : (ℤ × ℤ) × ℤ) :
    ‖outerModes x δ p‖ ≤
      148 * Real.sqrt (x + 2 * δ) ^ 3 /
        (Real.pi ^ 3 * δ ^ 2 * sqNorm p ^ 2) := by
  by_cases hp : p = ((0, 0), 0)
  · subst p
    simp [outerModes, sqNorm]
  · have hs := sqNorm_ge_one_of_ne_zero hp
    simpa [outerModes, hp, Complex.norm_real, Real.norm_eq_abs,
      NT0379BallFourier.sqNorm] using
      NT0379SmoothedDecay.outerCoefficient_high hx hδ hs

theorem innerModes_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) : Summable (innerModes x δ) := by
  apply summable_of_radial_four_bound _
    (148 * Real.sqrt x ^ 3 / (Real.pi ^ 3 * δ ^ 2))
  intro p
  convert innerModes_high hδ hx p using 1 <;> ring

theorem outerModes_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) : Summable (outerModes x δ) := by
  apply summable_of_radial_four_bound _
    (148 * Real.sqrt (x + 2 * δ) ^ 3 / (Real.pi ^ 3 * δ ^ 2))
  intro p
  convert outerModes_high hδ hx p using 1 <;> ring

theorem innerModes_total_bound {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    (∑' p, ‖innerModes x δ p‖) ≤
      26 * (Real.sqrt x / Real.pi + 1 / (2 * Real.pi ^ 2)) * K +
      26 * (148 * Real.sqrt x ^ 3 / (Real.pi ^ 3 * δ ^ 2)) / K := by
  apply total_frequency_bound _ _ _ K hK
  · positivity
  · positivity
  · exact innerModes_low hδ hx
  · intro p
    convert innerModes_high hδ hx p using 1 <;> ring

theorem outerModes_total_bound {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    (∑' p, ‖outerModes x δ p‖) ≤
      26 * (Real.sqrt (x + 2 * δ) / Real.pi + 1 / (2 * Real.pi ^ 2)) * K +
      26 * (148 * Real.sqrt (x + 2 * δ) ^ 3 /
        (Real.pi ^ 3 * δ ^ 2)) / K := by
  apply total_frequency_bound _ _ _ K hK
  · positivity
  · positivity
  · exact outerModes_low hδ hx
  · intro p
    convert outerModes_high hδ hx p using 1 <;> ring

/-- The frequency cutoff `K ≍ t` balances the inverse-square and
inverse-fourth-power estimates when the radial smoothing width is `t`. -/
theorem optimize_frequency (t A B : ℝ) (K : ℕ)
    (ht : 1 ≤ t) (hKlo : t ≤ (K : ℝ)) (hKhi : (K : ℝ) ≤ 2 * t)
    (hAhi : A ≤ 2 * t ^ 2)
    (hBhi : B ≤ 148 * t ^ 4) :
    26 * A * (K : ℝ) + 26 * B / (K : ℝ) ≤ 4000 * t ^ 3 := by
  have htpos : 0 < t := by linarith
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le htpos hKlo
  calc
    26 * A * (K : ℝ) + 26 * B / (K : ℝ)
        ≤ 26 * (2 * t ^ 2) * (2 * t) + 26 * (148 * t ^ 4) / t := by
          gcongr
    _ = 3952 * t ^ 3 := by
      field_simp
      ring
    _ ≤ 4000 * t ^ 3 := by nlinarith [pow_nonneg htpos.le 3]

theorem sqrt_cube_increment_bound {x δ : ℝ}
    (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hδx : 2 * δ ≤ x) :
    Real.sqrt (x + 2 * δ) ^ 3 - Real.sqrt x ^ 3 ≤
      6 * δ * Real.sqrt x := by
  let R := Real.sqrt x
  let T := Real.sqrt (x + 2 * δ)
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = x := Real.sq_sqrt (by linarith)
  have hT2 : T ^ 2 = x + 2 * δ := Real.sq_sqrt (by linarith)
  have hRT : R ≤ T := Real.sqrt_le_sqrt (by linarith)
  have hT2le : T ^ 2 ≤ 2 * R ^ 2 := by nlinarith
  have hd : (T - R) * R ≤ δ := by
    have hs : (T - R) * (T + R) = 2 * δ := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hRT) (sub_nonneg.mpr hRT)]
  dsimp [R, T] at *
  nlinarith [mul_nonneg (show 0 ≤ δ by exact hδ)
    (show 0 ≤ Real.sqrt x by positivity),
    sq_nonneg (Real.sqrt (x + 2 * δ) - Real.sqrt x)]

theorem parameter_bounds {t : ℝ} (ht : 2 ≤ t) :
    1 + 2 * t ≤ t ^ 4 ∧
    Real.sqrt (t ^ 4) = t ^ 2 ∧
    Real.sqrt (t ^ 4 + 2 * t) ≤ 2 * t ^ 2 ∧
    2 * t ≤ t ^ 4 := by
  have ht0 : 0 ≤ t := by linarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have hx : 1 + 2 * t ≤ t ^ 4 := by
    nlinarith [sq_nonneg (t ^ 2 - 4), mul_nonneg (sub_nonneg.mpr ht2) ht0]
  have hsqrt : Real.sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sq_nonneg t)]
  have hout : Real.sqrt (t ^ 4 + 2 * t) ≤ 2 * t ^ 2 := by
    have harg : 0 ≤ t ^ 4 + 2 * t := by positivity
    have hright : 0 ≤ 2 * t ^ 2 := by positivity
    apply (Real.sqrt_le_iff).2
    constructor
    · exact hright
    · nlinarith [sq_nonneg (t ^ 2 - 4)]
  exact ⟨hx, hsqrt, hout, by linarith⟩

def latticeEquiv : NT0379TorusLift.Lattice ≃ ((ℤ × ℤ) × ℤ) where
  toFun k := ((k 0, k 1), k 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv k := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, c⟩
    rfl

theorem latticeEquiv_sqNorm (k : NT0379TorusLift.Lattice) :
    sqNorm (latticeEquiv k) = ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
  simp [latticeEquiv, sqNorm, Fin.sum_univ_three]

theorem innerModes_fin_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) :
    Summable (fun k : NT0379TorusLift.Lattice => innerModes x δ (latticeEquiv k)) := by
  exact latticeEquiv.summable_iff.mpr (innerModes_summable hδ hx)

theorem outerModes_fin_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) :
    Summable (fun k : NT0379TorusLift.Lattice => outerModes x δ (latticeEquiv k)) := by
  exact latticeEquiv.summable_iff.mpr (outerModes_summable hδ hx)

theorem innerModes_fin_total_bound {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    (∑' k : NT0379TorusLift.Lattice, ‖innerModes x δ (latticeEquiv k)‖) ≤
      26 * (Real.sqrt x / Real.pi + 1 / (2 * Real.pi ^ 2)) * K +
      26 * (148 * Real.sqrt x ^ 3 / (Real.pi ^ 3 * δ ^ 2)) / K := by
  calc
    _ = ∑' p, ‖innerModes x δ p‖ :=
      latticeEquiv.tsum_eq (fun p => ‖innerModes x δ p‖)
    _ ≤ _ := innerModes_total_bound hδ hx hK

theorem outerModes_fin_total_bound {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    (∑' k : NT0379TorusLift.Lattice, ‖outerModes x δ (latticeEquiv k)‖) ≤
      26 * (Real.sqrt (x + 2 * δ) / Real.pi + 1 / (2 * Real.pi ^ 2)) * K +
      26 * (148 * Real.sqrt (x + 2 * δ) ^ 3 /
        (Real.pi ^ 3 * δ ^ 2)) / K := by
  calc
    _ = ∑' p, ‖outerModes x δ p‖ :=
      latticeEquiv.tsum_eq (fun p => ‖outerModes x δ p‖)
    _ ≤ _ := outerModes_total_bound hδ hx hK

def coordEquiv : NT0379TorusLift.Vec ≃ᵐ ℝ × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).trans
        Complex.measurableEquivRealProd.symm))

theorem coordEquiv_volume_preserving :
    MeasureTheory.MeasurePreserving coordEquiv := by
  exact (MeasureTheory.MeasurePreserving.prod
    (MeasureTheory.MeasurePreserving.id _)
    (Complex.volume_preserving_equiv_real_prod.symm.comp
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem coordEquiv_apply (v : NT0379TorusLift.Vec) :
    coordEquiv v = (v 0, ⟨v 1, v 2⟩) := by
  change (v 0, Complex.measurableEquivRealProd.symm ((Fin.tail v) 0, (Fin.tail v) 1)) = _
  constructor <;> rfl

def finVecToE (v : NT0379TorusLift.Vec) : WithLp 2 (ℝ × ℂ) :=
  WithLp.toLp 2 (coordEquiv v)

theorem finVecToE_norm_sq (v : NT0379TorusLift.Vec) :
    ‖finVecToE v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  rw [show finVecToE v = WithLp.toLp 2 (v 0, ⟨v 1, v 2⟩) by
    simp [finVecToE, coordEquiv_apply]]
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem finVecToE_inner (k : NT0379TorusLift.Lattice)
    (v : NT0379TorusLift.Vec) :
    ⟪finVecToE (NT0379TorusLift.castVec k), finVecToE v⟫_ℝ =
      ∑ i : Fin 3, (k i : ℝ) * v i := by
  rw [show finVecToE (NT0379TorusLift.castVec k) =
      WithLp.toLp 2 ((k 0 : ℝ), ⟨(k 1 : ℝ), (k 2 : ℝ)⟩) by
    simp [finVecToE, coordEquiv_apply, NT0379TorusLift.castVec]]
  rw [show finVecToE v = WithLp.toLp 2 (v 0, ⟨v 1, v 2⟩) by
    simp [finVecToE, coordEquiv_apply]]
  rw [WithLp.prod_inner_apply]
  have hreal : ⟪(k 0 : ℝ), v 0⟫_ℝ = (k 0 : ℝ) * v 0 := by
    calc
      _ = ⟪(k 0 : ℝ) • (1 : ℝ), (v 0) • (1 : ℝ)⟫_ℝ := by simp
      _ = (k 0 : ℝ) * v 0 := by
        rw [real_inner_smul_left, real_inner_smul_right]
        simp
  simp [Fin.sum_univ_three, Complex.mul_re, hreal]
  ring

theorem mFourier_modOne_eq_exp (k : NT0379TorusLift.Lattice)
    (v : NT0379TorusLift.Vec) :
    UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v) =
      Complex.exp (-((2 * Real.pi *
        (∑ i : Fin 3, (k i : ℝ) * v i) : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, NT0379Periodization.modOne,
    ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
  rw [← Complex.exp_sum Finset.univ]
  apply congrArg Complex.exp
  push_cast
  simp [Fin.sum_univ_three]
  ring

theorem integral_ball_fin_frequency (R : ℝ)
    (k : NT0379TorusLift.Lattice) (hR : 0 ≤ R) (hk : k ≠ 0) :
    (∫ v : NT0379TorusLift.Vec,
      if (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 then
        UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v)
      else 0) =
      (NT0379BallFourier.ballCoefficient R
        (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ) := by
  let q := finVecToE (NT0379TorusLift.castVec k)
  have hq : q ≠ 0 := by
    intro hzero
    have hsum : (∑ i : Fin 3, (k i : ℝ) ^ 2) = 0 := by
      rw [← finVecToE_norm_sq]
      change ‖q‖ ^ 2 = 0
      rw [hzero]
      simp
    have hki (i : Fin 3) : k i = 0 := by
      have hi : (k i : ℝ) ^ 2 ≤ ∑ j : Fin 3, (k j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
      rw [hsum] at hi
      exact_mod_cast (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
    exact hk (funext hki)
  have hball := NT0379BallRotation.integral_ball_frequency R q hR hq
  have hnorm : ‖q‖ ^ 2 = ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
    finVecToE_norm_sq _
  rw [hnorm] at hball
  let g : WithLp 2 (ℝ × ℂ) → ℂ := fun x =>
    if ‖x‖ ^ 2 ≤ R ^ 2 then
      Complex.exp (-((2 * Real.pi * ⟪q, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
    else 0
  have hchange := (WithLp.volume_preserving_toLp ℝ ℂ).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × ℂ)).measurableEmbedding g
  have hcoord := coordEquiv_volume_preserving.integral_comp
    coordEquiv.measurableEmbedding (fun p : ℝ × ℂ => g (WithLp.toLp 2 p))
  calc
    (∫ v : NT0379TorusLift.Vec,
      if (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 then
        UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v)
      else 0) = ∫ v : NT0379TorusLift.Vec, g (finVecToE v) := by
        congr 1
        funext v
        have hphase : UnitAddTorus.mFourier (-k)
            (NT0379Periodization.modOne v) =
            Complex.exp (-((2 * Real.pi * ⟪q, finVecToE v⟫_ℝ : ℝ) : ℂ) *
              Complex.I) := by
          rw [mFourier_modOne_eq_exp]
          congr 2
          exact congrArg (fun z : ℝ => -((2 * Real.pi * z : ℝ) : ℂ))
            (finVecToE_inner k v).symm
        change (if (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 then
          UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v) else 0) =
          (if ‖finVecToE v‖ ^ 2 ≤ R ^ 2 then
            Complex.exp (-((2 * Real.pi * ⟪q, finVecToE v⟫_ℝ : ℝ) : ℂ) *
              Complex.I) else 0)
        rw [finVecToE_norm_sq, hphase]
    _ = ∫ p : ℝ × ℂ, g (WithLp.toLp 2 p) := hcoord
    _ = ∫ x : WithLp 2 (ℝ × ℂ), g x := hchange
    _ = _ := hball

theorem integral_ball_fin_volume (R : ℝ) (hR : 0 ≤ R) :
    (∫ v : NT0379TorusLift.Vec,
      if (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 then (1 : ℝ) else 0) =
      (4 / 3) * Real.pi * R ^ 3 := by
  classical
  let e : NT0379TorusLift.Vec ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hchange := hmp.integral_comp e.measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin 3) =>
      if y ∈ Metric.closedBall 0 R then (1 : ℝ) else 0)
  have hset : ∀ v : NT0379TorusLift.Vec,
      (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 ↔
        e v ∈ Metric.closedBall 0 R := by
    intro v
    have hnorm : ‖e v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.sqrt (∑ i : Fin 3, (v i) ^ 2)) ^ 2 = _
      rw [Real.sq_sqrt (by positivity)]
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hv
      have hs : ‖e v‖ ^ 2 ≤ R ^ 2 := by simpa [hnorm] using hv
      exact (sq_le_sq₀ (norm_nonneg _) hR).mp hs
    · intro hv
      nlinarith [mul_nonneg (sub_nonneg.mpr hv)
        (add_nonneg hR (norm_nonneg (e v)))]
  calc
    (∫ v : NT0379TorusLift.Vec,
      if (∑ i : Fin 3, (v i) ^ 2) ≤ R ^ 2 then (1 : ℝ) else 0) =
      ∫ v : NT0379TorusLift.Vec,
        if e v ∈ Metric.closedBall 0 R then (1 : ℝ) else 0 := by
          congr 1; funext v; simp only [hset]
    _ = ∫ y : EuclideanSpace ℝ (Fin 3),
        if y ∈ Metric.closedBall 0 R then (1 : ℝ) else 0 := hchange
    _ = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)).toReal := by
      change (∫ y : EuclideanSpace ℝ (Fin 3),
        (Metric.closedBall 0 R).indicator (fun _ => (1 : ℝ)) y) = _
      exact integral_indicator_one (μ := volume)
        (measurableSet_closedBall : MeasurableSet
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    _ = _ := by
      rw [EuclideanSpace.volume_closedBall_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
      ring

end
end NT0379FinalAssembly

/- Support section: NT0379SpatialIdentity. -/

namespace NT0379SpatialIdentity

open MeasureTheory NT0379SmoothedDecay NT0379BallFourier
open scoped BigOperators

noncomputable section

private abbrev V := NT0379TorusLift.Vec
private abbrev L := NT0379TorusLift.Lattice

private def sq (v : V) : ℝ := ∑ i : Fin 3, (v i) ^ 2
private def ph (k : L) (v : V) : ℂ :=
  UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v)

private theorem sq_nonneg (v : V) : 0 ≤ sq v := by
  exact Finset.sum_nonneg fun i _ => _root_.sq_nonneg _

private theorem sq_measurable : Measurable sq := by
  unfold sq
  fun_prop

private theorem ph_measurable (k : L) : Measurable (ph k) := by
  unfold ph
  exact (UnitAddTorus.mFourier (-k)).continuous.measurable.comp
    NT0379TorusLift.continuous_modOne.measurable

private theorem ph_norm_le (k : L) (v : V) : ‖ph k v‖ ≤ 1 := by
  unfold ph
  have hnorm : ‖UnitAddTorus.mFourier (-k)‖ = 1 := UnitAddTorus.mFourier_norm
  exact ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm
    (NT0379Periodization.modOne v)).trans_eq hnorm

private theorem sq_sublevel_finite {B : ℝ} (hB : 0 ≤ B) :
    volume {v : V | sq v ≤ B} ≠ ⊤ := by
  let R := Real.sqrt B
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsubset : {v : V | sq v ≤ B} ⊆ Metric.closedBall (0 : V) R := by
    intro v hv
    have hi (i : Fin 3) : (v i) ^ 2 ≤ B := by
      have hsingle : (v i) ^ 2 ≤ sq v := by
        unfold sq
        exact Finset.single_le_sum (fun j _ => _root_.sq_nonneg (v j)) (Finset.mem_univ i)
      exact hsingle.trans hv
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    have hsq : (v i) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt hB]
      exact hi i
    simpa [Real.norm_eq_abs] using abs_le_of_sq_le_sq hsq hR
  exact ne_of_lt ((measure_mono hsubset).trans_lt measure_closedBall_lt_top)

theorem outerSmooth_fourier_eq_coefficient {x δ : ℝ} (hδ : 0 < δ)
    (hx : 0 ≤ x) (k : L) (hk : k ≠ 0) :
    (∫ v : V, ph k v * (NT0379Poisson.outerSmooth x δ (sq v) : ℂ)) =
      (outerCoefficient x δ (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ) := by
  have hmain := integral_phase_outerSmooth volume (ph k) sq hδ
    (ph_measurable k) sq_measurable (ph_norm_le k)
    (sq_sublevel_finite (by linarith : 0 ≤ x + 2 * δ))
  rw [hmain]
  unfold outerCoefficient
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
    simpa [Set.uIcc_of_le hδ.le] using ht
  dsimp only
  rw [integral_phase_outerTent volume (ph k) sq hδ
    (ph_measurable k) sq_measurable (ph_norm_le k)
    (sq_sublevel_finite (by linarith [hx, ht'.1, hδ] : 0 ≤ x + t + δ))]
  have hinner :
      (∫ u in (0 : ℝ)..δ, ∫ z : V,
        if sq z ≤ x + t + u then ph k z / (δ : ℂ) else 0) =
        ∫ u in (0 : ℝ)..δ,
          (ballCoefficient (Real.sqrt (x + t + u))
            (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ) / (δ : ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) δ := by
      simpa [Set.uIcc_of_le hδ.le] using hu
    have harg : 0 ≤ x + t + u := by linarith [hx, ht'.1, hu'.1]
    have hball := NT0379FinalAssembly.integral_ball_fin_frequency
      (Real.sqrt (x + t + u)) k (Real.sqrt_nonneg _) hk
    have hsqrt : Real.sqrt (x + t + u) ^ 2 = x + t + u := Real.sq_sqrt harg
    dsimp only
    have heq : (∫ z : V, if sq z ≤ x + t + u then ph k z / (δ : ℂ) else 0) =
        (∫ z : V, if sq z ≤ x + t + u then ph k z else 0) / (δ : ℂ) := by
      calc
        _ = ∫ z : V, (if sq z ≤ x + t + u then ph k z else 0) / (δ : ℂ) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with z
          split_ifs <;> simp
        _ = _ := MeasureTheory.integral_div _ _
    rw [heq]
    simpa [ph, sq, hsqrt] using congrArg (fun w : ℂ => w / (δ : ℂ)) hball
  rw [hinner]
  calc
    _ = ((∫ u in (0 : ℝ)..δ,
      (ballCoefficient (Real.sqrt (x + t + u))
        (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ)) / (δ : ℂ)) / (δ : ℂ) := by
      exact congrArg (fun w : ℂ => w / (δ : ℂ))
        (intervalIntegral.integral_div (δ : ℂ) (fun u : ℝ =>
          (ballCoefficient (Real.sqrt (x + t + u))
            (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ)))
    _ = _ := by
      simp only [intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
        Complex.ofReal_div, Complex.ofReal_pow]
      ring

theorem innerSmooth_fourier_eq_coefficient {x δ : ℝ} (hδ : 0 < δ)
    (hx : 2 * δ ≤ x) (k : L) (hk : k ≠ 0) :
    (∫ v : V, ph k v * (NT0379Poisson.innerSmooth x δ (sq v) : ℂ)) =
      (innerCoefficient x δ (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ) := by
  have hmain := integral_phase_innerSmooth volume (ph k) sq hδ
    (ph_measurable k) sq_measurable (ph_norm_le k)
    (sq_sublevel_finite (by linarith : 0 ≤ x))
  rw [hmain]
  unfold innerCoefficient
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) δ := by
    simpa [Set.uIcc_of_le hδ.le] using ht
  dsimp only
  rw [integral_phase_innerTent volume (ph k) sq hδ
    (ph_measurable k) sq_measurable (ph_norm_le k)
    (sq_sublevel_finite (by linarith [ht'.2] : 0 ≤ x - t))]
  have hinner :
      (∫ u in (0 : ℝ)..δ, ∫ z : V,
        if sq z ≤ x - t - u then ph k z / (δ : ℂ) else 0) =
        ∫ u in (0 : ℝ)..δ,
          (ballCoefficient (Real.sqrt (x - t - u))
            (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ) / (δ : ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) δ := by
      simpa [Set.uIcc_of_le hδ.le] using hu
    have harg : 0 ≤ x - t - u := by linarith [hx, ht'.2, hu'.2]
    have hball := NT0379FinalAssembly.integral_ball_fin_frequency
      (Real.sqrt (x - t - u)) k (Real.sqrt_nonneg _) hk
    have hsqrt : Real.sqrt (x - t - u) ^ 2 = x - t - u := Real.sq_sqrt harg
    dsimp only
    have heq : (∫ z : V, if sq z ≤ x - t - u then ph k z / (δ : ℂ) else 0) =
        (∫ z : V, if sq z ≤ x - t - u then ph k z else 0) / (δ : ℂ) := by
      calc
        _ = ∫ z : V, (if sq z ≤ x - t - u then ph k z else 0) / (δ : ℂ) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with z
          split_ifs <;> simp
        _ = _ := MeasureTheory.integral_div _ _
    rw [heq]
    simpa [ph, sq, hsqrt] using congrArg (fun w : ℂ => w / (δ : ℂ)) hball
  rw [hinner]
  calc
    _ = ((∫ u in (0 : ℝ)..δ,
      (ballCoefficient (Real.sqrt (x - t - u))
        (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ)) / (δ : ℂ)) / (δ : ℂ) := by
      exact congrArg (fun w : ℂ => w / (δ : ℂ))
        (intervalIntegral.integral_div (δ : ℂ) (fun u : ℝ =>
          (ballCoefficient (Real.sqrt (x - t - u))
            (∑ i : Fin 3, (k i : ℝ) ^ 2) : ℂ)))
    _ = _ := by
      simp only [intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
        Complex.ofReal_div, Complex.ofReal_pow]
      ring

end
end NT0379SpatialIdentity

/- Support section: NT0379SmoothTopology. -/

namespace NT0379SmoothTopology

open MeasureTheory NT0379Poisson NT0379BallFourier
noncomputable section

theorem innerSmooth_continuous_q (x δ : ℝ) (hδ : 0 ≤ δ) :
    Continuous (fun q : ℝ => innerSmooth x δ q) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      innerTent (x - p.2) δ p.1 / δ) := by
    unfold innerTent
    fun_prop
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun q t : ℝ => innerTent (x - t) δ q / δ)
    hcont (show IsCompact (Set.Icc (0 : ℝ) δ) from isCompact_Icc)
  convert h using 1
  funext q
  rw [innerSmooth, intervalIntegral.integral_of_le hδ,
    ← integral_Icc_eq_integral_Ioc]

theorem outerSmooth_continuous_q (x δ : ℝ) (hδ : 0 ≤ δ) :
    Continuous (fun q : ℝ => outerSmooth x δ q) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      outerTent (x + p.2) δ p.1 / δ) := by
    unfold outerTent
    fun_prop
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun q t : ℝ => outerTent (x + t) δ q / δ)
    hcont (show IsCompact (Set.Icc (0 : ℝ) δ) from isCompact_Icc)
  convert h using 1
  funext q
  rw [outerSmooth, intervalIntegral.integral_of_le hδ,
    ← integral_Icc_eq_integral_Ioc]

abbrev V := NT0379TorusLift.Vec

def sq (v : V) : ℝ := ∑ i : Fin 3, (v i) ^ 2

def innerSpatial (x δ : ℝ) (hδ : 0 ≤ δ) : C(V, ℂ) :=
  ⟨fun v => (innerSmooth x δ (sq v) : ℂ), by
    exact Complex.continuous_ofReal.comp
      ((innerSmooth_continuous_q x δ hδ).comp (by
        unfold sq
        fun_prop))⟩

def outerSpatial (x δ : ℝ) (hδ : 0 ≤ δ) : C(V, ℂ) :=
  ⟨fun v => (outerSmooth x δ (sq v) : ℂ), by
    exact Complex.continuous_ofReal.comp
      ((outerSmooth_continuous_q x δ hδ).comp (by
        unfold sq
        fun_prop))⟩

theorem sq_nonnegative (v : V) : 0 ≤ sq v := by
  unfold sq
  exact Finset.sum_nonneg fun i _ => _root_.sq_nonneg (v i)

theorem innerSpatial_hasCompactSupport {x δ : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x) :
    HasCompactSupport (innerSpatial x δ hδ.le) := by
  let K : Set V := {v | ∀ i, v i ∈ Set.Icc (-Real.sqrt x) (Real.sqrt x)}
  have hK : IsCompact K := by
    dsimp [K]
    convert (isCompact_univ_pi fun _ : Fin 3 =>
      (isCompact_Icc : IsCompact (Set.Icc (-Real.sqrt x) (Real.sqrt x)))) using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  apply HasCompactSupport.intro hK
  intro v hv
  have hcoord : ∃ i : Fin 3, v i < -Real.sqrt x ∨ Real.sqrt x < v i := by
    by_contra h
    push Not at h
    apply hv
    intro i
    exact ⟨(h i).1, (h i).2⟩
  obtain ⟨i, hi⟩ := hcoord
  have hi2 : x < (v i) ^ 2 := by
    have hs := Real.sq_sqrt hx
    rcases hi with hi | hi <;> nlinarith [Real.sqrt_nonneg x]
  have hle : (v i) ^ 2 ≤ sq v := by
    exact Finset.single_le_sum (fun j _ => _root_.sq_nonneg (v j)) (Finset.mem_univ i)
  have hxsq : x < sq v := lt_of_lt_of_le hi2 hle
  simp only [innerSpatial, ContinuousMap.coe_mk]
  exact_mod_cast innerSmooth_eq_zero hδ hxsq.le

theorem outerSpatial_hasCompactSupport {x δ : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x + 2 * δ) :
    HasCompactSupport (outerSpatial x δ hδ.le) := by
  let K : Set V := {v | ∀ i,
    v i ∈ Set.Icc (-Real.sqrt (x + 2 * δ)) (Real.sqrt (x + 2 * δ))}
  have hK : IsCompact K := by
    dsimp [K]
    convert (isCompact_univ_pi fun _ : Fin 3 =>
      (isCompact_Icc : IsCompact
        (Set.Icc (-Real.sqrt (x + 2 * δ)) (Real.sqrt (x + 2 * δ))))) using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  apply HasCompactSupport.intro hK
  intro v hv
  have hcoord : ∃ i : Fin 3,
      v i < -Real.sqrt (x + 2 * δ) ∨ Real.sqrt (x + 2 * δ) < v i := by
    by_contra h
    push Not at h
    apply hv
    intro i
    exact ⟨(h i).1, (h i).2⟩
  obtain ⟨i, hi⟩ := hcoord
  have hi2 : x + 2 * δ < (v i) ^ 2 := by
    have hs := Real.sq_sqrt hx
    rcases hi with hi | hi <;> nlinarith [Real.sqrt_nonneg (x + 2 * δ)]
  have hle : (v i) ^ 2 ≤ sq v := by
    exact Finset.single_le_sum (fun j _ => _root_.sq_nonneg (v j)) (Finset.mem_univ i)
  have hxsq : x + 2 * δ < sq v := lt_of_lt_of_le hi2 hle
  simp only [outerSpatial, ContinuousMap.coe_mk]
  exact_mod_cast outerSmooth_eq_zero hδ hxsq.le

end
end NT0379SmoothTopology

/- Support section: NT0379PoissonApply. -/

namespace NT0379PoissonApply

open MeasureTheory NT0379FinalAssembly NT0379SmoothTopology
open NT0379SmoothedDecay NT0379TorusLift
noncomputable section
set_option maxHeartbeats 1000000

abbrev L := NT0379TorusLift.Lattice

def innerFullModes (x δ : ℝ) (hδ : 0 ≤ δ) (k : L) : ℂ :=
  if k = 0 then latticeFourier (innerSpatial x δ hδ) 0
  else innerModes x δ (latticeEquiv k)

def outerFullModes (x δ : ℝ) (hδ : 0 ≤ δ) (k : L) : ℂ :=
  if k = 0 then latticeFourier (outerSpatial x δ hδ) 0
  else outerModes x δ (latticeEquiv k)

 theorem innerFullModes_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) : Summable (innerFullModes x δ hδ.le) := by
  let g : L → ℂ := fun k => innerModes x δ (latticeEquiv k)
  have hg : Summable g := innerModes_fin_summable hδ hx
  have hu := hg.update (0 : L) (latticeFourier (innerSpatial x δ hδ.le) 0)
  apply hu.congr
  intro k
  by_cases hk : k = 0
  · subst k; simp [innerFullModes]
  · simp [innerFullModes, g, hk]

 theorem outerFullModes_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) : Summable (outerFullModes x δ hδ.le) := by
  let g : L → ℂ := fun k => outerModes x δ (latticeEquiv k)
  have hg : Summable g := outerModes_fin_summable hδ hx
  have hu := hg.update (0 : L) (latticeFourier (outerSpatial x δ hδ.le) 0)
  apply hu.congr
  intro k
  by_cases hk : k = 0
  · subst k; simp [outerFullModes]
  · simp [outerFullModes, g, hk]

 theorem latticeFourier_inner_eq {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) (k : L) :
    latticeFourier (innerSpatial x δ hδ.le) k = innerFullModes x δ hδ.le k := by
  by_cases hk : k = 0
  · subst k; simp [innerFullModes]
  · rw [innerFullModes, if_neg hk]
    change (∫ v, UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v) *
      (NT0379Poisson.innerSmooth x δ (NT0379SmoothTopology.sq v) : ℂ)) = _
    convert NT0379SpatialIdentity.innerSmooth_fourier_eq_coefficient hδ
      (by linarith : 2 * δ ≤ x) k hk using 1
    · rw [innerModes, if_neg]
      · simp [latticeEquiv, NT0379Frequency.sqNorm, Fin.sum_univ_three]
      · intro hp
        apply hk
        apply latticeEquiv.injective
        simpa [latticeEquiv] using hp

 theorem latticeFourier_outer_eq {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) (k : L) :
    latticeFourier (outerSpatial x δ hδ.le) k = outerFullModes x δ hδ.le k := by
  by_cases hk : k = 0
  · subst k; simp [outerFullModes]
  · rw [outerFullModes, if_neg hk]
    change (∫ v, UnitAddTorus.mFourier (-k) (NT0379Periodization.modOne v) *
      (NT0379Poisson.outerSmooth x δ (NT0379SmoothTopology.sq v) : ℂ)) = _
    convert NT0379SpatialIdentity.outerSmooth_fourier_eq_coefficient hδ
      (by linarith : 0 ≤ x) k hk using 1
    · rw [outerModes, if_neg]
      · simp [latticeEquiv, NT0379Frequency.sqNorm, Fin.sum_univ_three]
      · intro hp
        apply hk
        apply latticeEquiv.injective
        simpa [latticeEquiv] using hp

 theorem inner_poisson {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) :
    (∑' k : L, innerFullModes x δ hδ.le k) =
      ∑' n : L, innerSpatial x δ hδ.le (castVec n) := by
  have hf : Summable (latticeFourier (innerSpatial x δ hδ.le)) := by
    apply (innerFullModes_summable hδ hx).congr
    intro k
    exact (latticeFourier_inner_eq hδ hx k).symm
  rw [← poisson_compactSupport_tsum (innerSpatial x δ hδ.le)
    (innerSpatial_hasCompactSupport hδ (by linarith)) hf]
  apply tsum_congr
  intro k
  exact (latticeFourier_inner_eq hδ hx k).symm

 theorem outer_poisson {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) :
    (∑' k : L, outerFullModes x δ hδ.le k) =
      ∑' n : L, outerSpatial x δ hδ.le (castVec n) := by
  have hf : Summable (latticeFourier (outerSpatial x δ hδ.le)) := by
    apply (outerFullModes_summable hδ hx).congr
    intro k
    exact (latticeFourier_outer_eq hδ hx k).symm
  rw [← poisson_compactSupport_tsum (outerSpatial x δ hδ.le)
    (outerSpatial_hasCompactSupport hδ (by linarith)) hf]
  apply tsum_congr
  intro k
  exact (latticeFourier_outer_eq hδ hx k).symm

 theorem latticeFourier_zero_eq_integral (f : V → ℂ) :
    latticeFourier f 0 = ∫ v, f v := by
  unfold latticeFourier
  apply integral_congr_ae
  filter_upwards with v
  simp [UnitAddTorus.mFourier_zero]


end
end NT0379PoissonApply

/- Support section: NT0379Reduction. -/

namespace NT0379Reduction

open scoped BigOperators Classical

noncomputable def Vsphere (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ × ℤ //
    (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} : ℝ)

noncomputable def Acircle (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)

private theorem square_iff_interval (x : ℝ) (hx : 0 ≤ x) (v : ℤ) :
    (v : ℝ) ^ 2 ≤ x ↔ v ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋ := by
  rw [Finset.mem_Icc]
  constructor
  · intro hv
    have habs : |(v : ℝ)| ≤ Real.sqrt x := by
      have h := (sq_le_sq (a := (v : ℝ)) (b := Real.sqrt x)).mp
        (by simpa only [Real.sq_sqrt hx] using hv)
      simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using h
    refine ⟨?_, ?_⟩
    · have hneg : (-(v : ℝ)) ≤ Real.sqrt x :=
        (neg_le_abs _).trans habs
      have hfloor : -v ≤ ⌊Real.sqrt x⌋ := Int.le_floor.mpr (by simpa using hneg)
      omega
    · exact Int.le_floor.mpr ((le_abs_self (v : ℝ)).trans habs)
  · rintro ⟨hl, hu⟩
    have hupper : (v : ℝ) ≤ Real.sqrt x := Int.le_floor.mp hu
    have hlower : (-(v : ℝ)) ≤ Real.sqrt x := by
      have : -v ≤ ⌊Real.sqrt x⌋ := by omega
      simpa using (Int.le_floor.mp this)
    have habs : |(v : ℝ)| ≤ Real.sqrt x := abs_le.mpr ⟨by linarith, hupper⟩
    rw [← Real.sq_sqrt hx, sq_le_sq]
    simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using habs

private def sphereSigma (x : ℝ) :
    {p : ℤ × ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} ≃
      (w : {w : ℤ // (w : ℝ) ^ 2 ≤ x}) ×
        {p : ℤ × ℤ //
          (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w.1 : ℝ) ^ 2} where
  toFun p :=
    ⟨⟨p.1.2.2, by
      have h := p.2
      nlinarith [sq_nonneg (p.1.1 : ℝ), sq_nonneg (p.1.2.1 : ℝ)]⟩,
      ⟨(p.1.1, p.1.2.1), by nlinarith [p.2]⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.1.2, q.1.1), by nlinarith [q.2.2]⟩
  left_inv p := by cases p with | mk p hp => cases p; rfl
  right_inv q := by
    cases q with
    | mk w p => cases w; cases p; rfl

private def circleToFin2 (y : ℝ) :
    {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ y} ≃
      {v : Fin 2 → ℤ // ∑ i, (v i : ℝ) ^ 2 ≤ y} where
  toFun p := ⟨![p.1.1, p.1.2], by simpa [Fin.sum_univ_two] using p.2⟩
  invFun v := ⟨(v.1 0, v.1 1), by simpa [Fin.sum_univ_two] using v.2⟩
  left_inv p := by cases p; rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

private theorem finite_circle (y : ℝ) (hy : 0 ≤ y) :
    Finite {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ y} := by
  let n := ⌊Real.sqrt y⌋₊
  let I := {z : ℤ // -(n : ℤ) - 1 ≤ z ∧ z ≤ (n : ℤ) + 1}
  letI : Finite I := (Set.finite_Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).to_subtype
  have coord_mem (z : ℤ) (hz : (z : ℝ) ^ 2 ≤ y) :
      -(n : ℤ) - 1 ≤ z ∧ z ≤ (n : ℤ) + 1 := by
    have hs' := (sq_le_sq (a := (z : ℝ)) (b := Real.sqrt y)).mp
      (by simpa [Real.sq_sqrt hy] using hz)
    have hs : |(z : ℝ)| ≤ Real.sqrt y := by
      simpa [abs_of_nonneg (Real.sqrt_nonneg y)] using hs'
    have hfu : Real.sqrt y < (⌊Real.sqrt y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : (-(n : ℝ) - 1) ≤ (z : ℝ) := by
      dsimp [n]
      linarith [neg_le_of_abs_le hs]
    have hu : (z : ℝ) ≤ (n : ℝ) + 1 := by
      dsimp [n]
      linarith [(abs_le.mp hs).2]
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hu
  let f (p : {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ y}) : I × I :=
    (⟨p.1.1, coord_mem p.1.1 (by nlinarith [p.2, sq_nonneg (p.1.2 : ℝ)])⟩,
      ⟨p.1.2, coord_mem p.1.2 (by nlinarith [p.2, sq_nonneg (p.1.1 : ℝ)])⟩)
  apply Finite.of_injective f
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : I × I => z.1.1) h)
    (congrArg (fun z : I × I => z.2.1) h)

theorem sphere_slice_card (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {p : ℤ × ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} =
      ∑ w ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
        Nat.card {p : ℤ × ℤ //
          (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w : ℝ) ^ 2} := by
  let e : {w : ℤ // (w : ℝ) ^ 2 ≤ x} ≃
      {w : ℤ // w ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} :=
    Equiv.subtypeEquivRight (square_iff_interval x hx)
  letI : Finite {w : ℤ // (w : ℝ) ^ 2 ≤ x} := Finite.of_equiv _ e.symm
  letI : Fintype {w : ℤ // (w : ℝ) ^ 2 ≤ x} := Fintype.ofFinite _
  letI (w : {w : ℤ // (w : ℝ) ^ 2 ≤ x}) :
      Finite {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w.1 : ℝ) ^ 2} :=
    finite_circle _ (sub_nonneg.mpr w.2)
  calc
    _ = ∑ w : {w : ℤ // (w : ℝ) ^ 2 ≤ x},
          Nat.card {p : ℤ × ℤ //
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w.1 : ℝ) ^ 2} := by
      rw [Nat.card_congr (sphereSigma x), Nat.card_sigma]
    _ = ∑ w : {w : ℤ // w ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋},
          Nat.card {p : ℤ × ℤ //
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w.1 : ℝ) ^ 2} := by
      simpa only [show ∀ w, (e w).1 = w.1 from fun _ => rfl] using
        Equiv.sum_comp e (fun w : {w : ℤ //
          w ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} =>
          Nat.card {p : ℤ × ℤ //
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w.1 : ℝ) ^ 2})
    _ = _ := Finset.sum_coe_sort
      (Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋)
      (fun w : ℤ => Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x - (w : ℝ) ^ 2})

theorem Vsphere_eq_circle_slices (x : ℝ) (hx : 0 ≤ x) :
    Vsphere x = ∑ w ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
      Acircle (x - (w : ℝ) ^ 2) := by
  simp only [Vsphere, Acircle]
  rw [sphere_slice_card x hx]
  push_cast
  rfl


end NT0379Reduction

/- Support section: NT0379SphereCount. -/

namespace NT0379SphereCount

open MeasureTheory NT0379FinalAssembly NT0379SmoothTopology NT0379TorusLift
noncomputable section

abbrev L := NT0379TorusLift.Lattice

def ballSet (x : ℝ) : Set L :=
  {k | NT0379SmoothTopology.sq (castVec k) ≤ x}

theorem ballSet_finite (x : ℝ) (hx : 0 ≤ x) : (ballSet x).Finite := by
  let K : Set V := {v | ∀ i,
    v i ∈ Set.Icc (-Real.sqrt x) (Real.sqrt x)}
  have hK : IsCompact K := by
    dsimp [K]
    convert (isCompact_univ_pi fun _ : Fin 3 =>
      (isCompact_Icc : IsCompact (Set.Icc (-Real.sqrt x) (Real.sqrt x)))) using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  have hpre : (castVec ⁻¹' K).Finite :=
    tendsto_cofinite_cocompact_iff.mp NT0379TorusLift.tendsto_castVec_cofinite K hK
  apply hpre.subset
  intro k hk
  have hq : NT0379SmoothTopology.sq (castVec k) ≤ x := hk
  intro i
  have hi : ((k i : ℝ)) ^ 2 ≤ x := by
    have hs : (k i : ℝ) ^ 2 ≤ NT0379SmoothTopology.sq (castVec k) := by
      unfold NT0379SmoothTopology.sq
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((k j : ℝ)))
        (Finset.mem_univ i)
    exact hs.trans hq
  have habs : |(k i : ℝ)| ≤ Real.sqrt x := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    simpa [Real.sq_sqrt hx] using hi
  exact abs_le.mp habs

def sphereIndicator (x : ℝ) (k : L) : ℝ :=
  if NT0379SmoothTopology.sq (castVec k) ≤ x then 1 else 0

theorem sphereIndicator_tsum (x : ℝ) (hx : 0 ≤ x) :
    (∑' k : L, sphereIndicator x k) = ((ballSet_finite x hx).toFinset.card : ℝ) := by
  classical
  let hfinite := ballSet_finite x hx
  rw [tsum_eq_sum (s := hfinite.toFinset) (by
    intro k hk
    have hnot : ¬ NT0379SmoothTopology.sq (castVec k) ≤ x := by
      intro hq
      exact hk ((Set.Finite.mem_toFinset hfinite).mpr hq)
    simp [sphereIndicator, hnot])]
  have hmem (k : L) (hk : k ∈ hfinite.toFinset) :
      NT0379SmoothTopology.sq (castVec k) ≤ x :=
    (Set.Finite.mem_toFinset hfinite).mp hk
  rw [show (∑ k ∈ hfinite.toFinset, sphereIndicator x k) =
      ∑ _k ∈ hfinite.toFinset, (1 : ℝ) from by
    apply Finset.sum_congr rfl
    intro k hk
    simp [sphereIndicator, hmem k hk]]
  simp

def ballSetEquiv (x : ℝ) :
    {k : L // k ∈ ballSet x} ≃
      {p : ℤ × ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} where
  toFun k := ⟨(k.1 0, k.1 1, k.1 2), by
    simpa [ballSet, NT0379SmoothTopology.sq, castVec, Fin.sum_univ_three] using k.2⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2], by
    simpa [ballSet, NT0379SmoothTopology.sq, castVec, Fin.sum_univ_three] using p.2⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b, c⟩, hp⟩
    rfl

theorem ballSet_card_eq_Vsphere (x : ℝ) (hx : 0 ≤ x) :
    (((ballSet_finite x hx).toFinset.card : ℕ) : ℝ) = NT0379Reduction.Vsphere x := by
  letI : Fintype (ballSet x) := (ballSet_finite x hx).fintype
  have hcard : (ballSet_finite x hx).toFinset.card = Nat.card (ballSet x) := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hcard, Nat.card_congr (ballSetEquiv x)]
  rfl

theorem sphereIndicator_tsum_eq_Vsphere (x : ℝ) (hx : 0 ≤ x) :
    (∑' k : L, sphereIndicator x k) = NT0379Reduction.Vsphere x := by
  rw [sphereIndicator_tsum x hx, ballSet_card_eq_Vsphere x hx]

end
end NT0379SphereCount

/- Support section: NT0379Sandwich. -/

namespace NT0379Sandwich

open NT0379PoissonApply NT0379SphereCount NT0379SmoothTopology
open NT0379TorusLift NT0379FinalAssembly
noncomputable section

abbrev L := NT0379TorusLift.Lattice

theorem inner_lattice_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 0 ≤ x) :
    Summable (fun n : L => NT0379Poisson.innerSmooth x δ (sq (castVec n))) := by
  have hf := innerSpatial_hasCompactSupport hδ hx
  have hfinite : {n : L | innerSpatial x δ hδ.le (castVec n) ≠ 0}.Finite := by
    apply (NT0379TorusLift.finite_active (innerSpatial x δ hδ.le) hf
      NT0379TorusLift.closedCubeCompact).subset
    intro n hn
    refine ⟨⟨0, ?_⟩, ?_⟩
    · show ∀ i, (0 : ℝ) ∈ Set.Icc 0 1
      simp
    simpa [NT0379TorusLift.translate] using hn
  have hs : Summable (fun n : L => innerSpatial x δ hδ.le (castVec n)) :=
    summable_of_hasFiniteSupport hfinite
  exact Complex.summable_ofReal.mp hs

theorem outer_lattice_summable {x δ : ℝ} (hδ : 0 < δ)
    (hx : 0 ≤ x + 2 * δ) :
    Summable (fun n : L => NT0379Poisson.outerSmooth x δ (sq (castVec n))) := by
  have hf := outerSpatial_hasCompactSupport hδ hx
  have hfinite : {n : L | outerSpatial x δ hδ.le (castVec n) ≠ 0}.Finite := by
    apply (NT0379TorusLift.finite_active (outerSpatial x δ hδ.le) hf
      NT0379TorusLift.closedCubeCompact).subset
    intro n hn
    refine ⟨⟨0, ?_⟩, ?_⟩
    · show ∀ i, (0 : ℝ) ∈ Set.Icc 0 1
      simp
    simpa [NT0379TorusLift.translate] using hn
  have hs : Summable (fun n : L => outerSpatial x δ hδ.le (castVec n)) :=
    summable_of_hasFiniteSupport hfinite
  exact Complex.summable_ofReal.mp hs

theorem sphere_lattice_summable (x : ℝ) (hx : 0 ≤ x) :
    Summable (sphereIndicator x) := by
  apply summable_of_hasFiniteSupport
  apply (ballSet_finite x hx).subset
  intro n hn
  by_contra hnot
  exact hn (by simp [sphereIndicator, ballSet] at hnot ⊢; exact hnot)

theorem lattice_sandwich {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (∑' n : L, NT0379Poisson.innerSmooth x δ (sq (castVec n))) ≤
      NT0379Reduction.Vsphere x ∧
    NT0379Reduction.Vsphere x ≤
      (∑' n : L, NT0379Poisson.outerSmooth x δ (sq (castVec n))) := by
  have hi := inner_lattice_summable hδ hx
  have ho := outer_lattice_summable hδ (by linarith)
  have hs := sphere_lattice_summable x hx
  rw [← sphereIndicator_tsum_eq_Vsphere x hx]
  constructor
  · exact hi.tsum_le_tsum (fun n => NT0379Poisson.innerSmooth_le_indicator hδ) hs
  · exact hs.tsum_le_tsum (fun n => NT0379Poisson.indicator_le_outerSmooth hδ) ho

end
end NT0379Sandwich

/- Support section: NT0379ZeroBounds. -/

namespace NT0379ZeroBounds

open MeasureTheory NT0379TorusLift NT0379SmoothTopology NT0379FinalAssembly
open NT0379Poisson NT0379PoissonApply
noncomputable section

abbrev V := NT0379TorusLift.Vec
private abbrev q := NT0379SmoothTopology.sq

private theorem sublevel_finite {B : ℝ} (hB : 0 ≤ B) :
    volume {v : V | q v ≤ B} ≠ ⊤ := by
  let R := Real.sqrt B
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsubset : {v : V | q v ≤ B} ⊆ Metric.closedBall (0 : V) R := by
    intro v hv
    have hi (i : Fin 3) : (v i) ^ 2 ≤ B := by
      have hsingle : (v i) ^ 2 ≤ q v := by
        unfold q NT0379SmoothTopology.sq
        exact Finset.single_le_sum (fun j _ => _root_.sq_nonneg (v j)) (Finset.mem_univ i)
      exact hsingle.trans hv
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    have hsq : (v i) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt hB]
      exact hi i
    simpa [Real.norm_eq_abs] using abs_le_of_sq_le_sq hsq hR
  exact ne_of_lt ((measure_mono hsubset).trans_lt measure_closedBall_lt_top)

private theorem ball_integrable {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun v : V => if q v ≤ B then (1 : ℝ) else 0) := by
  have hs : MeasurableSet {v : V | q v ≤ B} := by
    have hq : Measurable q := by unfold q NT0379SmoothTopology.sq; fun_prop
    exact measurableSet_le hq measurable_const
  have h := (integrable_indicator_iff hs).2
    (integrableOn_const (s := {v : V | q v ≤ B}) (C := (1 : ℝ))
      (sublevel_finite hB))
  simpa [Set.indicator, Set.mem_setOf_eq] using h

private theorem ball_integral {B : ℝ} (hB : 0 ≤ B) :
    (∫ v : V, if q v ≤ B then (1 : ℝ) else 0) =
      (4 / 3) * Real.pi * Real.sqrt B ^ 3 := by
  convert integral_ball_fin_volume (Real.sqrt B) (Real.sqrt_nonneg B) using 1
  · apply integral_congr_ae
    filter_upwards with v
    simp only [Real.sq_sqrt hB]
    rfl

theorem zero_lower {x δ : ℝ} (hδ : 0 < δ) (hx : 2 * δ ≤ x) :
    (4 / 3) * Real.pi * Real.sqrt (x - 2 * δ) ^ 3 ≤
      (∫ v : V, innerSmooth x δ (q v)) := by
  have hB : 0 ≤ x - 2 * δ := by linarith
  rw [← ball_integral hB]
  apply integral_mono (ball_integrable hB)
    (((innerSpatial x δ hδ.le).continuous.integrable_of_hasCompactSupport
      (innerSpatial_hasCompactSupport hδ (by linarith))).re.congr (by
        filter_upwards with v
        rfl))
  intro v
  by_cases hv : q v ≤ x - 2 * δ
  · simpa [hv, innerSmooth_eq_one hδ hv]
  · simpa [hv] using innerSmooth_nonneg (x := x) (δ := δ) (q := q v) hδ

theorem zero_upper {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (∫ v : V, outerSmooth x δ (q v)) ≤
      (4 / 3) * Real.pi * Real.sqrt (x + 2 * δ) ^ 3 := by
  have hB : 0 ≤ x + 2 * δ := by linarith
  rw [← ball_integral hB]
  apply integral_mono
    (((outerSpatial x δ hδ.le).continuous.integrable_of_hasCompactSupport
      (outerSpatial_hasCompactSupport hδ (by linarith))).re.congr (by
        filter_upwards with v
        rfl))
    (ball_integrable hB)
  intro v
  by_cases hv : q v ≤ x + 2 * δ
  · simpa [hv] using outerSmooth_le_one (x := x) (δ := δ) (q := q v) hδ
  · have hz : outerSmooth x δ (q v) = 0 :=
      outerSmooth_eq_zero hδ (le_of_lt (lt_of_not_ge hv))
    simp [hv, hz]

end
end NT0379ZeroBounds

/- Support section: NT0379Combine. -/

namespace NT0379Combine

open MeasureTheory NT0379TorusLift NT0379SmoothTopology NT0379FinalAssembly
open NT0379PoissonApply NT0379Sandwich
noncomputable section

abbrev L := NT0379TorusLift.Lattice

theorem inner_full_decomposition {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) :
    (∑' k : L, innerFullModes x δ hδ.le k) =
      latticeFourier (innerSpatial x δ hδ.le) 0 +
        ∑' k : L, innerModes x δ (latticeEquiv k) := by
  rw [(innerFullModes_summable hδ hx).tsum_eq_add_tsum_ite 0]
  simp only [innerFullModes, if_pos]
  congr 1
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [innerModes, latticeEquiv]
  · simp [innerFullModes, hk]

theorem outer_full_decomposition {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) :
    (∑' k : L, outerFullModes x δ hδ.le k) =
      latticeFourier (outerSpatial x δ hδ.le) 0 +
        ∑' k : L, outerModes x δ (latticeEquiv k) := by
  rw [(outerFullModes_summable hδ hx).tsum_eq_add_tsum_ite 0]
  simp only [outerFullModes, if_pos]
  congr 1
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [outerModes, latticeEquiv]
  · simp [outerFullModes, hk]

theorem inner_modes_error {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) :
    |((∑' k : L, innerFullModes x δ hδ.le k).re -
      ∫ v : V, NT0379Poisson.innerSmooth x δ (sq v))| ≤
      ∑' k : L, ‖innerModes x δ (latticeEquiv k)‖ := by
  rw [inner_full_decomposition hδ hx, latticeFourier_zero_eq_integral]
  have hi : Integrable (fun v : V => (innerSpatial x δ hδ.le) v) volume :=
    ((innerSpatial x δ hδ.le).continuous.integrable_of_hasCompactSupport
    (innerSpatial_hasCompactSupport hδ (by linarith)))
  rw [Complex.add_re, show (∫ v : V, (innerSpatial x δ hδ.le) v).re =
      ∫ v : V, NT0379Poisson.innerSmooth x δ (sq v) by
        have hh := integral_re hi
        simpa [innerSpatial] using hh.symm, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans
    (norm_tsum_le_tsum_norm (innerModes_fin_summable hδ hx).norm)

theorem outer_modes_error {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) :
    |((∑' k : L, outerFullModes x δ hδ.le k).re -
      ∫ v : V, NT0379Poisson.outerSmooth x δ (sq v))| ≤
      ∑' k : L, ‖outerModes x δ (latticeEquiv k)‖ := by
  rw [outer_full_decomposition hδ hx, latticeFourier_zero_eq_integral]
  have hi : Integrable (fun v : V => (outerSpatial x δ hδ.le) v) volume :=
    ((outerSpatial x δ hδ.le).continuous.integrable_of_hasCompactSupport
    (outerSpatial_hasCompactSupport hδ (by linarith)))
  rw [Complex.add_re, show (∫ v : V, (outerSpatial x δ hδ.le) v).re =
      ∫ v : V, NT0379Poisson.outerSmooth x δ (sq v) by
        have hh := integral_re hi
        simpa [outerSpatial] using hh.symm, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans
    (norm_tsum_le_tsum_norm (outerModes_fin_summable hδ hx).norm)

theorem mode_bounds_at_scale {t : ℝ} (ht : 2 ≤ t) :
    (∑' k : L, ‖innerModes (t ^ 4) t (latticeEquiv k)‖) ≤ 4000 * t ^ 3 ∧
    (∑' k : L, ‖outerModes (t ^ 4) t (latticeEquiv k)‖) ≤ 4000 * t ^ 3 := by
  have hp : 3 < Real.pi := Real.pi_gt_three
  have ht0 : 0 < t := by linarith
  obtain ⟨hx, hsqrt, hout, _⟩ := parameter_bounds ht
  let K := ⌈t⌉₊
  have hKlo : t ≤ (K : ℝ) := Nat.le_ceil t
  have hKhi : (K : ℝ) ≤ 2 * t := by
    have h := Nat.ceil_lt_add_one ht0.le
    dsimp [K]
    linarith
  have hK : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hp0 : 0 < Real.pi := by linarith
  have hp1 : 1 ≤ Real.pi := by linarith
  have hp3 : 1 ≤ Real.pi ^ 3 := by nlinarith [sq_nonneg Real.pi]
  have hAinner :
      Real.sqrt (t ^ 4) / Real.pi + 1 / (2 * Real.pi ^ 2) ≤ 2 * t ^ 2 := by
    rw [hsqrt]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hfirst : t ^ 2 / Real.pi ≤ t ^ 2 := (div_le_iff₀ hp0).2 (by nlinarith)
    have hsecond : 1 / (2 * Real.pi ^ 2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg Real.pi]
    linarith
  have hAouter :
      Real.sqrt (t ^ 4 + 2 * t) / Real.pi +
        1 / (2 * Real.pi ^ 2) ≤ 2 * t ^ 2 := by
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hroot : Real.sqrt (t ^ 4 + 2 * t) ≤
        (3 / 2) * t ^ 2 := by
      apply (Real.sqrt_le_iff).2
      constructor
      · positivity
      · have hpow : t ^ 4 ≥ 4 * t := by nlinarith [sq_nonneg (t ^ 2 - 4)]
        nlinarith
    have hfirst : Real.sqrt (t ^ 4 + 2 * t) / Real.pi ≤
        (3 / 2) * t ^ 2 := by
      calc
        _ ≤ (3 / 2) * t ^ 2 / Real.pi := by gcongr
        _ ≤ _ := (div_le_iff₀ hp0).2 (by nlinarith)
    have hsecond : 1 / (2 * Real.pi ^ 2) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg Real.pi]
    nlinarith
  have hBinner :
      148 * Real.sqrt (t ^ 4) ^ 3 / (Real.pi ^ 3 * t ^ 2) ≤
        148 * t ^ 4 := by
    rw [hsqrt]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ t ^ 4 by positivity)
      (show 0 ≤ Real.pi ^ 3 - 1 by linarith)]
  have hBouter :
      148 * Real.sqrt (t ^ 4 + 2 * t) ^ 3 /
        (Real.pi ^ 3 * t ^ 2) ≤ 148 * t ^ 4 := by
    apply (div_le_iff₀ (by positivity)).2
    have hroot : 0 ≤ Real.sqrt (t ^ 4 + 2 * t) := Real.sqrt_nonneg _
    have hroot3 : Real.sqrt (t ^ 4 + 2 * t) ^ 3 ≤ 8 * t ^ 6 := by
      nlinarith [hout, mul_nonneg
        (show 0 ≤ 2 * t ^ 2 - Real.sqrt (t ^ 4 + 2 * t) by linarith)
        (show 0 ≤ (2 * t ^ 2) ^ 2 +
          2 * t ^ 2 * Real.sqrt (t ^ 4 + 2 * t) +
          Real.sqrt (t ^ 4 + 2 * t) ^ 2 by positivity)]
    have hp27 : 8 ≤ Real.pi ^ 3 := by nlinarith [sq_nonneg Real.pi]
    nlinarith [mul_nonneg (show 0 ≤ t ^ 6 by positivity)
      (show 0 ≤ Real.pi ^ 3 - 8 by linarith)]
  constructor
  · exact (innerModes_fin_total_bound ht0 hx hK).trans
      (optimize_frequency t _ _ K (by linarith) hKlo hKhi hAinner hBinner)
  · exact (outerModes_fin_total_bound ht0 (by nlinarith) hK).trans
      (optimize_frequency t _ _ K (by linarith) hKlo hKhi hAouter hBouter)

theorem inner_poisson_real {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 + 2 * δ ≤ x) :
    (∑' n : L, NT0379Poisson.innerSmooth x δ (sq (castVec n))) =
      (∑' k : L, innerFullModes x δ hδ.le k).re := by
  have hp := inner_poisson hδ hx
  have heq : (∑' n : L, innerSpatial x δ hδ.le (castVec n)) =
      ((∑' n : L, NT0379Poisson.innerSmooth x δ (sq (castVec n)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    rfl
  rw [heq] at hp
  exact congrArg Complex.re hp.symm

theorem outer_poisson_real {x δ : ℝ} (hδ : 0 < δ)
    (hx : 1 ≤ x) :
    (∑' n : L, NT0379Poisson.outerSmooth x δ (sq (castVec n))) =
      (∑' k : L, outerFullModes x δ hδ.le k).re := by
  have hp := outer_poisson hδ hx
  have heq : (∑' n : L, outerSpatial x δ hδ.le (castVec n)) =
      ((∑' n : L, NT0379Poisson.outerSmooth x δ (sq (castVec n)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    rfl
  rw [heq] at hp
  exact congrArg Complex.re hp.symm

theorem sqrt_cube_decrement_bound {x δ : ℝ}
    (hx : 1 + 2 * δ ≤ x) (hδ : 0 ≤ δ) (h4 : 4 * δ ≤ x) :
    Real.sqrt x ^ 3 - Real.sqrt (x - 2 * δ) ^ 3 ≤
      6 * δ * Real.sqrt x := by
  have h := sqrt_cube_increment_bound
    (x := x - 2 * δ) (δ := δ) (by linarith) hδ (by linarith)
  have hs : Real.sqrt (x - 2 * δ) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (by linarith)
  have hd : 0 ≤ 6 * δ := by positivity
  rw [show x - 2 * δ + 2 * δ = x by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left hs hd)

theorem discrepancy_at_scale {t : ℝ} (ht : 2 ≤ t) :
    |NT0379Reduction.Vsphere (t ^ 4) -
      (4 / 3) * Real.pi * (t ^ 4) ^ (3 / 2 : ℝ)| ≤
      4100 * t ^ 3 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hx, hsqrt, _, htw⟩ := parameter_bounds ht
  have hsand := lattice_sandwich ht0 (by positivity : 0 ≤ t ^ 4)
  have himode := (mode_bounds_at_scale ht).1
  have homode := (mode_bounds_at_scale ht).2
  have hierr := inner_modes_error ht0 hx
  have ht4one : 1 ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
  have hoerr := outer_modes_error ht0 ht4one
  have hip := inner_poisson_real ht0 hx
  have hop := outer_poisson_real ht0 ht4one
  have hiz := NT0379ZeroBounds.zero_lower ht0 htw
  have hoz := NT0379ZeroBounds.zero_upper ht0 (by positivity : 0 ≤ t ^ 4)
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpile : Real.pi ≤ 4 := Real.pi_le_four
  have hsqrtm : Real.sqrt (t ^ 4 - 2 * t) ≤ Real.sqrt (t ^ 4) :=
    Real.sqrt_le_sqrt (by linarith)
  have h4 : 4 * t ≤ t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 4)]
  have hvolin := sqrt_cube_decrement_bound hx ht0.le h4
  have hvolout := sqrt_cube_increment_bound ht4one
    ht0.le htw
  have hpow : (t ^ 4) ^ (3 / 2 : ℝ) = t ^ 6 := by
    rw [Real.rpow_div_two_eq_sqrt 3 (by positivity : 0 ≤ t ^ 4), hsqrt]
    norm_num
    ring
  have hmain : (4 / 3) * Real.pi * (t ^ 4) ^ (3 / 2 : ℝ) =
      (4 / 3) * Real.pi * Real.sqrt (t ^ 4) ^ 3 := by
    rw [hpow, hsqrt]
    ring
  have hlower :
      (4 / 3) * Real.pi * (t ^ 4) ^ (3 / 2 : ℝ) -
        NT0379Reduction.Vsphere (t ^ 4) ≤ 4100 * t ^ 3 := by
    rw [hmain]
    have hs1 := hsand.1
    rw [hip] at hs1
    have habslo : -(∑' k : L, ‖innerModes (t ^ 4) t (latticeEquiv k)‖) ≤
        (∑' k : L, innerFullModes (t ^ 4) t ht0.le k).re -
          ∫ v : V, NT0379Poisson.innerSmooth (t ^ 4) t (sq v) :=
      (neg_le_of_abs_le hierr)
    have hvolume :
        (4 / 3) * Real.pi *
          (Real.sqrt (t ^ 4) ^ 3 - Real.sqrt (t ^ 4 - 2 * t) ^ 3) ≤
          32 * t ^ 3 := by
      calc
        _ ≤ (4 / 3) * Real.pi * (6 * t * Real.sqrt (t ^ 4)) := by
          gcongr
        _ = 8 * Real.pi * t ^ 3 := by rw [hsqrt]; ring
        _ ≤ 32 * t ^ 3 := by
          have ht3 : 0 ≤ t ^ 3 := by positivity
          nlinarith
    nlinarith [hiz, himode]
  have hupper :
      NT0379Reduction.Vsphere (t ^ 4) -
        (4 / 3) * Real.pi * (t ^ 4) ^ (3 / 2 : ℝ) ≤ 4100 * t ^ 3 := by
    rw [hmain]
    have hs1 := hsand.2
    rw [hop] at hs1
    have habsup :
        (∑' k : L, outerFullModes (t ^ 4) t ht0.le k).re -
          ∫ v : V, NT0379Poisson.outerSmooth (t ^ 4) t (sq v) ≤
        (∑' k : L, ‖outerModes (t ^ 4) t (latticeEquiv k)‖) :=
      (le_trans (le_abs_self _) hoerr)
    have hvolume :
        (4 / 3) * Real.pi *
          (Real.sqrt (t ^ 4 + 2 * t) ^ 3 - Real.sqrt (t ^ 4) ^ 3) ≤
          32 * t ^ 3 := by
      calc
        _ ≤ (4 / 3) * Real.pi * (6 * t * Real.sqrt (t ^ 4)) := by
          gcongr
        _ = 8 * Real.pi * t ^ 3 := by rw [hsqrt]; ring
        _ ≤ 32 * t ^ 3 := by
          have ht3 : 0 ≤ t ^ 3 := by positivity
          nlinarith
    nlinarith [hoz, homode]
  rw [abs_le]
  constructor <;> linarith

theorem discrepancy_power {x : ℝ} (hx : 16 ≤ x) :
    |NT0379Reduction.Vsphere x -
      (4 / 3) * Real.pi * x ^ (3 / 2 : ℝ)| ≤
      4100 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  let t := x ^ (1 / 4 : ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
  have ht : 2 ≤ t := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0 ≤ (16 : ℝ)) hx0
      (by norm_num : 0 < (1 / 4 : ℝ))).2 at hx
    norm_num at hx ⊢
    simpa [t] using hx
  have ht4 : t ^ 4 = x := by
    dsimp [t]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hx0]
    norm_num
  have ht3 : t ^ 3 = x ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  simpa [ht4, ht3] using discrepancy_at_scale ht

theorem discrepancy_bigO :
    (fun x : ℝ => NT0379Reduction.Vsphere x -
      (4 / 3) * Real.pi * x ^ ((3 : ℝ) / 2))
      =O[Filter.atTop]
        (fun x : ℝ => x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) := by
  apply Asymptotics.IsBigO.of_bound 4100
  filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
    Filter.eventually_ge_atTop (Real.exp 1)] with x hx hexp
  have hx0 : 0 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log.monotoneOn
      (by exact Real.exp_pos 1)
      (by have := Real.exp_pos 1; exact lt_of_lt_of_le this hexp) hexp
  have hlog2 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  have hrpow : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg hrpow (sq_nonneg _))]
  exact (discrepancy_power hx).trans (by nlinarith)

end
end NT0379Combine

namespace PanPan_P438_Ex9

namespace PanPan.FoundationsAnalyticNT

open Complex Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

/-- Lattice points in a ball `V(x) = #{(u,v,w) ∈ ℤ³ : u²+v²+w² ≤ x}`, `x > 2`. -/
noncomputable def Vsphere (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ x} : ℝ)

namespace P438_Ex9

/-- (P438, 习题9).  *For `x > 2` let `V(x)` be the number of lattice points
`(u,v,w) ∈ ℤ³` with `u²+v²+w² ≤ x`.  Then `V(x) = (4/3)π x^{3/2} + O(x^{3/4} log² x)`.* -/
theorem statement :
    (fun x : ℝ => Vsphere x - (4 / 3) * Real.pi * x ^ ((3 : ℝ) / 2))
      =O[atTop] (fun x : ℝ => x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) := by
  simpa only [Vsphere, NT0379Reduction.Vsphere] using NT0379Combine.discrepancy_bigO

end P438_Ex9

end PanPan.FoundationsAnalyticNT

end PanPan_P438_Ex9
