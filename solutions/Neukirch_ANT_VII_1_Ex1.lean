import Mathlib

namespace Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

noncomputable def mellinTransform (f : ℝ → ℂ) (Linf : ℂ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), (f y - Linf) * (y : ℂ) ^ s / (y : ℂ)

theorem exercise_1_1
    {f : ℝ → ℂ} {Linf : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    mellinTransform f Linf (s / b) =
      (b : ℂ) * (a : ℂ) ^ (s / b) *
        mellinTransform (fun y => f (a * y ^ b)) Linf s := by
  let h : ℝ → ℂ := fun x => f x - Linf
  have hM (F : ℝ → ℂ) (L : ℂ) (q : ℂ) :
      mellinTransform F L q = mellin (fun x => F x - L) q := by
    unfold mellinTransform mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    change (F x - L) * (x : ℂ) ^ q / (x : ℂ) =
      (x : ℂ) ^ (q - 1) • (F x - L)
    rw [smul_eq_mul]
    have hcpow : (x : ℂ) ^ (q - 1) = (x : ℂ) ^ q / (x : ℂ) := by
      simpa only [Complex.cpow_one] using Complex.cpow_sub q (1 : ℂ) hx0
    calc
      (F x - L) * (x : ℂ) ^ q / (x : ℂ) =
          ((x : ℂ) ^ q / (x : ℂ)) * (F x - L) := by
        field_simp [hx0]
      _ = (x : ℂ) ^ (q - 1) * (F x - L) := by rw [← hcpow]
  have hcomp (q : ℂ) :
      mellin (fun y => f (a * y ^ b) - Linf) q =
        (b : ℂ)⁻¹ * (a : ℂ) ^ (-(q / b)) * mellin h (q / b) := by
    rw [show (fun y => f (a * y ^ b) - Linf) = fun y => h (a * y ^ b) by
      funext y; rfl]
    rw [mellin_comp_rpow (fun t => h (a * t)) q b]
    rw [mellin_comp_mul_left (f := h) (s := q / b) ha]
    simp only [abs_of_pos hb]
    change b⁻¹ • ((a : ℂ) ^ (-(q / b)) • mellin h (q / b)) = _
    have hreal (z : ℂ) : b⁻¹ • z = ((b⁻¹ : ℝ) : ℂ) * z := Complex.real_smul
    rw [hreal, ofReal_inv, smul_eq_mul]
    ring
  rw [hM f Linf (s / b), hM (fun y => f (a * y ^ b)) Linf s]
  rw [hcomp s]
  have hpow : (a : ℂ) ^ (-(s / b)) = ((a : ℂ) ^ (s / b))⁻¹ := by
    rw [Complex.cpow_neg]
  rw [hpow]
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have haPow : (a : ℂ) ^ (s / b) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, ofReal_eq_zero, ha.ne']
  simp only [h]
  field_simp [haPow]

end Neukirch.Chapter7.Section1
