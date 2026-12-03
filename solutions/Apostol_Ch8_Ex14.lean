/- @problem
id:          NT-0069
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex14
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch8_Ex14.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/78
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped Real ZMod
open ZMod ComplexConjugate

/-! ### Exercise 8.14 -/
namespace Apostol_Ch8_Ex14

open DirichletCharacter

-- Gauss and Fourier lemmas adapted from AlgNTex_10_5_3 work by the LeanNTBench proof team.
section Gauss
open Complex
private theorem char_inv_conj {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    χ⁻¹ a = conj (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
    exact Complex.inv_eq_conj (χ.unit_norm_eq_one ha.unit)
  · simp [MulChar.map_nonunit _ ha]
private theorem std_conj {m : ℕ} [NeZero m] (a : ZMod m) :
    conj (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
open ComplexConjugate
private theorem gauss_inv_conj {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * conj (gaussSum χ ZMod.stdAddChar) := by
  rw [gaussSum, gaussSum, map_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.neg (ZMod m))
  intro a
  simp only [Equiv.neg_apply, map_mul, char_inv_conj, std_conj, neg_neg]
  rw [show (-a : ZMod m) = (-1) * a by ring, map_mul]
  have h : χ (-1) * conj (χ (-1)) = 1 := by
    have hn : ‖χ (-1)‖ = 1 := by simpa using χ.unit_norm_eq_one (-1 : (ZMod m)ˣ)
    rw [← Complex.inv_eq_conj hn]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  rw [map_mul]
  calc
    conj (χ a) * ZMod.stdAddChar a = 1 * (conj (χ a) * ZMod.stdAddChar a) := by ring
    _ = (χ (-1) * conj (χ (-1))) * (conj (χ a) * ZMod.stdAddChar a) := by rw [h]
    _ = _ := by ring

open ComplexConjugate
private theorem gauss_product {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hp : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = (m : ℂ) * χ (-1) := by
  have hd := congrFun (ZMod.dft_dft (χ : ZMod m → ℂ)) (1 : ZMod m)
  have he : ZMod.dft (χ : ZMod m → ℂ) = fun k => χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
    funext k
    exact hp.fourierTransform_eq_inv_mul_gaussSum k
  rw [he] at hd
  rw [ZMod.dft_mul_const] at hd
  have hn : ZMod.dft (fun k => χ⁻¹ (-k)) (1 : ZMod m) = gaussSum χ⁻¹ ZMod.stdAddChar := by
    rw [show ZMod.dft (fun k => χ⁻¹ (-k)) 1 = ZMod.dft (⇑(χ⁻¹)) (-1) from congrFun (ZMod.dft_comp_neg (⇑(χ⁻¹))) 1]
    rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
    simp
  change ZMod.dft (fun k => χ⁻¹ (-k)) 1 * gaussSum χ ZMod.stdAddChar = (m : ℂ) • χ (-1) at hd
  rw [hn, smul_eq_mul] at hd
  simpa [mul_comm] using hd
open ComplexConjugate
private theorem primitive_gauss_norm {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hp : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt m := by
  have h := gauss_product χ hp
  rw [gauss_inv_conj] at h
  have hn : χ (-1) ≠ 0 := by
    have he : ‖χ (-1)‖ = 1 := by simpa using χ.unit_norm_eq_one (-1 : (ZMod m)ˣ)
    exact norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hh : gaussSum χ ZMod.stdAddChar * conj (gaussSum χ ZMod.stdAddChar) = (m : ℂ) := by
    apply mul_right_cancel₀ hn
    calc
      _ = gaussSum χ ZMod.stdAddChar * (χ (-1) * conj (gaussSum χ ZMod.stdAddChar)) := by ring
      _ = _ := h
  have hs : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (m : ℝ) := by
    have hh' := congrArg norm hh
    simpa only [norm_mul, Complex.norm_conj, Complex.norm_natCast, pow_two] using hh'
  exact (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg _)).mpr hs.symm |>.symm
private theorem primitive_sum_fourier {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hp : χ.IsPrimitive) (N : ℕ) :
    (∑ n ∈ Finset.range N, χ n) = (m : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
      ∑ k : ZMod m, χ⁻¹ (-k) * ∑ n ∈ Finset.range N, ZMod.stdAddChar (k * (n : ZMod m)) := by
  have hi (a : ZMod m) : χ a = (m : ℂ)⁻¹ * ∑ k : ZMod m,
      ZMod.stdAddChar (k * a) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) := by
    have h := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod m → ℂ)) a
    rw [ZMod.invDFT_apply] at h
    simpa only [smul_eq_mul, hp.fourierTransform_eq_inv_mul_gaussSum] using h.symm
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro n hn
  ring

end Gauss

open Real intervalIntegral

private theorem sine_parabola_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    x * (π - x) / π ≤ sin x := by
  have hi : (∫ t in (0 : ℝ)..x, (1 - 2 / π * t)) ≤ ∫ t in (0 : ℝ)..x, cos t := by
    apply intervalIntegral.integral_mono_on hx0
    · exact ((continuous_const.sub ((continuous_const.div_const _).mul continuous_id))).intervalIntegrable _ _
    · exact continuous_cos.intervalIntegrable _ _
    · intro t ht
      exact one_sub_mul_le_cos ht.1 (ht.2.trans hx)
  rw [integral_cos, sin_zero] at hi
  have hint : (∫ t in (0 : ℝ)..x, (1 - 2 / π * t)) = x - x ^ 2 / π := by
    rw [integral_sub, integral_one, integral_const_mul, integral_id]
    · ring
    · exact intervalIntegral.intervalIntegrable_const
    · exact continuous_id.intervalIntegrable _ _ |>.const_mul _
  rw [hint] at hi
  calc
    x * (π - x) / π = x - x ^ 2 / π := by field_simp
    _ ≤ sin x := by simpa using hi

private theorem sine_parabola {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π) :
    x * (π - x) / π ≤ sin x := by
  by_cases h : x ≤ π / 2
  · exact sine_parabola_half hx0 h
  · have hy := sine_parabola_half (x := π - x) (by linarith) (by linarith)
    rw [sin_pi_sub] at hy
    convert hy using 1
    ring

private theorem cosecant_le_recip {x : ℝ} (hx0 : 0 < x) (hx : x < π) :
    1 / sin x ≤ 1 / x + 1 / (π - x) := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 hx
  have hpx : 0 < π - x := sub_pos.mpr hx
  have hp : 0 < x * (π - x) / π := by positivity
  have hb := sine_parabola hx0.le hx.le
  have hr : 1 / sin x ≤ 1 / (x * (π - x) / π) := one_div_le_one_div_of_le hp hb
  calc
    1 / sin x ≤ 1 / (x * (π - x) / π) := hr
    _ = 1 / x + 1 / (π - x) := by
      field_simp
      ring


private theorem sum_recip_reflect (k : ℕ) (hk : 1 < k) :
    (∑ j ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (k - j)) =
      ∑ j ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / j := by
  apply Finset.sum_bij (fun j _ => k - j)
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj j₂ hj₂ heq
    simp only [Finset.mem_Icc] at hj hj₂
    omega
  · intro j hj
    refine ⟨k - j, ?_, ?_⟩
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hj
      omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have h : k - (k - j) = j := by omega
    simp [Nat.cast_sub (by omega : j ≤ k)]

private theorem cosecant_sum_le (k : ℕ) (hk : 1 < k) :
    (∑ j ∈ Finset.Icc 1 (k - 1), 1 / sin (π * j / k)) ≤
      2 * k / π * (1 + log k) := by
  let S := Finset.Icc 1 (k - 1)
  have hpoint (j : ℕ) (hj : j ∈ S) :
      1 / sin (π * j / k) ≤ (k / π) * (1 / j + 1 / (k - j)) := by
    have hj' : 1 ≤ j ∧ j ≤ k - 1 := Finset.mem_Icc.mp hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj'.1
    have hjk : j < k := by omega
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hxpos : 0 < π * j / k := by positivity
    have hxlt : π * j / k < π := by
      apply (div_lt_iff₀ hkpos).mpr
      have := (show (j : ℝ) < k by exact_mod_cast hjk)
      nlinarith [pi_pos]
    have h := cosecant_le_recip hxpos hxlt
    calc
      1 / sin (π * j / k) ≤ 1 / (π * j / k) + 1 / (π - π * j / k) := h
      _ = (k / π) * (1 / j + 1 / (k - j)) := by
        have hjne : (j : ℝ) ≠ 0 := ne_of_gt hjpos
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        have hdiff : (k : ℝ) - j ≠ 0 := by
          have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
          linarith
        field_simp
  have hsum :
      (∑ j ∈ S, 1 / sin (π * j / k)) ≤
        (k / π) * ((∑ j ∈ S, (1 : ℝ) / j) + (∑ j ∈ S, (1 : ℝ) / (k - j))) := by
    calc
      _ ≤ ∑ j ∈ S, (k / π) * (1 / j + 1 / (k - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpoint j hj
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [show (∑ j ∈ S, (1 : ℝ) / (k - j)) = ∑ j ∈ S, (1 : ℝ) / j from
    sum_recip_reflect k hk] at hsum
  have hharm : (∑ j ∈ S, (1 : ℝ) / j) = (harmonic (k - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [S]
  rw [hharm] at hsum
  have hlog : (harmonic (k - 1) : ℝ) ≤ 1 + log k := by
    have h := harmonic_le_one_add_log (k - 1)
    have hle : (k - 1 : ℕ) ≤ k := by omega
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    have hle' : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hle
    linarith [log_le_log hpos hle']
  calc
    _ ≤ (k / π) * ((harmonic (k - 1) : ℝ) + harmonic (k - 1)) := hsum
    _ = (2 * k / π) * (harmonic (k - 1) : ℝ) := by ring
    _ ≤ 2 * k / π * (1 + log k) := mul_le_mul_of_nonneg_left hlog (by positivity)

private theorem cosecant_sum_lt (k : ℕ) (hk : 1 < k) :
    (∑ j ∈ Finset.Icc 1 (k - 1), 1 / sin (π * j / k)) <
      (k : ℝ) + (2 / π) * k * log k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  calc
    _ ≤ 2 * k / π * (1 + log k) := cosecant_sum_le k hk
    _ < (k : ℝ) + (2 / π) * k * log k := by
      have hp : (2 : ℝ) < π := by linarith [pi_gt_three]
      have hpi : 0 < π := pi_pos
      have hcoef : 2 * k / π < (k : ℝ) := by
        apply (div_lt_iff₀ hpi).mpr
        nlinarith
      calc
        2 * k / π * (1 + log k) = 2 * k / π + (2 / π) * k * log k := by ring
        _ < (k : ℝ) + (2 / π) * k * log k := by
          simpa only [add_comm] using add_lt_add_right hcoef ((2 / π) * k * log k)


private theorem geom_sum_norm_le (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  have hden : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc
      ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  apply (le_div_iff₀ hden).mpr
  calc
    ‖∑ n ∈ Finset.range N, z ^ n‖ * ‖z - 1‖ =
        ‖(∑ n ∈ Finset.range N, z ^ n) * (z - 1)‖ := (norm_mul _ _).symm
    _ = ‖z ^ N - 1‖ := by rw [geom_sum_mul]
    _ ≤ 2 := hnum


private theorem std_kernel_pow (k : ℕ) [NeZero k] (a : ZMod k) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod k)) = (ZMod.stdAddChar a) ^ n := by
  rw [show a * (n : ZMod k) = n • a by simp [nsmul_eq_mul, mul_comm]]
  rw [AddChar.map_nsmul_eq_pow]

private theorem std_kernel_norm (k : ℕ) [NeZero k] (a : ZMod k) :
    ‖ZMod.stdAddChar a - 1‖ = 2 * sin (π * a.val / k) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hx : (2 * (π : ℝ) * a.val / k : ℝ) / 2 = π * a.val / k := by ring
  have hexp : (↑(Complex.exp (2 * π * Complex.I * a.val / k)) : ℂ) =
      Complex.exp (Complex.I * (2 * (π : ℝ) * a.val / k)) := by
    congr 1
    ring
  rw [hexp]
  have hn := Complex.norm_exp_I_mul_ofReal_sub_one (2 * π * a.val / k)
  have hc : Complex.I * (2 * (π : ℂ) * (a.val : ℂ) / k) =
      Complex.I * ((2 * π * (a.val : ℝ) / k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, hn, hx]
  have hangle0 : 0 ≤ π * a.val / k := by positivity
  have hanglepi : π * a.val / k ≤ π := by
    have hav : a.val < k := ZMod.val_lt a
    have hk : (0 : ℝ) < k := by exact_mod_cast (NeZero.pos k)
    apply (div_le_iff₀ hk).mpr
    have hav' : (a.val : ℝ) ≤ k := by exact_mod_cast hav.le
    nlinarith [pi_pos]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hangle0 hanglepi))]

private theorem std_kernel_geom_bound (k : ℕ) [NeZero k] (a : ZMod k) (ha : a ≠ 0)
    (N : ℕ) :
    ‖∑ n ∈ Finset.range N, ZMod.stdAddChar (a * (n : ZMod k))‖ ≤
      1 / sin (π * a.val / k) := by
  simp_rw [std_kernel_pow]
  have hz : ‖ZMod.stdAddChar a‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hz1 : ZMod.stdAddChar a ≠ 1 := by
    intro h
    have hzero : ZMod.stdAddChar a = ZMod.stdAddChar (0 : ZMod k) := by simpa using h
    exact ha (ZMod.injective_stdAddChar hzero)
  have hb := geom_sum_norm_le (ZMod.stdAddChar a) hz hz1 N
  rw [std_kernel_norm] at hb
  have ha0 : 0 < a.val := Nat.pos_of_ne_zero (by
    intro hv
    exact ha ((ZMod.val_eq_zero a).mp hv))
  have hav : a.val < k := ZMod.val_lt a
  have hk : (0 : ℝ) < k := by exact_mod_cast (NeZero.pos k)
  have hx0 : 0 < π * a.val / k := by positivity
  have hxpi : π * a.val / k < π := by
    apply (div_lt_iff₀ hk).mpr
    have hav' : (a.val : ℝ) < k := by exact_mod_cast hav
    nlinarith [pi_pos]
  have hs : 0 < sin (π * a.val / k) := sin_pos_of_pos_of_lt_pi hx0 hxpi
  convert hb using 1
  field_simp


private theorem cosecant_zmod_sum_lt (k : ℕ) (hk : 1 < k) :
    letI : NeZero k := ⟨by omega⟩
    (∑ a : ZMod k, if a = 0 then (0 : ℝ) else 1 / sin (π * a.val / k)) <
      (k : ℝ) + (2 / π) * k * log k := by
  letI : NeZero k := ⟨by omega⟩
  have hsum :
      (∑ a : ZMod k, if a = 0 then (0 : ℝ) else 1 / sin (π * a.val / k)) =
        ∑ j ∈ Finset.Icc 1 (k - 1), 1 / sin (π * j / k) := by
    have hflip (a : ZMod k) :
        (if a = 0 then (0 : ℝ) else 1 / sin (π * a.val / k)) =
          if a ≠ 0 then 1 / sin (π * a.val / k) else 0 := by
      by_cases h : a = 0 <;> simp [h]
    simp_rw [hflip]
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a ha
      have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_Icc]
      constructor
      · exact Nat.pos_of_ne_zero (by intro hv; exact ha' ((ZMod.val_eq_zero a).mp hv))
      · have := ZMod.val_lt a
        omega
    · intro a₁ ha₁ a₂ ha₂ heq
      exact (ZMod.val_injective k) heq
    · intro j hj
      have hj' : 1 ≤ j ∧ j ≤ k - 1 := Finset.mem_Icc.mp hj
      have hjk : j < k := by omega
      refine ⟨(j : ZMod k), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hz
        have hd : k ∣ j := (ZMod.natCast_eq_zero_iff j k).mp hz
        exact (Nat.not_dvd_of_pos_of_lt hj'.1 hjk) hd
      · simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt hjk
    · intro a ha
      rfl
  rw [hsum]
  exact cosecant_sum_lt k hk

/-- Exercise 8.14. An improvement of Pólya's inequality: for a primitive character
`χ` mod `k > 1` and every `N`, `|∑_{n ≤ N} χ(n)| < √k + (2/π) √k · log k`.

In LaTeX: for a primitive `\chi \bmod k`,
`\left|\sum_{n\le N}\chi(n)\right| < \sqrt{k} + \dfrac{2}{\pi}\sqrt{k}\,\log k`.

(Apostol Ch.8, Ex. 14) -/
theorem statement (k : ℕ) (hk : 1 < k) (χ : DirichletCharacter ℂ k)
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod k)‖
      < Real.sqrt k + (2 / π) * Real.sqrt k * Real.log k := by
  letI : NeZero k := ⟨by omega⟩
  have hfour := primitive_sum_fourier χ hχ (N + 1)
  have hzero : χ (0 : ZMod k) = 0 := χ.map_zero' (by omega)
  have hicc : (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod k)) =
      ∑ n ∈ Finset.range (N + 1), χ (n : ZMod k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
    simp [hzero, Finset.Ico_add_one_right_eq_Icc]
  rw [hicc, hfour]
  let F : ZMod k → ℂ := fun a =>
    χ⁻¹ (-a) * ∑ n ∈ Finset.range (N + 1), ZMod.stdAddChar (a * (n : ZMod k))
  have hF (a : ZMod k) :
      ‖F a‖ ≤ if a = 0 then (0 : ℝ) else 1 / Real.sin (π * a.val / k) := by
    by_cases ha : a = 0
    · subst a
      have hi : χ⁻¹ (0 : ZMod k) = 0 := (χ⁻¹).map_zero' (by omega)
      simp [F, hi]
    · simp only [ha, ↓reduceIte]
      calc
        ‖F a‖ = ‖χ⁻¹ (-a)‖ *
            ‖∑ n ∈ Finset.range (N + 1), ZMod.stdAddChar (a * (n : ZMod k))‖ := norm_mul _ _
        _ ≤ 1 * ‖∑ n ∈ Finset.range (N + 1), ZMod.stdAddChar (a * (n : ZMod k))‖ :=
          mul_le_mul_of_nonneg_right ((χ⁻¹).norm_le_one (-a)) (norm_nonneg _)
        _ ≤ 1 / Real.sin (π * a.val / k) := by
          simpa using std_kernel_geom_bound k a ha (N + 1)
  have hsum : ‖∑ a : ZMod k, F a‖ < (k : ℝ) + (2 / π) * k * Real.log k := by
    calc
      ‖∑ a : ZMod k, F a‖ ≤ ∑ a : ZMod k, ‖F a‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod k, if a = 0 then (0 : ℝ) else 1 / Real.sin (π * a.val / k) :=
        Finset.sum_le_sum (fun a _ => hF a)
      _ < _ := cosecant_zmod_sum_lt k hk
  change ‖(k : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar * ∑ a : ZMod k, F a‖ < _
  have hkreal : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hgauss := primitive_gauss_norm χ hχ
  have hknorm : ‖((k : ℂ)⁻¹)‖ = 1 / (k : ℝ) := by
    simp
  rw [norm_mul, norm_mul, hknorm, hgauss]
  have hsqrt : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hkreal.le
  have hpos : 0 < Real.sqrt k / (k : ℝ) := by positivity
  have hlt := mul_lt_mul_of_pos_left hsum hpos
  have heq : (1 / (k : ℝ)) * Real.sqrt k * ‖∑ a : ZMod k, F a‖ =
      Real.sqrt k / k * ‖∑ a : ZMod k, F a‖ := by ring
  rw [heq]
  calc
    Real.sqrt k / k * ‖∑ a : ZMod k, F a‖ <
        Real.sqrt k / k * ((k : ℝ) + (2 / π) * k * Real.log k) := hlt
    _ = Real.sqrt k + (2 / π) * Real.sqrt k * Real.log k := by
      field_simp


#print axioms statement

end Apostol_Ch8_Ex14
