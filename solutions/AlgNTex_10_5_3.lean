/- @problem
id:          NT-9002
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 10.5.3
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_10_5_3.lean
status:      accepted
targets:     algNTex_10_5_3
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/92 https://github.com/ahhwuhu/LeanANT/pull/163
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/

import Mathlib



/- Reused proof work from .workspace/tmp/NT9002Partial.lean. -/
namespace AlgNTex_10_5_3

private theorem sum_range_character_zero (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∑ n ∈ Finset.range m, χ n = 0 := by
  have hr : (∑ i : Fin m, χ (i : ℕ)) = ∑ n ∈ Finset.range m, χ n := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [← hr]
  calc
    (∑ i : Fin m, χ (i : ℕ)) = ∑ a : ZMod m, χ a := by
      apply Fintype.sum_equiv (ZMod.finEquiv m)
      intro i
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m =>
          apply congrArg χ
          apply ZMod.val_injective (m + 1)
          change (↑i.val : ZMod (m + 1)).val = i.val
          exact ZMod.val_natCast_of_lt i.isLt
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
private theorem sum_range_add_period (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + m), χ n = ∑ n ∈ Finset.range N, χ n := by
  rw [Finset.sum_range_add]
  have hs : ∑ i ∈ Finset.range m, χ (N + i) = 0 := by
    have hr : (∑ i : Fin m, χ ((N + (i : ℕ)) : ZMod m)) = ∑ n ∈ Finset.range m, χ (N + n) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (Finset.mem_range.mp hi)]
    rw [← hr]
    calc
      _ = ∑ a : ZMod m, χ ((N : ZMod m) + a) := by
        apply Fintype.sum_equiv (ZMod.finEquiv m)
        intro i
        cases m with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m =>
          have he : ((i : ℕ) : ZMod (m + 1)) = ZMod.finEquiv (m + 1) i := by
            apply ZMod.val_injective (m + 1)
            change (↑i.val : ZMod (m + 1)).val = i.val
            exact ZMod.val_natCast_of_lt i.isLt
          rw [he]
          congr 2
      _ = ∑ a : ZMod m, χ a := by
        exact Fintype.sum_equiv (Equiv.addLeft (N : ZMod m)) _ _ (fun _ => rfl)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  simpa [hs]
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem sum_range_mod (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, χ n = ∑ n ∈ Finset.range (N % m), χ n := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hm : N < m
    · rw [Nat.mod_eq_of_lt hm]
    · have hmN : m ≤ N := Nat.le_of_not_gt hm
      have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hsub : N - m < N := Nat.sub_lt (by omega) hpos
      have he : N - m + m = N := Nat.sub_add_cancel hmN
      rw [← he, sum_range_add_period m χ hχ, ih _ hsub]
      congr 1
      rw [Nat.add_mod_right]
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem sum_Icc_nat (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (N : ℕ) :
    (∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), χ n) = ∑ n ∈ Finset.range (N + 1), χ n := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [Finset.mem_Icc]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hn))⟩
  · intro a ha b hb hab
    exact Int.ofNat_inj.mp hab
  · intro n hn
    have hn0 := (Finset.mem_Icc.mp hn).1
    refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
    apply Finset.mem_range.mpr
    have h := (Finset.mem_Icc.mp hn).2
    omega
  · intro n hn
    simp
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem reduce_integer_sum (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 0 ≤ Int.floor x) :
    (∑ n ∈ Finset.Icc 0 (Int.floor x), χ n) =
      ∑ n ∈ Finset.range (((Int.floor x).toNat + 1) % m), χ n := by
  conv_lhs => rw [← Int.toNat_of_nonneg hx]
  rw [sum_Icc_nat, sum_range_mod m χ hχ]
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem norm_sum_range_le (m : ℕ) (χ : DirichletCharacter ℂ m) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => χ.norm_le_one _)
    _ = N := by simp
 theorem norm_sum_range_le_complement (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (N : ℕ) (hN : N ≤ m) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ m - (N : ℝ) := by
  have hs := sum_range_character_zero m χ hχ
  conv at hs => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le hN]
  rw [Finset.sum_range_add] at hs
  have he : (∑ n ∈ Finset.range N, χ n) = -∑ i ∈ Finset.range (m - N), χ (N + i) :=
    eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add] using hs)
  rw [he, norm_neg]
  calc
    _ ≤ ∑ i ∈ Finset.range (m - N), ‖χ (N + i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m - N), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => χ.norm_le_one _)
    _ = m - (N : ℝ) := by simp [Nat.cast_sub hN]
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem norm_sum_le_half_period (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ (m : ℝ) / 2 := by
  rw [sum_range_mod m χ hχ N]
  have ha := norm_sum_range_le m χ (N % m)
  have hb := norm_sum_range_le_complement m χ hχ (N % m)
    (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))))
  linarith
end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002Small.lean. -/
open Real

private lemma log_lower (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (k : ℝ) * (0.6931471803 : ℝ) + 2 * r / (r + 2) ≤
      Real.log ((2 : ℝ) ^ k * (1 + r)) := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hr := Real.le_log_one_add_of_nonneg hr
  nlinarith

private lemma small_arithmetic (m : ℕ) (hm : 1 ≤ m) (hm12 : m ≤ 12) :
    Real.sqrt m ≤ 1 + Real.log m := by
  interval_cases m <;> norm_num at *
  case «2» =>
    have hlog := log_lower 1 0 (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
      Real.sqrt_nonneg (2 : ℝ)]
  case «3» =>
    have hlog := log_lower 1 (1 / 2) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num),
      Real.sqrt_nonneg (3 : ℝ)]
  case «4» =>
    have hlog := log_lower 2 (0) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (4 : ℝ) by norm_num),
      Real.sqrt_nonneg (4 : ℝ)]
  case «5» =>
    have hlog := log_lower 2 (1 / 4) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num),
      Real.sqrt_nonneg (5 : ℝ)]
  case «6» =>
    have hlog := log_lower 2 (1 / 2) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (6 : ℝ) by norm_num),
      Real.sqrt_nonneg (6 : ℝ)]
  case «7» =>
    have hlog := log_lower 2 (3 / 4) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (7 : ℝ) by norm_num),
      Real.sqrt_nonneg (7 : ℝ)]
  case «8» =>
    have hlog := log_lower 3 (0) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (8 : ℝ) by norm_num),
      Real.sqrt_nonneg (8 : ℝ)]
  case «9» =>
    have hlog := log_lower 3 (1 / 8) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (9 : ℝ) by norm_num),
      Real.sqrt_nonneg (9 : ℝ)]
  case «10» =>
    have hlog := log_lower 3 (1 / 4) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (10 : ℝ) by norm_num),
      Real.sqrt_nonneg (10 : ℝ)]
  case «11» =>
    have hlog := log_lower 3 (3 / 8) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (11 : ℝ) by norm_num),
      Real.sqrt_nonneg (11 : ℝ)]
  case «12» =>
    have hlog := log_lower 3 (1 / 2) (by norm_num)
    norm_num at hlog
    nlinarith [Real.sq_sqrt (show 0 ≤ (12 : ℝ) by norm_num),
      Real.sqrt_nonneg (12 : ℝ)]

namespace AlgNTex_10_5_3

theorem sharp_prefix_of_small_modulus (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ)
    (hm : m ≤ 12) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  have hmpos : 1 ≤ m := NeZero.pos m
  have hsqrt : Real.sqrt m ≤ 1 + Real.log m := small_arithmetic m hmpos hm
  have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    _ ≤ (m : ℝ) / 2 := norm_sum_le_half_period m χ hχ N
    _ = Real.sqrt m * Real.sqrt m / 2 := by rw [hsq]
    _ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by gcongr

theorem target_of_small_modulus (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ) (hm : m ≤ 12) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      (Real.sqrt m) * (1 + Real.log m) / 2 := by
  have hmpos : 1 ≤ m := (NeZero.pos m)
  have hsqrt : Real.sqrt m ≤ 1 + Real.log m := small_arithmetic m hmpos hm
  have hsqrt0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  by_cases hx : 0 ≤ Int.floor x
  · rw [reduce_integer_sum m χ hχ x hx]
    calc
      ‖∑ n ∈ Finset.range (((Int.floor x).toNat + 1) % m), χ n‖ ≤
          (m : ℝ) / 2 := norm_sum_le_half_period m χ hχ _
      _ = Real.sqrt m * Real.sqrt m / 2 := by rw [hsq]
      _ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by
        gcongr
  · have he : Finset.Icc (0 : ℤ) (Int.floor x) = ∅ := by
      exact Finset.Icc_eq_empty (by omega)
    rw [he]
    simp only [Finset.sum_empty, norm_zero]
    positivity

end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/GaussNorm.lean. -/
open scoped ZMod
open Complex ZMod ComplexConjugate
namespace AlgNTex_10_5_3
private theorem char_inv_conj {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    χ⁻¹ a = conj (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
    exact Complex.inv_eq_conj (χ.unit_norm_eq_one ha.unit)
  · simp [MulChar.map_nonunit _ ha]
private theorem std_conj {m : ℕ} [NeZero m] (a : ZMod m) :
    conj (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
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
end AlgNTex_10_5_3

namespace AlgNTex_10_5_3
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
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
open ComplexConjugate
 theorem primitive_gauss_norm {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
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
end AlgNTex_10_5_3
namespace AlgNTex_10_5_3
 theorem primitive_sum_fourier {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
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
end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002GeneralFourier.lean. -/
open scoped ZMod
open Complex ZMod

namespace AlgNTex_10_5_3

noncomputable def fourierKernel (m N : ℕ) [NeZero m] (k : ZMod m) : ℂ :=
  ∑ n ∈ Finset.range N, ZMod.stdAddChar (k * (n : ZMod m))

private theorem dft_prefix_formula {m : ℕ} [NeZero m]
    (f : ZMod m → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) =
      (m : ℂ)⁻¹ * ∑ k : ZMod m,
        ZMod.dft f k * fourierKernel m N k := by
  have hi (a : ZMod m) :
      f a = (m : ℂ)⁻¹ * ∑ k : ZMod m,
        ZMod.stdAddChar (k * a) * ZMod.dft f k := by
    have h := congrFun (ZMod.dft.symm_apply_apply f) a
    rw [ZMod.invDFT_apply] at h
    simpa only [smul_eq_mul] using h.symm
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold fourierKernel
  rw [Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem prefix_bound_of_dft_bound {m : ℕ} [NeZero m]
    (f : ZMod m → ℂ) (N : ℕ) (C : ℝ)
    (hzero : ZMod.dft f 0 = 0)
    (hcoeff : ∀ k : ZMod m, k ≠ 0 → ‖ZMod.dft f k‖ ≤ C) :
    ‖∑ n ∈ Finset.range N, f n‖ ≤
      C / m * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖ := by
  have hsum : (∑ k : ZMod m, ZMod.dft f k * fourierKernel m N k) =
      ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ZMod.dft f k * fourierKernel m N k := by
    rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ (0 : ZMod m))]
    simp [hzero]
  rw [dft_prefix_formula f N, hsum, norm_mul, norm_inv, Complex.norm_natCast]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hsumle :
      ‖∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
          ZMod.dft f k * fourierKernel m N k‖ ≤
        C * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
          ‖fourierKernel m N k‖ := by
    calc
      _ ≤ ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
          ‖ZMod.dft f k * fourierKernel m N k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
          C * ‖fourierKernel m N k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hcoeff k (Finset.ne_of_mem_erase hk)) (norm_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    (m : ℝ)⁻¹ * ‖∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ZMod.dft f k * fourierKernel m N k‖ ≤
      (m : ℝ)⁻¹ * (C * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) :=
      mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = C / m * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖ := by ring

theorem character_prefix_bound_of_fourier_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (N : ℕ) (C : ℝ)
    (hcoeff : ∀ k : ZMod m, k ≠ 0 → ‖ZMod.dft (χ : ZMod m → ℂ) k‖ ≤ C) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      C / m * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖ := by
  have hzero : ZMod.dft (χ : ZMod m → ℂ) 0 = 0 := by
    rw [ZMod.dft_apply_zero]
    exact χ.sum_eq_zero_of_ne_one hχ
  exact prefix_bound_of_dft_bound (χ : ZMod m → ℂ) N C hzero hcoeff

theorem character_sharp_of_fourier_and_kernel_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (N : ℕ) (C : ℝ)
    (hcoeff : ∀ k : ZMod m, k ≠ 0 → ‖ZMod.dft (χ : ZMod m → ℂ) k‖ ≤ C)
    (hCnonneg : 0 ≤ C)
    (hC : C ≤ Real.sqrt m)
    (hkernel :
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hlog : 0 ≤ 1 + Real.log m := by
    have hm1 : (1 : ℝ) ≤ m := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    linarith [Real.log_nonneg hm1]
  have h := character_prefix_bound_of_fourier_bound χ hχ N C hcoeff
  calc
    _ ≤ C / m * ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
      ‖fourierKernel m N k‖ := h
    _ ≤ C / m * ((m : ℝ) * (1 + Real.log m) / 2) :=
      mul_le_mul_of_nonneg_left hkernel (by positivity)
    _ = C * (1 + Real.log m) / 2 := by field_simp
    _ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by gcongr


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002CochranePublic.lean. -/
open ComplexConjugate
open Real intervalIntegral
open Filter Topology

namespace AlgNTex_10_5_3

private local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private theorem integral_sin_mul_const (c : ℝ) (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin (c * x)) =
      (1 - Real.cos (c * Real.pi)) / c := by
  have hf : (∫ x in (0 : ℝ)..Real.pi, Real.sin (c * x)) =
      -Real.cos (c * Real.pi) / c - (-Real.cos (c * 0) / c) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -Real.cos (c * x) / c)
      (f' := fun x => Real.sin (c * x))
    · intro x _
      convert ((Real.hasDerivAt_cos (c * x)).comp x
        (hasDerivAt_const_mul c)).neg.div_const c using 1 <;> field_simp <;> ring
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hf]
  simp
  ring

private theorem integral_sin_odd (j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((2 * j + 1 : ℕ) * x)) =
      2 / (2 * j + 1 : ℝ) := by
  have hc : (2 * j + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [integral_sin_mul_const _ hc]
  have hcos : Real.cos ((2 * j + 1 : ℕ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi]
    simp [pow_add, pow_mul]
  push_cast at hcos
  rw [hcos]
  ring

private theorem sin_mul_cos_even (j : ℕ) (x : ℝ) :
    2 * Real.sin x * Real.cos ((2 * j : ℕ) * x) =
      Real.sin ((2 * j + 1 : ℕ) * x) -
        Real.sin (((2 * j : ℕ) - 1) * x) := by
  by_cases hj : j = 0
  · subst j
    simp
    ring
  · have hpos : 1 ≤ 2 * j := by omega
    have harg1 : ((2 * j + 1 : ℕ) : ℝ) * x = x + (2 * j : ℕ) * x := by
      push_cast
      ring
    have harg2 : (((2 * j : ℕ) - 1 : ℕ) : ℝ) * x = (2 * j : ℕ) * x - x := by
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    simp only [Nat.cast_sub hpos, Nat.cast_one] at harg2
    rw [harg1, harg2, Real.sin_add, Real.sin_sub]
    ring

/-- The nonconstant real Fourier coefficient of `|sin|` on a period. -/
theorem integral_sin_cos_even (j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
      Real.sin x * Real.cos ((2 * (j + 1) : ℕ) * x)) =
        -2 / (4 * (j + 1 : ℝ) ^ 2 - 1) := by
  have hprod (x : ℝ) :
      Real.sin x * Real.cos ((2 * (j + 1) : ℕ) * x) =
        (Real.sin ((2 * (j + 1) + 1 : ℕ) * x) -
          Real.sin ((2 * j + 1 : ℕ) * x)) / 2 := by
    have h := sin_mul_cos_even (j + 1) x
    have hnat : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have hcast : ((2 * (j + 1) : ℕ) : ℝ) - 1 = (2 * j + 1 : ℕ) := by
      push_cast
      ring
    rw [hcast] at h
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub,
    integral_sin_odd (j + 1), integral_sin_odd j]
  · push_cast
    have hd : (4 * (j + 1 : ℝ) ^ 2 - 1) ≠ 0 := by
      have hj : (1 : ℝ) ≤ j + 1 := by
        have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        linarith
      nlinarith
    have hj1 : (2 * (j + 1 : ℝ) + 1) ≠ 0 := by positivity
    have hj2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    ring_nf at hd hj1 hj2 ⊢
    field_simp [hd, hj1, hj2]
    ring
  · exact (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _

private theorem integral_cos_mul_const (c : ℝ) (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (c * x)) =
      Real.sin (c * Real.pi) / c := by
  have hf : (∫ x in (0 : ℝ)..Real.pi, Real.cos (c * x)) =
      Real.sin (c * Real.pi) / c - Real.sin (c * 0) / c := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.sin (c * x) / c)
      (f' := fun x => Real.cos (c * x))
    · intro x _
      convert ((Real.hasDerivAt_sin (c * x)).comp x
        (hasDerivAt_const_mul c)).div_const c using 1 <;> field_simp
    · exact (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).intervalIntegrable _ _
  simpa using hf

private theorem integral_cos_nat_mul (n : ℕ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (n * x)) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [integral_cos_mul_const _ hnr]
  rw [show (n : ℝ) * Real.pi = n * Real.pi by rfl,
    Real.sin_nat_mul_pi]
  simp

private theorem sin_mul_sin_even (j : ℕ) (x : ℝ) :
    2 * Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x) =
      Real.cos ((2 * j + 1 : ℕ) * x) -
        Real.cos ((2 * (j + 1) + 1 : ℕ) * x) := by
  have harg1 : ((2 * j + 1 : ℕ) : ℝ) * x =
      (2 * (j + 1) : ℕ) * x - x := by
    push_cast
    ring
  have harg2 : ((2 * (j + 1) + 1 : ℕ) : ℝ) * x =
      (2 * (j + 1) : ℕ) * x + x := by
    push_cast
    ring
  rw [harg1, harg2, Real.cos_sub, Real.cos_add]
  ring

theorem integral_sin_sin_even (j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
      Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x)) = 0 := by
  have hprod (x : ℝ) :
      Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x) =
        (Real.cos ((2 * j + 1 : ℕ) * x) -
          Real.cos ((2 * (j + 1) + 1 : ℕ) * x)) / 2 := by
    linarith [sin_mul_sin_even j x]
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub,
    integral_cos_nat_mul (2 * j + 1) (by omega),
    integral_cos_nat_mul (2 * (j + 1) + 1) (by omega)]
  · simp
  · exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _

private noncomputable def absSinCircle : C(AddCircle Real.pi, ℂ) := by
  letI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hper : Function.Periodic
      (fun x : ℝ => ((|Real.sin x| : ℝ) : ℂ)) Real.pi := by
    intro x
    change ((|Real.sin (x + Real.pi)| : ℝ) : ℂ) = ↑|Real.sin x|
    rw [Real.sin_add_pi, abs_neg]
  exact ⟨hper.lift, continuous_coinduced_dom.mpr (by
    simpa only [Function.Periodic.lift_coe] using
      (Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_sin)))⟩

private theorem absSinCircle_coe (x : ℝ) :
    absSinCircle (x : AddCircle Real.pi) = (|Real.sin x| : ℝ) := by
  letI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  simp [absSinCircle, Function.Periodic.lift_coe]

theorem integral_sin_exp_even (j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
      (Real.sin x : ℂ) *
        Complex.exp (Complex.I * (-(2 * (j + 1) : ℝ) * x : ℝ))) =
      ((-2 / (4 * (j + 1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
  have hpoint (x : ℝ) :
      (Real.sin x : ℂ) *
          Complex.exp (Complex.I * (-(2 * (j + 1) : ℝ) * x : ℝ)) =
        ((Real.sin x * Real.cos ((2 * (j + 1) : ℕ) * x) : ℝ) : ℂ) -
          Complex.I *
            ((Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    have hangle : (((-(2 * (j + 1) : ℝ) * x : ℝ)) : ℂ) =
        -((((2 * (j + 1) : ℝ) * x : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hangle, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub]
  · have hI :
        (∫ x in (0 : ℝ)..Real.pi,
          Complex.I *
            ((Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x) : ℝ) : ℂ)) =
        Complex.I * (∫ x in (0 : ℝ)..Real.pi,
          ((Real.sin x * Real.sin ((2 * (j + 1) : ℕ) * x) : ℝ) : ℂ)) :=
      intervalIntegral.integral_const_mul _ _
    rw [hI, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal,
      integral_sin_cos_even,
      integral_sin_sin_even]
    simp
  · exact (Complex.continuous_ofReal.comp
      ((Real.continuous_sin.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_sin.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))).intervalIntegrable _ _

private theorem fourierCoeff_absSinCircle_pos (j : ℕ) :
    fourierCoeff absSinCircle (j + 1 : ℤ) =
      ((-2 / (Real.pi * (4 * (j + 1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  letI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [fourierCoeff_eq_intervalIntegral absSinCircle (j + 1 : ℤ) 0]
  have hEq :
      (∫ x in (0 : ℝ)..Real.pi,
        fourier (-(j + 1 : ℤ)) (x : AddCircle Real.pi) *
          absSinCircle (x : AddCircle Real.pi)) =
      ∫ x in (0 : ℝ)..Real.pi,
        (Real.sin x : ℂ) *
          Complex.exp (Complex.I * (-(2 * (j + 1) : ℝ) * x : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ Real.pi := by
      simpa only [Set.uIcc_of_le (le_of_lt Real.pi_pos), Set.mem_Icc] using hx
    dsimp only
    rw [fourier_coe_apply, absSinCircle_coe]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have harg : 2 * (Real.pi : ℂ) * Complex.I *
        ((-(j + 1 : ℤ) : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ) =
        Complex.I * (-(2 * (j + 1) : ℝ) * x : ℝ) := by
      push_cast
      field_simp [hpi]
    rw [harg]
    ring
  simp only [zero_add, smul_eq_mul]
  rw [hEq, integral_sin_exp_even]
  change ((1 / Real.pi : ℝ) : ℂ) *
      ((-2 / (4 * (j + 1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) =
        ((-2 / (Real.pi * (4 * (j + 1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ)
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]

private theorem absSinCircle_conj (t : AddCircle Real.pi) :
    conj (absSinCircle t) = absSinCircle t := by
  induction t using Quotient.inductionOn with
  | h x =>
      rw [absSinCircle_coe]
      exact Complex.conj_ofReal _

private theorem fourierCoeff_absSinCircle_neg (n : ℤ) :
    fourierCoeff absSinCircle (-n) =
      conj (fourierCoeff absSinCircle n) := by
  simp only [fourierCoeff, neg_neg]
  have hc := (integral_conj (μ := AddCircle.haarAddCircle)
    (f := fun t : AddCircle Real.pi => fourier (-n) t • absSinCircle t))
  calc
    (∫ t : AddCircle Real.pi,
      fourier n t • absSinCircle t ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle Real.pi,
          conj (fourier (-n) t • absSinCircle t) ∂AddCircle.haarAddCircle := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with t
            simp only [smul_eq_mul, map_mul, absSinCircle_conj]
            simpa using (fourier_neg (n := -n) (x := t)).symm
    _ = _ := hc

private theorem fourierCoeff_absSinCircle_zero :
    fourierCoeff absSinCircle 0 = ((2 / Real.pi : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral absSinCircle 0 0]
  simp only [zero_add, neg_zero, fourier_zero, one_smul]
  have hEq :
      (∫ x in (0 : ℝ)..Real.pi, absSinCircle (x : AddCircle Real.pi)) =
        ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ Real.pi := by
      simpa only [Set.uIcc_of_le (le_of_lt Real.pi_pos), Set.mem_Icc] using hx
    dsimp only
    rw [absSinCircle_coe, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)]
  rw [hEq, intervalIntegral.integral_ofReal, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]
  norm_num
  change ((Real.pi⁻¹ : ℝ) : ℂ) * 2 = 2 / (Real.pi : ℂ)
  rw [Complex.ofReal_inv]
  ring

private theorem fourierCoeff_absSinCircle_pos_norm (j : ℕ) :
    ‖fourierCoeff absSinCircle (j + 1 : ℤ)‖ ≤
      2 / Real.pi * (1 / (j + 1 : ℝ) ^ 2) := by
  rw [fourierCoeff_absSinCircle_pos]
  have hp : 0 < Real.pi * (4 * (j + 1 : ℝ) ^ 2 - 1) := by
    have hj : (1 : ℝ) ≤ j + 1 := by
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    have hd : 0 < 4 * (j + 1 : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonpos (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)]
  simp only [neg_div, neg_neg, one_div]
  have hd : 0 < (j + 1 : ℝ) ^ 2 := by positivity
  have hden : 0 < Real.pi * ((j + 1 : ℝ) ^ 2) := by positivity
  rw [mul_comm (2 / Real.pi)]
  have he : ((j + 1 : ℝ) ^ 2)⁻¹ * (2 / Real.pi) =
      2 / (Real.pi * ((j + 1 : ℝ) ^ 2)) := by field_simp
  rw [he]
  change 2 / (Real.pi * (4 * (j + 1 : ℝ) ^ 2 - 1)) ≤
    2 / (Real.pi * ((j + 1 : ℝ) ^ 2))
  apply (div_le_div_iff₀ hp hden).2
  have hj : (1 : ℝ) ≤ j + 1 := by
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hsq : ((j + 1 : ℝ) ^ 2) ≤ 4 * (j + 1 : ℝ) ^ 2 - 1 := by
    nlinarith [sq_nonneg ((j + 1 : ℝ) - 1)]
  nlinarith [mul_nonneg (le_of_lt Real.pi_pos)
    (show 0 ≤ 4 * (j + 1 : ℝ) ^ 2 - 1 - (j + 1 : ℝ) ^ 2 by linarith)]

private theorem summable_fourierCoeff_absSinCircle :
    Summable (fourierCoeff absSinCircle) := by
  have hpseries : Summable (fun n : ℕ => (2 / Real.pi) *
      ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 hbase
    exact hshift.mul_left (2 / Real.pi)
  have hpos : Summable (fun n : ℕ => fourierCoeff absSinCircle (n : ℤ)) := by
    apply (summable_nat_add_iff (f := fun n : ℕ =>
      fourierCoeff absSinCircle (n : ℤ)) 1).mp
    apply Summable.of_norm_bounded hpseries
    intro j
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      fourierCoeff_absSinCircle_pos_norm j
  have hneg : Summable (fun n : ℕ => fourierCoeff absSinCircle (-(n : ℤ))) := by
    apply (summable_nat_add_iff (f := fun n : ℕ =>
      fourierCoeff absSinCircle (-(n : ℤ))) 1).mp
    apply Summable.of_norm_bounded hpseries
    intro j
    rw [show -((j + 1 : ℕ) : ℤ) = -(j + 1 : ℤ) by norm_cast,
      fourierCoeff_absSinCircle_neg, Complex.norm_conj]
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      fourierCoeff_absSinCircle_pos_norm j
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private theorem absSinCircle_fourier_reconstruction (x : ℝ) :
    HasSum (fun n : ℤ =>
      fourierCoeff absSinCircle n • fourier n (x : AddCircle Real.pi))
      ((|Real.sin x| : ℝ) : ℂ) := by
  simpa only [absSinCircle_coe] using
    has_pointwise_sum_fourier_series_of_summable
      summable_fourierCoeff_absSinCircle (x : AddCircle Real.pi)

private theorem fourier_pair_eq_cos (n : ℕ) (x : ℝ) :
    fourier (n + 1 : ℤ) (x : AddCircle Real.pi) +
      fourier (-(n + 1 : ℤ)) (x : AddCircle Real.pi) =
        (2 * Real.cos (2 * (n + 1 : ℝ) * x) : ℝ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℤ) : ℂ) * (x : ℂ)) /
        (Real.pi : ℂ) =
          ((2 * (n + 1 : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    field_simp
    push_cast
    ring
  rw [fourier_neg, fourier_coe_apply, harg, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem fourier_term_pair_eq_cos (n : ℕ) (x : ℝ) :
    fourierCoeff absSinCircle (n + 1 : ℤ) •
        fourier (n + 1 : ℤ) (x : AddCircle Real.pi) +
      fourierCoeff absSinCircle (-(n + 1 : ℤ)) •
        fourier (-(n + 1 : ℤ)) (x : AddCircle Real.pi) =
      ((-4 * Real.cos (2 * (n + 1 : ℝ) * x) /
        (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  rw [fourierCoeff_absSinCircle_neg, fourierCoeff_absSinCircle_pos]
  simp only [map_div₀, map_neg, map_ofNat, map_mul, map_sub, map_one,
    Complex.conj_ofReal, smul_eq_mul]
  rw [← mul_add, fourier_pair_eq_cos]
  push_cast
  ring

theorem summable_abs_sin_cos_series (x : ℝ) :
    Summable (fun n : ℕ =>
      -4 * Real.cos (2 * (n + 1 : ℝ) * x) /
        (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) := by
  let f : ℤ → ℂ := fun n =>
    fourierCoeff absSinCircle n • fourier n (x : AddCircle Real.pi)
  have hs : Summable f :=
    (absSinCircle_fourier_reconstruction x).summable
  have hp : Summable (fun n : ℕ => f (n + 1 : ℤ)) := by
    have := (summable_int_iff_summable_nat_and_neg.mp hs).1
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => f (n : ℤ)) 1).2 this
  have hn : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    have := (summable_int_iff_summable_nat_and_neg.mp hs).2
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => f (-(n : ℤ))) 1).2 this
  rw [← Complex.summable_ofReal]
  exact (hp.add hn).congr (fun n => fourier_term_pair_eq_cos n x)

private theorem abs_sin_eq_fourier_cos_series (x : ℝ) :
    ((|Real.sin x| : ℝ) : ℂ) =
      ((2 / Real.pi : ℝ) : ℂ) +
        ∑' n : ℕ, ((-4 * Real.cos (2 * (n + 1 : ℝ) * x) /
          (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  let f : ℤ → ℂ := fun n =>
    fourierCoeff absSinCircle n • fourier n (x : AddCircle Real.pi)
  have hf : HasSum f ((|Real.sin x| : ℝ) : ℂ) :=
    absSinCircle_fourier_reconstruction x
  have hs : Summable f := hf.summable
  have hp : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hs).1
  have hn : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hs).2
  have hp' : Summable (fun n : ℕ => f (n + 1 : ℤ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => f (n : ℤ)) 1).2 hp
  have hn' : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => f (-(n : ℤ))) 1).2 hn
  have htp : (∑' n : ℕ+, f (n : ℤ)) =
      ∑' n : ℕ, f (n + 1 : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ)))
  have htn : (∑' n : ℕ+, f (-(n : ℤ))) =
      ∑' n : ℕ, f (-(n + 1 : ℤ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (-(n : ℤ))))
  calc
    ((|Real.sin x| : ℝ) : ℂ) = ∑' n : ℤ, f n := hf.tsum_eq.symm
    _ = f 0 + (∑' n : ℕ+, f (n : ℤ)) +
        ∑' n : ℕ+, f (-(n : ℤ)) := tsum_int_eq_zero_add_tsum_pnat hs
    _ = f 0 + (∑' n : ℕ, f (n + 1 : ℤ)) +
        ∑' n : ℕ, f (-(n + 1 : ℤ)) := by
          rw [htp, htn]
    _ = f 0 + ∑' n : ℕ, (f (n + 1 : ℤ) + f (-(n + 1 : ℤ))) := by
          rw [hp'.tsum_add hn']
          ring
    _ = ((2 / Real.pi : ℝ) : ℂ) +
        ∑' n : ℕ, ((-4 * Real.cos (2 * (n + 1 : ℝ) * x) /
          (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
          rw [show f 0 = ((2 / Real.pi : ℝ) : ℂ) by
            simp [f, fourierCoeff_absSinCircle_zero]]
          congr 1
          apply tsum_congr
          intro n
          exact fourier_term_pair_eq_cos n x

theorem abs_sin_fourier_cos_series_real (x : ℝ) :
    |Real.sin x| = 2 / Real.pi +
      ∑' n : ℕ, -4 * Real.cos (2 * (n + 1 : ℝ) * x) /
        (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_tsum]
  exact abs_sin_eq_fourier_cos_series x

theorem weighted_abs_sin_fourier (m : ℕ) (x : ℝ) :
    (∑ a ∈ Finset.range (m - 1),
        |Real.sin ((a + 1 : ℕ) * x)| / (a + 1 : ℝ)) =
      (2 / Real.pi) * (∑ a ∈ Finset.range (m - 1),
        (a + 1 : ℝ)⁻¹) +
      ∑' n : ℕ, ∑ a ∈ Finset.range (m - 1),
        (-4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
          (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ) := by
  have hs (a : ℕ) : Summable (fun n : ℕ =>
      (-4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
        (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ)) :=
    (summable_abs_sin_cos_series _).div_const _
  calc
    (∑ a ∈ Finset.range (m - 1),
        |Real.sin ((a + 1 : ℕ) * x)| / (a + 1 : ℝ)) =
      ∑ a ∈ Finset.range (m - 1),
        ((2 / Real.pi) + ∑' n : ℕ,
          -4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
            (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [abs_sin_fourier_cos_series_real]
    _ = (2 / Real.pi) * (∑ a ∈ Finset.range (m - 1),
        (a + 1 : ℝ)⁻¹) +
      ∑ a ∈ Finset.range (m - 1), ∑' n : ℕ,
        (-4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
          (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ) := by
            simp_rw [add_div, tsum_div_const]
            rw [Finset.sum_add_distrib]
            congr 1
            · simp only [div_eq_mul_inv, Finset.mul_sum]
    _ = _ := by
      rw [(Summable.tsum_finsetSum (fun a _ => hs a)).symm]

private theorem sum_fourier_coeff_range (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1)) =
        (N : ℝ) / (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (4 * (N + 1 : ℝ) ^ 2 - 1) ≠ 0 := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      have h3 : (2 * ((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem tsum_fourier_coeff_eq_half :
    (∑' n : ℕ, (1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1)) = 1 / 2 := by
  have hs : Summable (fun n : ℕ =>
      (1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1)) := by
    have := summable_abs_sin_cos_series 0
    convert this.mul_left (-(Real.pi / 4)) using 1
    funext n
    simp only [mul_zero, Real.cos_zero]
    field_simp
  suffices hlim : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, (1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1))
      atTop (𝓝 (1 / 2)) by
    exact ((hasSum_iff_tendsto_nat_of_summable_norm hs.norm).2 hlim).tsum_eq
  simp only [sum_fourier_coeff_range]
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hratio : (fun N : ℕ => (N : ℝ) / (2 * N + 1)) =ᶠ[atTop]
      (fun N : ℕ => 1 / (2 + (N : ℝ)⁻¹)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with N hN
    have hnr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    field_simp
  apply Filter.Tendsto.congr' hratio.symm
  have hden : Tendsto (fun N : ℕ => (2 : ℝ) + (N : ℝ)⁻¹)
      atTop (𝓝 (2 : ℝ)) := by simpa using (tendsto_const_nhds.add ht)
  simpa [one_div] using hden.inv₀ (by norm_num : (2 : ℝ) ≠ 0)

theorem norm_geom_sum_sine_ratio (t : ℝ) (N : ℕ)
    (hz : Complex.exp (Complex.I * t) ≠ 1) :
    ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * t) ^ n‖ =
      |Real.sin (N * t / 2)| / |Real.sin (t / 2)| := by
  have hden : ‖Complex.exp (Complex.I * t) - 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hgeom := geom_sum_mul (Complex.exp (Complex.I * t)) N
  have hnorm := congrArg norm hgeom
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one] at hnorm
  have hpow : Complex.exp (Complex.I * t) ^ N =
      Complex.exp (Complex.I * (N * t : ℝ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, Complex.norm_exp_I_mul_ofReal_sub_one (N * t : ℝ)] at hnorm
  have htwo : ‖2 * Real.sin (t / 2)‖ = 2 * |Real.sin (t / 2)| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htwoN : ‖2 * Real.sin (N * t / 2)‖ =
      2 * |Real.sin (N * t / 2)| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [htwo, htwoN] at hnorm
  have hsine : |Real.sin (t / 2)| ≠ 0 := by
    intro h
    apply hden
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, htwo, h]
    ring
  apply (eq_div_iff hsine).2
  nlinarith [hnorm]

theorem norm_stdAddChar_geom_sum (m N : ℕ) [NeZero m]
    (k : ZMod m) (hk : k ≠ 0) :
    ‖∑ n ∈ Finset.range N, ZMod.stdAddChar (k * (n : ZMod m))‖ =
      |Real.sin (Real.pi * N * k.val / m)| /
        Real.sin (Real.pi * k.val / m) := by
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero (by
    intro hv
    exact hk ((ZMod.val_eq_zero k).mp hv))
  have hkm : k.val < m := ZMod.val_lt k
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hangle0 : 0 < Real.pi * k.val / m := by positivity
  have hanglepi : Real.pi * k.val / m < Real.pi := by
    apply (div_lt_iff₀ hm).mpr
    have hv : (k.val : ℝ) < m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi * k.val / m) :=
    Real.sin_pos_of_pos_of_lt_pi hangle0 hanglepi
  have hexp : (ZMod.stdAddChar k : ℂ) =
      Complex.exp (Complex.I * (2 * Real.pi * k.val / m : ℝ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have hz : Complex.exp (Complex.I * (2 * Real.pi * k.val / m : ℝ)) ≠ 1 := by
    rw [← hexp]
    intro h
    have h0 : ZMod.stdAddChar k = ZMod.stdAddChar (0 : ZMod m) := by
      simpa using h
    exact hk (ZMod.injective_stdAddChar h0)
  have hterm (n : ℕ) :
      ZMod.stdAddChar (k * (n : ZMod m)) =
        Complex.exp (Complex.I * (2 * Real.pi * k.val / m : ℝ)) ^ n := by
    rw [show k * (n : ZMod m) = n • k by simp [nsmul_eq_mul, mul_comm],
      AddChar.map_nsmul_eq_pow, hexp]
  simp_rw [hterm]
  rw [norm_geom_sum_sine_ratio _ N hz]
  have hsimp : (N : ℝ) * (2 * Real.pi * k.val / m) / 2 =
      Real.pi * N * k.val / m := by ring
  have hsimp0 : (2 * Real.pi * k.val / m) / 2 =
      Real.pi * k.val / m := by ring
  rw [hsimp, hsimp0, abs_of_pos hsin]

/-- Cochrane's finite trigonometric sum, indexed by the nonzero residues. -/
noncomputable def cochraneSum (m N : ℕ) [NeZero m] : ℝ :=
  ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
    |Real.sin (Real.pi * N * k.val / m)| /
      Real.sin (Real.pi * k.val / m)

theorem cochraneSum_eq_kernel_norm (m N : ℕ) [NeZero m] :
    cochraneSum m N =
      ∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖∑ n ∈ Finset.range N,
          ZMod.stdAddChar (k * (n : ZMod m))‖ := by
  unfold cochraneSum
  apply Finset.sum_congr rfl
  intro k hk
  exact (norm_stdAddChar_geom_sum m N k (Finset.ne_of_mem_erase hk)).symm

theorem cochraneSum_zero_of_dvd (m N : ℕ) [NeZero m] (hN : m ∣ N) :
    cochraneSum m N = 0 := by
  rw [cochraneSum_eq_kernel_norm]
  apply Finset.sum_eq_zero
  intro k hk
  have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
  let z : ℂ := ZMod.stdAddChar k
  have hz : z ≠ 1 := by
    intro h
    have h0 : ZMod.stdAddChar k = ZMod.stdAddChar (0 : ZMod m) := by
      simpa [z] using h
    exact hk0 (ZMod.injective_stdAddChar h0)
  have hroot : z ^ m = 1 := by
    change (ZMod.stdAddChar k) ^ m = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  obtain ⟨a, rfl⟩ := hN
  have hpow : z ^ (m * a) = 1 := by rw [pow_mul, hroot, one_pow]
  have hgeom : (∑ n ∈ Finset.range (m * a), z ^ n) * (z - 1) = 0 := by
    rw [geom_sum_mul, hpow, sub_self]
  have hsum : ∑ n ∈ Finset.range (m * a), z ^ n = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz)
  have hterm (n : ℕ) :
      ZMod.stdAddChar (k * (n : ZMod m)) = z ^ n := by
    rw [show k * (n : ZMod m) = n • k by simp [nsmul_eq_mul, mul_comm],
      AddChar.map_nsmul_eq_pow]
  simp_rw [hterm]
  simp [hsum]

theorem cochraneSum_mod (m N : ℕ) [NeZero m] :
    cochraneSum m N = cochraneSum m (N % m) := by
  rw [cochraneSum_eq_kernel_norm, cochraneSum_eq_kernel_norm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
  let z : ℂ := ZMod.stdAddChar k
  have hz : z ≠ 1 := by
    intro h
    have h0 : ZMod.stdAddChar k = ZMod.stdAddChar (0 : ZMod m) := by
      simpa [z] using h
    exact hk0 (ZMod.injective_stdAddChar h0)
  have hroot : z ^ m = 1 := by
    change (ZMod.stdAddChar k) ^ m = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  have hpow : z ^ N = z ^ (N % m) := by
    conv_lhs => rw [← Nat.mod_add_div N m]
    rw [pow_add, pow_mul, hroot, one_pow, mul_one]
  have hgeomN := geom_sum_mul z N
  have hgeomR := geom_sum_mul z (N % m)
  have hsum : (∑ n ∈ Finset.range N, z ^ n) =
      ∑ n ∈ Finset.range (N % m), z ^ n := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hz))
    rw [hgeomN, hgeomR, hpow]
  have hterm (n : ℕ) :
      ZMod.stdAddChar (k * (n : ZMod m)) = z ^ n := by
    rw [show k * (n : ZMod m) = n • k by simp [nsmul_eq_mul, mul_comm],
      AddChar.map_nsmul_eq_pow]
  simp_rw [hterm]
  rw [hsum]

private theorem norm_mean_conj_le (z : ℂ) :
    ‖(z + conj z) / 2‖ ≤ ‖z‖ ∧ ‖(z - conj z) / 2‖ ≤ ‖z‖ := by
  constructor
  · calc
      ‖(z + conj z) / 2‖ = ‖z + conj z‖ / 2 := by norm_num [norm_div]
      _ ≤ (‖z‖ + ‖conj z‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le z (conj z)) (by norm_num)
      _ = ‖z‖ := by simp
  · calc
      ‖(z - conj z) / 2‖ = ‖z - conj z‖ / 2 := by norm_num [norm_div]
      _ ≤ (‖z‖ + ‖conj z‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le z (conj z)) (by norm_num)
      _ = ‖z‖ := by simp

theorem paired_kernel_le_cochraneSum (m N : ℕ) [NeZero m] :
    (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
      ‖((∑ n ∈ Finset.range N,
          ZMod.stdAddChar (k * (n : ZMod m))) +
        conj (∑ n ∈ Finset.range N,
          ZMod.stdAddChar (k * (n : ZMod m)))) / 2‖) ≤ cochraneSum m N ∧
    (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
      ‖((∑ n ∈ Finset.range N,
          ZMod.stdAddChar (k * (n : ZMod m))) -
        conj (∑ n ∈ Finset.range N,
          ZMod.stdAddChar (k * (n : ZMod m)))) / 2‖) ≤ cochraneSum m N := by
  rw [cochraneSum_eq_kernel_norm]
  constructor <;> apply Finset.sum_le_sum <;> intro k hk
  · exact (norm_mean_conj_le _).1
  · exact (norm_mean_conj_le _).2


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002GaussShift.lean. -/
open scoped ZMod
open Complex ZMod

namespace AlgNTex_10_5_3

theorem stdAddChar_scaled_modulus (q m p n : ℕ)
    [NeZero q] [NeZero m] (hp : 0 < p) (hm : m = q * p) :
    ZMod.stdAddChar ((p * n : ℕ) : ZMod m) =
      ZMod.stdAddChar (n : ZMod q) := by
  rw [show ((p * n : ℕ) : ZMod m) = ((p * n : ℤ) : ZMod m) by norm_cast]
  rw [show (n : ZMod q) = ((n : ℤ) : ZMod q) by norm_cast]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  rw [hm]
  push_cast
  field_simp [hq, hp']

theorem primitive_gauss_shift_norm_le {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (a : ZMod q) :
    ‖gaussSum ψ (ZMod.stdAddChar.mulShift a)‖ ≤ Real.sqrt q := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hψ]
  calc
    ‖ψ⁻¹ a * gaussSum ψ ZMod.stdAddChar‖ =
      ‖ψ⁻¹ a‖ * Real.sqrt q := by rw [norm_mul, primitive_gauss_norm ψ hψ]
    _ ≤ 1 * Real.sqrt q := by
      exact mul_le_mul_of_nonneg_right ((ψ⁻¹).norm_le_one a) (Real.sqrt_nonneg q)
    _ = _ := one_mul _


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002CRT.lean. -/
open scoped ZMod
open Complex ZMod

namespace AlgNTex_10_5_3

private theorem crt_decomp (q p : ℕ) (h : q.Coprime p)
    (u : ZMod q) (v : ZMod p) :
    (ZMod.chineseRemainder h).symm (u, v) =
      (ZMod.chineseRemainder h).symm (u, 0) +
        (ZMod.chineseRemainder h).symm (0, v) := by
  rw [← map_add]
  simp

private theorem crt_left_as_idempotent (q p : ℕ) [NeZero q] (h : q.Coprime p)
    (u : ZMod q) :
    (ZMod.chineseRemainder h).symm (u, 0) =
      (ZMod.chineseRemainder h).symm (1, 0) * (u.val : ZMod (q * p)) := by
  apply (ZMod.chineseRemainder h).injective
  rw [RingEquiv.apply_symm_apply]
  rw [map_mul, RingEquiv.apply_symm_apply]
  rw [map_natCast]
  change (u, 0) = (1, 0) * ((u.val : ZMod q), (u.val : ZMod p))
  ext
  · simpa using (ZMod.natCast_zmod_val u).symm
  · simp

private theorem crt_right_as_idempotent (q p : ℕ) [NeZero p] (h : q.Coprime p)
    (v : ZMod p) :
    (ZMod.chineseRemainder h).symm (0, v) =
      (ZMod.chineseRemainder h).symm (0, 1) * (v.val : ZMod (q * p)) := by
  apply (ZMod.chineseRemainder h).injective
  rw [RingEquiv.apply_symm_apply]
  rw [map_mul, RingEquiv.apply_symm_apply]
  rw [map_natCast]
  change (0, v) = (0, 1) * ((v.val : ZMod q), (v.val : ZMod p))
  ext
  · simp
  · simpa using (ZMod.natCast_zmod_val v).symm

private theorem crt_left_val_dvd_right (q p : ℕ)
    [NeZero (q * p)] (h : q.Coprime p) :
    p ∣ ((ZMod.chineseRemainder h).symm (1, 0)).val := by
  let e : ZMod (q * p) := (ZMod.chineseRemainder h).symm (1, 0)
  have he : (e.val : ZMod p) = 0 := by
    have hh := congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (1, 0))
    simpa [e, ZMod.chineseRemainder] using hh
  exact (ZMod.natCast_eq_zero_iff _ _).mp he

private theorem crt_left_scaled (q p : ℕ) [NeZero (q * p)]
    (h : q.Coprime p) :
    (ZMod.chineseRemainder h).symm (1, 0) =
      ((p * (((ZMod.chineseRemainder h).symm (1, 0)).val / p) : ℕ) :
        ZMod (q * p)) := by
  have hd := crt_left_val_dvd_right q p h
  rw [Nat.mul_div_cancel_left' hd]
  exact (ZMod.natCast_zmod_val _).symm

private theorem crt_left_addChar (q p : ℕ)
    [NeZero q] [NeZero (q * p)] (hp : 0 < p) (h : q.Coprime p)
    (k : ZMod (q * p)) (u : ZMod q) :
    ZMod.stdAddChar
      (k * (ZMod.chineseRemainder h).symm (u, 0)) =
      ZMod.stdAddChar
        ((k.val * (((ZMod.chineseRemainder h).symm (1, 0)).val / p) * u.val : ℕ) :
          ZMod q) := by
  let t := ((ZMod.chineseRemainder h).symm (1, 0)).val / p
  calc
    ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (u, 0)) =
      ZMod.stdAddChar ((p * (k.val * t * u.val) : ℕ) : ZMod (q * p)) := by
        congr 1
        rw [crt_left_as_idempotent q p h u, crt_left_scaled q p h]
        simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
        ring
    _ = ZMod.stdAddChar ((k.val * t * u.val : ℕ) : ZMod q) :=
      stdAddChar_scaled_modulus q (q * p) p _ hp rfl

private theorem crt_left_gauss_norm_le (q p : ℕ)
    [NeZero q] [NeZero (q * p)] (hp : 0 < p) (h : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (k : ZMod (q * p)) :
    ‖∑ u : ZMod q,
      ψ u * ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (u, 0))‖ ≤ Real.sqrt q := by
  have hs : (∑ u : ZMod q,
      ψ u * ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (u, 0))) =
      gaussSum ψ (ZMod.stdAddChar.mulShift
        ((k.val * (((ZMod.chineseRemainder h).symm (1, 0)).val / p) : ℕ) : ZMod q)) := by
    rw [gaussSum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [crt_left_addChar q p hp h k u, AddChar.mulShift_apply]
    congr 1
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hs]
  exact primitive_gauss_shift_norm_le ψ hψ _

private theorem crt_left_gauss_norm_le_of_bound (q p : ℕ)
    [NeZero q] [NeZero (q * p)] (hp : 0 < p) (h : q.Coprime p)
    (ξ : DirichletCharacter ℂ q) (C : ℝ)
    (hξ : ∀ a : ZMod q,
      ‖gaussSum ξ (ZMod.stdAddChar.mulShift a)‖ ≤ C)
    (k : ZMod (q * p)) :
    ‖∑ u : ZMod q,
      ξ u * ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (u, 0))‖ ≤ C := by
  have hs : (∑ u : ZMod q,
      ξ u * ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (u, 0))) =
      gaussSum ξ (ZMod.stdAddChar.mulShift
        ((k.val * (((ZMod.chineseRemainder h).symm (1, 0)).val / p) : ℕ) : ZMod q)) := by
    rw [gaussSum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [crt_left_addChar q p hp h k u, AddChar.mulShift_apply]
    congr 1
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hs]
  exact hξ _

private theorem crt_right_nonzero_norm_le (q p : ℕ)
    [NeZero p] [NeZero (q * p)] (h : q.Coprime p) (k : ZMod (q * p)) :
    ‖∑ v ∈ (Finset.univ.erase (0 : ZMod p)),
      ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (0, v))‖ ≤ (p - 1 : ℕ) := by
  calc
    _ ≤ ∑ v ∈ (Finset.univ.erase (0 : ZMod p)),
      ‖ZMod.stdAddChar
        (k * (ZMod.chineseRemainder h).symm (0, v))‖ := norm_sum_le _ _
    _ = (p - 1 : ℕ) := by
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe]
      simp [ZMod.card, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))]

private theorem crt_isUnit_iff (q p : ℕ) (h : q.Coprime p)
    (u : ZMod q) (v : ZMod p) :
    IsUnit ((ZMod.chineseRemainder h).symm (u, v)) ↔
      IsUnit u ∧ IsUnit v := by
  simpa only [Prod.isUnit_iff] using
    (isUnit_map_iff (ZMod.chineseRemainder h).symm (u, v))

private theorem crt_left_cast (q p : ℕ) (h : q.Coprime p)
    (u : ZMod q) (v : ZMod p) :
    ZMod.cast ((ZMod.chineseRemainder h).symm (u, v)) = u := by
  have hh := congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (u, v))
  simpa [ZMod.chineseRemainder] using hh

private theorem crt_changeLevel_value (q p : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (h : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (u : ZMod q) (v : ZMod p) :
    (ψ.changeLevel (dvd_mul_right q p))
      ((ZMod.chineseRemainder h).symm (u, v)) =
      if v = 0 then 0 else ψ u := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hv : v = 0
  · have hnon : ¬IsUnit ((ZMod.chineseRemainder h).symm (u, v)) := by
      rw [crt_isUnit_iff q p h u v]
      simp [hv]
    simp only [hv, ↓reduceIte]
    exact MulChar.map_nonunit _ (by simpa only [hv] using hnon)
  · by_cases hu : IsUnit u
    · have hvunit : IsUnit v := isUnit_iff_ne_zero.mpr hv
      have hx : IsUnit ((ZMod.chineseRemainder h).symm (u, v)) :=
        (crt_isUnit_iff q p h u v).mpr ⟨hu, hvunit⟩
      have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ
        (dvd_mul_right q p) hx.unit
      simpa [hv, crt_left_cast q p h u v] using hh
    · have hnon : ¬IsUnit ((ZMod.chineseRemainder h).symm (u, v)) := by
        rw [crt_isUnit_iff q p h u v]
        simp [hu]
      simp [hv, MulChar.map_nonunit _ hnon, MulChar.map_nonunit _ hu]

private theorem induced_gauss_factor (q p : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (h : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (k : ZMod (q * p)) :
    gaussSum (ψ.changeLevel (dvd_mul_right q p))
      (ZMod.stdAddChar.mulShift k) =
      (∑ u : ZMod q,
        ψ u * ZMod.stdAddChar
          (k * (ZMod.chineseRemainder h).symm (u, 0))) *
        (∑ v ∈ (Finset.univ.erase (0 : ZMod p)),
          ZMod.stdAddChar
            (k * (ZMod.chineseRemainder h).symm (0, v))) := by
  rw [gaussSum]
  let E := ZMod.chineseRemainder h
  have hreindex :
      (∑ a : ZMod (q * p),
        (ψ.changeLevel (dvd_mul_right q p)) a *
          (ZMod.stdAddChar.mulShift k) a) =
      ∑ z : ZMod q × ZMod p,
        (ψ.changeLevel (dvd_mul_right q p)) (E.symm z) *
          (ZMod.stdAddChar.mulShift k) (E.symm z) := by
    exact (Fintype.sum_equiv E.symm.toEquiv _ _ (fun _ => rfl)).symm
  rw [hreindex, Fintype.sum_prod_type]
  dsimp only [E]
  simp_rw [crt_changeLevel_value q p hp h ψ]
  simp_rw [AddChar.mulShift_apply]
  calc
    (∑ u : ZMod q, ∑ v : ZMod p,
        (if v = 0 then 0 else ψ u) *
          ZMod.stdAddChar (k * (ZMod.chineseRemainder h).symm (u, v))) =
      ∑ u : ZMod q, ∑ v : ZMod p,
        (if v = 0 then 0 else ψ u) *
          (ZMod.stdAddChar (k * (ZMod.chineseRemainder h).symm (u, 0)) *
            ZMod.stdAddChar (k * (ZMod.chineseRemainder h).symm (0, v))) := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      rw [crt_decomp q p h u v, mul_add, AddChar.map_add_eq_mul]
    _ = ∑ u : ZMod q,
        (ψ u * ZMod.stdAddChar
          (k * (ZMod.chineseRemainder h).symm (u, 0))) *
          (∑ v ∈ (Finset.univ.erase (0 : ZMod p)),
            ZMod.stdAddChar
              (k * (ZMod.chineseRemainder h).symm (0, v))) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) _
        (Finset.mem_univ (0 : ZMod p))]
      simp only [ite_true, zero_mul, add_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
      simp [hv0]
      ring
    _ = _ := by rw [Finset.sum_mul]

theorem primitive_prime_extension_fourier_norm_le (q p : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (h : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (k : ZMod (q * p)) :
    ‖ZMod.dft (ψ.changeLevel (dvd_mul_right q p) : ZMod (q * p) → ℂ) k‖ ≤
      (p - 1 : ℕ) * Real.sqrt q := by
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
  rw [induced_gauss_factor q p hp h ψ (-k), norm_mul]
  have hleft := crt_left_gauss_norm_le q p hp.pos h ψ hψ (-k)
  have hright := crt_right_nonzero_norm_le q p h (-k)
  have hright_nonneg : (0 : ℝ) ≤ (p - 1 : ℕ) := Nat.cast_nonneg _
  calc
    _ ≤ Real.sqrt q * (p - 1 : ℕ) :=
      mul_le_mul hleft hright (norm_nonneg _) (Real.sqrt_nonneg q)
    _ = (p - 1 : ℕ) * Real.sqrt q := by ring

theorem prime_extension_fourier_norm_le_of_bound (q p : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (h : q.Coprime p)
    (ξ : DirichletCharacter ℂ q) (C : ℝ)
    (hξ : ∀ a : ZMod q,
      ‖gaussSum ξ (ZMod.stdAddChar.mulShift a)‖ ≤ C)
    (k : ZMod (q * p)) :
    ‖ZMod.dft (ξ.changeLevel (dvd_mul_right q p) : ZMod (q * p) → ℂ) k‖ ≤
      (p - 1 : ℕ) * C := by
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
  rw [induced_gauss_factor q p hp h ξ (-k), norm_mul]
  have hleft := crt_left_gauss_norm_le_of_bound q p hp.pos h ξ C hξ (-k)
  have hright := crt_right_nonzero_norm_le q p h (-k)
  calc
    _ ≤ C * (p - 1 : ℕ) :=
      mul_le_mul hleft hright (norm_nonneg _) (le_trans (norm_nonneg _) hleft)
    _ = (p - 1 : ℕ) * C := by ring

theorem prime_extension_fourier_norm_le_of_dft_bound (q p : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (h : q.Coprime p)
    (ξ : DirichletCharacter ℂ q) (C : ℝ)
    (hξ : ∀ a : ZMod q, ‖ZMod.dft (ξ : ZMod q → ℂ) a‖ ≤ C)
    (k : ZMod (q * p)) :
    ‖ZMod.dft (ξ.changeLevel (dvd_mul_right q p) : ZMod (q * p) → ℂ) k‖ ≤
      (p - 1 : ℕ) * C := by
  apply prime_extension_fourier_norm_le_of_bound q p hp h ξ C
  · intro a
    have hh := hξ (-a)
    rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift] at hh
    simpa only [neg_neg] using hh

theorem primitive_two_three_fourier_norm_le (q : ℕ)
    [NeZero q] [NeZero (q * 2)] [NeZero ((q * 2) * 3)]
    (hcop2 : q.Coprime 2) (hcop3 : (q * 2).Coprime 3)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (k : ZMod ((q * 2) * 3)) :
    ‖ZMod.dft (((ψ.changeLevel (dvd_mul_right q 2)).changeLevel
      (dvd_mul_right (q * 2) 3) : DirichletCharacter ℂ ((q * 2) * 3)) :
        ZMod ((q * 2) * 3) → ℂ) k‖ ≤ 2 * Real.sqrt q := by
  have h2 (a : ZMod (q * 2)) :
      ‖ZMod.dft (ψ.changeLevel (dvd_mul_right q 2) : ZMod (q * 2) → ℂ) a‖ ≤
        Real.sqrt q := by
    simpa using primitive_prime_extension_fourier_norm_le q 2
      (by norm_num) hcop2 ψ hψ a
  have h3 := prime_extension_fourier_norm_le_of_dft_bound
    (q * 2) 3 (by norm_num) hcop3
    (ψ.changeLevel (dvd_mul_right q 2)) (Real.sqrt q) h2 k
  simpa using h3



end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002CochraneArithmetic.lean. -/
namespace AlgNTex_10_5_3

theorem twice_gcd_le_of_nonperiodic (m N : ℕ) (hm : 0 < m)
    (hN : N % m ≠ 0) : 2 * Nat.gcd m N ≤ m := by
  let d := Nat.gcd m N
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left N hm
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m N
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkone : k ≠ 1 := by
    intro h
    have hmd : m = d := by simpa only [h, mul_one] using hk
    have hdiv : m ∣ N := by
      rw [hmd]
      exact Nat.gcd_dvd_right m N
    exact hN (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  have hk2 : 2 ≤ k := by omega
  nlinarith

/-- The numerical constants in Cochrane's published finite trigonometric-sum
estimate imply the benchmark's one-half constant once the gcd is a proper
divisor.  The analytic estimate itself is a separate, still-unformalized
theorem. -/
theorem cochrane_bound_implies_half (m d : ℕ)
    (hm : 7 ≤ m) (hd : 2 * d ≤ m) :
    (4 / Real.pi ^ 2 : ℝ) * m * Real.log m +
        (38 / 100 : ℝ) * m + 608 / 1000 +
        (116 / 1000 : ℝ) * d ^ 2 / m ≤
      (m : ℝ) * (1 + Real.log m) / 2 := by
  have hmreal : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hdreal : (2 : ℝ) * d ≤ m := by exact_mod_cast hd
  have hdnonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog : (0 : ℝ) ≤ Real.log m :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpipos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hcoef : (4 / Real.pi ^ 2 : ℝ) ≤ 1 / 2 := by
    have hsq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    apply (div_le_iff₀ hpipos).2
    nlinarith
  have hlogpart : (4 / Real.pi ^ 2 : ℝ) * m * Real.log m ≤
      (1 / 2 : ℝ) * m * Real.log m := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (le_of_lt hmpos)) hlog
  have hd2 : (4 : ℝ) * d ^ 2 ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 2 * d)]
  have hfrac : (116 / 1000 : ℝ) * d ^ 2 / m ≤
      (29 / 1000 : ℝ) * m := by
    apply (div_le_iff₀ hmpos).2
    nlinarith
  have hconstant : (38 / 100 : ℝ) * m + 608 / 1000 +
      (29 / 1000 : ℝ) * m ≤ (1 / 2 : ℝ) * m := by
    linarith
  linarith

theorem cochrane_estimate_implies_kernel_bound (m N : ℕ)
    (hm : 7 ≤ m) (hN : N % m ≠ 0) (F : ℝ)
    (hcochrane : F ≤
      (4 / Real.pi ^ 2 : ℝ) * m * Real.log m +
        (38 / 100 : ℝ) * m + 608 / 1000 +
        (116 / 1000 : ℝ) * (Nat.gcd m N) ^ 2 / m) :
    F ≤ (m : ℝ) * (1 + Real.log m) / 2 :=
  hcochrane.trans <|
    cochrane_bound_implies_half m (Nat.gcd m N) hm
      (twice_gcd_le_of_nonperiodic m N (by omega) hN)


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002CochraneThree.lean. -/
namespace AlgNTex_10_5_3

private theorem log_nat_ge_two (m : ℕ) (hm : 9 ≤ m) :
    (2 : ℝ) ≤ Real.log m := by
  have hexp : Real.exp (2 : ℝ) < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 : ℝ)]
  have hmreal : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  exact (Real.le_log_iff_exp_le hmpos).mpr (le_trans hexp.le hmreal)

theorem cochrane_three_lift_arithmetic (m d : ℕ) (F : ℝ)
    (hm : 9 ≤ m) (hd : 2 * d ≤ m)
    (hF : F ≤
      (4 / Real.pi ^ 2 : ℝ) * m * Real.log m +
        (38 / 100 : ℝ) * m + 608 / 1000 +
        (116 / 1000 : ℝ) * d ^ 2 / m) :
    4 * F ≤ (m : ℝ) * Real.sqrt 3 * (1 + Real.log m) := by
  have hmreal : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hdreal : (2 : ℝ) * d ≤ m := by exact_mod_cast hd
  have hdnonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog : (2 : ℝ) ≤ Real.log m := log_nat_ge_two m hm
  have hpipos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hcoef : (4 / Real.pi ^ 2 : ℝ) ≤ 406 / 1000 := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by
      convert Real.pi_gt_d2 using 1 <;> norm_num
    have hsq : (314 / 100 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    apply (div_le_iff₀ hpipos).2
    nlinarith
  have hd2 : (4 : ℝ) * d ^ 2 ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 2 * d)]
  have hfrac : (116 / 1000 : ℝ) * d ^ 2 / m ≤
      (29 / 1000 : ℝ) * m := by
    apply (div_le_iff₀ hmpos).2
    nlinarith
  have hmain :
      F ≤ (406 / 1000 : ℝ) * m * Real.log m +
        (409 / 1000 : ℝ) * m + 608 / 1000 := by
    have hlogprod : (0 : ℝ) ≤ (m : ℝ) * Real.log m := by positivity
    have hcoefpart := mul_le_mul_of_nonneg_right hcoef hlogprod
    nlinarith
  have hroot : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_nonneg (3 : ℝ)]
  have hlogprod : (0 : ℝ) ≤ (m : ℝ) * (1 + Real.log m) := by positivity
  have hrootprod := mul_le_mul_of_nonneg_left hroot hlogprod
  have hlower : (2 : ℝ) * m ≤ (m : ℝ) * Real.log m := by nlinarith
  nlinarith


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002SmallPrimeLift.lean. -/
open scoped ZMod
open Complex ZMod

namespace AlgNTex_10_5_3

theorem primitive_prime_extension_prefix_kernel_bound (q p N : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (hcop : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1) :
    ‖∑ n ∈ Finset.range N,
      (ψ.changeLevel (dvd_mul_right q p)) n‖ ≤
      ((p - 1 : ℕ) * Real.sqrt q) / (q * p : ℕ) *
        ∑ k ∈ (Finset.univ.erase (0 : ZMod (q * p))),
          ‖fourierKernel (q * p) N k‖ := by
  have hχne : ψ.changeLevel (dvd_mul_right q p) ≠ 1 := by
    intro he
    exact hψne ((DirichletCharacter.changeLevel_eq_one_iff (dvd_mul_right q p)).mp he)
  exact character_prefix_bound_of_fourier_bound
    (ψ.changeLevel (dvd_mul_right q p)) hχne N
    ((p - 1 : ℕ) * Real.sqrt q)
    (fun k hk => primitive_prime_extension_fourier_norm_le q p hp hcop ψ hψ k)

theorem primitive_prime_extension_sharp_of_kernel_bound (q p N : ℕ)
    [NeZero q] [NeZero p] [NeZero (q * p)]
    (hp : p.Prime) (hcop : q.Coprime p)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hcoef : ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt p)
    (hkernel :
      (∑ k ∈ (Finset.univ.erase (0 : ZMod (q * p))),
        ‖fourierKernel (q * p) N k‖) ≤
        (q * p : ℕ) * (1 + Real.log (q * p)) / 2) :
    ‖∑ n ∈ Finset.range N,
      (ψ.changeLevel (dvd_mul_right q p)) n‖ ≤
        Real.sqrt (q * p) * (1 + Real.log (q * p)) / 2 := by
  have hlog : 0 ≤ 1 + Real.log (q * p) := by
    have hm1 : (1 : ℝ) ≤ (q * p : ℕ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q * p)))
    have hlog0 : 0 ≤ Real.log (q * p) := by
      simpa only [Nat.cast_mul] using Real.log_nonneg hm1
    linarith
  have hmpos : (0 : ℝ) < (q * p : ℕ) := by
    exact_mod_cast NeZero.pos (q * p)
  have hprim := primitive_prime_extension_prefix_kernel_bound
    q p N hp hcop ψ hψ hψne
  calc
    _ ≤ ((p - 1 : ℕ) * Real.sqrt q) / (q * p : ℕ) *
      ∑ k ∈ (Finset.univ.erase (0 : ZMod (q * p))),
        ‖fourierKernel (q * p) N k‖ := hprim
    _ ≤ ((p - 1 : ℕ) * Real.sqrt q) / (q * p : ℕ) *
        ((q * p : ℕ) * (1 + Real.log (q * p)) / 2) :=
      mul_le_mul_of_nonneg_left hkernel (by positivity)
    _ = ((p - 1 : ℕ) * Real.sqrt q) *
        (1 + Real.log (q * p)) / 2 := by field_simp
    _ ≤ (Real.sqrt p * Real.sqrt q) *
        (1 + Real.log (q * p)) / 2 := by
      gcongr
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg q)]; ring

theorem primitive_two_extension_sharp_of_kernel_bound (q N : ℕ)
    [NeZero q] [NeZero (q * 2)]
    (hcop : q.Coprime 2)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel :
      (∑ k ∈ (Finset.univ.erase (0 : ZMod (q * 2))),
        ‖fourierKernel (q * 2) N k‖) ≤
        (q * 2 : ℕ) * (1 + Real.log (q * 2)) / 2) :
    ‖∑ n ∈ Finset.range N,
      (ψ.changeLevel (dvd_mul_right q 2)) n‖ ≤
        Real.sqrt (q * 2) * (1 + Real.log (q * 2)) / 2 := by
  have hcoef : (((2 - 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 : ℕ) := by
    norm_num
  exact primitive_prime_extension_sharp_of_kernel_bound
    q 2 N (by norm_num) hcop ψ hψ hψne hcoef hkernel

theorem primitive_three_extension_sharp_of_cochrane (q N : ℕ)
    [NeZero q] [NeZero (q * 3)]
    (hcop : q.Coprime 3)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hm : 9 ≤ q * 3) (hN : N % (q * 3) ≠ 0)
    (hcochrane :
      (∑ k ∈ (Finset.univ.erase (0 : ZMod (q * 3))),
        ‖fourierKernel (q * 3) N k‖) ≤
        (4 / Real.pi ^ 2 : ℝ) * (q * 3) * Real.log (q * 3) +
          (38 / 100 : ℝ) * (q * 3) + 608 / 1000 +
          (116 / 1000 : ℝ) * (Nat.gcd (q * 3) N) ^ 2 / (q * 3)) :
    ‖∑ n ∈ Finset.range N,
      (ψ.changeLevel (dvd_mul_right q 3)) n‖ ≤
        Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
  let F : ℝ := ∑ k ∈ (Finset.univ.erase (0 : ZMod (q * 3))),
    ‖fourierKernel (q * 3) N k‖
  have hF : 4 * F ≤ (q * 3 : ℕ) * Real.sqrt 3 *
      (1 + Real.log (q * 3)) := by
    convert cochrane_three_lift_arithmetic (q * 3) (Nat.gcd (q * 3) N) F hm
      (twice_gcd_le_of_nonperiodic (q * 3) N (by omega) hN)
      (by simpa only [F, Nat.cast_mul] using hcochrane) using 1 <;> push_cast <;> ring
  have hmpos : (0 : ℝ) < (q * 3 : ℕ) := by exact_mod_cast NeZero.pos (q * 3)
  have hqnonneg : (0 : ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hprefix := primitive_prime_extension_prefix_kernel_bound
    q 3 N (by norm_num) hcop ψ hψ hψne
  calc
    _ ≤ ((3 - 1 : ℕ) * Real.sqrt q) / (q * 3 : ℕ) * F := hprefix
    _ ≤ Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
      rw [Real.sqrt_mul (Nat.cast_nonneg q)]
      norm_num only [show (3 - 1 : ℕ) = 2 by decide]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hmpos).2
      nlinarith [mul_le_mul_of_nonneg_left hF hqnonneg]

theorem primitive_two_three_extension_sharp_of_kernel_bound (q N : ℕ)
    [NeZero q] [NeZero (q * 2)] [NeZero ((q * 2) * 3)]
    (hcop2 : q.Coprime 2) (hcop3 : (q * 2).Coprime 3)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel :
      (∑ k ∈ (Finset.univ.erase (0 : ZMod ((q * 2) * 3))),
        ‖fourierKernel ((q * 2) * 3) N k‖) ≤
        (((q * 2) * 3 : ℕ) : ℝ) *
          (1 + Real.log ((q * 2) * 3)) / 2) :
    ‖∑ n ∈ Finset.range N,
      ((ψ.changeLevel (dvd_mul_right q 2)).changeLevel
        (dvd_mul_right (q * 2) 3)) n‖ ≤
        Real.sqrt ((q * 2) * 3) *
          (1 + Real.log ((q * 2) * 3)) / 2 := by
  let ξ : DirichletCharacter ℂ ((q * 2) * 3) :=
    (ψ.changeLevel (dvd_mul_right q 2)).changeLevel
      (dvd_mul_right (q * 2) 3)
  have hχne : ξ ≠ 1 := by
    intro he
    have he2 := (DirichletCharacter.changeLevel_eq_one_iff
      (dvd_mul_right (q * 2) 3)).mp he
    exact hψne ((DirichletCharacter.changeLevel_eq_one_iff
      (dvd_mul_right q 2)).mp he2)
  have hcoeff (k : ZMod ((q * 2) * 3)) (hk : k ≠ 0) :
      ‖ZMod.dft (ξ : ZMod ((q * 2) * 3) → ℂ) k‖ ≤
        2 * Real.sqrt q :=
    primitive_two_three_fourier_norm_le q hcop2 hcop3 ψ hψ k
  have hC : 2 * Real.sqrt q ≤ Real.sqrt (((q * 2) * 3 : ℕ) : ℝ) := by
    have hsix : (2 : ℝ) ≤ Real.sqrt 6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sqrt_nonneg (6 : ℝ)]
    have hq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    calc
      _ ≤ Real.sqrt 6 * Real.sqrt q :=
        mul_le_mul_of_nonneg_right hsix hq
      _ = Real.sqrt (((q * 2) * 3 : ℕ) : ℝ) := by
        have hnat : (q * 2) * 3 = q * 6 := by omega
        rw [hnat]
        push_cast
        rw [Real.sqrt_mul (Nat.cast_nonneg q)]
        norm_num
        ring
  simpa only [ξ, Nat.cast_mul] using
    (character_sharp_of_fourier_and_kernel_bound ξ hχne N
      (2 * Real.sqrt q) hcoeff (by positivity) hC
      (by simpa only [Nat.cast_mul] using hkernel))


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/Conductor.lean. -/
namespace AlgNTex_10_5_3
 theorem character_from_conductor (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) :
    χ n = if Nat.Coprime n m then χ.primitiveCharacter n else 0 := by
  split_ifs with hn
  · let hu := ZMod.unitOfCoprime n hn
    have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level hu
    rw [χ.changeLevel_primitiveCharacter] at hh
    simpa [hu, ZMod.coe_unitOfCoprime, ZMod.cast_natCast χ.conductor_dvd_level] using hh
  · apply MulChar.map_nonunit
    simpa [ZMod.isUnit_iff_coprime] using hn
end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002ConductorSieve.lean. -/
namespace AlgNTex_10_5_3

private def multiplesCount (N p : ℕ) := if N = 0 then 0 else (N - 1) / p + 1

private theorem mul_lt_iff_lt_multiplesCount (N p j : ℕ) (hp : 0 < p) :
    p * j < N ↔ j < multiplesCount N p := by
  unfold multiplesCount
  by_cases hN : N = 0
  · simp [hN]
  · simp only [hN, ↓reduceIte]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    rw [mul_comm j p]
    omega

/-- In a finite prefix, the multiples of `p` are indexed by the ceiling of
`N / p`.  This exact reindexing is useful when a character is induced from a
smaller conductor. -/
private theorem sum_range_filter_dvd {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (p N : ℕ) (hp : 0 < p) :
    ∑ n ∈ (Finset.range N).filter (p ∣ ·), f n =
      ∑ j ∈ Finset.range (multiplesCount N p), f (p * j) := by
  apply Finset.sum_bij (fun n _ => n / p)
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hN, hpn⟩
    exact Finset.mem_range.mpr ((mul_lt_iff_lt_multiplesCount N p (n / p) hp).mp
      (by simpa [Nat.mul_div_cancel_left' hpn] using Finset.mem_range.mp hN))
  · intro a ha b hb he
    have hpa := (Finset.mem_filter.mp ha).2
    have hpb := (Finset.mem_filter.mp hb).2
    calc
      a = p * (a / p) := (Nat.mul_div_cancel_left' hpa).symm
      _ = p * (b / p) := by rw [he]
      _ = b := Nat.mul_div_cancel_left' hpb
  · intro j hj
    refine ⟨p * j, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr ((mul_lt_iff_lt_multiplesCount N p j hp).mpr
          (Finset.mem_range.mp hj))
      · exact dvd_mul_right p j
    · simp [Nat.mul_div_cancel_left j hp]
  · intro n hn
    simp [Nat.mul_div_cancel_left' (Finset.mem_filter.mp hn).2]

theorem sum_range_remove_multiples {α : Type*} [AddCommGroup α]
    (f : ℕ → α) (p N : ℕ) (hp : 0 < p) :
    ∑ n ∈ (Finset.range N).filter (¬ p ∣ ·), f n =
      (∑ n ∈ Finset.range N, f n) -
        (∑ j ∈ Finset.range (multiplesCount N p), f (p * j)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N)
    (p := fun n : ℕ => p ∣ n) (f := f)
  rw [sum_range_filter_dvd f p N hp] at hsplit
  exact eq_sub_of_add_eq' hsplit

theorem character_prefix_remove_multiples (q p N : ℕ) (hp : 0 < p)
    (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ)
    (hf : ∀ n, f n = if p ∣ n then 0 else χ n) :
    (∑ n ∈ Finset.range N, f n) =
      (∑ n ∈ Finset.range N, χ n) -
        χ p * (∑ j ∈ Finset.range (multiplesCount N p), χ j) := by
  simp_rw [hf]
  have hs :
      (∑ n ∈ Finset.range N, if p ∣ n then (0 : ℂ) else χ n) =
        ∑ n ∈ (Finset.range N).filter (¬ p ∣ ·), χ n := by
    simp [Finset.sum_ite]
  rw [hs, sum_range_remove_multiples (fun n => χ n) p N hp]
  congr 1
  have hm (j : ℕ) : χ (p * j) = χ p * χ j := by
    exact map_mul χ (p : ZMod q) (j : ZMod q)
  simp_rw [show ∀ j : ℕ, χ ((p * j : ℕ) : ZMod q) = χ p * χ j from
    fun j => by
      rw [show ((p * j : ℕ) : ZMod q) = (p : ZMod q) * (j : ZMod q) from
        Nat.cast_mul p j]
      exact hm j]
  exact (Finset.mul_sum (s := Finset.range (multiplesCount N p))
    (f := fun j : ℕ => χ j) (a := χ p)).symm

private theorem changeLevel_value (q m n : ℕ) [NeZero m]
    (hq : q ∣ m) (ξ : DirichletCharacter ℂ q) :
    (ξ.changeLevel hq) n = if n.Coprime m then ξ n else 0 := by
  split_ifs with hn
  · let hu := ZMod.unitOfCoprime n hn
    have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd ξ hq hu
    simpa [hu, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hq] using hh
  · apply MulChar.map_nonunit
    simpa [ZMod.isUnit_iff_coprime] using hn

theorem character_value_prime_extension (q m p : ℕ) [NeZero m]
    (ξ : DirichletCharacter ℂ q) (hp : p.Prime)
    (hm : m = q * p) (n : ℕ) :
    (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n =
      if p ∣ n then 0 else ξ n := by
  rw [changeLevel_value]
  have hc : n.Coprime m ↔ n.Coprime q ∧ ¬p ∣ n := by
    have hc' : n.Coprime (q * p) ↔ n.Coprime q ∧ ¬p ∣ n := by
      rw [Nat.coprime_mul_iff_right]
      simp [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    simpa only [← hm] using hc'
  by_cases hpn : p ∣ n
  · simp [hpn, hc]
  · by_cases hcn : n.Coprime q
    · simp [hpn, hc, hcn]
    · simp [hpn, hc, hcn]
      have hn : ¬IsUnit (n : ZMod q) := by
        simpa only [ZMod.isUnit_iff_coprime, Nat.coprime_comm] using hcn
      exact (MulChar.map_nonunit ξ hn).symm

theorem character_prefix_prime_extension (q m p N : ℕ) [NeZero m]
    (ξ : DirichletCharacter ℂ q) (hp : p.Prime)
    (hm : m = q * p) :
    (∑ n ∈ Finset.range N,
      (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n) =
      (∑ n ∈ Finset.range N, ξ n) -
        ξ p * (∑ j ∈ Finset.range (multiplesCount N p), ξ j) := by
  exact character_prefix_remove_multiples q p N hp.pos ξ
    (fun n : ℕ => (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n)
    (character_value_prime_extension q m p ξ hp hm)

theorem character_value_prime_lift (m p : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hm : m = χ.conductor * p) (n : ℕ) :
    χ n = if p ∣ n then 0 else χ.primitiveCharacter n := by
  rw [character_from_conductor]
  have hc : n.Coprime m ↔ n.Coprime χ.conductor ∧ ¬p ∣ n := by
    have hc' : n.Coprime (χ.conductor * p) ↔
        n.Coprime χ.conductor ∧ ¬p ∣ n := by
      rw [Nat.coprime_mul_iff_right]
      simp [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    simpa only [← hm] using hc'
  by_cases hpn : p ∣ n
  · simp [hpn, hc]
  · by_cases hcn : n.Coprime χ.conductor
    · simp [hpn, hc, hcn]
    · simp [hpn, hc, hcn]
      have hn : ¬IsUnit (n : ZMod χ.conductor) := by
        simpa only [ZMod.isUnit_iff_coprime, Nat.coprime_comm] using hcn
      exact (MulChar.map_nonunit χ.primitiveCharacter hn).symm

theorem character_prefix_prime_lift (m p N : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hm : m = χ.conductor * p) :
    (∑ n ∈ Finset.range N, χ n) =
      (∑ n ∈ Finset.range N, χ.primitiveCharacter n) -
        χ.primitiveCharacter p *
          (∑ j ∈ Finset.range (multiplesCount N p), χ.primitiveCharacter j) := by
  exact character_prefix_remove_multiples χ.conductor p N hp.pos
    χ.primitiveCharacter (fun n : ℕ => χ n)
    (character_value_prime_lift m p χ hp hm)

theorem character_prefix_prime_lift_norm (m p N : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hm : m = χ.conductor * p) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      ‖∑ n ∈ Finset.range N, χ.primitiveCharacter n‖ +
        ‖∑ j ∈ Finset.range (multiplesCount N p), χ.primitiveCharacter j‖ := by
  rw [character_prefix_prime_lift m p N χ hp hm]
  calc
    _ ≤ ‖∑ n ∈ Finset.range N, χ.primitiveCharacter n‖ +
      ‖χ.primitiveCharacter p *
        ∑ j ∈ Finset.range (multiplesCount N p), χ.primitiveCharacter j‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      gcongr
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (χ.primitiveCharacter.norm_le_one (p : ZMod χ.conductor))

private theorem two_conductor_bounds_le_lift (q p : ℕ)
    (hq : 1 ≤ q) (hp : 4 ≤ p) :
    2 * (Real.sqrt q * (1 + Real.log q) / 2) ≤
      Real.sqrt (q * p) * (1 + Real.log (q * p)) / 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hq)
  have hppos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hp)
  have hqle : (q : ℝ) ≤ q * p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    nlinarith
  have hlog : Real.log q ≤ Real.log (q * p) := Real.log_le_log hqpos hqle
  have hlognonneg : (0 : ℝ) ≤ 1 + Real.log q := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hh := Real.log_nonneg hq1
    linarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt p := by
    have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [Real.sq_sqrt (le_of_lt hppos), Real.sqrt_nonneg p]
  rw [Real.sqrt_mul (le_of_lt hqpos)]
  have h1 : 2 * (Real.sqrt q * (1 + Real.log q)) ≤
      Real.sqrt q * Real.sqrt p * (1 + Real.log q) := by
    calc
      _ = (Real.sqrt q * (1 + Real.log q)) * 2 := by ring
      _ ≤ (Real.sqrt q * (1 + Real.log q)) * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = _ := by ring
  have h2 : Real.sqrt q * Real.sqrt p * (1 + Real.log q) ≤
      Real.sqrt q * Real.sqrt p * (1 + Real.log (q * p)) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem sharp_bound_prime_extension (q m p N : ℕ) [NeZero m]
    (ξ : DirichletCharacter ℂ q) (hp : p.Prime) (hp4 : 4 ≤ p)
    (hm : m = q * p)
    (hξ : ∀ K : ℕ,
      ‖∑ n ∈ Finset.range K, ξ n‖ ≤
        Real.sqrt q * (1 + Real.log q) / 2) :
    ‖∑ n ∈ Finset.range N,
      (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n‖ ≤
        Real.sqrt m * (1 + Real.log m) / 2 := by
  have hqpos : 1 ≤ q := by
    have hmpos : m ≠ 0 := NeZero.ne m
    rw [hm] at hmpos
    exact Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hmpos)
  have hsum := character_prefix_prime_extension q m p N ξ hp hm
  have hB := two_conductor_bounds_le_lift q p hqpos hp4
  have hnorm :
      ‖∑ n ∈ Finset.range N,
        (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n‖ ≤
      ‖∑ n ∈ Finset.range N, ξ n‖ +
        ‖∑ j ∈ Finset.range (multiplesCount N p), ξ j‖ := by
    rw [hsum]
    calc
      _ ≤ ‖∑ n ∈ Finset.range N, ξ n‖ +
        ‖ξ p * ∑ j ∈ Finset.range (multiplesCount N p), ξ j‖ := norm_sub_le _ _
      _ ≤ _ := by
        gcongr
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one (p : ZMod q))
  calc
    _ ≤ ‖∑ n ∈ Finset.range N, ξ n‖ +
      ‖∑ j ∈ Finset.range (multiplesCount N p), ξ j‖ := hnorm
    _ ≤ 2 * (Real.sqrt q * (1 + Real.log q) / 2) := by
      linarith [hξ N, hξ (multiplesCount N p)]
    _ ≤ Real.sqrt (q * p) * (1 + Real.log (q * p)) / 2 := hB
    _ = _ := by
      have hcast : (m : ℝ) = (q : ℝ) * p := by exact_mod_cast hm
      rw [hcast]

theorem sharp_bound_old_prime_extension (q m p N : ℕ) [NeZero m]
    (ξ : DirichletCharacter ℂ q) (hp : p.Prime)
    (hpold : p ∣ q) (hm : m = q * p)
    (hξ : ‖∑ n ∈ Finset.range N, ξ n‖ ≤
      Real.sqrt q * (1 + Real.log q) / 2) :
    ‖∑ n ∈ Finset.range N,
      (ξ.changeLevel (m := m) (by simpa [hm] using dvd_mul_right q p)) n‖ ≤
        Real.sqrt m * (1 + Real.log m) / 2 := by
  have hpzero : ξ (p : ZMod q) = 0 := by
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_refl p) hpold
  have hprefix := character_prefix_prime_extension q m p N ξ hp hm
  rw [hpzero, zero_mul, sub_zero] at hprefix
  rw [hprefix]
  have hqpos : (0 : ℝ) < q := by
    have hmq : q ≠ 0 := by
      have hh : m ≠ 0 := NeZero.ne m
      rw [hm] at hh
      exact left_ne_zero_of_mul hh
    exact_mod_cast Nat.pos_of_ne_zero hmq
  have hqle : (q : ℝ) ≤ m := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hcast : (m : ℝ) = q * p := by exact_mod_cast hm
    rw [hcast]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hqle
  have hlog := Real.log_le_log hqpos hqle
  have hlognonneg : (0 : ℝ) ≤ 1 + Real.log q := by
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast (ne_of_gt hqpos))
    linarith [Real.log_nonneg hq1]
  calc
    _ ≤ Real.sqrt q * (1 + Real.log q) / 2 := hξ
    _ ≤ Real.sqrt m * (1 + Real.log q) / 2 := by gcongr
    _ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by gcongr

theorem sharp_bound_prime_lift_of_conductor_bound (m p N : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hp4 : 4 ≤ p) (hm : m = χ.conductor * p)
    (hprim : ∀ K : ℕ,
      ‖∑ n ∈ Finset.range K, χ.primitiveCharacter n‖ ≤
        Real.sqrt χ.conductor * (1 + Real.log χ.conductor) / 2) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  have hcpos : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr
    (χ.conductor_ne_zero (NeZero.ne m))
  have hsum := character_prefix_prime_lift_norm m p N χ hp hm
  have hB := two_conductor_bounds_le_lift χ.conductor p hcpos hp4
  calc
    _ ≤ ‖∑ n ∈ Finset.range N, χ.primitiveCharacter n‖ +
      ‖∑ j ∈ Finset.range (multiplesCount N p), χ.primitiveCharacter j‖ := hsum
    _ ≤ 2 * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor) / 2) := by
      linarith [hprim N, hprim (multiplesCount N p)]
    _ ≤ Real.sqrt (χ.conductor * p) * (1 + Real.log (χ.conductor * p)) / 2 := hB
    _ = _ := by
      have hcast : (m : ℝ) = (χ.conductor : ℝ) * p := by exact_mod_cast hm
      rw [hcast]

theorem character_prefix_prime_lift_of_old_prime (m p N : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hm : m = χ.conductor * p) (hpold : p ∣ χ.conductor) :
    (∑ n ∈ Finset.range N, χ n) =
      ∑ n ∈ Finset.range N, χ.primitiveCharacter n := by
  rw [character_prefix_prime_lift m p N χ hp hm]
  have hn : ¬IsUnit (p : ZMod χ.conductor) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_refl p) hpold
  rw [MulChar.map_nonunit χ.primitiveCharacter hn]
  simp

theorem sharp_bound_prime_lift_of_old_prime (m p N : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime)
    (hm : m = χ.conductor * p) (hpold : p ∣ χ.conductor)
    (hprim : ‖∑ n ∈ Finset.range N, χ.primitiveCharacter n‖ ≤
      Real.sqrt χ.conductor * (1 + Real.log χ.conductor) / 2) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  rw [character_prefix_prime_lift_of_old_prime m p N χ hp hm hpold]
  have hcpos : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr
    (χ.conductor_ne_zero (NeZero.ne m))
  have hcle : χ.conductor ≤ m := by
    have hh : χ.conductor ≤ χ.conductor * p := Nat.le_mul_of_pos_right _ hp.pos
    simpa only [← hm] using hh
  have hrle : (χ.conductor : ℝ) ≤ m := by exact_mod_cast hcle
  have hrpos : (0 : ℝ) < χ.conductor := by exact_mod_cast hcpos
  have hlog : Real.log χ.conductor ≤ Real.log m := Real.log_le_log hrpos hrle
  have hlognonneg : 0 ≤ 1 + Real.log χ.conductor := by
    have h1 : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast hcpos
    linarith [Real.log_nonneg h1]
  have hsqrt : Real.sqrt χ.conductor ≤ Real.sqrt m := Real.sqrt_le_sqrt hrle
  calc
    _ ≤ Real.sqrt χ.conductor * (1 + Real.log χ.conductor) / 2 := hprim
    _ ≤ Real.sqrt m * (1 + Real.log χ.conductor) / 2 := by
      gcongr
    _ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by
      gcongr


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002Floor.lean. -/
namespace AlgNTex_10_5_3

theorem norm_sum_le_floor_half_period (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ ((m / 2 : ℕ) : ℝ) := by
  rw [sum_range_mod m χ hχ N]
  have hN : N % m < m := Nat.mod_lt _ (NeZero.pos m)
  have ha := norm_sum_range_le m χ (N % m)
  have hb := norm_sum_range_le_complement m χ hχ (N % m) hN.le
  have hm : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
  rcases hm with hm | hm
  · by_cases hsmall : N % m ≤ m / 2
    · exact ha.trans (by exact_mod_cast hsmall)
    · have hlarge : m - N % m ≤ m / 2 := by omega
      calc
        _ ≤ (m : ℝ) - ((N % m : ℕ) : ℝ) := hb
        _ = ((m - N % m : ℕ) : ℝ) := by rw [Nat.cast_sub hN.le]
        _ ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hlarge
  · by_cases hsmall : N % m ≤ m / 2
    · exact ha.trans (by exact_mod_cast hsmall)
    · have hlarge : m - N % m ≤ m / 2 := by omega
      calc
        _ ≤ (m : ℝ) - ((N % m : ℕ) : ℝ) := hb
        _ = ((m - N % m : ℕ) : ℝ) := by rw [Nat.cast_sub hN.le]
        _ ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hlarge

private lemma floor_log_lower (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (k : ℝ) * (0.6931471803 : ℝ) + 2 * r / (r + 2) ≤
      Real.log ((2 : ℝ) ^ k * (1 + r)) := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hr' := Real.le_log_one_add_of_nonneg hr
  nlinarith

private theorem bound_thirteen :
    ((13 / 2 : ℕ) : ℝ) ≤ Real.sqrt 13 * (1 + Real.log 13) / 2 := by
  have hlog := floor_log_lower 3 (5 / 8) (by norm_num)
  norm_num at hlog ⊢
  have hsqrt : (18 / 5 : ℝ) ≤ Real.sqrt 13 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (13 : ℝ) by norm_num), Real.sqrt_nonneg (13 : ℝ)]
  have hl : (5 / 2 : ℝ) ≤ Real.log 13 := by
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (sub_nonneg.mpr hl)]

private theorem bound_fifteen :
    ((15 / 2 : ℕ) : ℝ) ≤ Real.sqrt 15 * (1 + Real.log 15) / 2 := by
  have hlog := floor_log_lower 3 (7 / 8) (by norm_num)
  norm_num at hlog ⊢
  have hsqrt : (387 / 100 : ℝ) ≤ Real.sqrt 15 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (15 : ℝ) by norm_num), Real.sqrt_nonneg (15 : ℝ)]
  have hl : (268 / 100 : ℝ) ≤ Real.log 15 := by
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (sub_nonneg.mpr hl)]

private theorem bound_fourteen :
    (6 : ℝ) ≤ Real.sqrt 14 * (1 + Real.log 14) / 2 := by
  have hlog := floor_log_lower 3 (3 / 4) (by norm_num)
  norm_num at hlog ⊢
  have hsqrt : (37 / 10 : ℝ) ≤ Real.sqrt 14 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (14 : ℝ) by norm_num), Real.sqrt_nonneg (14 : ℝ)]
  have hl : (26 / 10 : ℝ) ≤ Real.log 14 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (sub_nonneg.mpr hl)]

private theorem norm_sum_fourteen_le_six (χ : DirichletCharacter ℂ 14)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ 6 := by
  rw [sum_range_mod 14 χ hχ]
  let q := N % 14
  have hq : q < 14 := Nat.mod_lt N (by decide)
  by_cases hq0 : q = 0
  · simp [q, hq0]
  by_cases hq7 : q ≤ 7
  · have hqpos : 1 ≤ q := by omega
    have hsum : (∑ n ∈ Finset.range q, χ n) =
        ∑ i ∈ Finset.range (q - 1), χ (1 + i) := by
      conv_lhs => rw [← Nat.add_sub_of_le hqpos]
      rw [Finset.sum_range_add]
      have hz : χ (0 : ZMod 14) = 0 := χ.map_zero' (by decide)
      simp [hz]
    change ‖∑ n ∈ Finset.range q, χ n‖ ≤ 6
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ Finset.range (q - 1), ‖χ (1 + i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (q - 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => χ.norm_le_one _)
      _ = (q - 1 : ℕ) := by simp
      _ ≤ 6 := by exact_mod_cast (show q - 1 ≤ 6 by omega)
  · have hc := norm_sum_range_le_complement 14 χ hχ q hq.le
    change ‖∑ n ∈ Finset.range q, χ n‖ ≤ 6
    calc
      _ ≤ (14 : ℝ) - (q : ℝ) := hc
      _ = ((14 - q : ℕ) : ℝ) := by norm_num [Nat.cast_sub hq.le]
      _ ≤ 6 := by exact_mod_cast (show 14 - q ≤ 6 by omega)

theorem norm_sum_sharp_for_fourteen (χ : DirichletCharacter ℂ 14)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt 14 * (1 + Real.log 14) / 2 :=
  (norm_sum_fourteen_le_six χ hχ N).trans bound_fourteen

theorem norm_sum_sharp_for_thirteen_or_fifteen (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ)
    (hm : m = 13 ∨ m = 15) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤ Real.sqrt m * (1 + Real.log m) / 2 := by
  have h := norm_sum_le_floor_half_period m χ hχ N
  rcases hm with rfl | rfl
  · exact h.trans bound_thirteen
  · exact h.trans bound_fifteen

end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002-up-to-15.lean. -/
namespace AlgNTex_10_5_3

theorem sharp_prefix_of_modulus_le_fifteen (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ)
    (hm : m ≤ 15) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  by_cases hm12 : m ≤ 12
  · exact sharp_prefix_of_small_modulus m χ hχ N hm12
  have hcases : m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases hcases with h13 | h14 | h15
  · simpa only [h13] using
      norm_sum_sharp_for_thirteen_or_fifteen m χ hχ N (Or.inl h13)
  · subst m
    exact norm_sum_sharp_for_fourteen χ hχ N
  · simpa only [h15] using
      norm_sum_sharp_for_thirteen_or_fifteen m χ hχ N (Or.inr h15)

theorem target_of_modulus_le_fifteen (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ)
    (hm : m ≤ 15) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  by_cases hm12 : m ≤ 12
  · exact target_of_small_modulus m χ hχ x hm12
  have hm_cases : m = 13 ∨ m = 14 ∨ m = 15 := by omega
  by_cases hx : 0 ≤ Int.floor x
  · rw [reduce_integer_sum m χ hχ x hx]
    rcases hm_cases with rfl | rfl | rfl
    · exact norm_sum_sharp_for_thirteen_or_fifteen 13 χ hχ _ (Or.inl rfl)
    · exact norm_sum_sharp_for_fourteen χ hχ _
    · exact norm_sum_sharp_for_thirteen_or_fifteen 15 χ hχ _ (Or.inr rfl)
  · have he : Finset.Icc (0 : ℤ) (Int.floor x) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [he]
    simp only [Finset.sum_empty, norm_zero]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
    have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
    positivity

end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002SmallFactorization.lean. -/
namespace AlgNTex_10_5_3

private theorem peel_prime (q r p : ℕ) (hp : p.Prime) (hr : r ≠ 0) :
    ∃ t s : ℕ, (t = 1 ∨ t = p) ∧ r = t * s ∧
      (p ∣ s → p ∣ q * t) := by
  by_cases hpr : p ∣ r
  · refine ⟨p, r / p, Or.inr rfl, ?_, ?_⟩
    · exact (Nat.mul_div_cancel_left' hpr).symm
    · intro _
      exact dvd_mul_left p q
  · refine ⟨1, r, Or.inl rfl, by simp, ?_⟩
    intro hps
    exact (hpr hps).elim

/-- Remove one new factor of 2 and 3 from a conductor multiplier.  Every
remaining prime is already in the enlarged base modulus or is at least five. -/
theorem small_prime_factorization (q r : ℕ) (hr : r ≠ 0) :
    ∃ t₂ t₃ s : ℕ,
      (t₂ = 1 ∨ t₂ = 2) ∧ (t₃ = 1 ∨ t₃ = 3) ∧
      r = (t₂ * t₃) * s ∧
      (∀ p : ℕ, p.Prime → p ∣ s → p ∣ q * t₂ * t₃ ∨ 4 ≤ p) := by
  obtain ⟨t₂, u, ht₂, hru, h₂⟩ := peel_prime q r 2 (by norm_num) hr
  have hu : u ≠ 0 := by
    intro he
    simp [he] at hru
    exact hr hru
  obtain ⟨t₃, s, ht₃, hus, h₃⟩ :=
    peel_prime (q * t₂) u 3 (by norm_num) hu
  refine ⟨t₂, t₃, s, ht₂, ht₃, ?_, ?_⟩
  · rw [hru, hus]
    ring
  · intro p hp hps
    by_cases hp4 : 4 ≤ p
    · exact Or.inr hp4
    · have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le
        omega
      rcases hp23 with rfl | rfl
      · apply Or.inl
        have h₂u : 2 ∣ u := by
          rw [hus]
          exact dvd_mul_of_dvd_right hps t₃
        exact dvd_mul_of_dvd_left (h₂ h₂u) t₃
      · exact Or.inl (h₃ hps)


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002SafeMultiplier.lean. -/
namespace AlgNTex_10_5_3

/-! Repeated conductor primes do not change the character values.  A genuinely
new prime at least five costs a factor two, which is absorbed by its square
root.  This packages those two steps for an arbitrary multiplier. -/

private theorem safe_multiplier_aux (r : ℕ) :
    ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
      1 < r →
      (∀ p : ℕ, p.Prime → p ∣ r → p ∣ q ∨ 4 ≤ p) →
      (∀ K : ℕ,
        ‖∑ n ∈ Finset.range K, ξ n‖ ≤
          Real.sqrt q * (1 + Real.log q) / 2) →
      ∀ N : ℕ,
        ‖∑ n ∈ Finset.range N,
          (ξ.changeLevel (dvd_mul_right q r)) n‖ ≤
            Real.sqrt (q * r) * (1 + Real.log (q * r)) / 2 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro q hq ξ hr2 hsafe hξ N
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    let s := r / p
    have hrs : r = s * p := by
      dsimp [s]
      simpa only [mul_comm] using (Nat.mul_div_cancel_left' hpr).symm
    have hspos : 0 < s := by nlinarith [hrs, hp.pos]
    have hpor : p ∣ q ∨ 4 ≤ p := hsafe p hp hpr
    haveI : NeZero (q * r) := ⟨mul_ne_zero (NeZero.ne q) (by omega)⟩
    by_cases hs1 : s = 1
    · have hrp : r = p := by simpa [hs1] using hrs
      rcases hpor with hpq | hp4
      · have hstep := sharp_bound_old_prime_extension q (q * r) p N ξ hp hpq
          (by rw [hrp]) (hξ N)
        simpa only [hrp, Nat.cast_mul] using hstep
      · have hstep := sharp_bound_prime_extension q (q * r) p N ξ hp hp4
          (by rw [hrp]) hξ
        simpa only [hrp, Nat.cast_mul] using hstep
    · have hslt : s < r := by nlinarith [hrs, hp.two_le]
      have hs2 : 1 < s := by omega
      have hsafe_s : ∀ t : ℕ, t.Prime → t ∣ s → t ∣ q ∨ 4 ≤ t := by
        intro t ht hts
        apply hsafe t ht
        rw [hrs]
        exact dvd_mul_of_dvd_left hts p
      letI : NeZero (q * s) := ⟨mul_ne_zero (NeZero.ne q) (Nat.ne_of_gt hspos)⟩
      let ξs : DirichletCharacter ℂ (q * s) :=
        ξ.changeLevel (dvd_mul_right q s)
      have hsbound := ih s hslt q ξ hs2 hsafe_s hξ
      have hsbound' : ∀ K : ℕ,
          ‖∑ n ∈ Finset.range K, ξs n‖ ≤
            Real.sqrt ((q * s : ℕ) : ℝ) *
              (1 + Real.log ((q * s : ℕ) : ℝ)) / 2 := by
        intro K
        simpa only [ξs, Nat.cast_mul] using hsbound K
      have hpqs : p ∣ q * s ∨ 4 ≤ p := by
        rcases hpor with hpq | hp4
        · exact Or.inl (dvd_mul_of_dvd_left hpq s)
        · exact Or.inr hp4
      have hstep :
          ‖∑ n ∈ Finset.range N,
            (ξs.changeLevel (m := q * r)
              (by rw [hrs]; simpa only [mul_assoc] using dvd_mul_right (q * s) p)) n‖ ≤
            Real.sqrt (q * r) * (1 + Real.log (q * r)) / 2 := by
        rcases hpqs with hpold | hp4
        · simpa only [Nat.cast_mul] using
            (sharp_bound_old_prime_extension (q * s) (q * r) p N ξs hp hpold
              (by rw [hrs]; ring) (hsbound' N))
        · simpa only [Nat.cast_mul] using
            (sharp_bound_prime_extension (q * s) (q * r) p N ξs hp hp4
              (by rw [hrs]; ring) hsbound')
      have hchar :
          ξ.changeLevel (dvd_mul_right q r) =
            ξs.changeLevel (m := q * r)
              (by rw [hrs]; simpa only [mul_assoc] using dvd_mul_right (q * s) p) := by
        rw [DirichletCharacter.changeLevel_trans]
      simpa only [hchar, Nat.cast_mul] using hstep

theorem sharp_bound_safe_multiplier (q r : ℕ) [NeZero q]
    (ξ : DirichletCharacter ℂ q) (hr2 : 1 < r)
    (hsafe : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ q ∨ 4 ≤ p)
    (hξ : ∀ K : ℕ,
      ‖∑ n ∈ Finset.range K, ξ n‖ ≤
        Real.sqrt q * (1 + Real.log q) / 2)
    (N : ℕ) :
    ‖∑ n ∈ Finset.range N,
      (ξ.changeLevel (dvd_mul_right q r)) n‖ ≤
        Real.sqrt (q * r) * (1 + Real.log (q * r)) / 2 :=
  safe_multiplier_aux r q ξ hr2 hsafe hξ N


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002ConductorDecomposition.lean. -/
namespace AlgNTex_10_5_3

private theorem changeLevel_prefix_bound_congr (q m n N : ℕ)
    (ξ : DirichletCharacter ℂ q) (hqm : q ∣ m) (hqn : q ∣ n)
    (hmn : m = n) (B : ℝ)
    (h : ‖∑ k ∈ Finset.range N, (ξ.changeLevel hqm) k‖ ≤ B) :
    ‖∑ k ∈ Finset.range N, (ξ.changeLevel hqn) k‖ ≤ B := by
  subst n
  exact h

/-- A bound for the four possible small-prime bases extends to any multiplier.
The first two factors record whether 2 and 3 have appeared at least once;
all remaining prime factors are handled by `sharp_bound_safe_multiplier`. -/
theorem sharp_bound_of_small_prime_bases (q r : ℕ) [NeZero q]
    (hr : r ≠ 0) (ξ : DirichletCharacter ℂ q)
    (hbase : ∀ t₂ t₃ : ℕ,
      (t₂ = 1 ∨ t₂ = 2) → (t₃ = 1 ∨ t₃ = 3) →
      ∀ (hb : q * (t₂ * t₃) ≠ 0) (K : ℕ),
      ‖∑ n ∈ Finset.range K,
        (ξ.changeLevel (dvd_mul_right q (t₂ * t₃))) n‖ ≤
        Real.sqrt (q * (t₂ * t₃)) *
          (1 + Real.log (q * (t₂ * t₃))) / 2)
    (N : ℕ) :
    ‖∑ n ∈ Finset.range N,
      (ξ.changeLevel (dvd_mul_right q r)) n‖ ≤
      Real.sqrt (q * r) * (1 + Real.log (q * r)) / 2 := by
  obtain ⟨t₂, t₃, s, ht₂, ht₃, hrs, hsafe⟩ :=
    small_prime_factorization q r hr
  let b := q * (t₂ * t₃)
  have hb : b ≠ 0 := by
    have hqr : q * r ≠ 0 := mul_ne_zero (NeZero.ne q) hr
    rw [hrs] at hqr
    dsimp [b]
    exact left_ne_zero_of_mul (by simpa only [mul_assoc] using hqr)
  have hs : s ≠ 0 := by
    intro he
    simp [he] at hrs
    exact hr hrs
  letI : NeZero b := ⟨hb⟩
  letI : NeZero (q * r) := ⟨mul_ne_zero (NeZero.ne q) hr⟩
  let η : DirichletCharacter ℂ b :=
    ξ.changeLevel (dvd_mul_right q (t₂ * t₃))
  have hη : ∀ K : ℕ,
      ‖∑ n ∈ Finset.range K, η n‖ ≤
        Real.sqrt b * (1 + Real.log b) / 2 := by
    intro K
    simpa only [η, b, Nat.cast_mul] using hbase t₂ t₃ ht₂ ht₃ hb K
  by_cases hs1 : s = 1
  · subst s
    simp only [mul_one] at hrs
    subst r
    simpa only [η, b, Nat.cast_mul] using hη N
  · have hs2 : 1 < s := by omega
    have hsafe' : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ b ∨ 4 ≤ p := by
      intro p hp hps
      simpa only [b, mul_assoc] using hsafe p hp hps
    have hstep := sharp_bound_safe_multiplier b s η hs2 hsafe' hη N
    have hbdvd : b ∣ q * r := by
      rw [hrs]
      simpa only [b, mul_assoc] using (dvd_mul_right b s)
    have hchar : ξ.changeLevel (dvd_mul_right q r) =
        η.changeLevel hbdvd := by
      rw [DirichletCharacter.changeLevel_trans]
    rw [hchar]
    have hmod : b * s = q * r := by simp [b, hrs, mul_assoc]
    have ht := changeLevel_prefix_bound_congr b (b * s) (q * r) N η
      (dvd_mul_right b s) hbdvd hmod
      (Real.sqrt (b * s) * (1 + Real.log (b * s)) / 2) hstep
    convert ht using 1 <;> simp only [hrs, b, Nat.cast_mul] <;> ring


/-- Reduce an arbitrary character to the four small-prime base estimates
for its primitive character. -/
theorem sharp_bound_of_conductor_small_bases (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m)
    (hbase : ∀ t₂ t₃ : ℕ,
      (t₂ = 1 ∨ t₂ = 2) → (t₃ = 1 ∨ t₃ = 3) →
      ∀ (hb : χ.conductor * (t₂ * t₃) ≠ 0) (K : ℕ),
      ‖∑ n ∈ Finset.range K,
        (χ.primitiveCharacter.changeLevel
          (dvd_mul_right χ.conductor (t₂ * t₃))) n‖ ≤
        Real.sqrt (χ.conductor * (t₂ * t₃)) *
          (1 + Real.log (χ.conductor * (t₂ * t₃))) / 2)
    (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  let q := χ.conductor
  let r := m / q
  have hq : q ≠ 0 := χ.conductor_ne_zero (NeZero.ne m)
  have hqr : q * r = m := by
    dsimp [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel χ.conductor_dvd_level
  have hr : r ≠ 0 := by
    intro he
    simp [he] at hqr
    exact (NeZero.ne m) hqr.symm
  letI : NeZero q := ⟨hq⟩
  have hprefix := sharp_bound_of_small_prime_bases q r hr
    χ.primitiveCharacter (by simpa only [q] using hbase) N
  have htransfer := changeLevel_prefix_bound_congr q (q * r) m N
    χ.primitiveCharacter (dvd_mul_right q r) χ.conductor_dvd_level hqr
    (Real.sqrt (q * r) * (1 + Real.log (q * r)) / 2) hprefix
  simpa only [q, ← Nat.cast_mul, hqr,
    DirichletCharacter.changeLevel_primitiveCharacter] using htransfer


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002IntervalTransfer.lean. -/
namespace AlgNTex_10_5_3

/-- Transfer a uniform prefix estimate to the integer interval in the benchmark. -/
theorem interval_bound_of_prefix_bound (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤ B := by
  by_cases hx : 0 ≤ Int.floor x
  · rw [reduce_integer_sum m χ hχ x hx]
    exact hprefix _
  · have hempty : Finset.Icc (0 : ℤ) (Int.floor x) = ∅ :=
      Finset.Icc_eq_empty_of_lt (lt_of_not_ge hx)
    simp [hempty, hB]

end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002FinalReduction.lean. -/
namespace AlgNTex_10_5_3

/-- The exact benchmark follows from the four small-prime conductor base
estimates, uniformly over natural prefixes. -/
theorem polya_vinogradov_of_small_prime_bases (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ)
    (hbase : ∀ t₂ t₃ : ℕ,
      (t₂ = 1 ∨ t₂ = 2) → (t₃ = 1 ∨ t₃ = 3) →
      ∀ (hb : χ.conductor * (t₂ * t₃) ≠ 0) (K : ℕ),
      ‖∑ n ∈ Finset.range K,
        (χ.primitiveCharacter.changeLevel
          (dvd_mul_right χ.conductor (t₂ * t₃))) n‖ ≤
        Real.sqrt (χ.conductor * (t₂ * t₃)) *
          (1 + Real.log (χ.conductor * (t₂ * t₃))) / 2) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  have hm1 : (1 : ℝ) ≤ m := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hB : 0 ≤ Real.sqrt m * (1 + Real.log m) / 2 := by
    positivity
  exact interval_bound_of_prefix_bound m χ hχ x _ hB
    (sharp_bound_of_conductor_small_bases m χ hbase)


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002CosineBound.lean. -/
namespace AlgNTex_10_5_3

/-- The cosine harmonic polynomial in Cochrane's sine-sum estimate. -/
noncomputable def cosineHarmonic (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.cos ((j + 1 : ℕ) * x) / (j + 1 : ℝ)

private theorem cosineHarmonic_pi (n : ℕ) :
    cosineHarmonic n Real.pi =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ) := by
  unfold cosineHarmonic
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_nat_mul_pi]

private theorem alternating_harmonic_integral (n : ℕ) :
    (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)) =
      -(∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range n, (-t) ^ j) := by
  rw [intervalIntegral.integral_finset_sum (fun j _ =>
    (by fun_prop : Continuous (fun t : ℝ => (-t) ^ j)).intervalIntegrable 0 1)]
  simp_rw [show ∀ j : ℕ, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ) =
      -(∫ t in (0 : ℝ)..1, (-t) ^ j) from by
        intro j
        have hfun : (fun t : ℝ => (-t) ^ j) =
            (fun t : ℝ => (-1 : ℝ) ^ j * t ^ j) := by
          funext t
          rw [neg_eq_neg_one_mul, mul_pow]
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
        rw [pow_succ]
        ring]
  rw [Finset.sum_neg_distrib]

private theorem odd_geom_sum (n : ℕ) (hn : Odd n) (t : ℝ) (ht : 0 ≤ t) :
    (∑ j ∈ Finset.range n, (-t) ^ j) = (1 + t ^ n) / (1 + t) := by
  have hden : 1 + t ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  have hgeom := geom_sum_mul (-t) n
  rw [neg_pow, hn.neg_one_pow] at hgeom
  ring_nf at hgeom ⊢
  linarith

private theorem inv_one_add_intervalIntegrable :
    IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹)
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀ (by fun_prop)
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  linarith [ht'.1]

private theorem integral_one_add_inv :
    (∫ t in (0 : ℝ)..1, (1 + t)⁻¹) = Real.log 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.log (1 + t))
      (f' := fun t : ℝ => (1 + t)⁻¹)
      (a := (0 : ℝ)) (b := 1)
      (by
        intro t ht
        have ht0 : 0 ≤ t := by
          have hmem : t ∈ Set.uIcc (0 : ℝ) 1 := ht
          simp only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Icc] at hmem
          exact hmem.1
        convert (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t
          ((hasDerivAt_const t 1).add (hasDerivAt_id t)) using 1 <;> ring)
      inv_one_add_intervalIntegrable
  convert h using 1 <;> norm_num

private theorem alternating_harmonic_odd_lower (n : ℕ) (hn : Odd n) :
    -Real.log 2 - 1 / (n + 1 : ℝ) ≤
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ) := by
  rw [alternating_harmonic_integral]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (∑ j ∈ Finset.range n, (-t) ^ j) ≤ (1 + t)⁻¹ + t ^ n := by
    rw [odd_geom_sum n hn t ht.1]
    have hp : 0 ≤ t ^ n := pow_nonneg ht.1 _
    have hden : 0 < 1 + t := by linarith [ht.1]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hden).2
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    nlinarith [mul_nonneg hp ht.1]
  have hInt := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => ∑ j ∈ Finset.range n, (-t) ^ j)
    (g := fun t : ℝ => (1 + t)⁻¹ + t ^ n)
    (μ := MeasureTheory.volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by exact (by fun_prop : Continuous
      (fun t : ℝ => ∑ j ∈ Finset.range n, (-t) ^ j)).intervalIntegrable _ _)
    (inv_one_add_intervalIntegrable.add
      ((by fun_prop : Continuous (fun t : ℝ => t ^ n)).intervalIntegrable _ _))
    hpoint
  rw [intervalIntegral.integral_add, integral_one_add_inv, integral_pow] at hInt
  · simpa [add_comm] using (neg_le_neg hInt)
  · exact inv_one_add_intervalIntegrable
  · exact (by fun_prop : Continuous (fun t : ℝ => t ^ n)).intervalIntegrable _ _

/-- The sum of the odd-frequency cosine terms.  This polynomial is the
difference between the cosine harmonic polynomial at `x` and at `π - x`. -/
private noncomputable def oddCosineHarmonic (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    Real.cos ((2 * j + 1 : ℕ) * x) / (2 * j + 1 : ℝ)

private theorem oddCosineHarmonic_deriv (r : ℕ) (x : ℝ) :
    HasDerivAt (oddCosineHarmonic r) (-∑ j ∈ Finset.range (r + 1),
      Real.sin ((2 * j + 1 : ℕ) * x)) x := by
  have hterm (j : ℕ) : HasDerivAt
      (fun y : ℝ => Real.cos ((2 * j + 1 : ℕ) * y) / (2 * j + 1 : ℝ))
      (-Real.sin ((2 * j + 1 : ℕ) * x)) x := by
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    convert ((Real.hasDerivAt_cos (((2 * j + 1 : ℕ) : ℝ) * x)).comp x
      (hasDerivAt_const_mul (((2 * j + 1 : ℕ) : ℝ)))).div_const
        (2 * (j : ℝ) + 1) using 1
    push_cast
    field_simp
  have hsum : HasDerivAt
      (fun y : ℝ => ∑ j ∈ Finset.range (r + 1),
        Real.cos ((2 * j + 1 : ℕ) * y) / (2 * j + 1 : ℝ))
      (∑ j ∈ Finset.range (r + 1), -Real.sin ((2 * j + 1 : ℕ) * x)) x :=
    by simpa only [Finset.sum_fn] using
      (HasDerivAt.sum (u := Finset.range (r + 1)) (fun j _ => hterm j))
  simpa only [oddCosineHarmonic, Finset.sum_neg_distrib] using hsum

private theorem oddCosineHarmonic_pi_div_two (r : ℕ) :
    oddCosineHarmonic r (Real.pi / 2) = 0 := by
  unfold oddCosineHarmonic
  apply Finset.sum_eq_zero
  intro j _
  have harg : ((2 * j + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      Real.pi / 2 + j * Real.pi := by push_cast; ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sin_nat_mul_pi]
  simp

private theorem odd_sine_telescoping (n : ℕ) (x : ℝ) :
    2 * Real.sin x *
      (∑ j ∈ Finset.range n, Real.sin ((2 * j + 1 : ℕ) * x)) =
        1 - Real.cos (2 * n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have harg1 : ((2 * n + 1 : ℕ) : ℝ) * x - x = 2 * n * x := by
        push_cast; ring
      have harg2 : ((2 * n + 1 : ℕ) : ℝ) * x + x = 2 * (n + 1) * x := by
        push_cast; ring
      have htrig : 2 * Real.sin x * Real.sin ((2 * n + 1 : ℕ) * x) =
          Real.cos (2 * n * x) - Real.cos (2 * (n + 1) * x) := by
        rw [← harg1, ← harg2, Real.cos_sub, Real.cos_add]
        ring
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

private theorem oddCosineHarmonic_nonneg_of_le_pi_div_two (r : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) : 0 ≤ oddCosineHarmonic r x := by
  have hanti : AntitoneOn (oddCosineHarmonic r) (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · change ContinuousOn (fun y : ℝ => ∑ j ∈ Finset.range (r + 1),
        Real.cos ((2 * j + 1 : ℕ) * y) / (2 * j + 1 : ℝ)) _
      fun_prop
    · intro y hy
      exact (oddCosineHarmonic_deriv r y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(oddCosineHarmonic_deriv r y).deriv]
      have hy' : y ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        interior_subset hy
      have hs : 0 ≤ ∑ j ∈ Finset.range (r + 1),
          Real.sin ((2 * j + 1 : ℕ) * y) := by
        by_cases hy0 : y = 0
        · subst y
          simp
        · have hypos : 0 < y := lt_of_le_of_ne hy'.1 (Ne.symm hy0)
          have hylt : y < Real.pi :=
            lt_of_le_of_lt hy'.2 (by nlinarith [Real.pi_pos])
          have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hypos hylt
          have htel := odd_sine_telescoping (r + 1) y
          have hcos : 1 - Real.cos (2 * (r + 1) * y) =
              2 * Real.sin ((r + 1) * y) ^ 2 := by
            rw [show 2 * (r + 1) * y = 2 * ((r + 1) * y) by ring,
              Real.cos_two_mul']
            nlinarith [Real.sin_sq_add_cos_sq ((r + 1) * y)]
          have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast] at htel
          rw [hcos] at htel
          nlinarith [sq_nonneg (Real.sin ((r + 1) * y))]
      linarith
  rw [← oddCosineHarmonic_pi_div_two r]
  exact hanti ⟨hx0, hx⟩ ⟨by positivity, le_rfl⟩ hx

private theorem cosineHarmonic_reflect (n : ℕ) (hn : 0 < n) (x : ℝ) :
    cosineHarmonic n x - cosineHarmonic n (Real.pi - x) =
      2 * oddCosineHarmonic ((n - 1) / 2) x := by
  let f : ℕ → ℝ := fun j =>
    Real.cos ((j + 1 : ℕ) * x) / (j + 1 : ℝ) -
      Real.cos ((j + 1 : ℕ) * (Real.pi - x)) / (j + 1 : ℝ)
  have hterm (j : ℕ) : f j =
      if Even j then
        2 * Real.cos ((j + 1 : ℕ) * x) / (j + 1 : ℝ) else 0 := by
    have hangle : ((j + 1 : ℕ) : ℝ) * (Real.pi - x) =
        (j + 1 : ℕ) * Real.pi - (j + 1 : ℕ) * x := by ring
    have hcos := Real.cos_nat_mul_pi_sub (((j + 1 : ℕ) : ℝ) * x) (j + 1)
    rw [show (j + 1 : ℕ) * Real.pi - ((j + 1 : ℕ) : ℝ) * x =
      ((j + 1 : ℕ) : ℝ) * Real.pi - ((j + 1 : ℕ) : ℝ) * x by rfl] at hcos
    unfold f
    rw [hangle, hcos]
    split_ifs with he
    · have ho : Odd (j + 1) := he.add_one
      rw [ho.neg_one_pow]
      ring
    · have he' : Even (j + 1) := Nat.even_add_one.mpr he
      rw [he'.neg_one_pow]
      ring
  have hsplit (r : ℕ) :
      (∑ j ∈ Finset.range (2 * r), f j) =
        2 * ∑ j ∈ Finset.range r,
          Real.cos ((2 * j + 1 : ℕ) * x) / (2 * j + 1 : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ]
        rw [hterm (2 * r), hterm (2 * r + 1)]
        have hnot : ¬Even (2 * r + 1) := by simp
        simp only [even_two_mul, if_pos, if_neg hnot, add_zero]
        push_cast
        ring
  have hmain : (∑ j ∈ Finset.range n, f j) =
      2 * ∑ j ∈ Finset.range ((n + 1) / 2),
        Real.cos ((2 * j + 1 : ℕ) * x) / (2 * j + 1 : ℝ) := by
    by_cases he : Even n
    · obtain ⟨r, hr⟩ := he
      have hnform : n = 2 * r := by omega
      have hdiv : (n + 1) / 2 = r := by omega
      rw [hnform]
      rw [show (2 * r + 1) / 2 = r by omega]
      exact hsplit r
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      obtain ⟨r, hr⟩ := ho
      rw [hr, Finset.sum_range_succ, hsplit r, hterm (2 * r)]
      simp only [even_two_mul, if_pos]
      have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      rw [hdiv, Finset.sum_range_succ]
      push_cast
      ring
  unfold cosineHarmonic oddCosineHarmonic
  rw [← Finset.sum_sub_distrib]
  change (∑ j ∈ Finset.range n, f j) = _
  rw [hmain]
  have hidx : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [hidx]

private theorem cosineHarmonic_ge_reflect_of_le_pi_div_two (n : ℕ) (x : ℝ)
    (hn : 0 < n) (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    cosineHarmonic n (Real.pi - x) ≤ cosineHarmonic n x := by
  rw [sub_nonneg.symm]
  rw [cosineHarmonic_reflect n hn]
  exact mul_nonneg (by norm_num)
    (oddCosineHarmonic_nonneg_of_le_pi_div_two ((n - 1) / 2) x hx0 hx)

private theorem cosineHarmonic_integral (n : ℕ) (x : ℝ) :
    cosineHarmonic n x =
      ∫ t in (0 : ℝ)..1,
        (∑ j ∈ Finset.range n,
          (Complex.exp (Complex.I * x) * t) ^ j *
            Complex.exp (Complex.I * x)).re := by
  unfold cosineHarmonic
  simp_rw [Complex.re_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hpoint (t : ℝ) :
        ((Complex.exp (Complex.I * x) * (t : ℂ)) ^ j *
            Complex.exp (Complex.I * x)).re =
          Real.cos ((j + 1 : ℕ) * x) * t ^ j := by
      rw [mul_pow]
      rw [show Complex.exp (Complex.I * x) ^ j * (t : ℂ) ^ j *
          Complex.exp (Complex.I * x) =
        (t : ℂ) ^ j * Complex.exp (Complex.I * x) ^ (j + 1) by ring]
      have hexp : Complex.exp (Complex.I * x) ^ (j + 1) =
          Complex.exp (Complex.I * ((j + 1 : ℕ) * x)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp, mul_comm, Complex.mul_re, ← Complex.ofReal_pow]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have harg : ((j + 1 : ℕ) : ℂ) * (x : ℂ) =
          (((j + 1 : ℕ) : ℝ) * x : ℝ) := by push_cast; ring
      rw [harg, mul_comm Complex.I _, Complex.exp_mul_I]
      have hc : (Complex.cos ((((j + 1 : ℕ) : ℝ) * x : ℝ) : ℂ)).re =
          Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
        simpa only [Complex.ofReal_re] using
          congrArg Complex.re (Complex.ofReal_cos (((j + 1 : ℕ) : ℝ) * x)).symm
      have hs : (Complex.sin ((((j + 1 : ℕ) : ℝ) * x : ℝ) : ℂ)).im = 0 := by
        simpa only [Complex.ofReal_im] using
          congrArg Complex.im (Complex.ofReal_sin (((j + 1 : ℕ) : ℝ) * x)).symm
      rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub, hc, hs, neg_zero, add_zero]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

private theorem complex_geom_integrand_lower (n : ℕ) (x t : ℝ)
    (hx : Real.pi / 2 ≤ x) (hxp : x ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(1 + t)⁻¹ - t ^ n ≤
      (∑ j ∈ Finset.range n,
        (Complex.exp (Complex.I * x) * t) ^ j *
          Complex.exp (Complex.I * x)).re := by
  let z : ℂ := Complex.exp (Complex.I * x)
  let w : ℂ := z * t
  have hcos : Real.cos x ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [Real.pi_pos] : x ≤ Real.pi + Real.pi / 2)
  have hznorm : ‖z‖ = 1 := by simp [z]
  have hdennorm : 1 ≤ ‖1 - w‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm]
    have hzre : z.re = Real.cos x := by
      dsimp [z]
      rw [mul_comm Complex.I _, Complex.exp_mul_I]
      simpa using Complex.cos_ofReal_re x
    rw [Complex.normSq_sub, Complex.normSq_one]
    have hwnorm : Complex.normSq w = t ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, hznorm]
      simp [w]
    have hwre : w.re = t * Real.cos x := by
      simp [w, z, hzre, mul_comm]
    rw [hwnorm]
    have hreal : (1 * (starRingEnd ℂ) w).re = t * Real.cos x := by
      simpa [hwre]
    rw [hreal]
    nlinarith [sq_nonneg t, mul_nonneg ht0 (neg_nonneg.mpr hcos)]
  have hden : 1 - w ≠ 0 := by
    intro h
    have : ‖1 - w‖ = 0 := by rw [h]; simp
    linarith
  change -(1 + t)⁻¹ - t ^ n ≤
    (∑ j ∈ Finset.range n, w ^ j * z).re
  rw [← Finset.sum_mul]
  rw [show (∑ j ∈ Finset.range n, w ^ j) = (1 - w ^ n) / (1 - w) by
    apply (eq_div_iff hden).2
    have hgeom := geom_sum_mul w n
    calc
      (∑ j ∈ Finset.range n, w ^ j) * (1 - w) =
          -((∑ j ∈ Finset.range n, w ^ j) * (w - 1)) := by ring
      _ = -(w ^ n - 1) := by rw [hgeom]
      _ = 1 - w ^ n := by ring]
  have hzre : z.re = Real.cos x := by
    dsimp [z]
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    simpa using Complex.cos_ofReal_re x
  have hzim : z.im = Real.sin x := by
    dsimp [z]
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    have hs : (Complex.sin (x : ℂ)).re = Real.sin x := by
      simpa only [Complex.ofReal_re] using
        congrArg Complex.re (Complex.ofReal_sin x).symm
    simp [Complex.add_im, Complex.mul_im, hs]
  have hwre : w.re = t * Real.cos x := by
    simp [w, hzre, mul_comm]
  have hwim : w.im = t * Real.sin x := by
    simp [w, hzim, mul_comm]
  have hsq : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq x
  have hD : Complex.normSq (1 - w) =
      1 - 2 * t * Real.cos x + t ^ 2 := by
    rw [Complex.normSq_sub, Complex.normSq_one]
    have hwnorm : Complex.normSq w = t ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, hznorm]
      simp
    rw [hwnorm]
    have hreal : (1 * (starRingEnd ℂ) w).re = t * Real.cos x := by
      simpa [hwre]
    rw [hreal]
    ring
  have hDpos : 0 < Complex.normSq (1 - w) :=
    Complex.normSq_pos.mpr hden
  have hmain : (z / (1 - w)).re =
      (Real.cos x - t) / Complex.normSq (1 - w) := by
    rw [Complex.div_re]
    rw [Complex.sub_re, Complex.sub_im]
    simp only [Complex.one_re, Complex.one_im, zero_sub]
    rw [hzre, hzim, hwre, hwim]
    rw [← add_div]
    apply (div_left_inj' hDpos.ne').mpr
    nlinarith [hsq]
  have hbase : -(1 + t)⁻¹ ≤ (z / (1 - w)).re := by
    rw [hmain]
    have htpos : 0 < 1 + t := by linarith
    have hineq : -Complex.normSq (1 - w) ≤
        (Real.cos x - t) * (1 + t) := by
      rw [hD]
      nlinarith [mul_nonneg (by nlinarith [Real.neg_one_le_cos x] :
          0 ≤ 1 + Real.cos x) (by linarith : 0 ≤ 1 - t)]
    have hscaled : -(1 + t)⁻¹ * Complex.normSq (1 - w) ≤
        Real.cos x - t := by
      calc
        -(1 + t)⁻¹ * Complex.normSq (1 - w) =
            -Complex.normSq (1 - w) / (1 + t) := by ring
        _ ≤ Real.cos x - t := (div_le_iff₀ htpos).2 hineq
    exact (le_div_iff₀ hDpos).2 hscaled
  have htail : (z * w ^ n / (1 - w)).re ≤ t ^ n := by
    calc
      (z * w ^ n / (1 - w)).re ≤ ‖z * w ^ n / (1 - w)‖ := Complex.re_le_norm _
      _ ≤ t ^ n := by
        rw [norm_div, norm_mul, hznorm, one_mul, norm_pow, norm_mul, hznorm]
        simp only [one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact div_le_self (pow_nonneg ht0 _) hdennorm
  have hdecomp : ((1 - w ^ n) / (1 - w) * z).re =
      (z / (1 - w)).re - (z * w ^ n / (1 - w)).re := by
    have hcomplex : (1 - w ^ n) / (1 - w) * z =
        z / (1 - w) - z * w ^ n / (1 - w) := by ring
    rw [hcomplex, Complex.sub_re]
  rw [hdecomp]
  linarith

private theorem cosineHarmonic_lower_semicircle (n : ℕ) (x : ℝ)
    (hx : Real.pi / 2 ≤ x) (hxp : x ≤ Real.pi) :
    -Real.log 2 - 1 / (n + 1 : ℝ) ≤ cosineHarmonic n x := by
  rw [cosineHarmonic_integral]
  have hleftInt : IntervalIntegrable
      (fun t : ℝ => -(1 + t)⁻¹ - t ^ n)
      MeasureTheory.volume 0 1 :=
    inv_one_add_intervalIntegrable.neg.sub
      ((by fun_prop : Continuous (fun t : ℝ => t ^ n)).intervalIntegrable _ _)
  have hrightInt : IntervalIntegrable
      (fun t : ℝ => (∑ j ∈ Finset.range n,
          (Complex.exp (Complex.I * x) * t) ^ j *
            Complex.exp (Complex.I * x)).re)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hInt := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    hleftInt hrightInt
    (fun t ht => complex_geom_integrand_lower n x t hx hxp ht.1 ht.2)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_neg,
    integral_one_add_inv, integral_pow] at hInt
  · simpa only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.cast_add, Nat.cast_one] using hInt
  · exact inv_one_add_intervalIntegrable.neg
  · exact (by fun_prop : Continuous (fun t : ℝ => t ^ n)).intervalIntegrable _ _

theorem cosineHarmonic_lower_of_Icc (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
    -Real.log 2 - 1 / (n + 1 : ℝ) ≤ cosineHarmonic n x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · have hreflect := cosineHarmonic_ge_reflect_of_le_pi_div_two n x hn hx.1 hhalf
    have hhalf' : Real.pi / 2 ≤ Real.pi - x := by linarith
    have hpi' : Real.pi - x ≤ Real.pi := by linarith [hx.1]
    exact (cosineHarmonic_lower_semicircle n (Real.pi - x) hhalf' hpi').trans hreflect
  · exact cosineHarmonic_lower_semicircle n x (by linarith) hx.2

private theorem cosineHarmonic_add_int_mul_two_pi (n : ℕ) (x : ℝ) (k : ℤ) :
    cosineHarmonic n (x + k * (2 * Real.pi)) = cosineHarmonic n x := by
  unfold cosineHarmonic
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (x + k * (2 * Real.pi)) =
      ((j + 1 : ℕ) : ℝ) * x + (((j + 1 : ℕ) : ℤ) * k : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem cosineHarmonic_two_pi_sub (n : ℕ) (x : ℝ) :
    cosineHarmonic n (2 * Real.pi - x) = cosineHarmonic n x := by
  unfold cosineHarmonic
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have harg : ((j + 1 : ℕ) : ℝ) * (2 * Real.pi - x) =
      (j + 1 : ℕ) * (2 * Real.pi) - ((j + 1 : ℕ) : ℝ) * x := by ring
  rw [harg, Real.cos_nat_mul_two_pi_sub]

theorem cosineHarmonic_lower (n : ℕ) (hn : 0 < n) (x : ℝ) :
    -Real.log 2 - 1 / (n + 1 : ℝ) ≤ cosineHarmonic n x := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let y := toIcoMod hp 0 x
  have hy : y ∈ Set.Ico (0 : ℝ) p := by
    simpa only [zero_add] using toIcoMod_mem_Ico hp 0 x
  have hxy : cosineHarmonic n x = cosineHarmonic n y := by
    have heq : x = y + toIcoDiv hp 0 x * p := by
      dsimp [y]
      rw [toIcoMod]
      ring
    rw [heq]
    simpa only [p] using cosineHarmonic_add_int_mul_two_pi n y
      (toIcoDiv hp 0 x)
  rw [hxy]
  by_cases hle : y ≤ Real.pi
  · exact cosineHarmonic_lower_of_Icc n hn y ⟨hy.1, hle⟩
  · have hlow : 0 ≤ 2 * Real.pi - y := by
      have : y < 2 * Real.pi := by simpa only [p, zero_add] using hy.2
      linarith
    have hupp : 2 * Real.pi - y ≤ Real.pi := by linarith
    rw [← cosineHarmonic_two_pi_sub n y]
    exact cosineHarmonic_lower_of_Icc n hn _ ⟨hlow, hupp⟩


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002Weighted.lean. -/
namespace AlgNTex_10_5_3

set_option maxHeartbeats 1000000

theorem weighted_abs_sin_le_harmonic (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    (∑ a ∈ Finset.range (m - 1),
        |Real.sin ((a + 1 : ℕ) * x)| / (a + 1 : ℝ)) ≤
      (2 / Real.pi) * (∑ a ∈ Finset.range (m - 1), (a + 1 : ℝ)⁻¹) +
        (2 / Real.pi) * (Real.log 2 + 1 / m) := by
  rw [weighted_abs_sin_fourier m x]
  let C : ℕ → ℝ := fun n =>
    ∑ a ∈ Finset.range (m - 1),
      (-4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
        (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ)
  have hrewrite (n : ℕ) : C n =
      (-4 / (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) *
        cosineHarmonic (m - 1) (2 * (n + 1 : ℝ) * x) := by
    unfold C cosineHarmonic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have harg : ((a + 1 : ℕ) : ℝ) * (2 * (n + 1 : ℝ) * x) =
        2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x) := by push_cast; ring
    rw [harg]
    ring
  have hdenpos (n : ℕ) : 0 < Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (0 : ℝ) < 4 * (n + 1 : ℝ) ^ 2 - 1 := by nlinarith
    exact mul_pos Real.pi_pos hd
  have hterm (n : ℕ) : C n ≤
      (4 / Real.pi) * (Real.log 2 + 1 / m) /
        (4 * (n + 1 : ℝ) ^ 2 - 1) := by
    rw [hrewrite]
    have hc := cosineHarmonic_lower (m - 1) (by omega)
      (2 * (n + 1 : ℝ) * x)
    have hneg : -4 / (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1)) < 0 := by
      exact div_neg_of_neg_of_pos (by norm_num) (hdenpos n)
    have hs := mul_le_mul_of_nonpos_left hc hneg.le
    have hmcast : (((m - 1 : ℕ) : ℝ) + 1) = m := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      ring
    rw [hmcast] at hs
    convert hs using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hsC : Summable C := by
    unfold C
    have hs (a : ℕ) : Summable (fun n : ℕ =>
        (-4 * Real.cos (2 * (n + 1 : ℝ) * ((a + 1 : ℕ) * x)) /
          (Real.pi * (4 * (n + 1 : ℝ) ^ 2 - 1))) / (a + 1 : ℝ)) :=
      (summable_abs_sin_cos_series _).div_const _
    exact summable_sum (fun a _ => hs a)
  have hsR : Summable (fun n : ℕ =>
      (4 / Real.pi) * (Real.log 2 + 1 / m) /
        (4 * (n + 1 : ℝ) ^ 2 - 1)) := by
    have hbase : Summable (fun n : ℕ =>
        (1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1)) := by
      have hs := (summable_abs_sin_cos_series 0).mul_left (-(Real.pi / 4))
      convert hs using 1
      funext n
      simp only [mul_zero, Real.cos_zero]
      field_simp [Real.pi_ne_zero]
    convert hbase.mul_left ((4 / Real.pi) * (Real.log 2 + 1 / m)) using 1
    funext n
    ring
  have hts := hsC.tsum_le_tsum hterm hsR
  have hfactor : (fun n : ℕ =>
      (4 / Real.pi) * (Real.log 2 + 1 / m) /
        (4 * (n + 1 : ℝ) ^ 2 - 1)) =
      fun n : ℕ => ((4 / Real.pi) * (Real.log 2 + 1 / m)) *
        ((1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2 - 1)) := by
    funext n
    ring
  rw [hfactor, tsum_mul_left, tsum_fourier_coeff_eq_half] at hts
  convert add_le_add_left hts ((2 / Real.pi) *
    (∑ a ∈ Finset.range (m - 1), (a + 1 : ℝ)⁻¹)) using 1 <;> ring


end AlgNTex_10_5_3

namespace AlgNTex_10_5_3

private theorem harmonic_real_le_log_add_two_thirds (h : ℕ) (hh : 6 ≤ h) :
    (harmonic h : ℝ) ≤ Real.log h + 2 / 3 := by
  have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone hh
  have hsix := Real.eulerMascheroniSeq'_six_lt_two_thirds
  have hpos : h ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hpos, if_false] at hanti
  have hh6 : (6 : ℕ) ≠ 0 := by norm_num
  simp only [Real.eulerMascheroniSeq', hh6, if_false] at hanti hsix
  have hlt := lt_of_le_of_lt hanti hsix
  have hlt' := (sub_lt_iff_lt_add).mp hlt
  linarith only [hlt']

private theorem reciprocal_range_eq_harmonic (h : ℕ) :
    (∑ a ∈ Finset.range h, ((a + 1 : ℕ) : ℝ)⁻¹) = (harmonic h : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem weighted_abs_sin_le_log (h : ℕ) (hh : 6 ≤ h) (x : ℝ) :
    (∑ a ∈ Finset.range h,
        |Real.sin ((a + 1 : ℕ) * x)| / (a + 1 : ℝ)) ≤
      (2 / Real.pi) * (Real.log h + 2 / 3 + Real.log 2 + 1 / (h + 1)) := by
  have hw := weighted_abs_sin_le_harmonic (h + 1) (by omega) x
  have hrec := reciprocal_range_eq_harmonic h
  simp only [Nat.cast_add, Nat.cast_one] at hrec
  rw [show h + 1 - 1 = h by omega, hrec] at hw
  have hharm := harmonic_real_le_log_add_two_thirds h hh
  have hcoef : 0 ≤ (2 / Real.pi : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hharm hcoef
  have hw' :
      (∑ a ∈ Finset.range h,
          |Real.sin ((a + 1 : ℕ) * x)| / (a + 1 : ℝ)) ≤
        (2 / Real.pi) * (harmonic h : ℝ) +
          (2 / Real.pi) * (Real.log 2 + 1 / ((h : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hw
  calc
    _ ≤ (2 / Real.pi) * (harmonic h : ℝ) +
        (2 / Real.pi) * (Real.log 2 + 1 / (h + 1)) := hw'
    _ ≤ (2 / Real.pi) * (Real.log h + 2 / 3) +
        (2 / Real.pi) * (Real.log 2 + 1 / (h + 1)) := add_le_add hmul le_rfl
    _ = _ := by push_cast; ring


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002KernelEstimate.lean. -/
set_option maxHeartbeats 1000000

namespace AlgNTex_10_5_3

/-- A telescoping form of the finite sine sum. -/
theorem finite_sine_sum_telescoping (n : ℕ) (t : ℝ) :
    2 * Real.sin (t / 2) * (∑ a ∈ Finset.range n, Real.sin ((a + 1 : ℕ) * t)) =
      Real.cos (t / 2) - Real.cos ((n + 1 / 2 : ℝ) * t) := by
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      ring_nf
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hangle1 : ((n : ℝ) + 1 / 2) * t =
          ((n + 1 : ℕ) : ℝ) * t - t / 2 := by push_cast; ring
      have hangle2 : (((n + 1 : ℕ) : ℝ) + 1 / 2) * t =
          ((n + 1 : ℕ) : ℝ) * t + t / 2 := by push_cast; ring
      rw [hangle1, hangle2, Real.cos_sub, Real.cos_add]
      ring

/-- The exact residue sine sum used in the finite geometric-kernel estimate. -/
theorem finite_sine_sum_eq_cot (m : ℕ) (hm : 1 < m) :
    (∑ a ∈ Finset.range (m - 1),
      Real.sin ((a + 1 : ℕ) * (Real.pi / m))) = Real.cot (Real.pi / (2 * m)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htheta : Real.pi / (2 * (m : ℝ)) = (Real.pi / m) / 2 := by ring
  have hsum := finite_sine_sum_telescoping (m - 1) (Real.pi / m)
  have hcos : Real.cos (((m - 1 : ℕ) + 1 / 2 : ℝ) * (Real.pi / m)) =
      -Real.cos (Real.pi / (2 * m)) := by
    have harg : (((m - 1 : ℕ) : ℝ) + 1 / 2) * (Real.pi / m) =
        Real.pi - Real.pi / (2 * m) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      field_simp
      ring
    rw [harg]
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring
  rw [htheta.symm, hcos] at hsum
  have hsin : Real.sin (Real.pi / (2 * m)) ≠ 0 := by
    have hlt : Real.pi / (2 * m) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
      have hm2 : (2 : ℝ) < 2 * m := by
        exact_mod_cast (by omega : 2 < 2 * m)
      nlinarith [Real.pi_pos]
    have hargpos : 0 < Real.pi / (2 * (m : ℝ)) := div_pos Real.pi_pos (by positivity)
    exact (Real.sin_pos_of_pos_of_lt_pi hargpos hlt).ne'
  rw [Real.cot_eq_cos_div_sin]
  apply (eq_div_iff hsin).2
  nlinarith [hsum]

/-- An elementary lower bound for cotangent in the first quadrant. -/
theorem cot_ge_inv_sub_half (x : ℝ) (hx : 0 < x)
    (hsmall : x ≤ Real.pi / 2) :
    x⁻¹ - x / 2 ≤ Real.cot x := by
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx (lt_of_le_of_lt hsmall (by linarith [Real.pi_pos]))
  have hcos : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hsmall⟩
  have hsinle : Real.sin x ≤ x := Real.sin_le hx.le
  have hratio : Real.cos x / x ≤ Real.cos x / Real.sin x :=
    div_le_div_of_nonneg_left hcos hsin hsinle
  have hcoslo := Real.one_sub_sq_div_two_le_cos (x := x)
  rw [Real.cot_eq_cos_div_sin]
  have hxinv : x⁻¹ - x / 2 = (1 - x ^ 2 / 2) / x := by
    field_simp
  rw [hxinv]
  exact (div_le_div_of_nonneg_right hcoslo hx.le).trans hratio

/-- The complementary elementary cotangent bound. -/
theorem cot_le_inv (x : ℝ) (hx : 0 < x)
    (hsmall : x < Real.pi / 2) : Real.cot x ≤ x⁻¹ := by
  have hcos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsmall⟩
  have htan : x ≤ Real.tan x := Real.le_tan hx.le hsmall
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx (lt_trans hsmall (by linarith [Real.pi_pos]))
  rw [Real.tan_eq_sin_div_cos] at htan
  rw [Real.cot_eq_cos_div_sin]
  apply (div_le_iff₀ hsin).2
  have hprod : x * Real.cos x ≤ Real.sin x :=
    (le_div_iff₀ hcos).mp htan
  have hxne : x ≠ 0 := hx.ne'
  calc
    Real.cos x ≤ Real.sin x / x := (le_div_iff₀ hx).2 (by nlinarith [hprod])
    _ = x⁻¹ * Real.sin x := by field_simp

/-- The cotangent difference identity used to bound cosecant. -/
theorem inv_sin_eq_cot_half_sub_cot (x : ℝ) (hx : 0 < x)
    (hsmall : x < Real.pi / 2) :
    (Real.sin x)⁻¹ = Real.cot (x / 2) - Real.cot x := by
  have hs : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx (lt_trans hsmall (by linarith [Real.pi_pos]))).ne'
  have hh : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x / 2)
      (by linarith [Real.pi_pos] : x / 2 < Real.pi)).ne'
  have hc : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hdouble : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    convert Real.sin_two_mul (x / 2) using 1
    ring_nf
  have hcosdouble : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (x / 2) using 1
    ring_nf
  rw [hdouble, hcosdouble]
  field_simp [hh, hc]
  ring

/-- A simple pointwise cosecant correction on the first half-period. -/
theorem inv_sin_le_inv_add_half (x : ℝ) (hx : 0 < x)
    (hsmall : x < Real.pi / 2) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + x / 2 := by
  rw [inv_sin_eq_cot_half_sub_cot x hx hsmall]
  have hh : 0 < x / 2 := by linarith
  have hhsmall : x / 2 < Real.pi / 2 := by linarith
  have hupper := cot_le_inv (x / 2) hh hhsmall
  have hlower := cot_ge_inv_sub_half x hx hsmall.le
  have hhalf : (x / 2)⁻¹ = 2 * x⁻¹ := by
    field_simp
  rw [hhalf] at hupper
  linarith

/-- The standard cubic lower approximation to sine, proved by monotonicity. -/
theorem sin_ge_sub_cube_six (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun y => Real.sin y - y + y ^ 3 / 6
  have hf (y : ℝ) : HasDerivAt f (Real.cos y - 1 + y ^ 2 / 2) y := by
    dsimp [f]
    convert ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 3).div_const 6) using 1
    simp only [id_eq]
    ring
  have hmono : Monotone f :=
    monotone_of_hasDerivAt_nonneg hf (fun y => by
      change (0 : ℝ) ≤ Real.cos y - 1 + y ^ 2 / 2
      have := Real.one_sub_sq_div_two_le_cos (x := y)
      linarith)
  have h := hmono hx
  dsimp [f] at h
  norm_num at h
  linarith

/-- A sharper cosecant correction obtained from the cubic sine bound. -/
theorem inv_sin_le_inv_add_cubic (x : ℝ) (hx : 0 < x)
    (hsmall : x ≤ Real.pi / 2) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + x / (6 - x ^ 2) := by
  have hpilt : Real.pi < 4 := Real.pi_lt_four
  have hx2 : x ^ 2 < 6 := by nlinarith
  have hpolypos : 0 < x - x ^ 3 / 6 := by
    have : 0 < 1 - x ^ 2 / 6 := by nlinarith
    nlinarith [mul_pos hx this]
  have hs := sin_ge_sub_cube_six x hx.le
  calc
    (Real.sin x)⁻¹ ≤ (x - x ^ 3 / 6)⁻¹ := inv_anti₀ hpolypos hs
    _ = x⁻¹ + x / (6 - x ^ 2) := by
      field_simp [hx.ne', ne_of_gt (sub_pos.mpr hx2)]
      ring

/-- Uniform version of the cubic cosecant correction on the first half-period. -/
theorem inv_sin_le_inv_add_uniform (x : ℝ) (hx : 0 < x)
    (hsmall : x ≤ Real.pi / 2) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + 4 * x / (24 - Real.pi ^ 2) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 24 - Real.pi ^ 2 := by nlinarith
  have hx2 : 4 * x ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hxd : 0 < 6 - x ^ 2 := by nlinarith
  have hcomp : (24 - Real.pi ^ 2) / 4 ≤ 6 - x ^ 2 := by
    nlinarith
  have hcorr : x / (6 - x ^ 2) ≤ 4 * x / (24 - Real.pi ^ 2) := by
    have h := div_le_div_of_nonneg_left hx.le (by positivity :
      (0 : ℝ) < (24 - Real.pi ^ 2) / 4) hcomp
    convert h using 1
    field_simp [ne_of_gt hden]
  linarith [inv_sin_le_inv_add_cubic x hx hsmall]

/-- Reflect the uniform estimate around the midpoint of a sine period. -/
theorem inv_sin_le_reflected_uniform (x : ℝ) (hx : 0 < x)
    (hpi : x < Real.pi) :
    (Real.sin x)⁻¹ ≤
      (min x (Real.pi - x))⁻¹ +
        4 * min x (Real.pi - x) / (24 - Real.pi ^ 2) := by
  by_cases hhalf : x ≤ Real.pi / 2
  · have hmin : min x (Real.pi - x) = x :=
      min_eq_left (by linarith)
    rw [hmin]
    exact inv_sin_le_inv_add_uniform x hx hhalf
  · have hy : 0 < Real.pi - x := by linarith
    have hysmall : Real.pi - x ≤ Real.pi / 2 := by linarith
    have hmin : min x (Real.pi - x) = Real.pi - x :=
      min_eq_right (by linarith)
    rw [hmin, ← Real.sin_pi_sub]
    exact inv_sin_le_inv_add_uniform _ hy hysmall

/-- The finite sine sum has the required main term with a quadratic correction. -/
theorem finite_sine_sum_lower (m : ℕ) (hm : 1 < m) :
    (2 * (m : ℝ)) / Real.pi - Real.pi / (4 * m) ≤
      ∑ a ∈ Finset.range (m - 1),
        Real.sin ((a + 1 : ℕ) * (Real.pi / m)) := by
  rw [finite_sine_sum_eq_cot m hm]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hsmall : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)
      (by norm_num : (0 : ℝ) < 2)).mpr
    have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hmone)]
  convert cot_ge_inv_sub_half _ hx hsmall using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem finite_sine_sum_upper (m : ℕ) (hm : 1 < m) :
    (∑ a ∈ Finset.range (m - 1),
      Real.sin ((a + 1 : ℕ) * (Real.pi / m))) ≤
      (2 * (m : ℝ)) / Real.pi := by
  rw [finite_sine_sum_eq_cot m hm]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hsmall : Real.pi / (2 * (m : ℝ)) < Real.pi / 2 := by
    apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)
      (by norm_num : (0 : ℝ) < 2)).mpr
    have hmone : (1 : ℝ) < m := by exact_mod_cast hm
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hmone)]
  convert cot_le_inv _ hx hsmall using 1; field_simp [Real.pi_ne_zero]

/-- A pointwise denominator estimate for the first half of the residue system. -/
theorem reciprocal_sine_le_half (m a : ℕ) (ha : 0 < a) (ham : 2 * a ≤ m) :
    (Real.sin (Real.pi * a / m))⁻¹ ≤ (m : ℝ) / (2 * a) := by
  have hm : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : 0 ≤ Real.pi * (a : ℝ) / m := by positivity
  have hxhalf : Real.pi * (a : ℝ) / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hmr (by norm_num : (0 : ℝ) < 2)]
    have hamr : (2 : ℝ) * a ≤ m := by exact_mod_cast ham
    nlinarith [Real.pi_pos]
  have hs := Real.mul_le_sin hx0 hxhalf
  have hleft : 2 * (a : ℝ) / m ≤ Real.sin (Real.pi * a / m) := by
    calc
      2 * (a : ℝ) / m = 2 / Real.pi * (Real.pi * a / m) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := hs
  have hden : 0 < 2 * (a : ℝ) / m := by positivity
  calc
    (Real.sin (Real.pi * a / m))⁻¹ ≤ (2 * (a : ℝ) / m)⁻¹ :=
      inv_anti₀ hden hleft
    _ = (m : ℝ) / (2 * a) := by field_simp

theorem reciprocal_sine_le_refined_half (m a : ℕ)
    (ha : 0 < a) (ham : 2 * a < m) :
    (Real.sin (Real.pi * a / m))⁻¹ ≤
      (m : ℝ) / (Real.pi * a) + Real.pi * a / (2 * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have harpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : 0 < Real.pi * a / m := by positivity
  have hsmall : Real.pi * a / m < Real.pi / 2 := by
    apply (div_lt_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 2)).mpr
    have har : (2 : ℝ) * a < m := by exact_mod_cast ham
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr har)]
  convert inv_sin_le_inv_add_half _ hx hsmall using 1
  field_simp [Real.pi_ne_zero]

theorem reciprocal_sine_le_uniform_half (m a : ℕ)
    (ha : 0 < a) (ham : 2 * a ≤ m) :
    (Real.sin (Real.pi * a / m))⁻¹ ≤
      (m : ℝ) / (Real.pi * a) +
        4 * Real.pi * a / ((24 - Real.pi ^ 2) * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have harpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hden : 0 < 24 - Real.pi ^ 2 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hx : 0 < Real.pi * a / m := by positivity
  have hsmall : Real.pi * a / m ≤ Real.pi / 2 := by
    apply (div_le_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 2)).mpr
    have har : (2 : ℝ) * a ≤ m := by exact_mod_cast ham
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr har)]
  convert inv_sin_le_inv_add_uniform _ hx hsmall using 1
  field_simp [Real.pi_ne_zero, ne_of_gt hden]

theorem reciprocal_sine_le_uniform (m a : ℕ)
    (ha : 0 < a) (ham : a < m) :
    (Real.sin (Real.pi * a / m))⁻¹ ≤
      (m : ℝ) / (Real.pi * min a (m - a)) +
        4 * Real.pi * min a (m - a) /
          ((24 - Real.pi ^ 2) * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_trans ha ham)
  have harpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : 0 < Real.pi * a / m := by positivity
  have hxpi : Real.pi * a / m < Real.pi := by
    apply (div_lt_iff₀ hmpos).2
    have har : (a : ℝ) < m := by exact_mod_cast ham
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr har)]
  have hma : ((m - a : ℕ) : ℝ) = m - a := by
    rw [Nat.cast_sub ham.le]
  have hmincast : ((min a (m - a) : ℕ) : ℝ) =
      min (a : ℝ) ((m : ℝ) - a) := by
    rw [Nat.cast_min, hma]
  have hminangle :
      min (Real.pi * a / m) (Real.pi - Real.pi * a / m) =
        Real.pi * (min a (m - a) : ℕ) / m := by
    rw [hmincast]
    by_cases h : (a : ℝ) ≤ m - a
    · rw [min_eq_left h]
      have hang : Real.pi * a / m ≤ Real.pi - Real.pi * a / m := by
        rw [show Real.pi - Real.pi * a / m =
          Real.pi * (m - a) / m by field_simp]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h Real.pi_pos.le) hmpos.le
      rw [min_eq_left hang]
    · rw [min_eq_right (le_of_not_ge h)]
      have hang : Real.pi - Real.pi * a / m ≤ Real.pi * a / m := by
        rw [show Real.pi - Real.pi * a / m =
          Real.pi * (m - a) / m by field_simp]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le) hmpos.le
      rw [min_eq_right hang]
      field_simp
  have h := inv_sin_le_reflected_uniform _ hx hxpi
  rw [hminangle] at h
  convert h using 1
  field_simp [Real.pi_ne_zero]

/-- A finite trigonometric kernel in the range presentation. -/
noncomputable def finiteSineKernel (m N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m - 1),
    |Real.sin (Real.pi * N * (j + 1) / m)| /
      Real.sin (Real.pi * (j + 1) / m)

private theorem finiteSineKernel_term_le_uniform (m N a : ℕ)
    (ha : 0 < a) (ham : a < m) :
    |Real.sin (Real.pi * N * a / m)| / Real.sin (Real.pi * a / m) ≤
      (m : ℝ) / (Real.pi * min a (m - a)) +
        4 * Real.pi * min a (m - a) /
          ((24 - Real.pi ^ 2) * m) := by
  have hsin : 0 < Real.sin (Real.pi * a / m) := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_trans ha ham)
    have hx0 : 0 < Real.pi * a / m := by positivity
    have hxpi : Real.pi * a / m < Real.pi := by
      apply (div_lt_iff₀ hmpos).2
      have hjr : (a : ℝ) < m := by exact_mod_cast ham
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hjr)]
    exact Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hnumer : |Real.sin (Real.pi * N * a / m)| ≤ 1 :=
    Real.abs_sin_le_one _
  have hquot :
      |Real.sin (Real.pi * N * a / m)| /
        Real.sin (Real.pi * a / m) ≤
      (Real.sin (Real.pi * a / m))⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hnumer hsin.le
  exact hquot.trans (reciprocal_sine_le_uniform m a ha ham)

private theorem finiteSineKernel_term_le_weighted (m N a : ℕ)
    (ha : 0 < a) (ham : a < m) :
    |Real.sin (Real.pi * N * a / m)| / Real.sin (Real.pi * a / m) ≤
      |Real.sin (Real.pi * N * a / m)| *
        ((m : ℝ) / (Real.pi * min a (m - a)) +
          4 * Real.pi * min a (m - a) /
            ((24 - Real.pi ^ 2) * m)) := by
  have h := reciprocal_sine_le_uniform m a ha ham
  have hmul := mul_le_mul_of_nonneg_left h
    (abs_nonneg (Real.sin (Real.pi * N * a / m)))
  simpa only [div_eq_mul_inv] using hmul

/-- The finite kernel bound retaining the oscillating numerator. -/
theorem finiteSineKernel_le_weighted_uniform (m N : ℕ) (hm : 1 < m) :
    finiteSineKernel m N ≤
      ∑ j ∈ Finset.range (m - 1),
        |Real.sin (Real.pi * N * (j + 1) / m)| *
          ((m : ℝ) / (Real.pi * min (j + 1) (m - (j + 1))) +
            4 * Real.pi * min (j + 1) (m - (j + 1)) /
              ((24 - Real.pi ^ 2) * m)) := by
  unfold finiteSineKernel
  apply Finset.sum_le_sum
  intro j hj
  simpa only [Nat.cast_add, Nat.cast_one] using
    finiteSineKernel_term_le_weighted m N (j + 1) (by omega) (by
      have h := Finset.mem_range.mp hj
      omega)

/-- A proved finite kernel estimate obtained by summing the uniform cosecant bound. -/
theorem finiteSineKernel_le_uniform (m N : ℕ) (hm : 1 < m) :
    finiteSineKernel m N ≤
      ∑ j ∈ Finset.range (m - 1),
        ((m : ℝ) / (Real.pi * min (j + 1) (m - (j + 1))) +
          4 * Real.pi * min (j + 1) (m - (j + 1)) /
            ((24 - Real.pi ^ 2) * m)) := by
  unfold finiteSineKernel
  apply Finset.sum_le_sum
  intro j hj
  simpa only [Nat.cast_add, Nat.cast_one] using
    finiteSineKernel_term_le_uniform m N (j + 1) (by omega) (by
      have h := Finset.mem_range.mp hj
      omega)


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002Reflection.lean. -/
namespace AlgNTex_10_5_3

set_option maxHeartbeats 1000000

private theorem symmetric_Ico_le_two_half (m : ℕ) (hm : 1 < m)
    (f : ℕ → ℝ) (hf : ∀ a, 0 < a → a < m → f (m - a) = f a)
    (hf0 : ∀ a, 0 < a → a ≤ m / 2 → 0 ≤ f a) :
    (∑ a ∈ Finset.Ico 1 m, f a) ≤
      2 * ∑ a ∈ Finset.Ico 1 (m / 2 + 1), f a := by
  let h := m / 2
  have hh : h + 1 ≤ m := by omega
  have hsplit := Finset.sum_Ico_consecutive f (by omega : 1 ≤ h + 1) hh
  have hreflect := Finset.sum_Ico_reflect f 1 (by omega : m - h ≤ m + 1)
  have htail : (∑ a ∈ Finset.Ico (h + 1) m, f a) =
      ∑ a ∈ Finset.Ico 1 (m - h), f a := by
    have hterms : ∀ a ∈ Finset.Ico 1 (m - h), f (m - a) = f a := by
      intro a ha
      have ha' := Finset.mem_Ico.mp ha
      exact hf a (by omega) (by omega)
    have hlo : m + 1 - (m - h) = h + 1 := by omega
    have hhi : m + 1 - 1 = m := by omega
    rw [hlo, hhi] at hreflect
    calc
      _ = ∑ a ∈ Finset.Ico 1 (m - h), f (m - a) := hreflect.symm
      _ = _ := Finset.sum_congr rfl hterms
  have hsub : Finset.Ico 1 (m - h) ⊆ Finset.Ico 1 (h + 1) := by
    intro a ha
    simp only [Finset.mem_Ico] at ha ⊢
    constructor
    · exact ha.1
    · have hmh : m - h ≤ h + 1 := by omega
      omega
  have hle : (∑ a ∈ Finset.Ico 1 (m - h), f a) ≤
      ∑ a ∈ Finset.Ico 1 (h + 1), f a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro a ha han
      have han' := Finset.mem_Ico.mp ha
      exact hf0 a (by omega) (by
        omega))
  have hsplit' : (∑ a ∈ Finset.Ico 1 m, f a) =
      (∑ a ∈ Finset.Ico 1 (h + 1), f a) +
        (∑ a ∈ Finset.Ico (h + 1) m, f a) := hsplit.symm
  rw [hsplit', htail]
  change _ ≤ 2 * ∑ a ∈ Finset.Ico 1 (h + 1), f a
  linarith

private theorem numerator_reflect (m N a : ℕ) (ha : a ≤ m) (hm : 0 < m) :
    |Real.sin (Real.pi * N * (m - a) / m)| =
      |Real.sin (Real.pi * N * a / m)| := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have ha' : ((m - a : ℕ) : ℝ) = m - a := by
    exact Nat.cast_sub ha
  have hang : Real.pi * N * ((m : ℝ) - a) / m =
      N * Real.pi - Real.pi * N * a / m := by
    field_simp
  rw [hang, Real.sin_nat_mul_pi_sub]
  simp only [abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem numerator_nonneg (m N a : ℕ) :
    0 ≤ |Real.sin (Real.pi * N * a / m)| := abs_nonneg _

theorem reflected_weighted_sine_le (m N : ℕ) (hm : 1 < m) :
    (∑ j ∈ Finset.range (m - 1),
        |Real.sin (Real.pi * N * (j + 1) / m)| /
          (min (j + 1) (m - (j + 1)) : ℝ)) ≤
      2 * ∑ j ∈ Finset.range (m / 2),
        |Real.sin (Real.pi * N * (j + 1) / m)| / (j + 1 : ℝ) := by
  let f : ℕ → ℝ := fun a =>
    |Real.sin (Real.pi * N * a / m)| / (min a (m - a) : ℝ)
  have hf : ∀ a, 0 < a → a < m → f (m - a) = f a := by
    intro a ha ham
    dsimp [f]
    rw [Nat.cast_sub (by omega : a ≤ m)]
    rw [numerator_reflect m N a (by omega) (by omega)]
    have hsub : (m : ℝ) - ((m : ℝ) - a) = a := by ring
    rw [hsub, min_comm]
  have hf0 : ∀ a, 0 < a → a ≤ m / 2 → 0 ≤ f a := by
    intro a ha hah
    change 0 ≤ |Real.sin (Real.pi * N * a / m)| /
      (min a (m - a) : ℝ)
    have hma : a ≤ m := by omega
    have hhalf : (a : ℝ) ≤ (m : ℝ) - a := by
      exact_mod_cast (show a ≤ m - a by omega)
    rw [min_eq_left hhalf]
    exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have h := symmetric_Ico_le_two_half m hm f hf hf0
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range] at h
  have hlen : m / 2 + 1 - 1 = m / 2 := by omega
  rw [hlen] at h
  have hleft : (∑ j ∈ Finset.range (m - 1), f (1 + j)) =
      ∑ j ∈ Finset.range (m - 1),
        |Real.sin (Real.pi * N * (j + 1) / m)| /
          (min (j + 1) (m - (j + 1)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, add_comm, Nat.cast_add, Nat.cast_one]
  have hright : (∑ j ∈ Finset.range (m / 2), f (1 + j)) =
      ∑ j ∈ Finset.range (m / 2),
        |Real.sin (Real.pi * N * (j + 1) / m)| / (j + 1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjh : j + 1 ≤ m / 2 := by
      have := Finset.mem_range.mp hj
      omega
    have hjm : j + 1 ≤ m := by omega
    have hhalf_nat : j + 1 ≤ m - (j + 1) := by omega
    have hhalf : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) - (j + 1 : ℕ) := by
      rw [← Nat.cast_sub hjm]
      exact_mod_cast hhalf_nat
    simp only [f, add_comm, Nat.cast_add, Nat.cast_one]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [← hcast, min_eq_left hhalf, hcast]
  rw [hleft, hright] at h
  exact h

theorem reflected_min_sum_le (m : ℕ) (hm : 1 < m) :
    (∑ j ∈ Finset.range (m - 1),
        (min (j + 1) (m - (j + 1)) : ℝ)) ≤
      (m : ℝ) ^ 2 / 4 + m / 2 := by
  let f : ℕ → ℝ := fun a => (min a (m - a) : ℝ)
  have hf : ∀ a, 0 < a → a < m → f (m - a) = f a := by
    intro a ha ham
    dsimp [f]
    rw [Nat.cast_sub (by omega : a ≤ m)]
    have hsub : (m : ℝ) - ((m : ℝ) - a) = a := by ring
    rw [hsub, min_comm]
  have hf0 : ∀ a, 0 < a → a ≤ m / 2 → 0 ≤ f a := by
    intro a _ hah
    dsimp [f]
    have hma : a ≤ m := by omega
    have hhalf_nat : a ≤ m - a := by omega
    have hhalf : (a : ℝ) ≤ (m : ℝ) - a := by
      rw [← Nat.cast_sub hma]
      exact_mod_cast hhalf_nat
    rw [min_eq_left hhalf]
    exact Nat.cast_nonneg _
  have h := symmetric_Ico_le_two_half m hm f hf hf0
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range] at h
  have hlen : m / 2 + 1 - 1 = m / 2 := by omega
  rw [hlen] at h
  have hright : (∑ j ∈ Finset.range (m / 2), f (1 + j)) =
      ∑ j ∈ Finset.range (m / 2), ((j + 1 : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjh : j + 1 ≤ m / 2 := by
      have := Finset.mem_range.mp hj
      omega
    dsimp [f]
    have hjm : j + 1 ≤ m := by omega
    have hhalf_nat : j + 1 ≤ m - (j + 1) := by omega
    have hhalf : ((1 + j : ℕ) : ℝ) ≤ (m : ℝ) - (1 + j : ℕ) := by
      rw [← Nat.cast_sub (by omega : 1 + j ≤ m)]
      exact_mod_cast (show 1 + j ≤ m - (1 + j) by omega)
    rw [min_eq_left hhalf]
    push_cast
    ring
  have hleft : (∑ j ∈ Finset.range (m - 1), f (1 + j)) =
      ∑ j ∈ Finset.range (m - 1),
        (min (j + 1) (m - (j + 1)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, Nat.cast_add, Nat.cast_one, add_comm]
  have hsum : ∀ h : ℕ,
      (∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℝ)) =
        (h : ℝ) * (h + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hleft, hright, hsum] at h
  have hfloor : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    have hd : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by
      exact_mod_cast (Nat.div_mul_le_self m 2)
    linarith
  have hfloor0 : (0 : ℝ) ≤ (m / 2 : ℕ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hprod := mul_nonneg (sub_nonneg.mpr hfloor)
    (add_nonneg hfloor0 (div_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 2)))
  nlinarith

theorem finiteSineKernel_le_half_weighted (m N : ℕ) (hm : 1 < m) :
    finiteSineKernel m N ≤
      (2 * m / Real.pi) *
        (∑ j ∈ Finset.range (m / 2),
          |Real.sin (Real.pi * N * (j + 1) / m)| / (j + 1 : ℝ)) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          ((m : ℝ) ^ 2 / 4 + m / 2) := by
  have hw := finiteSineKernel_le_weighted_uniform m N hm
  have href := reflected_weighted_sine_le m N hm
  have hmin := reflected_min_sum_le m hm
  let A : ℕ → ℝ := fun j => |Real.sin (Real.pi * N * (j + 1) / m)|
  let d : ℕ → ℝ := fun j => (min (j + 1) (m - (j + 1)) : ℝ)
  have hdecomp :
      (∑ j ∈ Finset.range (m - 1),
        A j * ((m : ℝ) / (Real.pi * d j) +
          4 * Real.pi * d j / ((24 - Real.pi ^ 2) * m))) =
        (m / Real.pi) *
          (∑ j ∈ Finset.range (m - 1), A j / d j) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          (∑ j ∈ Finset.range (m - 1), A j * d j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [A, d]
    ring
  have hnum :
      (∑ j ∈ Finset.range (m - 1), A j * d j) ≤
        ∑ j ∈ Finset.range (m - 1), d j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j + 1 < m := by
      have := Finset.mem_range.mp hj
      omega
    have hd : 0 ≤ d j := by
      dsimp [d]
      apply le_min
      · positivity
      · have hnat : j + 1 ≤ m := by omega
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [← hcast, ← Nat.cast_sub hnat]
        exact Nat.cast_nonneg _
    exact mul_le_of_le_one_left hd (Real.abs_sin_le_one _)
  have hco : 0 ≤ 4 * Real.pi / ((24 - Real.pi ^ 2) * m) := by
    have hpi : 0 < 24 - Real.pi ^ 2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    positivity
  have hmfac : 0 ≤ (m : ℝ) / Real.pi := by positivity
  have href' : (∑ j ∈ Finset.range (m - 1), A j / d j) ≤
      2 * ∑ j ∈ Finset.range (m / 2), A j / (j + 1 : ℝ) := href
  have hmin' : (∑ j ∈ Finset.range (m - 1), d j) ≤
      (m : ℝ) ^ 2 / 4 + m / 2 := hmin
  calc
    finiteSineKernel m N ≤
        (∑ j ∈ Finset.range (m - 1),
          A j * ((m : ℝ) / (Real.pi * d j) +
            4 * Real.pi * d j / ((24 - Real.pi ^ 2) * m))) := by
      apply hw.trans_eq
      apply Finset.sum_congr rfl
      intro j hj
      have hnat : j + 1 ≤ m := by
        have hj' := Finset.mem_range.mp hj
        omega
      have hcast : ((min (j + 1) (m - (j + 1)) : ℕ) : ℝ) =
          min ((j : ℝ) + 1) ((m : ℝ) - ((j : ℝ) + 1)) := by
        rw [Nat.cast_min, Nat.cast_sub hnat]
        push_cast
        rfl
      dsimp [A, d]
      rw [hcast]
    _ = (m / Real.pi) * (∑ j ∈ Finset.range (m - 1), A j / d j) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          (∑ j ∈ Finset.range (m - 1), A j * d j) := hdecomp
    _ ≤ (m / Real.pi) *
          (2 * ∑ j ∈ Finset.range (m / 2), A j / (j + 1 : ℝ)) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          ((m : ℝ) ^ 2 / 4 + m / 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left href' hmfac)
        (mul_le_mul_of_nonneg_left (hnum.trans hmin') hco)
    _ = _ := by dsimp [A]; ring

theorem finiteSineKernel_le_explicit (m N : ℕ) (hm : 12 ≤ m) :
    finiteSineKernel m N ≤
      (4 * m / Real.pi ^ 2) *
        (Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
          1 / (((m / 2 : ℕ) : ℝ) + 1)) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          ((m : ℝ) ^ 2 / 4 + m / 2) := by
  have hk := finiteSineKernel_le_half_weighted m N (by omega)
  have hh : 6 ≤ m / 2 := by omega
  have hw := weighted_abs_sin_le_log (m / 2) hh
    (Real.pi * N / m)
  have hsame :
      (∑ j ∈ Finset.range (m / 2),
        |Real.sin (Real.pi * N * (j + 1) / m)| / (j + 1 : ℝ)) =
      ∑ j ∈ Finset.range (m / 2),
        |Real.sin ((j + 1 : ℕ) * (Real.pi * N / m))| / (j + 1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 2
    push_cast
    ring
  rw [hsame] at hk
  have hcoef : 0 ≤ (2 * m / Real.pi : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hw hcoef
  refine hk.trans ?_
  calc
    _ ≤ (2 * m / Real.pi) *
          ((2 / Real.pi) *
            (Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
              1 / (((m / 2 : ℕ) : ℝ) + 1))) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          ((m : ℝ) ^ 2 / 4 + m / 2) := add_le_add hmul le_rfl
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

theorem cochraneSum_eq_finiteSineKernel (m N : ℕ) [NeZero m] (hm : 1 < m) :
    cochraneSum m N = finiteSineKernel m N := by
  unfold cochraneSum finiteSineKernel
  apply Finset.sum_bij (fun k _ => k.val - 1)
  · intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hkpos : 0 < k.val := by
      by_contra h
      have hkval : k.val = 0 := by omega
      exact hk0 (ZMod.val_injective m (by simpa using hkval))
    have hklt : k.val < m := ZMod.val_lt k
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha0 : 0 < a.val := by
      by_contra h
      have hav : a.val = 0 := by omega
      exact (Finset.ne_of_mem_erase ha) (ZMod.val_injective m (by simpa using hav))
    have hb0 : 0 < b.val := by
      by_contra h
      have hbv : b.val = 0 := by omega
      exact (Finset.ne_of_mem_erase hb) (ZMod.val_injective m (by simpa using hbv))
    exact ZMod.val_injective m (by omega)
  · intro j hj
    let k : ZMod m := (j + 1 : ℕ)
    have hjlt : j + 1 < m := by
      have := Finset.mem_range.mp hj
      omega
    have hkval : k.val = j + 1 := by
      simpa [k] using (ZMod.val_natCast_of_lt hjlt)
    have hk0 : k ≠ 0 := by
      intro he
      have heval : k.val = 0 := by simpa [he]
      omega
    refine ⟨k, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩, ?_⟩
    omega
  · intro k hk
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hkpos : 0 < k.val := by
      by_contra h
      have hkval : k.val = 0 := by omega
      exact hk0 (ZMod.val_injective m (by simpa using hkval))
    have hval : k.val - 1 + 1 = k.val := by omega
    have hcast : (((k.val - 1 : ℕ) : ℝ) + 1) = (k.val : ℝ) := by
      exact_mod_cast hval
    simp only [hcast]

theorem cochraneSum_le_explicit (m N : ℕ) [NeZero m] (hm : 12 ≤ m) :
    cochraneSum m N ≤
      (4 * m / Real.pi ^ 2) *
        (Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
          1 / (((m / 2 : ℕ) : ℝ) + 1)) +
        (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
          ((m : ℝ) ^ 2 / 4 + m / 2) := by
  rw [cochraneSum_eq_finiteSineKernel m N (by omega)]
  exact finiteSineKernel_le_explicit m N hm


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002ArithmeticExplicit.lean. -/
namespace AlgNTex_10_5_3

set_option maxHeartbeats 1000000

private theorem pi_coefficients :
    (4 / Real.pi ^ 2 : ℝ) ≤ 406 / 1000 ∧
    Real.pi / (24 - Real.pi ^ 2) ≤ 224 / 1000 := by
  have hlo : (314 / 100 : ℝ) < Real.pi := by
    convert Real.pi_gt_d2 using 1 <;> norm_num
  have hhi : Real.pi < (315 / 100 : ℝ) := by
    convert Real.pi_lt_d2 using 1 <;> norm_num
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  have hden : 0 < 24 - Real.pi ^ 2 := by nlinarith
  constructor
  · apply (div_le_iff₀ hpi2).2
    nlinarith [sq_nonneg (Real.pi - 314 / 100)]
  · apply (div_le_iff₀ hden).2
    nlinarith

private theorem log_half_sum_le_log (m : ℕ) (hm : 12 ≤ m) :
    Real.log ((m / 2 : ℕ) : ℝ) + Real.log 2 ≤ Real.log m := by
  have hh : 0 < m / 2 := by omega
  have hcast : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ m := by
    exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
  have hlog : Real.log ((2 : ℝ) * (m / 2 : ℕ)) ≤ Real.log m :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by exact_mod_cast (Nat.ne_of_gt hh) : ((m / 2 : ℕ) : ℝ) ≠ 0)] at hlog
  linarith

private theorem inv_half_succ_le (m : ℕ) (hm : 12 ≤ m) :
    (1 : ℝ) / (((m / 2 : ℕ) : ℝ) + 1) ≤ 2 / m := by
  have hpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hhpos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hhpos]
  have hnat : m ≤ 2 * (m / 2 + 1) := by omega
  have hreal : (m : ℝ) ≤ 2 * (((m / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hnat
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hpos).2 (by nlinarith)

private theorem explicit_kernel_le_rational (m N : ℕ) [NeZero m]
    (hm : 12 ≤ m) :
    cochraneSum m N ≤
      (406 / 1000 : ℝ) * m * Real.log m +
        (371 / 750 : ℝ) * m + 63 / 50 := by
  have h := cochraneSum_le_explicit m N hm
  have hlog := log_half_sum_le_log m hm
  have hinv := inv_half_succ_le m hm
  have hcoef := pi_coefficients
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hlognonneg : 0 ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos m)
  have hden : 0 < 24 - Real.pi ^ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hA : 0 ≤ (4 / Real.pi ^ 2 : ℝ) := by positivity
  have hB : 0 ≤ Real.pi / (24 - Real.pi ^ 2) := by positivity
  have hangle :
      Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
          1 / (((m / 2 : ℕ) : ℝ) + 1) ≤
        Real.log m + 2 / 3 + 2 / m := by linarith
  have hanglepos : 0 ≤ Real.log m + 2 / 3 + 2 / m := by positivity
  have hmult := mul_le_mul_of_nonneg_left hangle (mul_nonneg hA hmpos.le)
  have hcoefmult := mul_le_mul_of_nonneg_right hcoef.1 hanglepos
  have hcoefmult' := mul_le_mul_of_nonneg_left hcoefmult hmpos.le
  have hBmult := mul_le_mul_of_nonneg_right hcoef.2 (by
    nlinarith : 0 ≤ (m : ℝ) + 2)
  have hrew : (4 * m / Real.pi ^ 2 : ℝ) = (4 / Real.pi ^ 2) * m := by ring
  have hrewB :
      (4 * Real.pi / ((24 - Real.pi ^ 2) * m)) *
        ((m : ℝ) ^ 2 / 4 + m / 2) =
      (Real.pi / (24 - Real.pi ^ 2)) * ((m : ℝ) + 2) := by
    field_simp [ne_of_gt hmpos, ne_of_gt hden]
    ring
  rw [hrew, hrewB] at h
  have hmain :
      (4 / Real.pi ^ 2) * m *
          (Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
            1 / (((m / 2 : ℕ) : ℝ) + 1)) ≤
        (406 / 1000 : ℝ) * m *
          (Real.log m + 2 / 3 + 2 / m) := by
    calc
      _ ≤ (4 / Real.pi ^ 2) * m *
          (Real.log m + 2 / 3 + 2 / m) := hmult
      _ = m * ((4 / Real.pi ^ 2) *
          (Real.log m + 2 / 3 + 2 / m)) := by ring
      _ ≤ m * ((406 / 1000 : ℝ) *
          (Real.log m + 2 / 3 + 2 / m)) := hcoefmult'
      _ = _ := by ring
  calc
    cochraneSum m N ≤
        (4 / Real.pi ^ 2) * m *
          (Real.log ((m / 2 : ℕ) : ℝ) + 2 / 3 + Real.log 2 +
            1 / (((m / 2 : ℕ) : ℝ) + 1)) +
          (Real.pi / (24 - Real.pi ^ 2)) * (m + 2) := h
    _ ≤ (406 / 1000 : ℝ) * m *
          (Real.log m + 2 / 3 + 2 / m) +
        (224 / 1000 : ℝ) * (m + 2) := add_le_add hmain hBmult
    _ = _ := by field_simp [ne_of_gt hmpos]; ring

private theorem log_nat_ge_two_of_thirteen (m : ℕ) (hm : 13 ≤ m) :
    (2 : ℝ) ≤ Real.log m := by
  have hexp : Real.exp (2 : ℝ) < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 : ℝ)]
  have hmreal : (9 : ℝ) ≤ m := by exact_mod_cast (by omega : 9 ≤ m)
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < m)).mpr
    (le_trans hexp.le hmreal)

theorem cochraneSum_le_half_bound (m N : ℕ) [NeZero m]
    (hm : 13 ≤ m) :
    cochraneSum m N ≤ (m : ℝ) * (1 + Real.log m) / 2 := by
  have h := explicit_kernel_le_rational m N (by omega)
  have hmreal : (13 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := log_nat_ge_two_of_thirteen m hm
  have hprod : (2 : ℝ) * m ≤ m * Real.log m := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity)
      (sub_nonneg.mpr hlog)]
  nlinarith

private theorem log_nat_ge_five_of_303 (m : ℕ) (hm : 303 ≤ m) :
    (5 : ℝ) ≤ Real.log m := by
  have hexp : Real.exp (5 : ℝ) < 303 := by
    have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
      simpa using Real.exp_nat_mul (1 : ℝ) 5
    rw [hpow]
    calc
      _ < (3 : ℝ) ^ 5 := by gcongr; exact Real.exp_one_lt_three
      _ < 303 := by norm_num
  have hmreal : (303 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < m)).mpr
    (le_trans hexp.le hmreal)

theorem cochraneSum_le_three_bound (m N : ℕ) [NeZero m]
    (hm : 303 ≤ m) :
    4 * cochraneSum m N ≤
      (m : ℝ) * Real.sqrt 3 * (1 + Real.log m) := by
  have h := explicit_kernel_le_rational m N (by omega)
  have hmreal : (303 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := log_nat_ge_five_of_303 m hm
  have hprod : (5 : ℝ) * m ≤ m * Real.log m := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity)
      (sub_nonneg.mpr hlog)]
  have hroot : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_nonneg (3 : ℝ)]
  have hnonneg : (0 : ℝ) ≤ m * (1 + Real.log m) := by positivity
  have hrootprod := mul_le_mul_of_nonneg_left hroot hnonneg
  nlinarith

theorem twice_conductor_bound_le_three_lift (q : ℕ)
    (hq0 : 0 < q) (hq100 : q ≤ 100) :
    2 * (Real.sqrt q * (1 + Real.log q) / 2) ≤
      Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqreal : (q : ℝ) ≤ 100 := by exact_mod_cast hq100
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
  have hlog5 : Real.log q ≤ 5 := by
    apply (Real.log_le_iff_le_exp hqpos).2
    have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
      simpa using Real.exp_nat_mul (1 : ℝ) 5
    rw [hpow]
    have hlower : (27 / 10 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have hpowlo : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by
      gcongr
    have hnum : (100 : ℝ) < (27 / 10 : ℝ) ^ 5 := by norm_num
    linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).2
      Real.exp_one_lt_three.le
  have hroot : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_nonneg (3 : ℝ)]
  have hL : 0 ≤ 1 + Real.log q + Real.log 3 := by linarith
  have hrootprod := mul_le_mul_of_nonneg_right hroot hL
  have hratio : 2 * (1 + Real.log q) ≤
      Real.sqrt 3 * (1 + Real.log q + Real.log 3) := by
    nlinarith
  have hsq : Real.sqrt (q * 3) = Real.sqrt q * Real.sqrt 3 := by
    exact Real.sqrt_mul (Nat.cast_nonneg q) 3
  have hlg : Real.log (q * 3) = Real.log q + Real.log 3 := by
    exact Real.log_mul (ne_of_gt hqpos) (by norm_num)
  rw [hsq, hlg]
  have hqroot : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hratio hqroot]

theorem sharp_bound_three_extension_of_small_conductor (q N : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hq100 : q ≤ 100)
    (hψ : ∀ K : ℕ,
      ‖∑ n ∈ Finset.range K, ψ n‖ ≤
        Real.sqrt q * (1 + Real.log q) / 2) :
    ‖∑ n ∈ Finset.range N,
      (ψ.changeLevel (dvd_mul_right q 3)) n‖ ≤
        Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
  letI : NeZero (q * 3) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
  have heq := character_prefix_prime_extension q (q * 3) 3 N ψ
    (by norm_num) rfl
  rw [heq]
  calc
    _ ≤ ‖∑ n ∈ Finset.range N, ψ n‖ +
        ‖ψ 3 * ∑ j ∈ Finset.range (if N = 0 then 0 else (N - 1) / 3 + 1), ψ j‖ :=
      norm_sub_le _ _
    _ ≤ ‖∑ n ∈ Finset.range N, ψ n‖ +
        ‖ψ 3‖ * ‖∑ j ∈ Finset.range (if N = 0 then 0 else (N - 1) / 3 + 1), ψ j‖ := by
      rw [norm_mul]
    _ ≤ 2 * (Real.sqrt q * (1 + Real.log q) / 2) := by
      have hn := hψ N
      have hm := hψ (if N = 0 then 0 else (N - 1) / 3 + 1)
      have hc := ψ.norm_le_one (3 : ZMod q)
      have hB : 0 ≤ Real.sqrt q * (1 + Real.log q) / 2 := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
        have := Real.log_nonneg hq1
        positivity
      nlinarith [mul_le_mul hc hm (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))]
    _ ≤ _ := twice_conductor_bound_le_three_lift q (NeZero.pos q) hq100


end AlgNTex_10_5_3


/- Reused proof work from .workspace/tmp/NT9002BaseDispatcher.lean. -/
open scoped ZMod

namespace AlgNTex_10_5_3

set_option maxHeartbeats 1000000

private theorem changeLevel_prefix_bound_congr_local (q m n N : ℕ)
    (ξ : DirichletCharacter ℂ q) (hqm : q ∣ m) (hqn : q ∣ n)
    (hmn : m = n) (B : ℝ)
    (h : ‖∑ k ∈ Finset.range N, (ξ.changeLevel hqm) k‖ ≤ B) :
    ‖∑ k ∈ Finset.range N, (ξ.changeLevel hqn) k‖ ≤ B := by
  subst n
  exact h

/-- A sharp bound for a primitive character, once the finite kernel estimate
has been established for large moduli. -/
theorem primitive_sharp_of_kernel_bound (q N : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel : ∀ (m : ℕ) [NeZero m] (N : ℕ), 13 ≤ m →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ‖∑ n ∈ Finset.range N, ψ n‖ ≤
      Real.sqrt q * (1 + Real.log q) / 2 := by
  by_cases hq : q ≤ 12
  · exact sharp_prefix_of_small_modulus q ψ hψne N hq
  · have hq13 : 13 ≤ q := by omega
    apply character_sharp_of_fourier_and_kernel_bound ψ hψne N
      (Real.sqrt q) _ (Real.sqrt_nonneg q) le_rfl (hkernel q N hq13)
    intro k _
    rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
    exact primitive_gauss_shift_norm_le ψ hψ (-k)

theorem primitive_two_base_of_kernel_bound (q N : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel : ∀ (m : ℕ) [NeZero m] (N : ℕ), 13 ≤ m →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ‖∑ n ∈ Finset.range N, (ψ.changeLevel (dvd_mul_right q 2)) n‖ ≤
      Real.sqrt (q * 2) * (1 + Real.log (q * 2)) / 2 := by
  letI : NeZero (q * 2) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
  have hne : ψ.changeLevel (dvd_mul_right q 2) ≠ 1 := by
    intro h
    exact hψne ((DirichletCharacter.changeLevel_eq_one_iff
      (dvd_mul_right q 2)).mp h)
  by_cases hm : q * 2 ≤ 12
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      sharp_prefix_of_small_modulus (q * 2)
        (ψ.changeLevel (dvd_mul_right q 2)) hne N hm
  · have hm13 : 13 ≤ q * 2 := by omega
    by_cases h2 : 2 ∣ q
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        sharp_bound_old_prime_extension q (q * 2) 2 N ψ
          (by norm_num) h2 rfl
          (primitive_sharp_of_kernel_bound q N ψ hψ hψne hkernel)
    · have hc : q.Coprime 2 :=
        Nat.coprime_comm.mpr ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2)
      apply primitive_two_extension_sharp_of_kernel_bound q N hc ψ hψ hψne
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hkernel (q * 2) N hm13

theorem primitive_three_base_of_explicit_kernel (q N : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel : ∀ (m : ℕ) [NeZero m] (N : ℕ), 13 ≤ m →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ‖∑ n ∈ Finset.range N, (ψ.changeLevel (dvd_mul_right q 3)) n‖ ≤
      Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
  letI : NeZero (q * 3) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
  have hne : ψ.changeLevel (dvd_mul_right q 3) ≠ 1 := by
    intro h
    exact hψne ((DirichletCharacter.changeLevel_eq_one_iff
      (dvd_mul_right q 3)).mp h)
  by_cases hm : q * 3 ≤ 15
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      sharp_prefix_of_modulus_le_fifteen (q * 3)
        (ψ.changeLevel (dvd_mul_right q 3)) hne N hm
  · have hm16 : 16 ≤ q * 3 := by omega
    by_cases h3 : 3 ∣ q
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        sharp_bound_old_prime_extension q (q * 3) 3 N ψ
          (by norm_num) h3 rfl
          (primitive_sharp_of_kernel_bound q N ψ hψ hψne hkernel)
    · have hc : q.Coprime 3 :=
        Nat.coprime_comm.mpr ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
      by_cases hq100 : q ≤ 100
      · exact sharp_bound_three_extension_of_small_conductor q N ψ hq100
          (fun K => primitive_sharp_of_kernel_bound q K ψ hψ hψne hkernel)
      have hm303 : 303 ≤ q * 3 := by omega
      by_cases hperiod : N % (q * 3) = 0
      · rw [sum_range_mod (q * 3) (ψ.changeLevel (dvd_mul_right q 3)) hne N,
          hperiod]
        simp
        have hq1 : (1 : ℝ) ≤ q * 3 := by exact_mod_cast NeZero.pos (q * 3)
        have := Real.log_nonneg hq1
        positivity
      · have hprefix := primitive_prime_extension_prefix_kernel_bound
          q 3 N (by norm_num) hc ψ hψ hψne
        have hthree := cochraneSum_le_three_bound (q * 3) N hm303
        have hsum :
            (∑ k ∈ (Finset.univ.erase (0 : ZMod (q * 3))),
              ‖fourierKernel (q * 3) N k‖) = cochraneSum (q * 3) N :=
          (cochraneSum_eq_kernel_norm (q * 3) N).symm
        rw [hsum] at hprefix
        have hmpos : (0 : ℝ) < (q * 3 : ℕ) := by
          exact_mod_cast NeZero.pos (q * 3)
        have hqroot : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
        have hlog : 0 ≤ 1 + Real.log (q * 3) := by
          have hm1 : (1 : ℝ) ≤ (q * 3 : ℕ) := by
            exact_mod_cast NeZero.pos (q * 3)
          have hl : 0 ≤ Real.log (q * 3) := by
            simpa only [Nat.cast_mul] using Real.log_nonneg hm1
          linarith
        have hmul := mul_le_mul_of_nonneg_left hthree hqroot
        calc
          _ ≤ ((3 - 1 : ℕ) * Real.sqrt q) / (q * 3 : ℕ) *
              cochraneSum (q * 3) N := hprefix
          _ ≤ Real.sqrt (q * 3) * (1 + Real.log (q * 3)) / 2 := by
            rw [Real.sqrt_mul (Nat.cast_nonneg q)]
            norm_num only [show (3 - 1 : ℕ) = 2 by decide]
            rw [div_mul_eq_mul_div]
            apply (div_le_iff₀ hmpos).2
            have hcast : (((q * 3 : ℕ) : ℝ)) = (q : ℝ) * 3 := by norm_num
            rw [hcast] at hmul ⊢
            ring_nf at hmul ⊢
            linarith

theorem primitive_six_base_of_kernel_bound (q N : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel : ∀ (m : ℕ) [NeZero m] (N : ℕ), 13 ≤ m →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ‖∑ n ∈ Finset.range N, (ψ.changeLevel (dvd_mul_right q 6)) n‖ ≤
      Real.sqrt (q * 6) * (1 + Real.log (q * 6)) / 2 := by
  letI : NeZero (q * 6) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
  have hne : ψ.changeLevel (dvd_mul_right q 6) ≠ 1 := by
    intro h
    exact hψne ((DirichletCharacter.changeLevel_eq_one_iff
      (dvd_mul_right q 6)).mp h)
  by_cases hm : q * 6 ≤ 15
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      sharp_prefix_of_modulus_le_fifteen (q * 6)
        (ψ.changeLevel (dvd_mul_right q 6)) hne N hm
  · have hm13 : 13 ≤ q * 6 := by omega
    by_cases h2 : 2 ∣ q
    · haveI : NeZero (q * 3) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
      have hbase := primitive_three_base_of_explicit_kernel q N ψ hψ hψne
        hkernel
      have hold := sharp_bound_old_prime_extension (q * 3) (q * 6) 2 N
        (ψ.changeLevel (dvd_mul_right q 3)) (by norm_num)
        (dvd_mul_of_dvd_left h2 3) (by omega) (by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbase)
      convert hold using 1 <;> try { norm_num [mul_assoc] }
      rw [DirichletCharacter.changeLevel_trans]
    · by_cases h3 : 3 ∣ q
      · haveI : NeZero (q * 2) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
        have hbase := primitive_two_base_of_kernel_bound q N ψ hψ hψne hkernel
        have hold := sharp_bound_old_prime_extension (q * 2) (q * 6) 3 N
          (ψ.changeLevel (dvd_mul_right q 2)) (by norm_num)
          (dvd_mul_of_dvd_left h3 2) (by omega) (by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbase)
        convert hold using 1 <;> try { norm_num [mul_assoc] }
        rw [DirichletCharacter.changeLevel_trans]
      · have hc2 : q.Coprime 2 :=
          Nat.coprime_comm.mpr ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2)
        have hc3 : (q * 2).Coprime 3 := by
          apply Nat.coprime_comm.mpr
          apply (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
          intro hd
          rcases (by norm_num : Nat.Prime 3).dvd_mul.mp hd with hq | ht
          · exact h3 hq
          · norm_num at ht
        haveI : NeZero (q * 2) := ⟨mul_ne_zero (NeZero.ne q) (by norm_num)⟩
        haveI : NeZero ((q * 2) * 3) := ⟨by simpa [mul_assoc] using (NeZero.ne (q * 6))⟩
        have hbase := primitive_two_three_extension_sharp_of_kernel_bound
          q N hc2 hc3 ψ hψ hψne (by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using
              hkernel ((q * 2) * 3) N (by omega))
        let ξ : DirichletCharacter ℂ (q * 2) :=
          ψ.changeLevel (dvd_mul_right q 2)
        have hmod : (q * 2) * 3 = q * 6 := by omega
        have hbdvd : q * 2 ∣ q * 6 := by
          rw [← hmod]
          exact dvd_mul_right (q * 2) 3
        have htrans := changeLevel_prefix_bound_congr_local
          (q * 2) ((q * 2) * 3) (q * 6) N ξ
          (dvd_mul_right (q * 2) 3) hbdvd hmod
          (Real.sqrt ((q * 2) * 3) *
            (1 + Real.log ((q * 2) * 3)) / 2) hbase
        have hchar : ψ.changeLevel (dvd_mul_right q 6) =
            ξ.changeLevel hbdvd := by
          rw [DirichletCharacter.changeLevel_trans]
        rw [hchar]
        convert htrans using 1 <;> norm_num [hmod, ξ, mul_assoc]

theorem four_small_prime_bases_of_analytic_bounds (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hψne : ψ ≠ 1)
    (hkernel : ∀ (m : ℕ) [NeZero m] (N : ℕ), 13 ≤ m →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod m)),
        ‖fourierKernel m N k‖) ≤
          (m : ℝ) * (1 + Real.log m) / 2) :
    ∀ t₂ t₃ : ℕ,
      (t₂ = 1 ∨ t₂ = 2) → (t₃ = 1 ∨ t₃ = 3) →
      ∀ (hb : q * (t₂ * t₃) ≠ 0) (N : ℕ),
      ‖∑ n ∈ Finset.range N,
        (ψ.changeLevel (dvd_mul_right q (t₂ * t₃))) n‖ ≤
        Real.sqrt (q * (t₂ * t₃)) *
          (1 + Real.log (q * (t₂ * t₃))) / 2 := by
  intro t₂ t₃ ht₂ ht₃ hb N
  rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl
  · have h := primitive_sharp_of_kernel_bound q N ψ hψ hψne hkernel
    have hmod : q = q * (1 * 1) := by simp
    have htransfer := changeLevel_prefix_bound_congr_local q q
      (q * (1 * 1)) N ψ (dvd_refl q) (dvd_mul_right q (1 * 1))
      hmod (Real.sqrt q * (1 + Real.log q) / 2) (by
        simpa only [DirichletCharacter.changeLevel_self] using h)
    simpa only [one_mul, mul_one, Nat.cast_mul, Nat.cast_one] using htransfer
  · simpa using
      primitive_three_base_of_explicit_kernel q N ψ hψ hψne hkernel
  · simpa using
      primitive_two_base_of_kernel_bound q N ψ hψ hψne hkernel
  · have hsix := primitive_six_base_of_kernel_bound q N ψ hψ hψne
      hkernel
    convert hsix using 1 <;> norm_num [Real.sqrt_mul, mul_assoc]

theorem polya_vinogradov_of_analytic_bounds (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ)
    (hkernel : ∀ (r : ℕ) [NeZero r] (N : ℕ), 13 ≤ r →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod r)),
        ‖fourierKernel r N k‖) ≤
          (r : ℝ) * (1 + Real.log r) / 2) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  let q := χ.conductor
  letI : NeZero q := ⟨χ.conductor_ne_zero (NeZero.ne m)⟩
  have hψ : χ.primitiveCharacter.IsPrimitive :=
    χ.primitiveCharacter_isPrimitive
  have hψne : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    have he := DirichletCharacter.changeLevel_primitiveCharacter χ
    rw [h] at he
    simpa using he.symm
  apply polya_vinogradov_of_small_prime_bases m χ hχ x
  exact four_small_prime_bases_of_analytic_bounds q χ.primitiveCharacter
    hψ hψne hkernel

theorem polya_vinogradov (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  apply polya_vinogradov_of_analytic_bounds m χ hχ x
  intro r _ N hr
  rw [show (∑ k ∈ (Finset.univ.erase (0 : ZMod r)),
      ‖fourierKernel r N k‖) = cochraneSum r N by
    exact (cochraneSum_eq_kernel_norm r N).symm]
  exact cochraneSum_le_half_bound r N hr


end AlgNTex_10_5_3


namespace AlgNTex_10_5_3

/-- (Polya-Vinogradov inequality) The initial sum of a nontrivial character
modulo `m` is bounded by `sqrt m * (1 + log m) / 2`. -/
theorem algNTex_10_5_3 (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (x : ℝ) :
    ‖∑ n ∈ Finset.Icc 0 (Int.floor x), χ n‖ ≤
      Real.sqrt m * (1 + Real.log m) / 2 := by
  exact polya_vinogradov m χ hχ x

#print axioms AlgNTex_10_5_3.algNTex_10_5_3

end AlgNTex_10_5_3
