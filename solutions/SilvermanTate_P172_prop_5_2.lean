import Mathlib

namespace P172_prop_5_2

private lemma cube_diff_bound (a b : ℤ) (hb : 0 ≤ b) (hd : 1 ≤ a - b) :
    3 * a ^ 2 ≤ 4 * (a ^ 3 - b ^ 3) := by
  let d := a - b
  let q := 3 * b ^ 2 + 3 * b * d + d ^ 2
  have hd' : 1 ≤ d := by simpa [d] using hd
  have hd0 : 0 ≤ d := by omega
  have ha : a = b + d := by dsimp [d]; omega
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hmul : q ≤ d * q := by
    calc
      q = 1 * q := by ring
      _ ≤ d * q := mul_le_mul_of_nonneg_right hd' hq
  have hid : a ^ 3 - b ^ 3 = d * q := by
    dsimp [d, q]
    rw [ha]
    ring
  have hcmp : 3 * (b + d) ^ 2 ≤ 4 * q := by
    dsimp [q]
    nlinarith [sq_nonneg b, sq_nonneg d, mul_nonneg hb hd0]
  rw [hid, ha]
  nlinarith

private lemma cube_abs_bound (m x y : ℤ) (hm : 1 ≤ m)
    (hxy : x ^ 3 + y ^ 3 = m) : 3 * |x| ^ 2 ≤ 4 * m := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases hy : 0 ≤ y
    · by_cases hx0 : x = 0
      · simp [hx0]
        nlinarith [sq_nonneg y, mul_nonneg (le_of_lt (by omega : 0 < m)) (sq_nonneg y)]
      · have hx1 : 1 ≤ x := by omega
        have hy3 : 0 ≤ y ^ 3 := by positivity
        have hfac : 0 ≤ x ^ 2 * (4 * x - 3) :=
          mul_nonneg (sq_nonneg x) (by omega)
        nlinarith [hxy, hfac]
    · let b : ℤ := -y
      have hb : 0 ≤ b := by dsimp [b]; omega
      have hyEq : y = -b := by dsimp [b]; ring
      rw [hyEq] at hxy
      ring_nf at hxy
      have hlt : b < x := by
        by_contra hn
        have hle : x ≤ b := le_of_not_gt hn
        have hp : x ^ 3 ≤ b ^ 3 := by gcongr
        nlinarith
      have hgap : 1 ≤ x - b := by omega
      have hdiff := cube_diff_bound x b hb hgap
      nlinarith [hxy]
  · by_cases hy : 0 ≤ y
    · let b : ℤ := -x
      have hb : 0 ≤ b := by dsimp [b]; omega
      have hxEq : x = -b := by dsimp [b]; ring
      rw [hxEq] at hxy
      ring_nf at hxy
      have hlt : b < y := by
        by_contra hn
        have hle : y ≤ b := le_of_not_gt hn
        have hp : y ^ 3 ≤ b ^ 3 := by gcongr
        nlinarith
      have hgap : 1 ≤ y - b := by omega
      have hdiff := cube_diff_bound y b hb hgap
      have hby : b ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - b)]
      rw [hxEq, abs_neg, abs_of_nonneg hb]
      nlinarith [hxy]
    · have hx1 : x ≤ -1 := by omega
      have hy1 : y ≤ -1 := by omega
      have hx3 : x ^ 3 ≤ 0 := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : x ≤ 0) hx2]
      have hy3 : y ^ 3 ≤ 0 := by
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : y ≤ 0) hy2]
      nlinarith [hxy]

theorem statement (m : ℤ) (hm : 1 ≤ m) (x y : ℤ) (hxy : x ^ 3 + y ^ 3 = m) :
    ((max |x| |y| : ℤ) : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / 3) := by
  have hxInt := cube_abs_bound m x y hm hxy
  have hyInt := cube_abs_bound m y x hm (by nlinarith [hxy])
  have hmR : 0 < (m : ℝ) / 3 := by exact div_pos (by exact_mod_cast hm) (by norm_num)
  let B : ℝ := 2 * Real.sqrt ((m : ℝ) / 3)
  have hxSq : ((|x| : ℤ) : ℝ) ^ 2 ≤ B ^ 2 := by
    have hcast : (3 : ℝ) * ((|x| : ℤ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by exact_mod_cast hxInt
    have hs : Real.sqrt ((m : ℝ) / 3) ^ 2 = (m : ℝ) / 3 := Real.sq_sqrt hmR.le
    dsimp [B]
    nlinarith [hs]
  have hySq : ((|y| : ℤ) : ℝ) ^ 2 ≤ B ^ 2 := by
    have hcast : (3 : ℝ) * ((|y| : ℤ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by exact_mod_cast hyInt
    have hs : Real.sqrt ((m : ℝ) / 3) ^ 2 = (m : ℝ) / 3 := Real.sq_sqrt hmR.le
    dsimp [B]
    nlinarith [hs]
  have hxLe : ((|x| : ℤ) : ℝ) ≤ B :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hxSq
  have hyLe : ((|y| : ℤ) : ℝ) ≤ B :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hySq
  change ((max |x| |y| : ℤ) : ℝ) ≤ B
  simpa [B, Int.cast_max] using max_le hxLe hyLe

end P172_prop_5_2
