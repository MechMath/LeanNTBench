import Mathlib

/- ═══════════════ P203, Exercise 5.2 — solutions of ax³+bxy² = c satisfy max(|ax²|,|by²|) ≤ 1 + max(|a|,|b|)c² ═══════════════ -/

namespace P203_ex_5_2

/-- **Silverman–Tate, Exercise 5.2.** Let `a, b, c` be non-zero integers, and suppose that
`(x, y)` is a solution in integers to the equation `ax³ + bxy² = c`. Then
`max {|ax²|, |by²|} ≤ 1 + max {|a|, |b|} · c²`. -/
theorem statement (a b c x y : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * x ^ 3 + b * x * y ^ 2 = c) :
    max |a * x ^ 2| |b * y ^ 2| ≤ 1 + max |a| |b| * c ^ 2 := by
  have hfac : c = x * (a * x ^ 2 + b * y ^ 2) := by
    nlinarith [h]
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at hfac
    simp at hfac
    exact hc hfac
  have hd : a * x ^ 2 + b * y ^ 2 ≠ 0 := by
    intro hd
    rw [hd] at hfac
    simp at hfac
    exact hc hfac
  have habs : |c| = |x| * |a * x ^ 2 + b * y ^ 2| := by
    rw [hfac, abs_mul]
  let M : ℤ := max |a| |b|
  have hM : 0 ≤ M := by
    dsimp [M]
    exact le_trans (abs_nonneg a) (le_max_left _ _)
  have haM : |a| ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hbM : |b| ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hMone : 1 ≤ M := by
    dsimp [M]
    rcases le_total |a| |b| with hab | hba
    · rw [max_eq_right hab]
      exact Int.one_le_abs hb
    · rw [max_eq_left hba]
      exact Int.one_le_abs ha
  have hXone : 1 ≤ |x| := Int.one_le_abs hx
  let d : ℤ := a * x ^ 2 + b * y ^ 2
  have hdabs : |c| = |x| * |d| := by
    simpa [d] using habs
  have hdone : 1 ≤ |d| := Int.one_le_abs hd
  have hXsq : 1 ≤ |x| ^ 2 := by nlinarith [sq_nonneg (|x| - 1)]
  have hMXsq : 1 ≤ M * |x| ^ 2 := by
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ M * |x| ^ 2 :=
        mul_le_mul hMone hXsq (by norm_num) (by linarith [sq_nonneg |x|])
  have hsecond : 0 ≤ M * |x| ^ 2 * (|d| + 1) - 1 := by
    have hleft : 0 ≤ M * |x| ^ 2 := by positivity
    have hD : 1 ≤ |d| + 1 := by linarith
    have hprod : 1 ≤ M * |x| ^ 2 * (|d| + 1) := by
      calc
        1 ≤ M * |x| ^ 2 := hMXsq
        _ = M * |x| ^ 2 * 1 := by ring
        _ ≤ M * |x| ^ 2 * (|d| + 1) :=
          mul_le_mul_of_nonneg_left hD hleft
    linarith
  have hgap : 0 ≤ (|d| - 1) * (M * |x| ^ 2 * (|d| + 1) - 1) :=
    mul_nonneg (sub_nonneg.mpr hdone) hsecond
  have hmain : |d| + M * |x| ^ 2 ≤ 1 + M * |c| ^ 2 := by
    rw [hdabs]
    nlinarith [hgap]
  have hU : |a * x ^ 2| ≤ 1 + M * c ^ 2 := by
    have hUeq : |a * x ^ 2| = |a| * |x| ^ 2 := by rw [abs_mul, abs_pow]
    rw [hUeq]
    have hUx : |a| * |x| ^ 2 ≤ M * |x| ^ 2 :=
      mul_le_mul_of_nonneg_right haM (sq_nonneg |x|)
    have hbound : M * |x| ^ 2 ≤ 1 + M * |c| ^ 2 := by
      have hdnonneg : 0 ≤ |d| := abs_nonneg d
      linarith [hmain]
    calc
      |a| * |x| ^ 2 ≤ M * |x| ^ 2 := hUx
      _ ≤ 1 + M * |c| ^ 2 := hbound
      _ = 1 + M * c ^ 2 := by rw [sq_abs]
  have hV : |b * y ^ 2| ≤ 1 + M * c ^ 2 := by
    have hVeq : b * y ^ 2 = d - a * x ^ 2 := by
      dsimp [d]
      ring
    have htriangle : |b * y ^ 2| ≤ |d| + |a * x ^ 2| := by
      rw [hVeq]
      calc
        |d - a * x ^ 2| = |d + -(a * x ^ 2)| := rfl
        _ ≤ |d| + |-(a * x ^ 2)| := abs_add_le _ _
        _ = |d| + |a * x ^ 2| := by simp
    have hUbound : |a * x ^ 2| ≤ M * |x| ^ 2 := by
      have hUeq : |a * x ^ 2| = |a| * |x| ^ 2 := by rw [abs_mul, abs_pow]
      rw [hUeq]
      exact mul_le_mul_of_nonneg_right haM (sq_nonneg |x|)
    have hbound : |d| + |a * x ^ 2| ≤ 1 + M * |c| ^ 2 := by linarith [hmain]
    calc
      |b * y ^ 2| ≤ |d| + |a * x ^ 2| := htriangle
      _ ≤ 1 + M * |c| ^ 2 := hbound
      _ = 1 + M * c ^ 2 := by rw [sq_abs]
  simpa [M] using max_le hU hV

end P203_ex_5_2
