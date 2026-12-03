import Mathlib

namespace AlgNTex_1_4_7

private lemma square_ne_twice_square (a b : ℤ) (ha : 0 ≤ a) (hb : b ≠ 0)
    (h : a ^ 2 = 2 * b ^ 2) : False := by
  have hb' : (|b| : ℤ) ≠ 0 := by simpa using hb
  have hbr : (0 : ℝ) < (|b| : ℤ) := by exact_mod_cast (abs_pos.mpr hb)
  have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hreal : (a : ℝ) ^ 2 = 2 * (((|b| : ℤ) : ℝ) ^ 2) := by
    have hh : a ^ 2 = 2 * (|b| : ℤ) ^ 2 := by simpa using h
    exact_mod_cast hh
  have hsqrt : (Real.sqrt 2 : ℝ) * (|b| : ℤ) = a := by
    have hs : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    apply (sq_eq_sq₀ (mul_nonneg hp hbr.le) har).mp
    rw [mul_pow, hs]
    exact hreal.symm
  have heq : (Real.sqrt 2 : ℝ) = (a : ℝ) / (|b| : ℤ) := by
    apply (eq_div_iff (ne_of_gt hbr)).mpr
    exact hsqrt
  exact (irrational_sqrt_two.ne_rational a |b|) heq

theorem algNTex_1_4_7 (x y z : ℤ) :
  x^4 - y^4 = 2 * z^2 → z = 0 := by
  intro h
  by_contra hz
  by_cases hy : y = 0
  · subst y
    have he : (x ^ 2) ^ 2 = 2 * z ^ 2 := by
      nlinarith [h]
    exact square_ne_twice_square (x ^ 2) z (sq_nonneg x) hz he
  have hx : x ≠ 0 := by
    intro hx
    subst x
    nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (y ^ 2)]
  have hfour : z ^ 4 + (x * y) ^ 4 = (y ^ 4 + z ^ 2) ^ 2 := by
    linear_combination y ^ 4 * h
  exact not_fermat_42 hz (mul_ne_zero hx hy) hfour

end AlgNTex_1_4_7
