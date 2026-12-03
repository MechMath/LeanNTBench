/- @problem
id:          NT-0425
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P203.ex.5.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_P203_ex_5_6.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/425
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P203_ex_5_6



/- ═══════════════ P203, Exercise 5.6 — integer points on C_d : y² = x³ + d ═══════════════ -/

namespace P203_ex_5_6

/-- The set of integer points `C_d(ℤ) = {(x, y) : x, y ∈ ℤ and y² = x³ + d}` on the curve
`C_d : y² = x³ + d`. -/
def intPoints (d : ℤ) : Set (ℤ × ℤ) := {P : ℤ × ℤ | P.2 ^ 2 = P.1 ^ 3 + d}

/- A triple represents the rational point `(a/b²,c/b³)` on `y²=x³+3`.
The recurrence is the duplication formula, with denominators left unreduced. -/
private structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

private def step (T : Triple) : Triple :=
  ⟨T.a ^ 4 - 24 * T.a * T.b ^ 6,
   2 * T.b * T.c,
   -(T.a ^ 6 + 60 * T.a ^ 3 * T.b ^ 6 - 72 * T.b ^ 12)⟩

private def T : ℕ → Triple
  | 0 => ⟨1, 1, 2⟩
  | n + 1 => step (T n)

private lemma T_curve (n : ℕ) : (T n).c ^ 2 = (T n).a ^ 3 + 3 * (T n).b ^ 6 := by
  induction n with
  | zero => norm_num [T]
  | succ n ih =>
    simp only [T, step]
    have ih2 : (T n).c ^ 6 = ((T n).a ^ 3 + 3 * (T n).b ^ 6) ^ 3 := by
      rw [← ih]
      ring
    linear_combination
      (192 * (T n).b ^ 6 * ((T n).a ^ 6 + 6 * (T n).a ^ 3 * (T n).b ^ 6 +
        (T n).a ^ 3 * (T n).c ^ 2 + 9 * (T n).b ^ 12 +
        3 * (T n).b ^ 6 * (T n).c ^ 2 + (T n).c ^ 4)) * ih +
      -384 * (T n).b ^ 6 * ih2

private lemma T_a_odd (n : ℕ) : Odd (T n).a := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    simp only [T, step]
    rcases ih with ⟨k, hk⟩
    refine ⟨(8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 - 24 * (T n).b ^ 6 * k + 4 * k -
      12 * (T n).b ^ 6), ?_⟩
    rw [hk]
    ring

private lemma T_c_odd_of_pos (n : ℕ) : Odd (T (n+1)).c := by
  simp only [T, step]
  rcases T_a_odd n with ⟨k, hk⟩
  refine ⟨-32 * k ^ 6 - 96 * k ^ 5 - 120 * k ^ 4 - 80 * k ^ 3 - 30 * k ^ 2 -
    6 * k - 1 - 240 * (T n).b ^ 6 * k ^ 3 - 360 * (T n).b ^ 6 * k ^ 2 -
    180 * (T n).b ^ 6 * k - 30 * (T n).b ^ 6 + 36 * (T n).b ^ 12, ?_⟩
  rw [hk]
  ring

private lemma b_dvd_succ (n : ℕ) : (T n).b ∣ (T (n+1)).b := by
  simp [T, step]
  use 2 * (T n).c
  ring

private lemma b_ne_zero (n : ℕ) : (T n).b ≠ 0 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    simp only [T, step]
    have hc : (T n).c ≠ 0 := by
      rcases n with _ | n
      · norm_num [T]
      · rcases T_c_odd_of_pos n with ⟨k, hk⟩
        rw [hk]
        omega
    exact mul_ne_zero (mul_ne_zero (by norm_num) ih) hc

private lemma b_dvd_of_le {i n : ℕ} (h : i ≤ n) : (T i).b ∣ (T n).b := by
  induction n with
  | zero => simp_all
  | succ n hn =>
    rcases h.eq_or_lt with rfl | hlt
    · exact dvd_refl _
    · exact dvd_trans (hn (Nat.le_of_lt_succ hlt)) (b_dvd_succ n)

private def X (n i : ℕ) : ℤ := (T i).a * ((T n).b / (T i).b) ^ 2
private def Y (n i : ℕ) : ℤ := (T i).c * ((T n).b / (T i).b) ^ 3
private def d (n : ℕ) : ℤ := 3 * (T n).b ^ 6

private lemma point_mem (n i : ℕ) (hi : i ≤ n) : (X n i, Y n i) ∈ intPoints (d n) := by
  rw [show X n i = (T i).a * ((T n).b / (T i).b)^2 by rfl,
    show Y n i = (T i).c * ((T n).b / (T i).b)^3 by rfl]
  change _ = _
  have hb := b_dvd_of_le hi
  have hbn := b_ne_zero i
  obtain ⟨q, hq⟩ := hb
  rw [hq, Int.mul_ediv_cancel_left _ hbn]
  simp only [d]
  rw [hq]
  linear_combination q ^ 6 * T_curve i

end P203_ex_5_6
end SilvermanTate_P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private lemma c_ne_zero (n : ℕ) : (T n).c ≠ 0 := by
  rcases n with _ | n
  · norm_num [T]
  · rcases T_c_odd_of_pos n with ⟨k, hk⟩
    rw [hk]
    omega

private lemma b_val (n : ℕ) : padicValInt 2 (T (n+1)).b = n+2 := by
  induction n with
  | zero =>
    change padicValInt 2 4 = 2
    have h : padicValInt 2 (2 * (2 : ℤ)) = padicValInt 2 (2 : ℤ) + padicValInt 2 (2 : ℤ) :=
      padicValInt.mul (by norm_num) (by norm_num)
    have ht : padicValInt 2 (2 : ℤ) = 1 := by
      exact padicValInt.of_nat.trans (padicValNat.self (by omega))
    rw [ht] at h
    norm_num at h
    exact h
  | succ n ih =>
    have hodd : ¬ (2 : ℤ) ∣ (T (n+1)).c := by
      rcases T_c_odd_of_pos n with ⟨k, hk⟩
      rw [hk]
      omega
    have hs := @padicValInt_mul_eq_succ 2 inferInstance
      ((T (n+1)).b * (T (n+1)).c)
      (mul_ne_zero (b_ne_zero (n+1)) (c_ne_zero (n+1)))
    have hs' : padicValInt 2 ((T (n+1)).b * (T (n+1)).c * (2 : ℤ)) =
        padicValInt 2 ((T (n+1)).b * (T (n+1)).c) + 1 := hs
    have heq : (T (n+1+1)).b = (T (n+1)).b * (T (n+1)).c * 2 := by
      simp only [T, step]
      ring
    rw [heq, hs', padicValInt.mul (b_ne_zero (n+1)) (c_ne_zero (n+1)),
      padicValInt.eq_zero_of_not_dvd hodd, ih]

end SilvermanTate_P203_ex_5_6.P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private lemma X_val (n i : ℕ) (hi : i ≤ n) :
    padicValInt 2 (X (n+1) (i+1)) = 2 * (n-i) := by
  unfold X
  have hdiv := b_dvd_of_le (Nat.succ_le_succ hi)
  have hq : (T (n+1)).b / (T (i+1)).b ≠ 0 := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Int.mul_ediv_cancel_left _ (b_ne_zero (i+1))]
    intro hz
    subst q
    simp at hq
    exact b_ne_zero (n+1) hq
  have hai : (T (i+1)).a ≠ 0 := by
    rcases T_a_odd (i+1) with ⟨k, hk⟩
    rw [hk]
    omega
  rw [padicValInt.mul hai (pow_ne_zero _ hq)]
  have ha : padicValInt 2 (T (i+1)).a = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rcases T_a_odd (i+1) with ⟨k, hk⟩
    rw [hk]
    omega
  rw [ha, zero_add]
  have hpow : padicValInt 2 (((T (n+1)).b / (T (i+1)).b)^2) =
      padicValInt 2 ((T (n+1)).b / (T (i+1)).b) +
      padicValInt 2 ((T (n+1)).b / (T (i+1)).b) := by
    rw [pow_two, padicValInt.mul hq hq]
  rw [hpow]
  have hmul := @padicValInt.mul 2 inferInstance (T (i+1)).b
    ((T (n+1)).b / (T (i+1)).b) (b_ne_zero (i+1)) hq
  have hcancel : (T (i+1)).b * ((T (n+1)).b / (T (i+1)).b) = (T (n+1)).b :=
    Int.mul_ediv_cancel' hdiv
  rw [hcancel, b_val, b_val] at hmul
  omega

private lemma X_injective_on (n : ℕ) :
    Set.InjOn (fun i : ℕ => X (n+1) (i+1)) (Set.Iic n) := by
  intro i hi j hj heq
  change i ≤ n at hi
  change j ≤ n at hj
  have hv : padicValInt 2 (X (n+1) (i+1)) =
      padicValInt 2 (X (n+1) (j+1)) := congrArg _ heq
  rw [X_val n i hi, X_val n j hj] at hv
  omega

end SilvermanTate_P203_ex_5_6.P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private def points (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (n+1)).image (fun i => (X (n+1) (i+1), Y (n+1) (i+1)))

private lemma points_card (n : ℕ) : (points n).card = n+1 := by
  rw [points, Finset.card_image_iff.mpr]
  · simp
  · intro i hi j hj heq
    apply X_injective_on n (by simpa using hi) (by simpa using hj)
    exact congrArg Prod.fst heq

private lemma points_subset (n : ℕ) : ↑(points n) ⊆ intPoints (d (n+1)) := by
  intro P hP
  simp only [points, Finset.coe_image, Finset.coe_range, Set.image_image, Set.mem_image,
    Set.mem_setOf_eq] at hP
  obtain ⟨i, hi, rfl⟩ := hP
  exact point_mem (n+1) (i+1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp hi))

private lemma d_pos (n : ℕ) : 1 ≤ d n := by
  unfold d
  have hb : 1 ≤ (T n).b ^ 6 := by
    have h1 : (T n).b ^ 6 ≠ 0 := pow_ne_zero 6 (b_ne_zero n)
    have h2 : 0 ≤ (T n).b ^ 6 := by positivity
    omega
  omega

/-- **Silverman–Tate, Exercise 5.6(a).** For every integer `N ≥ 1` there is an integer `d ≥ 1`
so that `C_d(ℤ)` contains at least `N` points.

FIDELITY: "contains at least `N` points" is encoded as the existence of a `Finset` of `N` or
more distinct integer points contained in `C_d(ℤ)`. -/
theorem statement_a (N : ℕ) (_hN : 1 ≤ N) :
    ∃ d : ℤ, 1 ≤ d ∧ ∃ S : Finset (ℤ × ℤ), N ≤ S.card ∧ ↑S ⊆ intPoints d := by
  refine ⟨d (N+1), d_pos (N+1), points N, ?_, points_subset N⟩
  rw [points_card]
  omega

end SilvermanTate_P203_ex_5_6.P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private def M (n : ℕ) : ℤ := max 256 (max |(T n).a| (max |(T n).b| |(T n).c|))

private lemma M_large (n : ℕ) : 256 ≤ M n := le_max_left _ _
private lemma a_le_M (n : ℕ) : |(T n).a| ≤ M n :=
  (le_max_left _ _).trans (le_max_right _ _)
private lemma b_le_M (n : ℕ) : |(T n).b| ≤ M n :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
private lemma c_le_M (n : ℕ) : |(T n).c| ≤ M n :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma M_growth (n : ℕ) : M (n+1) ≤ (M n)^13 := by
  let m := M n
  have hm : 256 ≤ m := M_large n
  have ha : |(T n).a| ≤ m := a_le_M n
  have hb : |(T n).b| ≤ m := b_le_M n
  have hc : |(T n).c| ≤ m := c_le_M n
  have hm0 : 0 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have ha' : |(T (n+1)).a| ≤ 25 * m ^ 7 := by
    simp only [T, step]
    calc
      |(T n).a ^ 4 - 24 * (T n).a * (T n).b ^ 6| ≤
          |(T n).a ^ 4| + |24 * (T n).a * (T n).b ^ 6| := abs_sub _ _
      _ ≤ 25 * m ^ 7 := by
        rw [abs_pow, abs_mul, abs_mul, abs_pow]
        norm_num
        have h1 : |(T n).a| ^ 4 ≤ m ^ 4 := by gcongr
        have h2 : |(T n).a| * |(T n).b| ^ 6 ≤ m ^ 7 := by
          calc
            _ ≤ m * m ^ 6 := by gcongr
            _ = m ^ 7 := by ring
        have h3 : m ^ 4 ≤ m ^ 7 := by gcongr <;> omega
        nlinarith
  have hb' : |(T (n+1)).b| ≤ 2 * m ^ 2 := by
    simp only [T, step]
    rw [abs_mul, abs_mul]
    norm_num
    calc
      2 * |(T n).b| * |(T n).c| ≤ 2 * m * m := by gcongr
      _ = 2 * m ^ 2 := by ring
  have hc' : |(T (n+1)).c| ≤ 133 * m ^ 12 := by
    simp only [T, step, abs_neg]
    calc
      |(T n).a ^ 6 + 60 * (T n).a ^ 3 * (T n).b ^ 6 - 72 * (T n).b ^ 12| ≤
          |(T n).a ^ 6| + |60 * (T n).a ^ 3 * (T n).b ^ 6| +
            |72 * (T n).b ^ 12| := by
              calc
                _ ≤ |(T n).a ^ 6 + 60 * (T n).a ^ 3 * (T n).b ^ 6| +
                    |72 * (T n).b ^ 12| := abs_sub _ _
                _ ≤ _ := by gcongr; exact abs_add_le _ _
      _ ≤ 133 * m ^ 12 := by
        rw [abs_pow, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        norm_num
        have h1 : |(T n).a| ^ 6 ≤ m ^ 6 := by gcongr
        have h2 : |(T n).a| ^ 3 * |(T n).b| ^ 6 ≤ m ^ 9 := by
          calc
            _ ≤ m ^ 3 * m ^ 6 := by gcongr
            _ = m ^ 9 := by ring
        have h3 : |(T n).b| ^ 12 ≤ m ^ 12 := by gcongr
        have h4 : m ^ 6 ≤ m ^ 12 := by gcongr <;> omega
        have h5 : m ^ 9 ≤ m ^ 12 := by gcongr <;> omega
        nlinarith
  have h256 : 256 ≤ m ^ 13 := by
    have hp : m ^ 1 ≤ m ^ 13 := by gcongr <;> omega
    simpa using hm.trans (by simpa using hp)
  have h25 : 25 * m ^ 7 ≤ m ^ 13 := by
    have hp : m ^ 7 ≤ m ^ 12 := by gcongr <;> omega
    have hq : 25 * m ^ 12 ≤ m ^ 13 := by
      calc
        _ ≤ m * m ^ 12 := by gcongr; omega
        _ = m ^ 13 := by ring
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans hq
  have h2 : 2 * m ^ 2 ≤ m ^ 13 := by
    have hp : m ^ 2 ≤ m ^ 12 := by gcongr <;> omega
    have hq : 2 * m ^ 12 ≤ m ^ 13 := by
      calc
        _ ≤ m * m ^ 12 := by gcongr; omega
        _ = m ^ 13 := by ring
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans hq
  have h133 : 133 * m ^ 12 ≤ m ^ 13 := by
    calc
      _ ≤ m * m ^ 12 := by gcongr; omega
      _ = m ^ 13 := by ring
  exact max_le h256 (max_le (ha'.trans h25) (max_le (hb'.trans h2) (hc'.trans h133)))

end SilvermanTate_P203_ex_5_6.P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private lemma M_bound (n : ℕ) : M n ≤ (M 0) ^ (13^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      M (n+1) ≤ M n ^ 13 := M_growth n
      _ ≤ ((M 0) ^ (13^n)) ^ 13 := by gcongr <;> exact le_trans (by omega : (0:ℤ) ≤ 256) (M_large n)
      _ = (M 0) ^ (13^(n+1)) := by rw [← pow_mul]; congr 1

private lemma d_le_M (n : ℕ) : d n ≤ 3 * (M n)^6 := by
  unfold d
  have hb := b_le_M n
  have hp : (T n).b ^ 6 ≤ (M n)^6 := by
    have heq : (T n).b ^ 6 = |(T n).b| ^ 6 := by
      rw [← abs_pow]
      exact (abs_eq_self.mpr (by positivity)).symm
    rw [heq]
    gcongr
  omega

private lemma d_bound (n : ℕ) : d n ≤ 3 * ((M 0) ^ (13^n)) ^ 6 :=
  (d_le_M n).trans (mul_le_mul_of_nonneg_left (by
    exact pow_le_pow_left₀ (by exact le_trans (by norm_num : (0:ℤ) ≤ 256) (M_large n)) (M_bound n) 6) (by norm_num))

private lemma loglog_d_le (n : ℕ) :
    Real.log (Real.log (d n : ℝ)) ≤ (n : ℝ) * Real.log 13 + 1531 := by
  have hdpos : (0 : ℝ) < d n := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one (d_pos n))
  have hdbound : (d n : ℝ) ≤ 3 * ((M 0 : ℝ) ^ (13^n)) ^ 6 := by exact_mod_cast d_bound n
  have hM0 : (M 0 : ℝ) = 256 := by norm_num [M, T]
  rw [hM0] at hdbound
  have hlog := Real.log_le_log hdpos hdbound
  have hlog3 : Real.log 3 ≤ 2 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num) using 1 <;> norm_num
  have hlog256 : Real.log 256 ≤ 255 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num) using 1 <;> norm_num
  have h256pos : (0 : ℝ) < (256:ℝ) ^ (13^n) := by positivity
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (ne_of_gt h256pos)),
    Real.log_pow, Real.log_pow] at hlog
  have hinner : Real.log (d n : ℝ) ≤ 1532 * (13:ℝ)^n := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hlog
    have hpow : (1:ℝ) ≤ (13:ℝ)^n := one_le_pow₀ (by norm_num)
    have hmul := mul_nonneg (sub_nonneg.mpr hlog256)
      (by positivity : (0:ℝ) ≤ (13:ℝ)^n)
    nlinarith
  have hlogdnon : 0 ≤ Real.log (d n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast d_pos n)
  rcases eq_or_lt_of_le hlogdnon with hzero | hpos
  · rw [← hzero, Real.log_zero]
    have hn : (0:ℝ) ≤ (n:ℝ) * Real.log 13 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  · have hll := Real.log_le_log hpos hinner
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hll
    have hconst : Real.log 1532 ≤ 1531 := by
      convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 1532 by norm_num) using 1 <;> norm_num
    nlinarith

end SilvermanTate_P203_ex_5_6.P203_ex_5_6

namespace SilvermanTate_P203_ex_5_6.P203_ex_5_6

private lemma val_pow (z : ℤ) (hz : z ≠ 0) (k : ℕ) :
    padicValInt 2 (z ^ k) = k * padicValInt 2 z := by
  induction k with
  | zero => simp [padicValInt.one]
  | succ k ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero _ hz) hz, ih]
    simp [Nat.succ_mul, mul_add, add_comm]

private lemma d_val (n : ℕ) : padicValInt 2 (d (n+1)) = 6 * (n+2) := by
  unfold d
  rw [padicValInt.mul (by norm_num) (pow_ne_zero _ (b_ne_zero (n+1))),
    padicValInt.eq_zero_of_not_dvd (by norm_num : ¬ (2:ℤ) ∣ 3), zero_add,
    val_pow _ (b_ne_zero (n+1)), b_val]

private lemma d_injective : Function.Injective (fun n : ℕ => d (n+1)) := by
  intro n m h
  have hv : padicValInt 2 (d (n+1)) = padicValInt 2 (d (m+1)) := congrArg _ h
  rw [d_val, d_val] at hv
  omega

private lemma log13_le : Real.log 13 ≤ 12 := by
  convert Real.log_le_sub_one_of_pos (show (0:ℝ)<13 by norm_num) using 1 <;> norm_num

private lemma qualifying (n : ℕ) (hn : 192 ≤ n) :
    1 ≤ d (n+1) ∧ ∃ S : Finset (ℤ × ℤ), ↑S ⊆ intPoints (d (n+1)) ∧
      (1/20:ℝ) * Real.log (Real.log (d (n+1):ℝ)) < (S.card:ℝ) := by
  refine ⟨d_pos (n+1), points n, points_subset n, ?_⟩
  rw [points_card]
  have hbound := loglog_d_le (n+1)
  have hlog := log13_le
  have hn' : (192:ℝ) ≤ n := by exact_mod_cast hn
  have hscale : ((n+1:ℕ):ℝ) * Real.log 13 ≤ ((n+1:ℕ):ℝ) * 12 :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  push_cast at hbound hscale ⊢
  norm_num at hbound hscale ⊢
  nlinarith

/-- **Silverman–Tate, Exercise 5.6(b).** There is a constant `κ > 0` and infinitely many integers
`d ≥ 1` such that `#C_d(ℤ) > κ · log log d`.

FIDELITY: per the source footnote, the increasing sequence `1 ≤ d₁ < d₂ < ⋯` is encoded as
"there exist infinitely many `d ≥ 1`" (`Set.Infinite`); `#C_d(ℤ) > κ·log log d` is encoded as
the existence of a finite subset of `C_d(ℤ)` of cardinality exceeding `κ·log log d`, which is
exactly the assertion that `C_d(ℤ)` has more than `κ·log log d` elements. -/
theorem statement_b :
    ∃ κ : ℝ, 0 < κ ∧
      {d : ℤ | 1 ≤ d ∧ ∃ S : Finset (ℤ × ℤ), ↑S ⊆ intPoints d ∧
        κ * Real.log (Real.log (d : ℝ)) < (S.card : ℝ)}.Infinite := by
  refine ⟨1/20, by norm_num, ?_⟩
  have hset : Set.range (fun n : ℕ => d (n+193)) ⊆
      {d : ℤ | 1 ≤ d ∧ ∃ S : Finset (ℤ × ℤ), ↑S ⊆ intPoints d ∧
        (1/20:ℝ) * Real.log (Real.log (d : ℝ)) < (S.card : ℝ)} := by
    rintro d ⟨n, rfl⟩
    convert qualifying (n+192) (by omega) using 1 <;> congr 1 <;> omega
  apply (Set.infinite_range_of_injective (fun n m h => ?_)).mono hset
  have hh : d ((n+192)+1) = d ((m+192)+1) := by simpa [Nat.add_assoc] using h
  have := d_injective hh
  omega

end SilvermanTate_P203_ex_5_6.P203_ex_5_6
