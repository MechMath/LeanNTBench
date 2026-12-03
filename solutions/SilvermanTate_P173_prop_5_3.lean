/- @problem
id:          NT-0402
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P173.prop.5.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P173_prop_5_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/402
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace NT0402

-- The two-step rational transformation is the Viète identity used in
-- Hardy–Wright, Theorem 412. Starting with a large ratio gives any finite
-- number of distinct rational points before clearing their denominators.
private def step (P : ℚ × ℚ) : ℚ × ℚ :=
  let x := P.1
  let y := P.2
  let X := x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3)
  let Y := y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3)
  (X * (X ^ 3 - 2 * Y ^ 3) / (X ^ 3 + Y ^ 3),
   Y * (2 * X ^ 3 - Y ^ 3) / (X ^ 3 + Y ^ 3))

private lemma first_id (x y : ℚ) (h : x ^ 3 - y ^ 3 ≠ 0) :
    (x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3)) ^ 3 -
    (y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3)) ^ 3 = x ^ 3 + y ^ 3 := by
  field_simp
  ring

private lemma second_id (X Y : ℚ) (h : X ^ 3 + Y ^ 3 ≠ 0) :
    (X * (X ^ 3 - 2 * Y ^ 3) / (X ^ 3 + Y ^ 3)) ^ 3 +
    (Y * (2 * X ^ 3 - Y ^ 3) / (X ^ 3 + Y ^ 3)) ^ 3 = X ^ 3 - Y ^ 3 := by
  field_simp
  ring

private lemma step_preserves (P : ℚ × ℚ) (hxy : P.1 ^ 3 - P.2 ^ 3 ≠ 0)
    (hXY : (P.1 * (P.1 ^ 3 + 2 * P.2 ^ 3) / (P.1 ^ 3 - P.2 ^ 3)) ^ 3 +
      (P.2 * (2 * P.1 ^ 3 + P.2 ^ 3) / (P.1 ^ 3 - P.2 ^ 3)) ^ 3 ≠ 0) :
    (step P).1 ^ 3 + (step P).2 ^ 3 = P.1 ^ 3 + P.2 ^ 3 := by
  exact (second_id _ _ hXY).trans (first_id _ _ hxy)

private def U (t : ℚ) : ℚ := t * (t ^ 3 + 2) / (2 * t ^ 3 + 1)
private def V (t : ℚ) : ℚ := t * (t ^ 3 - 2) / (2 * t ^ 3 - 1)

private lemma U_bounds {t : ℚ} (ht : 8 ≤ t) :
    t / 2 ≤ U t ∧ U t ≤ 3 * t / 4 := by
  have ht0 : 0 < t := by linarith
  have hc : (8 : ℚ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht _
  have hd : 0 < 2 * t ^ 3 + 1 := by positivity
  constructor
  · dsimp [U]
    apply (div_le_div_iff₀ (by norm_num) hd).2
    nlinarith
  · dsimp [U]
    apply (div_le_div_iff₀ hd (by norm_num)).2
    nlinarith [mul_nonneg (show 0 ≤ t by positivity) (show 0 ≤ t ^ 3 - 3 by nlinarith)]

private lemma V_bounds {u : ℚ} (hu : 4 ≤ u) :
    u / 3 ≤ V u ∧ V u ≤ u / 2 := by
  have hu0 : 0 < u := by linarith
  have hc : (4 : ℚ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu _
  have hd : 0 < 2 * u ^ 3 - 1 := by nlinarith
  constructor
  · dsimp [V]
    apply (div_le_div_iff₀ (by norm_num) hd).2
    nlinarith [mul_nonneg (show 0 ≤ u by positivity) (show 0 ≤ u ^ 3 - 5 by nlinarith)]
  · dsimp [V]
    apply (div_le_div_iff₀ hd (by norm_num)).2
    nlinarith

private lemma first_ratio (x y : ℚ) (hy : y ≠ 0)
    (hd : x ^ 3 - y ^ 3 ≠ 0) :
    (x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3)) /
      (y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3)) = U (x / y) := by
  unfold U
  field_simp

private lemma second_ratio (X Y : ℚ) (hY : Y ≠ 0)
    (hd : X ^ 3 + Y ^ 3 ≠ 0) :
    (X * (X ^ 3 - 2 * Y ^ 3) / (X ^ 3 + Y ^ 3)) /
      (Y * (2 * X ^ 3 - Y ^ 3) / (X ^ 3 + Y ^ 3)) = V (X / Y) := by
  unfold V
  field_simp

private lemma step_good (P : ℚ × ℚ) (hx : 0 < P.1) (hy : 0 < P.2)
    (hr : 8 ≤ P.1 / P.2) :
    0 < (step P).1 ∧ 0 < (step P).2 ∧
    P.1 / P.2 / 6 ≤ (step P).1 / (step P).2 ∧
    (step P).1 / (step P).2 < P.1 / P.2 ∧
    (step P).1 ^ 3 + (step P).2 ^ 3 = P.1 ^ 3 + P.2 ^ 3 := by
  let x := P.1
  let y := P.2
  have hratio : x / y = P.1 / P.2 := rfl
  have hxy : y * 8 ≤ x := by simpa [mul_comm] using (le_div_iff₀ hy).mp hr
  have hxy3 : y ^ 3 * 8 ^ 3 ≤ x ^ 3 := by
    calc
      y ^ 3 * (8 : ℚ) ^ 3 = (y * 8) ^ 3 := by ring
      _ ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxy _
  have hd : 0 < x ^ 3 - y ^ 3 := by nlinarith [pow_pos hy 3]
  let X := x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3)
  let Y := y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hXY : 0 < X ^ 3 + Y ^ 3 := by positivity
  have hR : X / Y = U (x / y) := first_ratio x y (ne_of_gt hy) (ne_of_gt hd)
  have hu : 4 ≤ X / Y := by
    rw [hR]
    have h := (U_bounds hr).1
    linarith
  have hXY3 : Y ^ 3 * 4 ^ 3 ≤ X ^ 3 := by
    have hmul : Y * 4 ≤ X := by simpa [mul_comm] using (le_div_iff₀ hY).mp hu
    calc
      Y ^ 3 * (4 : ℚ) ^ 3 = (Y * 4) ^ 3 := by ring
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hmul _
  have hnum1 : 0 < X ^ 3 - 2 * Y ^ 3 := by nlinarith [pow_pos hY 3]
  have hnum2 : 0 < 2 * X ^ 3 - Y ^ 3 := by nlinarith [pow_pos hY 3]
  have hpos1 : 0 < (step P).1 := by dsimp [step, X, Y]; exact div_pos (mul_pos hX hnum1) hXY
  have hpos2 : 0 < (step P).2 := by dsimp [step, X, Y]; exact div_pos (mul_pos hY hnum2) hXY
  have hR' : (step P).1 / (step P).2 = V (X / Y) := by
    exact second_ratio X Y (ne_of_gt hY) (ne_of_gt hXY)
  have hUb := U_bounds hr
  have hVb := V_bounds hu
  refine ⟨hpos1, hpos2, ?_, ?_, ?_⟩
  · rw [hR', hR]
    change x / y / 2 ≤ U (x / y) ∧ U (x / y) ≤ 3 * (x / y) / 4 at hUb
    rw [hR] at hVb
    nlinarith
  · rw [hR', hR]
    change x / y / 2 ≤ U (x / y) ∧ U (x / y) ≤ 3 * (x / y) / 4 at hUb
    rw [hR] at hVb
    nlinarith [show 0 < x / y by positivity]
  · exact step_preserves P (ne_of_gt hd) (ne_of_gt hXY)

private lemma iterate_good (P : ℚ × ℚ) (n : ℕ) (hx : 0 < P.1) (hy : 0 < P.2)
    (hr : 8 * 6 ^ n ≤ P.1 / P.2) :
    0 < ((step^[n]) P).1 ∧ 0 < ((step^[n]) P).2 ∧
    8 ≤ ((step^[n]) P).1 / ((step^[n]) P).2 ∧
    ((step^[n]) P).1 ^ 3 + ((step^[n]) P).2 ^ 3 = P.1 ^ 3 + P.2 ^ 3 := by
  induction n generalizing P with
  | zero =>
      simp only [Function.iterate_zero, id_eq]
      refine ⟨hx, hy, ?_, trivial⟩
      simpa using hr
  | succ n ih =>
      have hr8 : 8 ≤ P.1 / P.2 := by
        have : (1 : ℚ) ≤ 6 ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨hsx, hsy, hlo, hhi, hsum⟩ := step_good P hx hy hr8
      have hrnext : 8 * 6 ^ n ≤ (step P).1 / (step P).2 := by
        have he : (6 : ℚ) ^ (n + 1) = 6 ^ n * 6 := by simp [pow_succ, mul_comm]
        rw [he] at hr
        nlinarith
      have hi := ih (step P) hsx hsy hrnext
      simpa [Function.iterate_succ_apply, hsum] using hi

private lemma scale_integral (q : ℚ) (D : ℕ) (hd : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨q.num * k, ?_⟩
  have h := Rat.mul_den_eq_num q
  push_cast
  rw [← h]
  ring

private def point (N i : ℕ) : ℚ × ℚ :=
  (step^[i]) ((8 * 6 ^ N : ℕ), (1 : ℚ))

private lemma point_good (N i : ℕ) (hi : i ≤ N) :
    0 < (point N i).1 ∧ 0 < (point N i).2 ∧
    8 ≤ (point N i).1 / (point N i).2 ∧
    (point N i).1 ^ 3 + (point N i).2 ^ 3 = (8 * 6 ^ N : ℕ) ^ 3 + 1 := by
  have hp : (6 : ℚ) ^ i ≤ 6 ^ N := pow_le_pow_right₀ (by norm_num) hi
  have hb : 8 * 6 ^ i ≤ ((8 * 6 ^ N : ℕ) : ℚ) / 1 := by
    push_cast
    nlinarith
  exact iterate_good ((8 * 6 ^ N : ℕ), (1 : ℚ)) i (by positivity) (by norm_num) hb

private lemma point_ratio_anti (N : ℕ) :
    StrictAnti (fun i : Fin (N + 1) =>
      (point N i).1 / (point N i).2) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  have hi : (i : ℕ) ≤ N := Nat.le_of_lt i.isLt
  obtain ⟨hx, hy, hr, _⟩ := point_good N i hi
  have hs := (step_good (point N i) hx hy hr).2.2.2.1
  simpa only [point, Fin.val_succ, Fin.val_castSucc,
    Function.iterate_succ_apply'] using hs

private def commonDen (N : ℕ) : ℕ :=
  ∏ i : Fin (N + 1), (point N i).1.den * (point N i).2.den

private lemma commonDen_pos (N : ℕ) : 0 < commonDen N := by
  unfold commonDen
  exact Finset.prod_pos fun i _ => mul_pos (Rat.den_pos _) (Rat.den_pos _)

private lemma commonDen_dvd_fst (N : ℕ) (i : Fin (N + 1)) :
    (point N i).1.den ∣ commonDen N := by
  apply dvd_trans (dvd_mul_right _ _)
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

private lemma commonDen_dvd_snd (N : ℕ) (i : Fin (N + 1)) :
    (point N i).2.den ∣ commonDen N := by
  apply dvd_trans (dvd_mul_left _ _)
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

private lemma scaled_exists (N : ℕ) (i : Fin (N + 1)) :
    ∃ P : ℤ × ℤ,
      (P.1 : ℚ) = (commonDen N : ℚ) * (point N i).1 ∧
      (P.2 : ℚ) = (commonDen N : ℚ) * (point N i).2 := by
  obtain ⟨x, hx⟩ := scale_integral (point N i).1 (commonDen N)
    (commonDen_dvd_fst N i)
  obtain ⟨y, hy⟩ := scale_integral (point N i).2 (commonDen N)
    (commonDen_dvd_snd N i)
  exact ⟨(x,y),hx,hy⟩

private noncomputable def scaled (N : ℕ) (i : Fin (N + 1)) : ℤ × ℤ :=
  Classical.choose (scaled_exists N i)

private lemma scaled_eq (N : ℕ) (i : Fin (N + 1)) :
    ((scaled N i).1 : ℚ) = (commonDen N : ℚ) * (point N i).1 ∧
    ((scaled N i).2 : ℚ) = (commonDen N : ℚ) * (point N i).2 :=
  Classical.choose_spec (scaled_exists N i)

private lemma scaled_injective (N : ℕ) : Function.Injective (scaled N) := by
  intro i j hij
  have hi := scaled_eq N i
  have hj := scaled_eq N j
  have hD : (commonDen N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (commonDen_pos N))
  have hx : (point N i).1 = (point N j).1 :=
    mul_left_cancel₀ hD (hi.1.symm.trans ((congrArg (fun P : ℤ × ℤ => (P.1 : ℚ)) hij).trans hj.1))
  have hy : (point N i).2 = (point N j).2 :=
    mul_left_cancel₀ hD (hi.2.symm.trans ((congrArg (fun P : ℤ × ℤ => (P.2 : ℚ)) hij).trans hj.2))
  apply (point_ratio_anti N).injective
  exact congrArg₂ (· / ·) hx hy

private lemma scaled_cubic (N : ℕ) (i : Fin (N + 1)) :
    (scaled N i).1 ^ 3 + (scaled N i).2 ^ 3 =
      (commonDen N : ℤ) ^ 3 * ((8 * 6 ^ N : ℕ) : ℤ) ^ 3 +
        (commonDen N : ℤ) ^ 3 := by
  have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
  have hs := (point_good N i hi).2.2.2
  obtain ⟨hx, hy⟩ := scaled_eq N i
  have hq : (((scaled N i).1 ^ 3 + (scaled N i).2 ^ 3 : ℤ) : ℚ) =
      (((commonDen N : ℤ) ^ 3 * ((8 * 6 ^ N : ℕ) : ℤ) ^ 3 +
        (commonDen N : ℤ) ^ 3 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    calc
      ((commonDen N : ℚ) * (point N i).1) ^ 3 +
          ((commonDen N : ℚ) * (point N i).2) ^ 3 =
          (commonDen N : ℚ) ^ 3 *
            ((point N i).1 ^ 3 + (point N i).2 ^ 3) := by ring
      _ = _ := by rw [hs]; push_cast; ring
  exact_mod_cast hq

private theorem many_points (N : ℕ) :
    ∃ m : ℤ, 1 ≤ m ∧ ∃ S : Finset (ℤ × ℤ),
      N ≤ S.card ∧ ∀ P ∈ S, P.1 ^ 3 + P.2 ^ 3 = m := by
  classical
  let M := N + 1
  let D := commonDen M
  let m : ℤ := (D : ℤ) ^ 3 * ((8 * 6 ^ M : ℕ) : ℤ) ^ 3 + (D : ℤ) ^ 3
  let S : Finset (ℤ × ℤ) := Finset.univ.image (scaled M)
  refine ⟨m, ?_, S, ?_, ?_⟩
  · have hD : 0 < (D : ℤ) := by exact_mod_cast commonDen_pos M
    have hmp : 0 < m := by dsimp [m]; positivity
    omega
  · dsimp [S]
    rw [Finset.card_image_of_injective _ (scaled_injective M), Finset.card_univ, Fintype.card_fin]
    omega
  · intro P hP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    exact scaled_cubic M i

end NT0402

namespace SilvermanTate_P173_prop_5_3

/- ═══════════════ P173, Proposition 5.3 — for every N there is m with ≥ N integer points on x³+y³ = m ═══════════════ -/

namespace P173_prop_5_3

/-- **Silverman–Tate, Proposition 5.3.** For every integer `N ≥ 1` there is an integer `m ≥ 1`
such that the cubic curve `x³ + y³ = m` has at least `N` points with integer coordinates.

FIDELITY: "has at least `N` integer points" is encoded as the existence of a `Finset` of `N` or
more distinct integer pairs, each solving the equation; this is equivalent to the solution set
having at least `N` elements and avoids `Set.ncard` degeneracies. -/
theorem statement (N : ℕ) (hN : 1 ≤ N) :
    ∃ m : ℤ, 1 ≤ m ∧ ∃ S : Finset (ℤ × ℤ),
      N ≤ S.card ∧ ∀ P ∈ S, P.1 ^ 3 + P.2 ^ 3 = m := by
  cases N with
  | zero => omega
  | succ n => exact NT0402.many_points (n + 1)

end P173_prop_5_3

end SilvermanTate_P173_prop_5_3
