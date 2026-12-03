/- @problem
id:          NT-0032
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex21
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex21.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/41
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 21 -/

namespace Apostol_Ch5_Ex21

/-- **Exercise 21** (Apostol Ch.5, Ex. 21).
Let `n` be a positive integer which is not a square.  Prove that for every integer
`a` relatively prime to `n` there exist integers `x` and `y` satisfying
`a·x ≡ y (mod n)` with `0 < x < √n` and `0 < |y| < √n`. -/
theorem statement (n : ℕ) (hn : 0 < n) (hns : ¬ ∃ m, n = m ^ 2) (a : ℤ)
    (ha : Int.gcd a (n : ℤ) = 1) :
    ∃ x y : ℤ, a * x ≡ y [ZMOD (n : ℤ)] ∧
      0 < x ∧ (x : ℝ) < Real.sqrt n ∧ 0 < |y| ∧ (|y| : ℝ) < Real.sqrt n := by
  let s := Nat.sqrt n
  have hn2 : 1 < n := by
    by_contra h
    have hn1 : n = 1 := by omega
    apply hns ⟨1, by simp [hn1]⟩
  have hspos : 0 < s := Nat.sqrt_pos.mpr (by omega)
  have hslt : s < n := Nat.sqrt_lt_self hn2
  have hsSq : s ^ 2 < n := by
    have hle : s ^ 2 ≤ n := Nat.sqrt_le' n
    by_contra h
    have heq : s ^ 2 = n := by omega
    exact hns ⟨s, heq.symm⟩
  have hsRlt : (s : ℝ) < Real.sqrt n :=
    (Real.lt_sqrt (Nat.cast_nonneg s)).2 (by exact_mod_cast hsSq)
  have hsR' : Real.sqrt n < (s : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsplus : 0 < (s : ℝ) + 1 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hrootpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hratio : (n : ℝ) / ((s : ℝ) + 1) < Real.sqrt n := by
    rw [div_lt_iff₀ hsplus]
    calc
      (n : ℝ) = Real.sqrt n * Real.sqrt n := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ < Real.sqrt n * ((s : ℝ) + 1) := mul_lt_mul_of_pos_left hsR' hrootpos
  obtain ⟨j, k, hkpos, hkle, happrox⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((a : ℝ) / (n : ℝ)) hspos
  let y : ℤ := a * k - j * (n : ℤ)
  have hyreal : (y : ℝ) = (n : ℝ) * ((k : ℝ) * ((a : ℝ) / (n : ℝ)) - j) := by
    dsimp [y]
    push_cast
    field_simp
  have hybound : |(y : ℝ)| ≤ (n : ℝ) / ((s : ℝ) + 1) := by
    rw [hyreal, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |(k : ℝ) * ((a : ℝ) / (n : ℝ)) - j|
          ≤ (n : ℝ) * (1 / ((s : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg n)
      _ = (n : ℝ) / ((s : ℝ) + 1) := by ring
  have hylt : |(y : ℝ)| < Real.sqrt n := lt_of_le_of_lt hybound hratio
  have hkle' : k ≤ (s : ℤ) := hkle
  have hklt : k < (n : ℤ) := by
    exact lt_of_le_of_lt hkle' (Int.ofNat_lt.mpr hslt)
  have hyne : y ≠ 0 := by
    intro hy0
    have hdiv : (n : ℤ) ∣ a * k := by
      refine ⟨j, ?_⟩
      have : a * k - j * (n : ℤ) = 0 := by simpa [y] using hy0
      have heq : a * k = (n : ℤ) * j := by nlinarith
      exact heq
    have hcop : IsCoprime (n : ℤ) a := by
      apply (Int.isCoprime_iff_gcd_eq_one).2
      simpa [Int.gcd_comm] using ha
    have hdivk : (n : ℤ) ∣ k := hcop.dvd_of_dvd_mul_left hdiv
    have hnle : (n : ℤ) ≤ k :=
      (Int.le_iff_pos_of_dvd (by exact_mod_cast hn) hdivk).2 hkpos
    exact (not_lt_of_ge hnle) hklt
  refine ⟨k, y, ?_, hkpos, ?_, ?_, ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-j, ?_⟩
    dsimp [y]
    ring
  · calc
      (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hkle'
      _ < Real.sqrt n := hsRlt
  · exact abs_pos.mpr hyne
  · simpa only [Int.cast_abs] using hylt

end Apostol_Ch5_Ex21
