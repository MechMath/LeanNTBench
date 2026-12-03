/- @problem
id:          NT-0017
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch14_Ex2.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/26
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 1000000



open scoped BigOperators

/-! ### Exercise 14.2 -/
namespace Apostol_Ch14_Ex2

/-- Exercise 2.  If `|x| < 1` then
`∏_{m=1}^∞ (1 + xᵐ) = ∏_{m=1}^∞ (1 - x^{2m-1})⁻¹`,
and one deduces that the number of partitions of `n` into unequal (distinct)
parts equals the number of partitions of `n` into odd parts.

In LaTeX:
`\prod_{m=1}^{\infty}(1+x^{m}) = \prod_{m=1}^{\infty}(1-x^{2m-1})^{-1}`, hence
`\#\{\text{partitions of } n \text{ into unequal parts}\}
   = \#\{\text{partitions of } n \text{ into odd parts}\}`.

(The product side ranges over `m ≥ 1`, encoded as `m+1` for `m : ℕ`; the
exponent `2m-1` is encoded as `2*m+1`.)

(Apostol Ch.14, Ex. 2) -/
theorem statement :
    (∀ x : ℝ, 0 ≤ x → x < 1 →
        ∏' m : ℕ, (1 + x ^ (m + 1)) = ∏' m : ℕ, (1 - x ^ (2 * m + 1))⁻¹) ∧
    (∀ n : ℕ,
        Finset.card (Nat.Partition.distincts n) = Finset.card (Nat.Partition.odds n)) := by
  constructor
  · intro x hx0 hx1
    have hgeom : Summable (fun n : ℕ => x ^ n) :=
      summable_geometric_of_lt_one hx0 hx1
    have htail : Summable (fun n : ℕ => x ^ (n + 1)) := by
      simpa using (summable_nat_add_iff (f := fun n : ℕ => x ^ n) 1).2 hgeom
    have hevenTail : Summable (fun n : ℕ => x ^ ((2 * n + 1) + 1)) := by
      have h := htail.comp_injective (i := fun n : ℕ => 2 * n + 1)
        (by intro a b hab; change 2 * a + 1 = 2 * b + 1 at hab; omega)
      simpa only [Function.comp_apply, Nat.mul_add, Nat.add_assoc] using h
    have hoddTail : Summable (fun n : ℕ => x ^ (2 * n + 1)) := by
      have h := hgeom.comp_injective (i := fun n : ℕ => 2 * n + 1)
        (by intro a b hab; change 2 * a + 1 = 2 * b + 1 at hab; omega)
      simpa only [Function.comp_apply] using h
    have hpow_le (n : ℕ) : x ^ (2 * n + 1) ≤ x := by
      rw [pow_succ]
      calc
        x ^ (2 * n) * x ≤ 1 * x := mul_le_mul_of_nonneg_right
          (pow_le_one₀ hx0 hx1.le) hx0
        _ = x := one_mul _
    have hmajor : Summable (fun n : ℕ => x ^ (2 * n + 1) / (1 - x)) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (hoddTail.mul_left (1 / (1 - x)))
    have hdev : Summable (fun n : ℕ =>
        x ^ (2 * n + 1) / (1 - x ^ (2 * n + 1))) := by
      apply Summable.of_nonneg_of_le
      · intro n
        have hp : x ^ (2 * n + 1) < 1 :=
          pow_lt_one₀ hx0 hx1 (by omega)
        have hd : 0 < 1 - x ^ (2 * n + 1) := by linarith
        exact div_nonneg (pow_nonneg hx0 _) hd.le
      · intro n
        have hp : x ^ (2 * n + 1) < 1 :=
          pow_lt_one₀ hx0 hx1 (by omega)
        have hd : 0 < 1 - x := by linarith
        have hdb : 1 - x ≤ 1 - x ^ (2 * n + 1) := by linarith [hpow_le n]
        exact div_le_div₀ (pow_nonneg hx0 _) le_rfl hd hdb
      · exact hmajor
    have hdevNorm : Summable (fun n : ℕ =>
        ‖x ^ (2 * n + 1) / (1 - x ^ (2 * n + 1))‖) := by
      have hn (n : ℕ) : 0 ≤ x ^ (2 * n + 1) / (1 - x ^ (2 * n + 1)) := by
        have hp : x ^ (2 * n + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
        exact div_nonneg (pow_nonneg hx0 _) (by linarith)
      exact hdev.congr (fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn n)])
    have hnormTail : Summable (fun n : ℕ => ‖x ^ (n + 1)‖) := by
      simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx0] using htail
    have hnormEven : Summable (fun n : ℕ => ‖x ^ ((2 * n + 1) + 1)‖) := by
      simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx0] using hevenTail
    have hplus : Multipliable (fun n : ℕ => 1 + x ^ (n + 1)) := by
      apply multipliable_one_add_of_summable
      simpa using hnormTail
    have hall : Multipliable (fun n : ℕ => 1 - x ^ (n + 1)) := by
      apply multipliable_one_add_of_summable
      simpa [Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg hx0] using htail
    have heven : Multipliable (fun n : ℕ => 1 - x ^ ((2 * n + 1) + 1)) := by
      apply multipliable_one_add_of_summable
      simpa [Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg hx0] using hevenTail
    have heven_ne : (∏' n : ℕ, (1 - x ^ ((2 * n + 1) + 1))) ≠ 0 := by
      apply tprod_one_add_ne_zero_of_summable
      · intro n
        have hpow : x ^ ((2 * n + 1) + 1) < 1 :=
          pow_lt_one₀ hx0 hx1 (by omega)
        linarith
      · simpa [Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg hx0] using hevenTail
    have hinv : Multipliable (fun n : ℕ => (1 - x ^ (2 * n + 1))⁻¹) := by
      apply (multipliable_one_add_of_summable hdevNorm).congr
      intro n
      have hp : x ^ (2 * n + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
      have hn : 1 - x ^ (2 * n + 1) ≠ 0 := by linarith
      field_simp [hn]
      ring
    have hodd_ne (n : ℕ) : 1 - x ^ (2 * n + 1) ≠ 0 := by
      have hp : x ^ (2 * n + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
      linarith
    have hodd : Multipliable (fun n : ℕ => 1 - x ^ (2 * n + 1)) := by
      apply multipliable_one_add_of_summable
      simpa [Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg hx0] using hoddTail
    have hinvProd :
        (∏' n : ℕ, (1 - x ^ (2 * n + 1))⁻¹) *
          (∏' n : ℕ, (1 - x ^ (2 * n + 1))) = 1 := by
      calc
        _ = ∏' n : ℕ, ((1 - x ^ (2 * n + 1))⁻¹ * (1 - x ^ (2 * n + 1))) :=
          (hinv.tprod_mul hodd).symm
        _ = ∏' n : ℕ, (1 : ℝ) := tprod_congr (fun n => inv_mul_cancel₀ (hodd_ne n))
        _ = 1 := by simp
    have hfac (n : ℕ) :
        (1 + x ^ (n + 1)) * (1 - x ^ (n + 1)) = 1 - x ^ ((2 * n + 1) + 1) := by
      have hpow : x ^ ((2 * n + 1) + 1) = (x ^ (n + 1)) ^ 2 := by
        rw [show (2 * n + 1) + 1 = (n + 1) * 2 by omega, pow_mul]
      rw [hpow]
      ring
    have hprodFactor :
        (∏' n : ℕ, (1 + x ^ (n + 1))) *
          (∏' n : ℕ, (1 - x ^ (n + 1))) =
            ∏' n : ℕ, (1 - x ^ ((2 * n + 1) + 1)) := by
      calc
        _ = ∏' n : ℕ, ((1 + x ^ (n + 1)) * (1 - x ^ (n + 1))) :=
          (hplus.tprod_mul hall).symm
        _ = _ := tprod_congr hfac
    have hsplit :
        (∏' n : ℕ, (1 - x ^ (n + 1))) =
          (∏' n : ℕ, (1 - x ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - x ^ ((2 * n + 1) + 1))) := by
      have ho : Multipliable (fun n : ℕ => 1 - x ^ ((2 * n + 1) + 1)) := by
        exact heven
      exact (tprod_even_mul_odd hodd ho).symm
    have hcancel :
        (∏' n : ℕ, (1 + x ^ (n + 1))) *
          (∏' n : ℕ, (1 - x ^ (2 * n + 1))) = 1 := by
      apply (mul_left_inj' heven_ne).mp
      simpa [hsplit, mul_assoc] using hprodFactor
    calc
      (∏' n : ℕ, (1 + x ^ (n + 1))) =
          (∏' n : ℕ, (1 - x ^ (2 * n + 1)))⁻¹ :=
        eq_inv_of_mul_eq_one_left hcancel
      _ = ∏' n : ℕ, (1 - x ^ (2 * n + 1))⁻¹ :=
        (eq_inv_of_mul_eq_one_left hinvProd).symm
  · intro n
    exact (Nat.Partition.card_odds_eq_card_distincts n).symm

end Apostol_Ch14_Ex2
