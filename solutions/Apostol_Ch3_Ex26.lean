/- @problem
id:          NT-0023
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex26
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex26.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/32
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 26 -/
namespace Apostol_Ch3_Ex26

private lemma sum_div_formula (a n : ℕ) (ha : 0 < a) :
    (∑ k ∈ Finset.Icc 1 n, k / a) =
      a * (n / a).choose 2 + (n / a) * (n % a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      let q := n / a
      let r := n % a
      have hdecomp : r + a * q = n := Nat.mod_add_div n a
      have hnext : n + 1 = (r + 1) + a * q := by omega
      have hr : r < a := Nat.mod_lt _ ha
      by_cases hboundary : r + 1 < a
      · have hdiv : (n + 1) / a = q := by
          rw [hnext, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hboundary]
          simp [q]
        have hmod : (n + 1) % a = r + 1 := by
          rw [hnext, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hboundary
        rw [hdiv, hmod]
        have hchoose : (q + 1).choose 2 = q.choose 2 + q := by
          simpa [Nat.add_comm] using Nat.choose_succ_succ q 1
        change a * q.choose 2 + q * (r + 1) + q =
          a * q.choose 2 + q * (r + 1 + 1)
        nlinarith
      · have heq : r + 1 = a := by omega
        have hdiv : (n + 1) / a = q + 1 := by
          rw [hnext, heq, Nat.add_mul_div_left a q ha]
          simp [Nat.div_self ha]
          omega
        have hmod : (n + 1) % a = 0 := by
          rw [hnext, heq, Nat.add_mul_mod_self_left, Nat.mod_self]
        rw [hdiv, hmod]
        have hchoose : (q + 1).choose 2 = q.choose 2 + q := by
          simpa [Nat.add_comm] using Nat.choose_succ_succ q 1
        change a * q.choose 2 + q * (r + 1) + (q + 1) =
          a * (q + 1).choose 2 + (q + 1) * (0 + 1)
        rw [hchoose, heq]
        nlinarith

/-- (Apostol Ch.3, Ex. 26)
For each $a \in \{1,2,\dots,7\}$ there exists an integer $b$ (depending on $a$) such that,
for all $n$,
\[ \sum_{k=1}^{n}\left[\tfrac{k}{a}\right] = \left[\tfrac{(2n+b)^2}{8a}\right]. \]-/
theorem statement (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 7) :
    ∃ b : ℤ, ∀ n : ℕ,
      ((∑ k ∈ Finset.Icc 1 n, ((k : ℤ) / a))
        = ⌊(((2 * (n : ℤ) + b) ^ 2 : ℤ) : ℝ) / (8 * a)⌋) := by
  refine ⟨2 - a, ?_⟩
  intro n
  let q := n / a
  let r := n % a
  have ha0 : 0 < a := by omega
  have hr : r < a := Nat.mod_lt _ ha0
  have hsum := sum_div_formula a n ha0
  have hform : (∑ k ∈ Finset.Icc 1 n, k / a : ℕ) =
      a * q.choose 2 + q * (r + 1) := by
    simpa [q, r] using hsum
  have hcastsum :
      (∑ k ∈ Finset.Icc 1 n, ((k : ℤ) / a)) =
        ((a * q.choose 2 + q * (r + 1) : ℕ) : ℤ) := by
    rw [show (∑ k ∈ Finset.Icc 1 n, ((k : ℤ) / a)) =
        ((∑ k ∈ Finset.Icc 1 n, k / a : ℕ) : ℤ) by
          simp [Int.natCast_ediv]]
    exact_mod_cast hform
  have hqr : n = a * q + r := by
    simpa [q, r, Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n a).symm
  let s : ℤ := 2 * r + 2 - a
  have hnum :
      ((2 * (n : ℤ) + (2 - a)) ^ 2 : ℤ) =
        8 * a * ((a * q.choose 2 + q * (r + 1) : ℕ) : ℤ) + s ^ 2 := by
    have hchoose : (q.choose 2 : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      exact Nat.cast_choose_two ℝ q
    have hreal :
        ((2 * (n : ℤ) + (2 - a)) ^ 2 : ℝ) =
          8 * a * ((a * q.choose 2 + q * (r + 1) : ℕ) : ℝ) + (s : ℝ) ^ 2 := by
      push_cast
      rw [show (n : ℝ) = a * q + r by exact_mod_cast hqr]
      rw [hchoose]
      dsimp [s]
      push_cast
      field_simp
      ring
    exact_mod_cast hreal
  have hslo : -(a : ℤ) ≤ s := by
    dsimp [s]
    omega
  have hshi : s ≤ a := by
    dsimp [s]
    omega
  have hsquare_le : s ^ 2 ≤ (a : ℤ) ^ 2 := by
    have hp : 0 ≤ ((a : ℤ) - s) * ((a : ℤ) + s) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hsmall : s ^ 2 < 8 * a := by
    have hprod : 0 < (a : ℤ) * (8 - a) :=
      mul_pos (by omega) (by omega)
    nlinarith
  have hden : (8 : ℤ) * a ≠ 0 := by omega
  rw [show (8 * (a : ℝ)) = ((8 * a : ℕ) : ℝ) by norm_num [Nat.cast_mul]]
  rw [Int.floor_div_natCast]
  simp only [Int.floor_intCast]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hnum, add_comm (8 * a * ((a * q.choose 2 + q * (r + 1) : ℕ) : ℤ)) (s ^ 2),
    Int.add_mul_ediv_left _ _ hden]
  have hrem : s ^ 2 / (8 * a : ℤ) = 0 := by
    apply Int.ediv_eq_zero_of_lt_abs
    · positivity
    · rw [abs_of_pos (by omega : (0 : ℤ) < 8 * a)]
      exact hsmall
  rw [hrem]
  simpa [q, r] using hcastsum

end Apostol_Ch3_Ex26
