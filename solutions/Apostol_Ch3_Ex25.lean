/- @problem
id:          NT-0001
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex25
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Apostol_Ch3_Ex25.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/10
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 25 -/
namespace Apostol_Ch3_Ex25

private lemma half_step (n : ℕ) :
    n ^ 2 / 4 + (n + 1) / 2 + (n + 2) / 2 = (n + 2) ^ 2 / 4 := by
  have h₁ : (n + 1) / 2 + (n + 2) / 2 = n + 1 := by omega
  have h₂ : (n + 2) ^ 2 = n ^ 2 + 4 * (n + 1) := by ring
  omega

private lemma sum_halves (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, k / 2) = n ^ 2 / 4 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih _ =>
      rw [show n + 2 = (n + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (n + 1) + 1)]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [ih]
      exact half_step n

private lemma third_step (n : ℕ) :
    n * (n - 1) / 6 + (n + 1) / 3 + (n + 2) / 3 + (n + 3) / 3 =
      (n + 3) * ((n + 3) - 1) / 6 := by
  have h₁ : (n + 1) / 3 + (n + 2) / 3 + (n + 3) / 3 = n + 1 := by omega
  have h₂ : (n + 3) * ((n + 3) - 1) = n * (n - 1) + 6 * (n + 1) := by
    cases n with
    | zero => norm_num
    | succ m => simp; ring
  omega

private lemma sum_thirds (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, k / 3) = n * (n - 1) / 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h₀ : n = 0
      · subst n; norm_num
      by_cases h₁ : n = 1
      · subst n; norm_num
      by_cases h₂ : n = 2
      · subst n; norm_num; omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm := ih m (by omega : m < m + 3)
      rw [show m + 3 = (m + 2) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (m + 2) + 1)]
      rw [show m + 2 = (m + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (m + 1) + 1)]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [hm]
      exact third_step m

/-- (Apostol Ch.3, Ex. 25)
For every $n$,
\[ \sum_{k=1}^{n}\left[\tfrac{k}{2}\right] = \left[\tfrac{n^2}{4}\right]
   \quad\text{and}\quad
   \sum_{k=1}^{n}\left[\tfrac{k}{3}\right] = \left[\tfrac{n(n-1)}{6}\right]. \] -/
theorem statement (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k / 2) = (n ^ 2) / 4)
      ∧ (∑ k ∈ Finset.Icc 1 n, (k / 3) = (n * (n - 1)) / 6) := by
  exact ⟨sum_halves n, sum_thirds n⟩

end Apostol_Ch3_Ex25
