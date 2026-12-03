/- @problem
id:          NT-0022
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex24
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex24.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/31
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 24 -/
namespace Apostol_Ch3_Ex24

private lemma sum_ite_le (N m : ℕ) (hm : m ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, if k ≤ m then 1 else 0) = m := by
  rw [Finset.sum_boole]
  have hs : {k ∈ Finset.Icc 1 N | k ≤ m} = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hs]
  simp

private lemma left_iff (x : ℝ) (n k : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    k ≤ ⌊Real.sqrt (x / n)⌋₊ ↔ ((n * k ^ 2 : ℕ) : ℝ) ≤ x := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor
  · intro hk
    have hk' : (k : ℝ) ≤ ⌊Real.sqrt (x / n)⌋₊ := by exact_mod_cast hk
    have hf : (⌊Real.sqrt (x / n)⌋₊ : ℝ) ≤ Real.sqrt (x / n) :=
      Nat.floor_le (by positivity)
    have hs : (k : ℝ) ≤ Real.sqrt (x / n) := hk'.trans hf
    rw [Real.le_sqrt hkreal (by positivity)] at hs
    rw [le_div_iff₀ hnpos] at hs
    have heq : ((n * k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 * n := by
      push_cast
      ring
    rw [heq]
    exact hs
  · intro hk
    have heq : ((n * k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 * n := by
      push_cast
      ring
    have hk' : (k : ℝ) ^ 2 * n ≤ x := by simpa [heq] using hk
    have hdiv : (k : ℝ) ^ 2 ≤ x / n := (le_div_iff₀ hnpos).2 hk'
    have hs : (k : ℝ) ≤ Real.sqrt (x / n) :=
      (Real.le_sqrt hkreal (by positivity)).2 hdiv
    exact Nat.le_floor hs

private lemma right_iff (x : ℝ) (n k : ℕ) (hk : 1 ≤ k) (hx : 0 ≤ x) :
    n ≤ ⌊x / (k : ℝ) ^ 2⌋₊ ↔ ((n * k ^ 2 : ℕ) : ℝ) ≤ x := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkden : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hkpos
  constructor
  · intro hn
    have hn' : (n : ℝ) ≤ ⌊x / (k : ℝ) ^ 2⌋₊ := by exact_mod_cast hn
    have hf : (⌊x / (k : ℝ) ^ 2⌋₊ : ℝ) ≤ x / (k : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    have hd : (n : ℝ) ≤ x / (k : ℝ) ^ 2 := hn'.trans hf
    rw [le_div_iff₀ hkden] at hd
    have heq : ((n * k ^ 2 : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) ^ 2 := by
      push_cast
      ring
    rw [heq]
    exact hd
  · intro hn
    have heq : ((n * k ^ 2 : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) ^ 2 := by
      push_cast
      ring
    have hn' : (n : ℝ) * (k : ℝ) ^ 2 ≤ x := by simpa [heq] using hn
    have hd : (n : ℝ) ≤ x / (k : ℝ) ^ 2 := (le_div_iff₀ hkden).2 hn'
    exact Nat.le_floor hd

/-- (Apostol Ch.3, Ex. 24)
For $x \ge 1$,
\[ \sum_{n\le x}\left[\sqrt{\tfrac{x}{n}}\right] = \sum_{n\le \sqrt{x}}\left[\tfrac{x}{n^2}\right]. \] -/
theorem statement (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ⌊Real.sqrt (x / n)⌋₊)
      = ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ⌊x / (n : ℝ) ^ 2⌋₊ := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hleft_bound : ∀ n ∈ Finset.Icc 1 N, ⌊Real.sqrt (x / n)⌋₊ ≤ N := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hdiv : x / n ≤ x := div_le_self hx0 hnreal
    have hsqrt : Real.sqrt (x / n) ≤ x := by
      calc
        Real.sqrt (x / n) ≤ Real.sqrt x := Real.sqrt_le_sqrt hdiv
        _ ≤ x := (Real.sqrt_le_iff).2 ⟨hx0, by nlinarith [hx]⟩
    exact Nat.floor_le_floor hsqrt
  have hright_bound : ∀ k ∈ Finset.Icc 1 N, ⌊x / (k : ℝ) ^ 2⌋₊ ≤ N := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hdiv : x / (k : ℝ) ^ 2 ≤ x := div_le_self hx0 hden
    exact Nat.floor_le_floor hdiv
  calc
    (∑ n ∈ Finset.Icc 1 N, ⌊Real.sqrt (x / n)⌋₊)
        = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            if k ≤ ⌊Real.sqrt (x / n)⌋₊ then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          symm
          exact sum_ite_le N ⌊Real.sqrt (x / n)⌋₊ (hleft_bound n hn)
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if k ≤ ⌊Real.sqrt (x / n)⌋₊ then 1 else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if n ≤ ⌊x / (k : ℝ) ^ 2⌋₊ then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have h₁ := left_iff x n k hn1 hx0
          have h₂ := right_iff x n k hk1 hx0
          rw [if_congr (h₁.trans h₂.symm) rfl rfl]
    _ = ∑ k ∈ Finset.Icc 1 N, ⌊x / (k : ℝ) ^ 2⌋₊ := by
          apply Finset.sum_congr rfl
          intro k hk
          exact sum_ite_le N ⌊x / (k : ℝ) ^ 2⌋₊ (hright_bound k hk)
    _ = ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ⌊x / (n : ℝ) ^ 2⌋₊ := by
          symm
          have hroot : ⌊Real.sqrt x⌋₊ ≤ N := by
            have hs : Real.sqrt x ≤ x := (Real.sqrt_le_iff).2
              ⟨hx0, by nlinarith [hx]⟩
            exact Nat.floor_le_floor hs
          apply Finset.sum_subset (Finset.Icc_subset_Icc_right hroot)
          intro k hk hknot
          have hkpos : (0 : ℝ) < k := by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            exact_mod_cast (by omega : 0 < k)
          have hkroot : ⌊Real.sqrt x⌋₊ < k := by
            have hkn : ¬ k ≤ ⌊Real.sqrt x⌋₊ := by
              intro hle
              exact hknot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
            omega
          have hroot_lt : Real.sqrt x < k := by
            exact (Nat.floor_lt (Real.sqrt_nonneg x)).1 hkroot
          have hxbound : x < (k : ℝ) ^ 2 := by
            have hs : Real.sqrt x < Real.sqrt ((k : ℝ) ^ 2) := by
              simpa [Real.sqrt_sq (le_of_lt hkpos)] using hroot_lt
            exact (Real.sqrt_lt_sqrt_iff hx0).1 hs
          have hq : x / (k : ℝ) ^ 2 < 1 := (div_lt_iff₀ (sq_pos_of_pos hkpos)).2 (by nlinarith)
          have hfloor : ⌊x / (k : ℝ) ^ 2⌋₊ = 0 := by
            have hf : ⌊x / (k : ℝ) ^ 2⌋₊ < 1 :=
              (Nat.floor_lt (by positivity : 0 ≤ x / (k : ℝ) ^ 2)).2 (by simpa using hq)
            omega
          simp [hfloor]

end Apostol_Ch3_Ex24
