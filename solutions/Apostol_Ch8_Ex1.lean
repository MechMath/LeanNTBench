import Mathlib

open scoped Real
open Complex

/-! ### Exercise 8.1 -/
namespace Apostol_Ch8_Ex1

/-- Exercise 8.1.  Let `x = e^{2πi/n}` (with `n ≥ 2`, so that `x ≠ 1`).  Then
`∑_{k=1}^{n-1} k · x^k = n / (x - 1)`.

In LaTeX: with `x = e^{2\pi i/n}`,
`\sum_{k=1}^{n-1} k x^{k} = \dfrac{n}{x-1}`.

(Apostol Ch.8, Ex. 1) -/
theorem statement (n : ℕ) (hn : 2 ≤ n) (x : ℂ)
    (hx : x = Complex.exp (2 * π * I / (n : ℂ))) :
    (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * x ^ k) = (n : ℂ) / (x - 1) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  have hc : (2 * (π : ℂ) * I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero <;> norm_num [Real.pi_ne_zero]
    · exact Complex.I_ne_zero
  let c : ℂ := 2 * (π : ℂ) * I
  have hc' : c ≠ 0 := hc
  have hroot : x ^ n = 1 := by
    calc
      x ^ n = Complex.exp (c / (n : ℂ)) ^ n := by rw [hx]
      _ = Complex.exp ((n : ℂ) * (c / (n : ℂ))) := by
        symm
        exact Complex.exp_nat_mul (c / (n : ℂ)) n
      _ = Complex.exp c := by congr 1; field_simp
      _ = 1 := by simp [c, Complex.exp_two_pi_mul_I]
  have hxne : x ≠ 1 := by
    intro h
    have he : Complex.exp (c / (n : ℂ)) = 1 := by
      rw [← hx]
      exact h
    obtain ⟨m, hm⟩ := (Complex.exp_eq_one_iff).mp he
    have hmul : (m : ℂ) * c * (n : ℂ) = c := by
      calc
        (m : ℂ) * c * (n : ℂ) = (c / (n : ℂ)) * (n : ℂ) := by rw [hm]
        _ = c := by field_simp
    have hmnC : (m : ℂ) * (n : ℂ) = 1 := by
      apply (mul_left_cancel₀ hc')
      calc
        c * ((m : ℂ) * (n : ℂ)) = (m : ℂ) * c * (n : ℂ) := by ring
        _ = c := hmul
        _ = c * 1 := by ring
    have hmn : m * (n : ℤ) = 1 := by exact_mod_cast hmnC
    have hn_eq : (n : ℤ) = 1 := Int.eq_one_of_mul_eq_one_left (by omega) hmn
    omega

  let S : ℂ := ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * x ^ k
  let G : ℂ := ∑ k ∈ Finset.Icc 1 (n - 1), x ^ k
  let C : Finset ℕ := Finset.Icc 2 (n - 1)

  have hA : Finset.Icc 1 (n - 1) = insert 1 C := by
    ext k
    simp [C, Finset.mem_Icc]
    omega
  have hB : Finset.Icc 2 n = insert n C := by
    have hnsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [← hnsub]
    ext k
    simp [C, Finset.mem_Icc]
    omega

  have hSsplit : S = x + ∑ k ∈ C, (k : ℂ) * x ^ k := by
    change (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * x ^ k) = _
    rw [hA]
    simp [C, Finset.sum_insert, Finset.mem_Icc]
  have hGsplit : G = x + ∑ k ∈ C, x ^ k := by
    change (∑ k ∈ Finset.Icc 1 (n - 1), x ^ k) = _
    rw [hA]
    simp [C, Finset.sum_insert, Finset.mem_Icc]

  have hshiftS :
      ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℂ) * x ^ k) * x =
        ∑ j ∈ Finset.Icc 2 n, (((j - 1 : ℕ) : ℂ) * x ^ j) := by
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro k hk
      have hk' : k + 1 - 1 = k := by omega
      simp only [hk', pow_succ]
      ring

  have hshiftG :
      ∑ k ∈ Finset.Icc 1 (n - 1), (x ^ k) * x =
        ∑ j ∈ Finset.Icc 2 n, x ^ j := by
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro k hk
      rw [pow_succ]

  have hn_notC : n ∉ C := by
    simp [C, Finset.mem_Icc]
    omega
  have hsumGinsert : (∑ j ∈ insert n C, x ^ j) = x ^ n + ∑ j ∈ C, x ^ j := by
    rw [Finset.sum_insert hn_notC]
  have hsumWinsert :
      (∑ j ∈ insert n C, (((j - 1 : ℕ) : ℂ) * x ^ j)) =
        (((n - 1 : ℕ) : ℂ) * x ^ n) +
          ∑ j ∈ C, (((j - 1 : ℕ) : ℂ) * x ^ j) := by
    rw [Finset.sum_insert hn_notC]

  have hgeomMul : (x - 1) * G = 1 - x := by
    have hleft : x * G = x ^ n + ∑ j ∈ C, x ^ j := by
      calc
        x * G = ∑ j ∈ Finset.Icc 2 n, x ^ j := by
          change x * (∑ j ∈ Finset.Icc 1 (n - 1), x ^ j) = _
          rw [Finset.mul_sum]
          calc
            (∑ j ∈ Finset.Icc 1 (n - 1), x * x ^ j) =
                ∑ j ∈ Finset.Icc 1 (n - 1), (x ^ j) * x := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = ∑ j ∈ Finset.Icc 2 n, x ^ j := hshiftG
        _ = ∑ j ∈ insert n C, x ^ j := by rw [hB]
        _ = x ^ n + ∑ j ∈ C, x ^ j := hsumGinsert
    calc
      (x - 1) * G = x * G - G := by ring
      _ = (x ^ n + ∑ j ∈ C, x ^ j) - (x + ∑ j ∈ C, x ^ j) := by rw [hleft, hGsplit]
      _ = 1 - x := by rw [hroot]; ring

  have hG : G = -1 := by
    have hzero : (x - 1) * (G + 1) = 0 := by
      calc
        (x - 1) * (G + 1) = (x - 1) * G + (x - 1) := by ring
        _ = (1 - x) + (x - 1) := by rw [hgeomMul]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hzero with hleft | hright
    · exact False.elim (hxne (sub_eq_zero.mp hleft))
    · exact (add_eq_zero_iff_eq_neg.mp hright)

  have hweightedMul :
      x * S = ∑ j ∈ Finset.Icc 2 n, (((j - 1 : ℕ) : ℂ) * x ^ j) := by
    change x * (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * x ^ k) = _
    rw [Finset.mul_sum]
    calc
      (∑ k ∈ Finset.Icc 1 (n - 1), x * ((k : ℂ) * x ^ k)) =
          ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℂ) * x ^ k) * x := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = ∑ j ∈ Finset.Icc 2 n, (((j - 1 : ℕ) : ℂ) * x ^ j) := hshiftS
  have hweightedSplit :
      x * S = ∑ j ∈ C, (((j - 1 : ℕ) : ℂ) * x ^ j) +
          (((n - 1 : ℕ) : ℂ) * x ^ n) := by
    calc
      x * S = ∑ j ∈ Finset.Icc 2 n, (((j - 1 : ℕ) : ℂ) * x ^ j) := hweightedMul
      _ = ∑ j ∈ insert n C, (((j - 1 : ℕ) : ℂ) * x ^ j) := by rw [hB]
      _ = _ := by rw [hsumWinsert]; ring
  have hCrel :
      (∑ j ∈ C, (((j - 1 : ℕ) : ℂ) * x ^ j)) -
        (∑ j ∈ C, (j : ℂ) * x ^ j) = -(∑ j ∈ C, x ^ j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Nat.cast_sub hj1]
    push_cast
    ring
  have hCgeom : (∑ j ∈ C, x ^ j) = -1 - x := by
    calc
      (∑ j ∈ C, x ^ j) = G - x := by rw [hGsplit]; ring
      _ = -1 - x := by rw [hG]
  have hmain : x * S - S = n := by
    calc
      x * S - S =
          ((∑ j ∈ C, (((j - 1 : ℕ) : ℂ) * x ^ j)) -
            (∑ j ∈ C, (j : ℂ) * x ^ j)) +
              (((n - 1 : ℕ) : ℂ) * x ^ n) - x := by
        rw [hweightedSplit, hSsplit]
        ring
      _ = n := by
        rw [hCrel, hroot, hCgeom]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring

  have hxminus : x - 1 ≠ 0 := sub_ne_zero.mpr hxne
  have hfinal : (x - 1) * S = n := by
    calc
      (x - 1) * S = x * S - S := by ring
      _ = n := hmain
  change S = (n : ℂ) / (x - 1)
  apply (eq_div_iff hxminus).2
  calc
    S * (x - 1) = (x - 1) * S := by ring
    _ = n := hfinal

end Apostol_Ch8_Ex1
