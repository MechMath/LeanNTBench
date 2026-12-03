import Mathlib

namespace AlgNTex_1_1_8

/-- A unique denominator divisible by a sufficiently high prime power
prevents a sum of reciprocals from being integral. -/
theorem algNTex_1_1_8
  (n : ℕ) (hn : n ≥ 2)
  (a : Fin n → ℤ) (ha_nz : ∀ k, a k ≠ 0)
  (p : ℕ) (hp : p.Prime)
  (h : ℕ) (hh : h > 0)
  (i : Fin n)
  (hi_dvd : (p ^ h : ℤ) ∣ a i)
  (hi_ndvd : ∀ j, j ≠ i → ¬((p ^ h : ℤ) ∣ a j)) :
  ¬ (∃ (z : ℤ), (∑ k : Fin n, (1 / (a k : ℚ))) = z) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hpi : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hval_i : h ≤ padicValInt p (a i) := by
    exact ((padicValInt_dvd_iff h (a i)).mp hi_dvd).resolve_left (ha_nz i)
  have hval_j (j : Fin n) (hji : j ≠ i) : padicValInt p (a j) < h := by
    have hj := hi_ndvd j hji
    have hnot : ¬(h ≤ padicValInt p (a j)) := by
      intro hle
      apply hj
      exact (padicValInt_dvd_iff h (a j)).mpr (Or.inr hle)
    omega
  have hnorm (j : Fin n) :
      padicNorm p (1 / (a j : ℚ)) = (p : ℚ) ^ padicValInt p (a j) := by
    have haj : (a j : ℚ) ≠ 0 := by exact_mod_cast ha_nz j
    have hq : (1 / (a j : ℚ)) ≠ 0 := one_div_ne_zero haj
    rw [padicNorm.eq_zpow_of_nonzero hq]
    simp [one_div, padicValRat.inv, padicValRat.of_int]
  have hnorm_i : 1 < padicNorm p (1 / (a i : ℚ)) := by
    rw [hnorm]
    have hv : (0 : ℤ) < padicValInt p (a i) := by omega
    simpa using (zpow_lt_zpow_right₀ hpi hv :
      (p : ℚ) ^ (0 : ℤ) < (p : ℚ) ^ (padicValInt p (a i) : ℤ))
  have hnorm_j (j : Fin n) (hji : j ≠ i) :
      padicNorm p (1 / (a j : ℚ)) < padicNorm p (1 / (a i : ℚ)) := by
    rw [hnorm j, hnorm i]
    have hv : (padicValInt p (a j) : ℤ) < (padicValInt p (a i) : ℤ) := by
      exact_mod_cast lt_of_lt_of_le (hval_j j hji) hval_i
    simpa only [zpow_natCast] using zpow_lt_zpow_right₀ hpi hv
  have hsum_bound (s : Finset (Fin n)) (his : i ∉ s) :
      padicNorm p (∑ j ∈ s, (1 / (a j : ℚ))) <
        padicNorm p (1 / (a i : ℚ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (lt_trans zero_lt_one hnorm_i)
    | @insert j s hjs ih =>
      have hji : j ≠ i := by
        intro heq
        apply his
        simp [heq]
      have his' : i ∉ s := by
        intro hi
        exact his (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hjs]
      exact lt_of_le_of_lt padicNorm.nonarchimedean
        (max_lt (hnorm_j j hji) (ih his'))
  intro hex
  obtain ⟨z, hz⟩ := hex
  have hsum := Finset.sum_erase_add Finset.univ (fun j : Fin n => (1 / (a j : ℚ)))
    (Finset.mem_univ i)
  have hrest := hsum_bound (Finset.univ.erase i) (by simp)
  have hne : padicNorm p (∑ j ∈ Finset.univ.erase i, (1 / (a j : ℚ))) ≠
      padicNorm p (1 / (a i : ℚ)) := ne_of_lt hrest
  have htotal : padicNorm p (∑ j : Fin n, (1 / (a j : ℚ))) =
      padicNorm p (1 / (a i : ℚ)) := by
    rw [← hsum, padicNorm.add_eq_max_of_ne hne, max_eq_right hrest.le]
  rw [hz] at htotal
  have hzle : padicNorm p (z : ℚ) ≤ 1 := padicNorm.of_int z
  linarith

end AlgNTex_1_1_8
