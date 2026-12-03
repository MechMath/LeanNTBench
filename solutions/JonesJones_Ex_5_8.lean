import Mathlib

open scoped BigOperators

/-! ### Exercise 5.8 -/
namespace ENT_5_ex8

/-- An odd number is bounded by the square of its totient. -/
lemma odd_totient_bound (n : ℕ) (hn : Odd n) : n ≤ Nat.totient n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · simp [hn1]
    have hn0 : n ≠ 0 := by
      intro h0
      subst n
      rcases hn with ⟨k, hk⟩
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    let k := n / p
    have hn_eq : p * k = n := by
      dsimp [k]
      exact Nat.mul_div_cancel' hpd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by
      intro hk0
      rw [hk0, mul_zero] at hn_eq
      exact hn0 hn_eq.symm)
    have hklt : k < n := by
      rw [← hn_eq]
      nlinarith [Nat.mul_le_mul_right k hp.two_le]
    have hkd : k ∣ n := by
      refine ⟨p, ?_⟩
      rw [← hn_eq]
      ac_rfl
    have hkodd : Odd k := hn.of_dvd_nat hkd
    have hih := ih k hklt hkodd
    rw [← hn_eq]
    by_cases hpk : p ∣ k
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpk]
      nlinarith [Nat.mul_le_mul_left p hih, hp.two_le]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk]
      have hpo : Odd p := hp.odd_of_ne_two (hn.ne_two_of_dvd_nat hpd)
      have hp3 : 3 ≤ p := hp.odd_iff.mp hpo
      have hq : 2 ≤ p - 1 := by omega
      have hpbound : p ≤ (p - 1) ^ 2 := by
        calc
          p ≤ 2 * (p - 1) := by omega
          _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hq
          _ = (p - 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_left p hih,
        Nat.mul_le_mul_right (2 * Nat.totient k ^ 2) hpbound]

/-- Every number is bounded by twice the square of its totient. -/
lemma totient_bound (n : ℕ) : n ≤ 2 * Nat.totient n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0]
    by_cases hn1 : n = 1
    · simp [hn1]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    let k := n / p
    have hn_eq : p * k = n := by
      dsimp [k]
      exact Nat.mul_div_cancel' hpd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by
      intro hk0
      rw [hk0, mul_zero] at hn_eq
      exact hn0 hn_eq.symm)
    have hklt : k < n := by
      rw [← hn_eq]
      nlinarith [Nat.mul_le_mul_right k hp.two_le]
    rw [← hn_eq]
    by_cases hpk : p ∣ k
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpk]
      nlinarith [Nat.mul_le_mul_left p (ih k hklt)]
    · by_cases hp2 : p = 2
      · subst p
        have hkodd : Odd k := Nat.not_even_iff_odd.mp (by
          intro he
          exact hpk (even_iff_two_dvd.mp he))
        rw [Nat.totient_two_mul_of_odd hkodd]
        nlinarith [odd_totient_bound k hkodd]
      · have hpo : Odd p := hp.odd_of_ne_two hp2
        have hp3 : 3 ≤ p := hp.odd_iff.mp hpo
        have hq : 2 ≤ p - 1 := by omega
        have hpbound : p ≤ (p - 1) ^ 2 := by
          calc
            p ≤ 2 * (p - 1) := by omega
            _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hq
            _ = (p - 1) ^ 2 := by ring
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk]
        nlinarith [Nat.mul_le_mul_left p (ih k hklt),
          Nat.mul_le_mul_right (2 * Nat.totient k ^ 2) hpbound]

/-- (J&J, Ex 5.8)
"Show that for each integer $m$, there are only finitely many integers $n$
such that $\phi(n) = m$."  ($\phi$ is Euler's function, `Nat.totient`.) -/
theorem statement (m : ℕ) :
    {n : ℕ | Nat.totient n = m}.Finite := by
  apply Set.Finite.subset (Set.finite_Iic (2 * m ^ 2))
  intro n hn
  rw [Set.mem_setOf_eq] at hn
  exact Set.mem_Iic.mpr (by
    have h := totient_bound n
    rw [hn] at h
    omega)

end ENT_5_ex8
