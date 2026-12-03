import Mathlib
open scoped BigOperators
namespace ENT_5_ex24
lemma pf_le {m n : ℕ} (hn : 0 < n) (heq : m * Nat.totient n = n) :
    ∀ q ∈ n.primeFactors, q ≤ m := by
  by_cases hn1 : n = 1
  · simp [hn1]
  let S := n.primeFactors
  have hs : S.Nonempty := Nat.nonempty_primeFactors.mpr <| (Nat.one_lt_iff_ne_zero_and_ne_one).2 ⟨hn.ne', hn1⟩
  let p := S.max' hs
  have hpmem : p ∈ S := Finset.max'_mem S hs
  have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hpmem).1
  have hq : ¬ p ∣ ∏ q ∈ S, (q - 1) := by
    intro hd
    rcases hpp.prime.dvd_finset_prod_iff (fun q => q - 1) |>.mp hd with ⟨q, hq, hdiv⟩
    have hqp : q ≤ p := S.le_max' q hq
    have hqtwo : 2 ≤ q := (Nat.mem_primeFactors.mp hq).1.two_le
    have : p ≤ q - 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hpP : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hpmem
  have hf := Nat.totient_mul_prod_primeFactors n
  have hcancel : Nat.totient n * (∏ q ∈ S, q) = Nat.totient n * (m * (∏ q ∈ S, (q - 1))) := by
    calc
      _ = n * (∏ q ∈ S, (q - 1)) := hf
      _ = (m * Nat.totient n) * (∏ q ∈ S, (q - 1)) := by rw [heq]
      _ = _ := by ac_rfl
  have hprod : (∏ q ∈ S, q) = m * (∏ q ∈ S, (q - 1)) := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn) hcancel
  have hpmq : p ∣ m * (∏ q ∈ S, (q - 1)) := by rw [← hprod]; exact hpP
  rcases hpp.dvd_mul.mp hpmq with hm | hq'
  · have hm0 : m ≠ 0 := by intro hm0; rw [hm0, zero_mul] at heq; omega
    have hp_le_m : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm
    intro q hqmem
    exact (S.le_max' q hqmem).trans hp_le_m
  · exact (hq hq').elim
lemma pow_two_of_pf_le {n : ℕ} (hn : n ≠ 0)
    (hbound : ∀ p ∈ n.primeFactors, p ≤ 2) : ∃ k : ℕ, n = 2 ^ k := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with h | ⟨p, hp, hpd, hodd⟩
  · exact h
  · have hpbound := hbound p (hp.mem_primeFactors hpd hn)
    rcases hodd with ⟨j, hj⟩
    have hp2 := hp.two_le
    omega

lemma pow_two_mul_three_of_pf_le {n : ℕ} (hn : n ≠ 0)
    (hbound : ∀ p ∈ n.primeFactors, p ≤ 3) : ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  obtain ⟨a, m, hmOdd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at hnm
    exact hn hnm
  have huniq : ∀ {d}, Nat.Prime d → d ∣ m → d = 3 := by
    intro d hd hdm
    have hdn : d ∣ n := by rw [hnm]; exact dvd_mul_of_dvd_right hdm _
    have hboundd := hbound d (hd.mem_primeFactors hdn hn)
    have hdne2 : d ≠ 2 := by
      intro heq
      subst d
      exact hmOdd.not_two_dvd_nat hdm
    have hd2 := hd.two_le
    omega
  have hmEq := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
  exact ⟨a, m.primeFactorsList.length, hnm.trans (congrArg (fun t => 2 ^ a * t) hmEq)⟩

theorem statement_a (n : ℕ) (hn : 1 ≤ n) :
    2 * Nat.totient n = n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  constructor
  · intro h
    have hbound := pf_le (by omega : 0 < n) h
    obtain ⟨k, hk⟩ := pow_two_of_pf_le (by omega) hbound
    have hkpos : 0 < k := by
      by_contra! hnot
      have : k = 0 := by omega
      rw [this] at hk
      simp at hk
      subst n
      norm_num [Nat.totient_one] at h
    exact ⟨k, by omega, hk⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    3 * Nat.totient n = n ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = 2 ^ a * 3 ^ b := by
  constructor
  · intro h
    have hbound := pf_le (by omega : 0 < n) h
    obtain ⟨a, b, hnEq⟩ := pow_two_mul_three_of_pf_le (by omega) hbound
    have h23 : Nat.Coprime 2 3 := (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)
    have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := h23.pow a b
    have htot : Nat.totient (2 ^ a * 3 ^ b) = Nat.totient (2 ^ a) * Nat.totient (3 ^ b) := Nat.totient_mul hcop
    have h' : 3 * (Nat.totient (2 ^ a) * Nat.totient (3 ^ b)) = 2 ^ a * 3 ^ b := by simpa [hnEq, htot] using h
    have ha : 0 < a := by
      by_contra! ha0
      have ha0' : a = 0 := by omega
      subst a
      cases b with
      | zero => norm_num [Nat.totient_one] at h'
      | succ b =>
        simp [Nat.totient_prime_pow_succ, Nat.prime_three, Nat.totient_one] at h'
        omega
    have hb : 0 < b := by
      by_contra! hb0
      have hb0' : b = 0 := by omega
      subst b
      cases a with
      | zero => norm_num [Nat.totient_one] at h'
      | succ a =>
        simp [Nat.totient_prime_pow_succ, Nat.prime_two, Nat.totient_one] at h'
        omega
    exact ⟨a, b, by omega, by omega, hnEq⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have h23 : Nat.Coprime 2 3 := (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)
    have hcop : Nat.Coprime (2 ^ (a' + 1)) (3 ^ (b' + 1)) := h23.pow (a' + 1) (b' + 1)
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime_pow_succ Nat.prime_three]
    simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
end ENT_5_ex24
