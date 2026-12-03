/- Reference solution for NT-9004 (AlgNTex_1_1_16).

NOT part of the benchmark: `solutions/` is excluded from every published artifact,
and this file is not a build target. It exists so the proof that came with the
problem upstream is not lost when the problem itself is reduced to a statement.

The benchmark carries the same statement with `sorry` in place of this proof.
Upstream: LeanANT@043bb01:LeanANT/AlgNTex_1_1_16.lean
-/

import Mathlib

namespace AlgNTex_1_1_16

/-- Show that $n\nmid 2^{n}-1$ for any natural number $n>1$. -/
theorem algNTex_1_1_16 (n : ℕ) (hn : 1 < n) : ¬ (n ∣ 2 ^ n - 1) := by
  -- Proof by contradiction: assume n ∣ 2^n - 1
  rintro ⟨k, hk⟩

  -- Let p be the minimal prime factor of n
  set p := Nat.minFac n
  have pp : Nat.Prime p := Nat.minFac_prime (Nat.ne_of_lt hn).symm
  have pn : p ∣ n := Nat.minFac_dvd n

  -- Then p ∣ 2^n - 1
  have p_dvd_2n : p ∣ 2 ^ n - 1 := Dvd.dvd.trans pn ⟨k, hk⟩

  -- Show p ≠ 2 (since 2^n - 1 is odd)
  have p_ne_two : p ≠ 2 := by
    intro hp
    have h_res : 2 ∣ 2 ^ n - 1 := by rwa [hp] at p_dvd_2n
    have h_contra : (2 ^ n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h_res
    rw [Nat.two_pow_sub_one_mod_two] at h_contra
    simp at h_contra
    linarith

  -- By Fermat's little theorem, 2^(p - 1) ≡ 1 (mod p)
  have h_fermat : (2 : ℤ) ^ (p - 1) ≡ 1 [ZMOD p] := by
    -- gcd(2, p) = 1 since p ≠ 2 and both are prime
    have two_ne_p : 2 ≠ p := by simpa [ne_comm] using p_ne_two
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).2 two_ne_p
    refine Int.ModEq.pow_card_sub_one_eq_one pp ?_
    exact Int.isCoprime_iff_gcd_eq_one.mpr hcop

  -- Key lemma: in ZMod p, (2 : ZMod p)^n = 1 (from p ∣ 2^n - 1)
  have two_pow_n : (2 : ZMod p) ^ n = 1 := by
    rcases p_dvd_2n with ⟨k, hk⟩
    -- Rewrite hk: 2^n - 1 = p * k as 2^n = p * k + 1
    have hk' : 2 ^ n = p * k + 1 := by
      have hpos : 0 < 2 ^ n := by norm_num
      omega
    -- Map the equality into ZMod p and simplify to ((2^n : ℕ) : ZMod p) = 1
    have hkZ : ((2 ^ n : ℕ) : ZMod p) = ((p * k + 1 : ℕ) : ZMod p) := by
      simpa using congrArg (fun t : ℕ => (t : ZMod p)) hk'
    have hkZ' : ((2 ^ n : ℕ) : ZMod p) = 1 := by
      simpa [Nat.cast_add, Nat.cast_mul] using hkZ
    -- Use ring homomorphism to rewrite ((2^n : ℕ) : ZMod p) as (2 : ZMod p)^n
    have hcast_pow : ((2 ^ n : ℕ) : ZMod p) = (2 : ZMod p) ^ n := by
      simpa using map_pow (Nat.castRingHom (ZMod p)) 2 n
    simpa [hcast_pow] using hkZ'

  -- Let d = orderOf(2 mod p)
  set d := orderOf (2 : ZMod p)
  -- Then d is the least positive integer with 2^d ≡ 1 (mod p)
  have two_pow_d_eq_one : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  -- d is minimal among positive integers with this property
  -- Formalizing minimality: if m > 0 and (2 : ZMod p)^m = 1, then d ∣ m
  have d_minimal : ∀ m, 0 < m → (2 : ZMod p) ^ m = 1 → d ∣ m := by
    intro m hm hpow
    -- By the property of the order, any positive integer m with a^m = 1 is divisible by orderOf a
    simpa [d] using (orderOf_dvd_of_pow_eq_one hpow)

  -- Hence d ∣ n and d ∣ p - 1
  have d_n_prop : d ∣ n ∧ d ∣ p - 1 := by
    constructor
    · -- Prove d ∣ n
      apply d_minimal
      · linarith
      · rw [two_pow_n]
    · -- Prove d ∣ p - 1
      apply d_minimal (p - 1)
      · have : 0 < p - 1 := Nat.sub_pos_of_lt pp.two_le
        exact this
      · have h_int_zmod : (2: ZMod p) ^ (p - 1) = 1 := by
          have := ZMod.intCast_eq_intCast_iff (2 ^ (p - 1)) 1 p
          simp at this
          rw [this]
          exact Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm h_fermat)) rfl)
        simpa [map_pow (Int.castRingHom (ZMod p))] using h_int_zmod

  -- Extract consequences from d ∣ n and d ∣ p - 1
  have d_dvd_n : d ∣ n := d_n_prop.1
  have d_dvd_p_sub_one : d ∣ p - 1 := d_n_prop.2

  -- Therefore d < p
  have d_lt_p : d < p := by
    -- From d ∣ p - 1 we get d ≤ p - 1
    have : d ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt pp.two_le) d_dvd_p_sub_one
    -- Since p - 1 < p, we have d < p
    have : 1 < p := pp.two_le
    exact ZMod.orderOf_lt this 2

  -- d > 1 (otherwise if d = 1, then 2 ≡ 1 (mod p), i.e., p ∣ 1 — contradiction)
  have d_gt_one : 1 < d := by
    by_contra hle
    -- If d ≤ 1, then d = 1 or 0
    have hd1 : d = 0 ∨ d = 1 := by omega
    rcases hd1 with (hd0 | hd1)
    · -- If d = 0, contradiction (orderOf is always positive)
      unfold d at hd0
      rw [orderOf_eq_zero_iff'] at hd0
      apply hd0 n
      linarith
      exact two_pow_n
    · -- If d = 1, then two_pow_d_eq_one gives (2 : ZMod p) ^ 1 = 1
      rw [hd1] at two_pow_d_eq_one
      simp at two_pow_d_eq_one
      -- From this we get 2 ≡ 1 (mod p), hence p ∣ 1 — contradiction
      have h_mod : (2 : ℤ) ≡ 1 [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
        exact two_pow_d_eq_one
      have h : (p : ℤ) ∣ 1 := by
        have : (2 - 1 : ℤ) ≡ (1 - 1) [ZMOD p] := by
          gcongr
        simp at this
        exact Int.dvd_of_emod_eq_zero this
      have : 2 ≤ p := by exact Nat.Prime.two_le pp
      refine Nat.Prime.not_dvd_one pp ?_
      exact Int.ofNat_dvd.mp h
  -- Contradiction: d > 1 and d < p, yet d ∣ n, so d has a prime factor q < p dividing n
  have : ∃ q, Nat.Prime q ∧ q ∣ d := by
    apply Nat.exists_prime_and_dvd
    intro he
    linarith

  rcases this with ⟨q, qp, qd⟩
  have qdvdn : q ∣ n := Dvd.dvd.trans qd d_dvd_n
  have : q < p := by
    have : 0 < orderOf (2 : ZMod p) := Nat.lt_trans (by decide) d_gt_one
    have : q ≤ orderOf (2 : ZMod p) := Nat.le_of_dvd this qd
    exact lt_of_le_of_lt this d_lt_p
  have : p ≤ q := Nat.minFac_le_of_dvd (Nat.Prime.two_le qp) qdvdn
  linarith

end AlgNTex_1_1_16
