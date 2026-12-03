import Mathlib

namespace AlgNTex_2_2_5

private theorem nat_sum_two_squares_iff (a : ℕ) (ha : 0 < a) :
    (∃ x y : ℕ, a = x ^ 2 + y ^ 2) ↔
      ∃ b c : ℕ, a = b ^ 2 * c ∧
        ∀ p : ℕ, p.Prime → p ≡ 3 [MOD 4] → ¬p ∣ c := by
  constructor
  · intro hsum
    obtain ⟨c, b, hcpos, hbpos, hbc, hcsq⟩ := Nat.sq_mul_squarefree_of_pos ha
    refine ⟨b, c, hbc.symm, ?_⟩
    intro p hp hpmod hpdiv
    haveI : Fact p.Prime := ⟨hp⟩
    have hpmem : p ∈ c.primeFactors := hp.mem_primeFactors hpdiv (by omega)
    have hca : c ∣ a := ⟨b ^ 2, by rw [← hbc]; ring⟩
    have hpina : p ∈ a.primeFactors :=
      Nat.primeFactors_mono hca (by omega) hpmem
    have heven : Even (padicValNat p a) :=
      (Nat.eq_sq_add_sq_iff.mp hsum) p hpina (by simpa [Nat.ModEq] using hpmod)
    have hfactor : c.factorization p = 1 := by
      grind [Squarefree.natFactorization_le_one,
        Nat.Prime.dvd_iff_one_le_factorization]
    have hvalc : padicValNat p c = 1 := by
      rw [← Nat.factorization_def c hp]
      exact hfactor
    have hbne : b ≠ 0 := by omega
    have hcne : c ≠ 0 := by omega
    have hval : padicValNat p a = 2 * padicValNat p b + 1 := by
      rw [← hbc, padicValNat.mul (pow_ne_zero 2 hbne) hcne,
        padicValNat.pow 2 hbne, hvalc]
    rw [hval] at heven
    rcases heven with ⟨k, hk⟩
    omega
  · rintro ⟨b, c, hbc, hbad⟩
    have hbne : b ≠ 0 := by
      intro hb
      simp [hb] at hbc
      omega
    have hcne : c ≠ 0 := by
      intro hc
      simp [hc] at hbc
      omega
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hpmem hpmod
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hp⟩
    have hpndiv : ¬p ∣ c := hbad p hp (by simpa [Nat.ModEq] using hpmod)
    rw [hbc, padicValNat.mul (pow_ne_zero 2 hbne) hcne,
      padicValNat.pow 2 hbne, padicValNat.eq_zero_of_not_dvd hpndiv]
    simp

/-- A positive integer is a sum of two squares exactly when its primes
congruent to 3 modulo 4 occur only in the square factor. -/
theorem algNTex_2_2_5 (a : ℤ) (ha : 0 < a) :
    (∃ x y : ℤ, a = x^2 + y^2) ↔
    (∃ b c : ℤ, a = b^2 * c ∧ ∀ p : ℕ, p.Prime → p ≡ 3 [MOD 4] → ¬((p:ℤ) ∣ c)) := by
  have ha_nat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  constructor
  · rintro ⟨x, y, hxy⟩
    have hsum : a.toNat = x.natAbs ^ 2 + y.natAbs ^ 2 := by
      apply (Nat.cast_injective (R := ℤ))
      simpa only [Nat.cast_add, Nat.cast_pow, ha_nat, Int.natAbs_sq] using hxy
    obtain ⟨b, c, hbc, hbad⟩ :=
      (nat_sum_two_squares_iff a.toNat (by omega)).mp ⟨x.natAbs, y.natAbs, hsum⟩
    refine ⟨b, c, ?_, ?_⟩
    · have hbcZ : (a.toNat : ℤ) = (b : ℤ) ^ 2 * c := by exact_mod_cast hbc
      simpa [ha_nat] using hbcZ
    · intro p hp hpmod hpdiv
      exact hbad p hp hpmod (Int.natCast_dvd.mp hpdiv)
  · rintro ⟨b, c, hbc, hbad⟩
    have hbne : b ≠ 0 := by
      intro hb
      simp [hb] at hbc
      omega
    have hcpos : 0 < c := by nlinarith [sq_pos_of_ne_zero hbne]
    have hc_cast : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hnat : a.toNat = b.natAbs ^ 2 * c.toNat := by
      apply (Nat.cast_injective (R := ℤ))
      simpa only [Nat.cast_mul, Nat.cast_pow, ha_nat, hc_cast,
        Int.natAbs_sq] using hbc
    have hbad_nat : ∀ p : ℕ, p.Prime → p ≡ 3 [MOD 4] → ¬p ∣ c.toNat := by
      intro p hp hpmod hpdiv
      apply hbad p hp hpmod
      rw [← hc_cast]
      exact Int.natCast_dvd_natCast.mpr hpdiv
    obtain ⟨x, y, hsum⟩ :=
      (nat_sum_two_squares_iff a.toNat (by omega)).mpr
        ⟨b.natAbs, c.toNat, hnat, hbad_nat⟩
    refine ⟨x, y, ?_⟩
    have hsumZ : (a.toNat : ℤ) = (x : ℤ) ^ 2 + y ^ 2 := by exact_mod_cast hsum
    simpa [ha_nat] using hsumZ

end AlgNTex_2_2_5
