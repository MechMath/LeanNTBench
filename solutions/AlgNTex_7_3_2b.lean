import Mathlib

namespace AlgNTex_7_3_2b

private lemma odd_lift (q : ℕ) [NeZero q] (hq : Odd q) (x : ZMod q) :
    ∃ b : ℕ, Odd b ∧ (b : ZMod q) = x := by
  by_cases hx : Odd x.val
  · exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
  · refine ⟨x.val + q, ?_, ?_⟩
    · have hnot : x.val % 2 ≠ 1 := mt Nat.odd_iff.mpr hx
      exact (Nat.even_iff.mpr (by omega)).add_odd hq
    · simp

private lemma odd_sq_mod_four (b : ℕ) (hb : Odd b) :
    (b : ℤ) ^ 2 ≡ 1 [ZMOD 4] := by
  obtain ⟨k, rfl⟩ := hb
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((k : ℤ) * (k + 1)), ?_⟩
  push_cast
  ring

private lemma coprime_four (q : ℕ) (hq : Odd q) : (4 : ℕ).Coprime q := by
  simpa using (Nat.coprime_two_left.mpr hq).pow_left 2

private lemma square_case (p q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 3)
    (hp4 : p % 4 = 1) (hpnonzero : (p : ZMod q) ≠ 0)
    (hs : IsSquare (p : ZMod q)) :
    ∃ b : ℕ, Odd b ∧ ¬ q ∣ b ∧ p ≡ (b : ℤ) ^ 2 [ZMOD (4 * q)] := by
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨b, hbodd, hbcast⟩ := odd_lift q hqodd x
  refine ⟨b, hbodd, ?_, ?_⟩
  · intro hqb
    have hz : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
    rw [hbcast] at hz
    apply hpnonzero
    rw [hx, hz]
    simp
  · have hp4int : (p : ℤ) ≡ (1 : ℤ) [ZMOD 4] :=
      Int.natCast_modEq_iff.mpr (by simpa [Nat.ModEq] using hp4)
    have h4 : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD 4] :=
      hp4int.trans (odd_sq_mod_four b hbodd).symm
    have hqcast : (p : ZMod q) = (b : ZMod q) ^ 2 := by
      simpa [hbcast, pow_two] using hx
    have hqint : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff (p : ℤ) ((b : ℤ) ^ 2) q).mp (by simpa using hqcast)
    have hcop : (4 : ℤ).natAbs.Coprime (q : ℤ).natAbs :=
      by simpa using coprime_four q hqodd
    have hcrt : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD (4 : ℤ) * q] :=
      (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h4, hqint⟩
    simpa using hcrt

private lemma neg_square_case (p q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 3)
    (hp4 : p % 4 = 3) (hpnonzero : (p : ZMod q) ≠ 0)
    (hs : IsSquare (-(p : ZMod q))) :
    ∃ b : ℕ, Odd b ∧ ¬ q ∣ b ∧ p ≡ -((b : ℤ) ^ 2) [ZMOD (4 * q)] := by
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨b, hbodd, hbcast⟩ := odd_lift q hqodd x
  refine ⟨b, hbodd, ?_, ?_⟩
  · intro hqb
    have hz : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
    rw [hbcast] at hz
    apply hpnonzero
    have hneg : -(p : ZMod q) = 0 := by rw [hx, hz]; simp
    exact neg_eq_zero.mp hneg
  · have hp43 : (p : ℤ) ≡ (3 : ℤ) [ZMOD 4] :=
      Int.natCast_modEq_iff.mpr (by simpa [Nat.ModEq] using hp4)
    have hp4int : (p : ℤ) ≡ (-1 : ℤ) [ZMOD 4] :=
      hp43.trans (by decide)
    have h4 : (p : ℤ) ≡ -((b : ℤ) ^ 2) [ZMOD 4] :=
      hp4int.trans (odd_sq_mod_four b hbodd).neg.symm
    have hqcast : (p : ZMod q) = -((b : ZMod q) ^ 2) := by
      have h := congrArg Neg.neg hx
      simpa [hbcast, pow_two] using h
    have hqint : (p : ℤ) ≡ -((b : ℤ) ^ 2) [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff (p : ℤ) (-((b : ℤ) ^ 2)) q).mp
        (by simpa using hqcast)
    have hcop : (4 : ℤ).natAbs.Coprime (q : ℤ).natAbs :=
      by simpa using coprime_four q hqodd
    have hcrt : (p : ℤ) ≡ -((b : ℤ) ^ 2) [ZMOD (4 : ℤ) * q] :=
      (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h4, hqint⟩
    simpa using hcrt

/-- Quadratic reciprocity expressed by odd square classes modulo `4q`. -/
theorem algNTex_7_3_2b (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q % 4 = 3) :
    legendreSym p q = 1 ↔
      ∃ b : ℕ, (Odd b ∧ ¬ q ∣ b) ∧ (p ≡ b ^ 2 [ZMOD (4 * q)] ∨ p ≡ -b ^ 2 [ZMOD (4 * q)]) := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
    omega
  have hqne : q ≠ 2 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hnegone : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one hqne, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq, Nat.odd_iff.mp hqodd]
  constructor
  · intro hleg
    rcases hp4 with hp4 | hp4
    · have hrec := legendreSym.quadratic_reciprocity_one_mod_four hp4 hqne
      have hchi : legendreSym q (p : ℤ) = 1 := by rw [hrec, hleg]
      have hpnz : (p : ZMod q) ≠ 0 := by
        intro hz
        have hzero := (legendreSym.eq_zero_iff q (p : ℤ)).mpr (by simpa using hz)
        omega
      have hpnzInt : ((p : ℤ) : ZMod q) ≠ 0 := by simpa using hpnz
      have hsq : IsSquare (p : ZMod q) := by
        simpa using (legendreSym.eq_one_iff q hpnzInt).mp hchi
      obtain ⟨b, hb, hqb, hmod⟩ := square_case p q hq hp4 hpnz
        hsq
      exact ⟨b, ⟨hb, hqb⟩, Or.inl hmod⟩
    · have hrec := legendreSym.quadratic_reciprocity_three_mod_four hp4 hq
      have hchi : legendreSym q (p : ℤ) = -1 := by rw [hrec, hleg]
      have hpnz : (p : ZMod q) ≠ 0 := by
        intro hz
        have hzero := (legendreSym.eq_zero_iff q (p : ℤ)).mpr (by simpa using hz)
        omega
      have hnegchi : legendreSym q (-(p : ℤ)) = 1 := by
        rw [show -(p : ℤ) = -1 * p by ring, legendreSym.mul,
          hnegone, hchi]
        norm_num
      have hnegpnz : ((-(p : ℤ)) : ZMod q) ≠ 0 := by simpa using hpnz
      have hsq : IsSquare (-(p : ZMod q)) := by
        simpa using (legendreSym.eq_one_iff q
          (by simpa only [Int.cast_neg] using hnegpnz)).mp hnegchi
      obtain ⟨b, hb, hqb, hmod⟩ := neg_square_case p q hq hp4 hpnz
        hsq
      exact ⟨b, ⟨hb, hqb⟩, Or.inr hmod⟩
  · rintro ⟨b, ⟨hbodd, hqndiv⟩, hmod | hmod⟩
    · have hbnonzero : (b : ZMod q) ≠ 0 := by
        intro hz
        exact hqndiv ((ZMod.natCast_eq_zero_iff b q).mp hz)
      have h4 : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD 4] :=
        hmod.of_mul_right (q : ℤ)
      have hp4int : (p : ℤ) ≡ (1 : ℤ) [ZMOD 4] :=
        h4.trans (odd_sq_mod_four b hbodd)
      have hp41 : p % 4 = 1 := by
        have hh := Int.natCast_modEq_iff.mp hp4int
        simpa [Nat.ModEq] using hh
      have hqmod : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD q] :=
        hmod.of_mul_left (4 : ℤ)
      have hqcast : (p : ZMod q) = (b : ZMod q) ^ 2 := by
        simpa using (ZMod.intCast_eq_intCast_iff (p : ℤ) ((b : ℤ) ^ 2) q).mpr hqmod
      have hlegp : legendreSym q (p : ℤ) = 1 := by
        have heq : legendreSym q (p : ℤ) = legendreSym q ((b : ℤ) ^ 2) := by
          simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hqcast
        exact heq.trans (legendreSym.sq_one' q (by simpa using hbnonzero))
      rw [← legendreSym.quadratic_reciprocity_one_mod_four hp41 hqne]
      exact hlegp
    · have hbnonzero : (b : ZMod q) ≠ 0 := by
        intro hz
        exact hqndiv ((ZMod.natCast_eq_zero_iff b q).mp hz)
      have h4 : (p : ℤ) ≡ -((b : ℤ) ^ 2) [ZMOD 4] :=
        hmod.of_mul_right (q : ℤ)
      have hp4int : (p : ℤ) ≡ (-1 : ℤ) [ZMOD 4] :=
        h4.trans (odd_sq_mod_four b hbodd).neg
      have hp43 : p % 4 = 3 := by
        have hh : (p : ℤ) ≡ (3 : ℤ) [ZMOD 4] := hp4int.trans (by decide)
        have hh' := Int.natCast_modEq_iff.mp hh
        simpa [Nat.ModEq] using hh'
      have hqmod : (p : ℤ) ≡ -((b : ℤ) ^ 2) [ZMOD q] :=
        hmod.of_mul_left (4 : ℤ)
      have hqcast : (p : ZMod q) = -((b : ZMod q) ^ 2) := by
        simpa using (ZMod.intCast_eq_intCast_iff (p : ℤ) (-((b : ℤ) ^ 2)) q).mpr hqmod
      have hlegp : legendreSym q (p : ℤ) = -1 := by
        have heq : legendreSym q (p : ℤ) = legendreSym q (-((b : ℤ) ^ 2)) := by
          simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hqcast
        rw [heq, show -((b : ℤ) ^ 2) = -1 * ((b : ℤ) ^ 2) by ring,
          legendreSym.mul, hnegone, legendreSym.sq_one' q (by simpa using hbnonzero)]
        norm_num
      have hrec := legendreSym.quadratic_reciprocity_three_mod_four hp43 hq
      rw [hlegp] at hrec
      omega

end AlgNTex_7_3_2b
