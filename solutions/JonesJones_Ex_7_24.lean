/- @problem
id:          NT-0241
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.24
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_24.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/251
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped BigOperators

/-! ### Exercise 7.24 -/
namespace ENT_7_ex24

/-- The property in Ex 7.24: every element of `U_p` is either a primitive
root or a quadratic residue mod `p`, but not both. -/
def xorProperty (p : ℕ) : Prop :=
  ∀ a : ZMod p, IsUnit a → Xor' (orderOf a = Nat.totient p) (IsSquare a)

private lemma dvd_pow_two_half {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2 ^ m)
    (hlt : d < 2 ^ m) : d ∣ 2 ^ (m - 1) := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hjlt : j < m := by
    by_contra hn
    have hmj : m ≤ j := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : 0 < 2) hmj
    omega
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).2 (by omega)

/-- (J&J Ex 7.24, first claim)
"Show that if $p$ is a Fermat prime $F_n$ [i.e. $F_n = 2^{2^n} + 1$], then each element of $U_p$ is either a primitive root or a quadratic residue, but not both." -/
theorem statement_a (n : ℕ) (hF : (2 ^ 2 ^ n + 1).Prime) :
    xorProperty (2 ^ 2 ^ n + 1) := by
  let p := 2 ^ 2 ^ n + 1
  have hp : p.Prime := hF
  letI : Fact p.Prime := ⟨hp⟩
  let q := 2 ^ (2 ^ n)
  have hp_eq : p = q + 1 := by rfl
  have hqpos : 0 < q := by positivity
  have hqge2 : 2 ≤ q := by
    dsimp [q]
    have hk0 : 0 < 2 ^ n := by positivity
    have hk : 1 ≤ 2 ^ n := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  have hqeven : Even q := by
    apply (even_iff_two_dvd).2
    exact dvd_pow (dvd_refl 2) (by positivity)
  have hphi : Nat.totient p = q := by
    rw [Nat.totient_prime hp]
    dsimp [p, q]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro he
    have hp2 : p = 2 := he
    omega
  have hfield : Fintype.card (ZMod p) = p := ZMod.card p
  have hqhalf : p / 2 = q / 2 := by
    obtain ⟨k, hk⟩ := hqeven
    rw [hp_eq, hk]
    omega
  have hsquare (a : ZMod p) (ha0 : a ≠ 0) :
      IsSquare a ↔ a ^ (q / 2) = 1 := by
    rw [FiniteField.isSquare_iff hchar ha0, hfield, hqhalf]
  intro a ha
  have ha0 : a ≠ 0 := ha.ne_zero
  have hord : orderOf a ∣ q := by
    have hd := ZMod.orderOf_dvd_card_sub_one ha0
    simpa [p, hp_eq] using hd
  have horder_le : orderOf a ≤ q := Nat.le_of_dvd hqpos hord
  by_cases hprim : orderOf a = q
  · have hnotSq : ¬ IsSquare a := by
      intro hsq
      have hpow := (hsquare a ha0).mp hsq
      have hdiv : orderOf a ∣ q / 2 := orderOf_dvd_of_pow_eq_one hpow
      rw [hprim] at hdiv
      have hhalfpos : 0 < q / 2 := by
        omega
      have hhalf_lt : q / 2 < q := by omega
      exact (Nat.not_dvd_of_pos_of_lt hhalfpos hhalf_lt) hdiv
    change Xor' (orderOf a = Nat.totient p) (IsSquare a)
    rw [hphi, hprim]
    simp [hnotSq]
  · have hlt : orderOf a < q := by omega
    have hdivhalf : orderOf a ∣ q / 2 := by
      have hpowq : q = 2 ^ (2 ^ n) := rfl
      have hdivq : orderOf a ∣ 2 ^ (2 ^ n) := by simpa [q] using hord
      have hltq : orderOf a < 2 ^ (2 ^ n) := by simpa [q] using hlt
      have hh := dvd_pow_two_half (d := orderOf a) (by positivity) hdivq hltq
      have hexp : (2 ^ n - 1) + 1 = 2 ^ n := by
        apply Nat.sub_add_cancel
        have : 0 < 2 ^ n := by positivity
        omega
      have hhalf : q / 2 = 2 ^ (2 ^ n - 1) := by
        dsimp [q]
        rw [← hexp, pow_succ]
        simp [mul_comm]
      rw [hhalf]
      exact hh
    have hpow : a ^ (q / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdivhalf
    have hsq : IsSquare a := (hsquare a ha0).mpr hpow
    change Xor' (orderOf a = Nat.totient p) (IsSquare a)
    rw [hphi]
    simp [hprim, hsq]

/-- (J&J Ex 7.24, second claim)
"Show that the Fermat primes are the only primes with this property." -/
theorem statement_b (p : ℕ) (hp : p.Prime) (h : xorProperty p) :
    ∃ n : ℕ, p = 2 ^ 2 ^ n + 1 := by
  by_cases hp2 : p = 2
  · subst p
    have hh := h (1 : ZMod 2) (by norm_num)
    norm_num [xorProperty] at hh
  · have hpgt : 2 < p := by have := hp.two_le; omega
    letI : Fact p.Prime := ⟨hp⟩
    let q := p - 1
    have hqpos : 0 < q := by dsimp [q]; omega
    have hp_eq : p = q + 1 := by dsimp [q]; omega
    have hphi : Nat.totient p = q := by
      rw [Nat.totient_prime hp]
    have hqeven : Even q := by
      rw [← hphi]
      exact Nat.totient_even hpgt
    have hqge2 : 2 ≤ q := by dsimp [q]; omega
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      intro he
      have : p = 2 := he
      omega
    have hfield : Fintype.card (ZMod p) = p := ZMod.card p
    have hqhalf : p / 2 = q / 2 := by
      obtain ⟨t, ht⟩ := hqeven
      rw [hp_eq, ht]
      omega
    have hsquare (a : ZMod p) (ha0 : a ≠ 0) :
        IsSquare a ↔ a ^ (q / 2) = 1 := by
      rw [FiniteField.isSquare_iff hchar ha0, hfield, hqhalf]
    have noOddFactor : ∀ r, Nat.Prime r → r ∣ q → Odd r → False := by
      intro r hr hdivr hrodd
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hgen : orderOf g = q := by
        calc
          orderOf g = Nat.card (ZMod p)ˣ := orderOf_eq_card_of_forall_mem_zpowers hg
          _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
          _ = Nat.totient p := ZMod.card_units_eq_totient p
          _ = q := hphi
      let a : ZMod p := ↑(g ^ r)
      have ha : IsUnit a := by
        refine ⟨g ^ r, ?_⟩
        rfl
      have ha0 : a ≠ 0 := ha.ne_zero
      have horderpow : orderOf (g ^ r) = q / r := by
        rw [orderOf_pow_of_dvd hr.ne_zero (hgen.symm ▸ hdivr), hgen]
      have horder_val : orderOf a = q / r := by
        change orderOf (↑(g ^ r) : ZMod p) = q / r
        rw [orderOf_units, horderpow]
      have hnotPrim : orderOf a ≠ Nat.totient p := by
        rw [hphi, horder_val]
        exact (Nat.div_lt_self hqpos hr.one_lt).ne
      have hnotSq : ¬ IsSquare a := by
        intro hs
        have hpow : a ^ (q / 2) = 1 := (hsquare a ha0).mp hs
        have hpowUnit : (g ^ r) ^ (q / 2) = 1 := by
          apply Units.ext
          simpa [a, map_pow] using hpow
        have hdivUnit : orderOf (g ^ r) ∣ q / 2 := orderOf_dvd_of_pow_eq_one hpowUnit
        have hdivs : q / r ∣ q / 2 := by rw [← horderpow]; exact hdivUnit
        let s := q / r
        have hqrs : q = r * s := by
          dsimp [s]
          exact (Nat.mul_div_cancel' hdivr).symm
        have hsEven : Even s := by
          have hprod : Even (r * s) := by rw [← hqrs]; exact hqeven
          rcases (Nat.even_mul.mp hprod) with hrEven | hsEven
          · exact False.elim ((Nat.not_even_iff_odd.mpr hrodd) hrEven)
          · exact hsEven
        obtain ⟨t, ht⟩ := hsEven
        have htpos : 0 < t := by
          have hspos : 0 < s := by
            dsimp [s]
            exact Nat.div_pos (Nat.le_of_dvd hqpos hdivr) hr.pos
          omega
        have hqhalf' : q / 2 = r * t := by
          have hfactor : q = 2 * (r * t) := by rw [hqrs, ht]; ring
          rw [hfactor]
          omega
        have htwoDivR : 2 ∣ r := by
          change s ∣ q / 2 at hdivs
          rw [ht, hqhalf'] at hdivs
          have hdiv' : 2 * t ∣ r * t := by
            rw [two_mul]
            exact hdivs
          exact Nat.dvd_of_mul_dvd_mul_right htpos hdiv'
        exact (Nat.not_even_iff_odd.mpr hrodd) (even_iff_two_dvd.mpr htwoDivR)
      have hprop := h a ha
      have hfalse : ¬ Xor' False False := by simp [Xor']
      apply hfalse
      simpa [hnotPrim, hnotSq] using hprop
    have hqpow_or := Nat.eq_two_pow_or_exists_odd_prime_and_dvd q
    rcases hqpow_or with ⟨k, hqpow⟩ | ⟨r, hr, hdivr, hrodd⟩
    · have hkpos : 0 < k := by
        by_contra hk
        have : k = 0 := by omega
        simp [this] at hqpow
        omega
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd k with ⟨n, hkp⟩ | ⟨r, hr, hdivk, hrodd⟩
      · refine ⟨n, ?_⟩
        rw [hp_eq, hqpow, hkp]
      · have hkm : k = r * (k / r) := by
          dsimp
          exact (Nat.mul_div_cancel' hdivk).symm
        let m := k / r
        have hmpos : 0 < m := by
          dsimp [m]
          exact Nat.div_pos (Nat.le_of_dvd hkpos hdivk) hr.pos
        have hmlt : m < k := by
          have hkm' : k = r * m := by simpa [m] using hkm
          rw [hkm']
          simpa [mul_comm] using lt_mul_of_one_lt_right hmpos hr.one_lt
        let d := 2 ^ m + 1
        have hbase : (2 : ZMod d) ^ m + 1 = 0 := by
          have hz := ZMod.natCast_self d
          change ((2 ^ m + 1 : ℕ) : ZMod d) = 0 at hz
          simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
        have hpowzero : (2 : ZMod d) ^ k + 1 = 0 := by
          have hoddneg : (-1 : ZMod d) ^ r = -1 := hrodd.neg_one_pow
          calc
            (2 : ZMod d) ^ k + 1 = ((2 : ZMod d) ^ m) ^ r + 1 := by
              rw [hkm, mul_comm r (k / r), pow_mul]
            _ = (-1 : ZMod d) ^ r + 1 := by rw [eq_neg_of_add_eq_zero_left hbase]
            _ = 0 := by rw [hoddneg]; simp
        have hdvd : d ∣ p := by
          apply (ZMod.natCast_eq_zero_iff p d).mp
          have hcast : (p : ZMod d) = (2 : ZMod d) ^ k + 1 := by
            rw [hp_eq, hqpow]
            norm_cast
          rw [hcast]
          exact hpowzero
        have hdgt : 1 < d := by
          dsimp [d]
          have hpowgt : 1 < 2 ^ m := one_lt_pow' (by norm_num) hmpos.ne'
          omega
        have hdpow : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hmlt
        have hdp : d < p := by
          rw [hp_eq, hqpow]
          dsimp [d]
          exact Nat.add_lt_add_right hdpow 1
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp'
        · omega
        · omega
    · exact False.elim (noOddFactor r hr hdivr hrodd)

end ENT_7_ex24
