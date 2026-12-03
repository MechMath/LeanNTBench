/- @problem
id:          NT-0266
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.24
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_24.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/276
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 6.24 -/
namespace ENT_6_ex24

/-- The Fermat numbers `F n = 2^(2^n) + 1` (`n ≥ 0`). -/
def F (n : ℕ) : ℕ := 2 ^ 2 ^ n + 1

/-- The Mersenne numbers `M p = 2^p - 1` (`p` prime). -/
def M (p : ℕ) : ℕ := 2 ^ p - 1

/-- (J&J Ex 6.24, Fermat part)
"For which Fermat primes … is $2$ a primitive root?"
Answer: exactly for $F_0 = 3$ and $F_1 = 5$. -/
theorem statement_a (n : ℕ) (hF : (F n).Prime) :
    orderOf (2 : ZMod (F n)) = Nat.totient (F n) ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro horder
    by_contra hn
    have hn2 : 2 ≤ n := by omega
    have hbase : (2 : ZMod (F n)) ^ (2 ^ n) + 1 = 0 := by
      have hzero : ((F n : ℕ) : ZMod (F n)) = 0 := ZMod.natCast_self _
      change (((2 ^ 2 ^ n + 1 : ℕ) : ZMod (F n))) = 0 at hzero
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
      simpa using hzero
    have hneg : (2 : ZMod (F n)) ^ (2 ^ n) = -1 := eq_neg_of_add_eq_zero_left hbase
    have hpow : (2 : ZMod (F n)) ^ (2 ^ (n + 1)) = 1 := by
      rw [show 2 ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ], pow_mul, hneg]
      norm_num
    have hdiv : orderOf (2 : ZMod (F n)) ∣ 2 ^ (n + 1) :=
      orderOf_dvd_of_pow_eq_one hpow
    have horderle : orderOf (2 : ZMod (F n)) ≤ 2 ^ (n + 1) :=
      Nat.le_of_dvd (by positivity) hdiv
    have hphi : Nat.totient (F n) = 2 ^ (2 ^ n) := by
      rw [Nat.totient_prime hF]
      simp [F]
    have hexp : n + 1 < 2 ^ n := by
      have hgrowth : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
            intro hk
            by_cases hk1 : k = 1
            · subst k
              norm_num
            · have hk' : 2 ≤ k := by omega
              have hs := ih hk'
              have hle : k + 2 ≤ 2 ^ k := by omega
              rw [pow_succ]
              nlinarith
      exact hgrowth n hn2
    have hpowlt : 2 ^ (n + 1) < 2 ^ (2 ^ n) := by
      gcongr
      norm_num
    rw [hphi] at horder
    omega
  · intro hn
    rcases hn with rfl | rfl
    · have ho : orderOf (2 : ZMod 3) = 2 := by
        apply orderOf_eq_prime <;> decide
      simpa [F] using ho
    · have ho : orderOf (2 : ZMod 5) = 4 := by
        rw [orderOf_eq_iff (by norm_num : 0 < 4)]
        constructor
        · decide
        · intro m hm hmpos
          interval_cases m <;> decide
      simpa [F] using ho

/-- (J&J Ex 6.24, Mersenne part)
"… and Mersenne primes is $2$ a primitive root?"
Answer: exactly for $M_2 = 3$. -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hM : (M p).Prime) :
    orderOf (2 : ZMod (M p)) = Nat.totient (M p) ↔ p = 2 := by
  constructor
  · intro horder
    by_contra hp2
    have hp3 : 3 ≤ p := by have hpge := hp.two_le; omega
    have hnat : 2 ^ p = M p + 1 := by
      have hpw : 1 ≤ 2 ^ p := by
        have hpos : 0 < 2 ^ p := by positivity
        omega
      rw [M]
      exact (Nat.sub_add_cancel hpw).symm
    have hpow : (2 : ZMod (M p)) ^ p = 1 := by
      have hc := congrArg (fun x : ℕ => (x : ZMod (M p))) hnat
      simpa [Nat.cast_pow] using hc
    have hdiv : orderOf (2 : ZMod (M p)) ∣ p := orderOf_dvd_of_pow_eq_one hpow
    have horderle : orderOf (2 : ZMod (M p)) ≤ p :=
      Nat.le_of_dvd (by omega) hdiv
    have hphi : Nat.totient (M p) = 2 ^ p - 2 := by
      rw [Nat.totient_prime hM]
      rw [M]
      have hpw : 2 ≤ 2 ^ p := by
        have hpowle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ p)
        norm_num at hpowle ⊢
        exact hpowle
      omega
    have hgrowth : ∀ k : ℕ, 3 ≤ k → k + 2 < 2 ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
          intro hk
          by_cases hk2 : k = 2
          · subst k
            norm_num
          · have hk' : 3 ≤ k := by omega
            have hs := ih hk'
            have hle : k + 3 ≤ 2 ^ k := by omega
            rw [pow_succ]
            nlinarith
    have hexp : p < 2 ^ p - 2 := by
      have h := hgrowth p hp3
      omega
    rw [hphi] at horder
    omega
  · intro hp2
    subst p
    have ho : orderOf (2 : ZMod 3) = 2 := by
      apply orderOf_eq_prime <;> decide
    simpa [M] using ho

end ENT_6_ex24
