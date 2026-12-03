/- @problem
id:          NT-0265
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.20
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_20.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/275
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 6.20 -/
namespace ENT_6_ex20

/-- A *Carmichael number* (book definition, quoted with Ex 6.20): a composite
integer `n` such that `a^(n-1) ≡ 1 (mod n)` for every `a ∈ U_n`, i.e. for
every integer `a` coprime to `n`. "Composite" = `1 < n` and `n` not prime. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : (ZMod n)ˣ, a ^ (n - 1) = 1

/-- (J&J Ex 6.20)
"Show that a Carmichael number must be a product of at least three distinct
primes." — i.e. `n` is squarefree with at least 3 distinct prime factors. -/
theorem statement (n : ℕ) (hn : IsCarmichael n) :
    Squarefree n ∧ 3 ≤ n.primeFactors.card := by
  rcases hn with ⟨hn1, hnprime, hpow⟩
  have hn0 : n ≠ 0 := by omega
  have hsf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hps
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hps
    have htdiv : p ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpn).2 hps
    let t := n / p
    have hfac : p * t = n := by
      dsimp [t]
      exact Nat.mul_div_cancel' hpn
    have htt : n ∣ t * t := by
      obtain ⟨k, hk⟩ := htdiv
      change t = p * k at hk
      refine ⟨k, ?_⟩
      rw [← hfac, hk]
      ring
    have htpos : 0 < t := by
      dsimp [t]
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have htlt : t < n := by
      dsimp [t]
      exact Nat.div_lt_self (by omega : 0 < n) hp.one_lt
    have htcast : (t : ZMod n) ≠ 0 := by
      intro h
      have hd : n ∣ t := (ZMod.natCast_eq_zero_iff t n).mp h
      exact (Nat.not_dvd_of_pos_of_lt htpos htlt) hd
    have hx2 : (t : ZMod n) * (t : ZMod n) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact htt
    let u : (ZMod n)ˣ :=
      ⟨1 + (t : ZMod n), 1 - (t : ZMod n), by
        calc
          (1 + (t : ZMod n)) * (1 - (t : ZMod n)) = 1 - (t : ZMod n) * (t : ZMod n) := by ring
          _ = 1 := by rw [hx2]; ring,
        by
        calc
          (1 - (t : ZMod n)) * (1 + (t : ZMod n)) = 1 - (t : ZMod n) * (t : ZMod n) := by ring
          _ = 1 := by rw [hx2]; ring⟩
    have hlin (k : ℕ) :
        (1 + (t : ZMod n)) ^ k = 1 + (k : ZMod n) * (t : ZMod n) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        calc
          (1 + (k : ZMod n) * (t : ZMod n)) * (1 + (t : ZMod n)) =
              1 + ((k : ZMod n) + 1) * (t : ZMod n) := by
                calc
                  _ = 1 + (k : ZMod n) * (t : ZMod n) + (t : ZMod n) +
                      ((k : ZMod n) * (t : ZMod n)) * (t : ZMod n) := by ring
                  _ = 1 + (k : ZMod n) * (t : ZMod n) + (t : ZMod n) := by
                    rw [mul_assoc, hx2, mul_zero, add_zero]
                  _ = 1 + ((k : ZMod n) + 1) * (t : ZMod n) := by ring
          _ = 1 + ((k + 1 : ℕ) : ZMod n) * (t : ZMod n) := by simp
    have hu := hpow u
    have huval : (1 + (t : ZMod n)) ^ (n - 1) = 1 := by
      simpa [u] using congrArg (fun z : (ZMod n)ˣ => (z : ZMod n)) hu
    have hprod : ((n - 1 : ℕ) : ZMod n) * (t : ZMod n) = 0 := by
      have h := hlin (n - 1)
      rw [huval] at h
      have h' : (1 : ZMod n) + 0 = 1 + ((n - 1 : ℕ) : ZMod n) * (t : ZMod n) := by
        simpa using h
      exact (add_left_cancel h').symm
    have hsub : (n - 1) * t + t = n * t := by
      rw [Nat.sub_mul]
      simp only [Nat.one_mul]
      have hle : 1 * t ≤ n * t := Nat.mul_le_mul_right t (by omega : 1 ≤ n)
      simpa using Nat.sub_add_cancel hle
    have hrel : ((n - 1 : ℕ) : ZMod n) * (t : ZMod n) = -(t : ZMod n) := by
      have hc := congrArg (fun x : ℕ => (x : ZMod n)) hsub
      simp only [Nat.cast_add, Nat.cast_mul] at hc
      have hncast : (n : ZMod n) = 0 := by simp
      have hc' : ((n - 1 : ℕ) : ZMod n) * (t : ZMod n) + (t : ZMod n) = 0 := by
        simpa [hncast] using hc
      exact (add_eq_zero_iff_eq_neg.mp hc')
    rw [hrel] at hprod
    exact htcast (neg_eq_zero.mp hprod)

  by_contra hcard
  have hcard' : n.primeFactors.card ≤ 2 := by
    have hnot3 : ¬ 3 ≤ n.primeFactors.card := by
      intro h3
      exact hcard ⟨hsf, h3⟩
    omega
  have hnprod : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hsf
  by_cases hzero : n.primeFactors.card = 0
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
    rw [hempty, Finset.prod_empty] at hnprod
    omega
  by_cases hone : n.primeFactors.card = 1
  · obtain ⟨p, hpfin⟩ := Finset.card_eq_one.mp hone
    have hpmem : p ∈ n.primeFactors := by rw [hpfin]; simp
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
    rw [hpfin, Finset.prod_singleton] at hnprod
    rw [← hnprod] at hnprime
    exact hnprime hpprime
  have htwo : n.primeFactors.card = 2 := by omega
  obtain ⟨p, q, hpq, hpqfin⟩ := Finset.card_eq_two.mp htwo
  have hpmem : p ∈ n.primeFactors := by rw [hpqfin]; simp
  have hqmem : q ∈ n.primeFactors := by rw [hpqfin]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
  have hq : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
  have hfac : n = p * q := by
    calc
      n = ∏ r ∈ n.primeFactors, r := hnprod.symm
      _ = ∏ r ∈ {p, q}, r := by rw [hpqfin]
      _ = p * q := Finset.prod_pair hpq
  have hpqcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  subst n
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hpdiv : p - 1 ∣ p * q - 1 := by
    let e := (Units.mapEquiv (ZMod.chineseRemainder hpqcop).toMulEquiv).trans .prodUnits
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    let v : (ZMod (p * q))ˣ := e.symm (g, 1)
    have hv := hpow v
    have hv' := congrArg e hv
    have hmap : e v = (g, 1) := by simp [v]
    have hgpow : g ^ (p * q - 1) = 1 := by
      have hpair : (g, (1 : (ZMod q)ˣ)) ^ (p * q - 1) = 1 := by
        calc
          (g, (1 : (ZMod q)ˣ)) ^ (p * q - 1) = e (v ^ (p * q - 1)) := by rw [map_pow, hmap]
          _ = e 1 := hv'
          _ = 1 := map_one e
      simpa using congrArg Prod.fst hpair
    rw [← hg]
    exact orderOf_dvd_iff_pow_eq_one.mpr hgpow
  have hqdiv : q - 1 ∣ p * q - 1 := by
    let e := (Units.mapEquiv (ZMod.chineseRemainder hpqcop).toMulEquiv).trans .prodUnits
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hq)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    let v : (ZMod (p * q))ˣ := e.symm (1, g)
    have hv := hpow v
    have hv' := congrArg e hv
    have hmap : e v = (1, g) := by simp [v]
    have hgpow : g ^ (p * q - 1) = 1 := by
      have hpair : ((1 : (ZMod p)ˣ), g) ^ (p * q - 1) = 1 := by
        calc
          ((1 : (ZMod p)ˣ), g) ^ (p * q - 1) = e (v ^ (p * q - 1)) := by rw [map_pow, hmap]
          _ = e 1 := hv'
          _ = 1 := map_one e
      simpa using congrArg Prod.snd hpair
    rw [← hg]
    exact orderOf_dvd_iff_pow_eq_one.mpr hgpow
  have hpqrel : p * q - 1 = p * (q - 1) + (p - 1) := by
    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hpeq : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    have hm : p * q = p * (q - 1) + p := by
      calc
        p * q = p * (q - 1 + 1) := congrArg (fun x : ℕ => p * x) hqeq.symm
        _ = p * (q - 1) + p := by rw [Nat.mul_add]; simp
    calc
      p * q - 1 = (p * (q - 1) + p) - 1 := congrArg (fun x : ℕ => x - 1) hm
      _ = p * (q - 1) + (p - 1) := by omega
  have hqsub : p - 1 ∣ q - 1 := by
    have hdvdmul : p - 1 ∣ p * (q - 1) := by
      have hsum : p - 1 ∣ p * (q - 1) + (p - 1) := by rw [← hpqrel]; exact hpdiv
      exact (Nat.dvd_add_iff_left (dvd_rfl : p - 1 ∣ p - 1)).mpr hsum
    have hcop : Nat.Coprime (p - 1) p := by
      exact (Nat.coprime_self_sub_left (by omega : 1 ≤ p)).2 (Nat.coprime_one_left p)
    exact (hcop.dvd_mul_left).mp hdvdmul
  have hpsub : q - 1 ∣ p - 1 := by
    have hqprel : p * q - 1 = q * (p - 1) + (q - 1) := by
      have hpeq : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      have hm : q * p = q * (p - 1) + q := by
        calc
          q * p = q * (p - 1 + 1) := congrArg (fun x : ℕ => q * x) hpeq.symm
          _ = q * (p - 1) + q := by rw [Nat.mul_add]; simp
      calc
        p * q - 1 = (q * (p - 1) + q) - 1 := by rw [Nat.mul_comm p q, hm]
        _ = q * (p - 1) + (q - 1) := by omega
    have hdvdmul : q - 1 ∣ q * (p - 1) := by
      have hsum : q - 1 ∣ q * (p - 1) + (q - 1) := by rw [← hqprel]; exact hqdiv
      exact (Nat.dvd_add_iff_left (dvd_rfl : q - 1 ∣ q - 1)).mpr hsum
    have hcop : Nat.Coprime (q - 1) q := by
      exact (Nat.coprime_self_sub_left (by omega : 1 ≤ q)).2 (Nat.coprime_one_left q)
    exact (hcop.dvd_mul_left).mp hdvdmul
  have hpminuspos : 0 < p - 1 := by omega
  have hqminuspos : 0 < q - 1 := by omega
  have hle1 : p - 1 ≤ q - 1 := Nat.le_of_dvd hqminuspos hqsub
  have hle2 : q - 1 ≤ p - 1 := Nat.le_of_dvd hpminuspos hpsub
  have : p = q := by omega
  exact hpq this

end ENT_6_ex20
