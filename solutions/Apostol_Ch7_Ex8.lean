import Mathlib
import Mathlib.NumberTheory.LSeries.PrimesInAP

open Polynomial

namespace Apostol_Ch7_Ex8

private lemma power_eq_of_modEq {q m e : ℕ} (hq : 1 < q)
    (h : q ^ e ≡ q ^ m [MOD q ^ (m + 1)]) : e = m := by
  by_cases hem : e ≤ m
  · have he : q ^ e < q ^ (m + 1) := by
      exact pow_lt_pow_right₀ hq (by omega)
    have hm : q ^ m < q ^ (m + 1) := by
      exact pow_lt_pow_right₀ hq (by omega)
    have hh : q ^ e = q ^ m := by
      exact Nat.ModEq.eq_of_lt_of_lt h he hm
    exact (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hh
  · have he : q ^ (m + 1) ∣ q ^ e := pow_dvd_pow q (by omega)
    have h0 : q ^ e % q ^ (m + 1) = 0 := Nat.mod_eq_zero_of_dvd he
    have hm : q ^ m % q ^ (m + 1) = q ^ m := Nat.mod_eq_of_lt
      (pow_lt_pow_right₀ hq (by omega))
    have := h
    rw [Nat.ModEq, h0, hm] at this
    exact False.elim ((pow_pos (by omega : 0 < q) m).ne' this.symm)

private lemma polynomial_eval_modEq {f : Polynomial ℤ} {a b M : ℕ}
    (hab : a ≡ b [MOD M]) :
    f.eval (a : ℤ) ≡ f.eval (b : ℤ) [ZMOD M] := by
  have habZ : (a : ℤ) ≡ b [ZMOD M] := Int.natCast_modEq_iff.mpr hab
  apply Int.modEq_of_dvd
  apply dvd_trans habZ.dvd
  exact Polynomial.sub_dvd_eval_sub (b : ℤ) (a : ℤ) f

private lemma prime_power_witness_unique_mod {q q' m e : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hm : 0 < m)
    (h : q' ^ e ≡ q ^ m [MOD q ^ (m + 1)]) : q' = q ∧ e = m := by
  have hqmod : q' ^ e ≡ q ^ m [MOD q] :=
    Nat.ModEq.of_dvd (dvd_pow_self q (by omega)) h
  have hqpow : q ∣ q ^ m := dvd_pow_self q hm.ne'
  have hdiv : q ∣ q' ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    change q' ^ e % q = q ^ m % q at hqmod
    exact hqmod.trans (Nat.mod_eq_zero_of_dvd hqpow)
  have hqq' : q = q' := Nat.prime_eq_prime_of_dvd_pow hq hq' hdiv
  subst q'
  exact ⟨rfl, power_eq_of_modEq hq.one_lt h⟩

private lemma finite_eval_fiber_nat (f : Polynomial ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hdeg : f.natDegree = n) (c : ℤ) :
    Set.Finite {a : ℕ | f.eval (a : ℤ) = c} := by
  have hfne : f - Polynomial.C c ≠ 0 := by
    intro h
    have heq : f = Polynomial.C c := sub_eq_zero.mp h
    simp [heq] at hdeg
    omega
  have hfin : Set.Finite {a : ℤ | f.eval a = c} := by
    convert (Polynomial.finite_setOf_isRoot (p := f - Polynomial.C c) hfne) using 1
    ext a
    simp [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
  exact Set.Finite.preimage (fun a ha b hb hab ↦ by exact_mod_cast hab) hfin

private lemma prime_value_base_eq (f : Polynomial ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hdeg : f.natDegree = n)
    (hf : ∀ p : ℕ, p.Prime → ∃ q : ℕ, ∃ m : ℕ, q.Prime ∧
        f.eval (p : ℤ) = (q : ℤ) ^ m)
    {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : 0 < m)
    (hval : f.eval (p : ℤ) = (q : ℤ) ^ m) : q = p := by
  by_contra hqp
  let M := q ^ (m + 1)
  have hM : M ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hcop : p.Coprime M := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp) |>.pow_right _
  have hInf := Nat.infinite_setOf_prime_and_modEq hM hcop
  have hsub : {r : ℕ | r.Prime ∧ r ≡ p [MOD M]} ⊆
      {r : ℕ | f.eval (r : ℤ) = (q : ℤ) ^ m} := by
    intro r hr
    rcases hr with ⟨hrprime, hrmod⟩
    obtain ⟨q', e, hq', hrval⟩ := hf r hrprime
    have hpoly := polynomial_eval_modEq (f := f) hrmod
    rw [hrval, hval] at hpoly
    have hnat : q' ^ e ≡ q ^ m [MOD M] := Int.natCast_modEq_iff.mp hpoly
    obtain ⟨hqq', hem⟩ := prime_power_witness_unique_mod hq hq' hm hnat
    simp only [Set.mem_setOf_eq, hrval, hqq', hem]
  have hFiber := finite_eval_fiber_nat f n hn hdeg ((q : ℤ) ^ m)
  exact hFiber.not_infinite (hInf.mono hsub)

private lemma finite_large_values (f : Polynomial ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hdeg : f.natDegree = n) :
    Set.Finite {p : ℕ | (p : ℤ) ^ (n + 1) ≤ |f.eval (p : ℤ)|} := by
  have hfne : f ≠ 0 := by
    intro he
    simp [he] at hdeg
    omega
  have hdegree : f.degree < (Polynomial.X ^ (n + 1) : Polynomial ℤ).degree := by
    rw [Polynomial.degree_eq_natDegree hfne, hdeg]
    simpa using (show (n : WithBot ℕ) < (n + 1 : ℕ) by exact_mod_cast Nat.lt_succ_self n)
  have hfin := Polynomial.finite_abs_eval_le_of_degree_lt hdegree
  have hpre := hfin.preimage (f := fun p : ℕ ↦ (p : ℤ))
    (fun a ha b hb hab ↦ by
      change (a : ℤ) = (b : ℤ) at hab
      exact_mod_cast hab)
  simpa only [Set.preimage_setOf_eq, Set.mem_setOf_eq, eval_pow, eval_X,
    abs_pow, abs_of_nonneg (Int.natCast_nonneg _)] using hpre

private lemma finite_power_fiber (f : Polynomial ℤ) (k : ℕ)
    (h : f ≠ Polynomial.X ^ k) :
    Set.Finite {p : ℕ | f.eval (p : ℤ) = (p : ℤ) ^ k} := by
  have hfin := Polynomial.finite_setOf_isRoot
    (p := f - Polynomial.X ^ k) (sub_ne_zero.mpr h)
  have hpre := hfin.preimage (f := fun p : ℕ ↦ (p : ℤ))
    (fun a ha b hb hab ↦ by
      change (a : ℤ) = (b : ℤ) at hab
      exact_mod_cast hab)
  convert hpre using 1
  ext p
  simp [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]

private lemma polynomial_eq_X_pow (f : Polynomial ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hdeg : f.natDegree = n)
    (hf : ∀ p : ℕ, p.Prime → ∃ q : ℕ, ∃ m : ℕ, q.Prime ∧
        f.eval (p : ℤ) = (q : ℤ) ^ m) : f = Polynomial.X ^ n := by
  by_contra hnot
  have hne (k : ℕ) (hk : k ≤ n) : f ≠ Polynomial.X ^ k := by
    intro he
    by_cases hkn : k = n
    · exact hnot (hkn ▸ he)
    · have hdk : f.natDegree = k := by simp [he]
      omega
  have hpow : Set.Finite {p : ℕ | ∃ k ∈ Finset.range (n + 1),
      f.eval (p : ℤ) = (p : ℤ) ^ k} := by
    have h := Set.Finite.biUnion (Finset.finite_toSet (Finset.range (n + 1)))
      (fun k hk ↦ finite_power_fiber f k (hne k (by simp at hk; omega)))
    convert h using 1
    ext p
    simp
  have hone := finite_eval_fiber_nat f n hn hdeg 1
  have hlarge := finite_large_values f n hn hdeg
  have hcover : {p : ℕ | p.Prime} ⊆
      ({p : ℕ | f.eval (p : ℤ) = 1} ∪
        ({p : ℕ | (p : ℤ) ^ (n + 1) ≤ |f.eval (p : ℤ)|} ∪
          {p : ℕ | ∃ k ∈ Finset.range (n + 1),
            f.eval (p : ℤ) = (p : ℤ) ^ k})) := by
    intro p hp
    obtain ⟨q, m, hq, hval⟩ := hf p hp
    by_cases hm : m = 0
    · left
      simp [hval, hm]
    right
    by_cases hbig : (p : ℤ) ^ (n + 1) ≤ |f.eval (p : ℤ)|
    · left; exact hbig
    right
    have hqp : q = p := prime_value_base_eq f n hn hdeg hf hp hq (by omega) hval
    have hsmall : |f.eval (p : ℤ)| < (p : ℤ) ^ (n + 1) := lt_of_not_ge hbig
    have hnonneg : 0 ≤ (p : ℤ) ^ m := pow_nonneg (by omega) _
    rw [hval, hqp, abs_of_nonneg hnonneg] at hsmall
    have hmle : m ≤ n := by
      by_contra hmn
      have hpowle : (p : ℤ) ^ (n + 1) ≤ (p : ℤ) ^ m :=
        pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
      omega
    exact ⟨m, Finset.mem_range.mpr (by omega), by simpa [hqp] using hval⟩
  have hfinite := hone.union (hlarge.union hpow)
  exact (Nat.infinite_setOf_prime) (hfinite.subset hcover)

theorem statement (f : Polynomial ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hdeg : f.natDegree = n)
    (hf : ∀ p : ℕ, p.Prime → ∃ q : ℕ, ∃ m : ℕ, q.Prime ∧
        f.eval (p : ℤ) = (q : ℤ) ^ m) :
    (∀ x : ℤ, f.eval x = x ^ n) ∧
      (∀ p : ℕ, p.Prime → ∀ q : ℕ, ∀ m : ℕ, q.Prime →
        f.eval (p : ℤ) = (q : ℤ) ^ m → q = p ∧ m = n) := by
  have hpoly := polynomial_eq_X_pow f n hn hdeg hf
  constructor
  · intro x
    simp [hpoly]
  · intro p hp q m hq hval
    have heq : q ^ m = p ^ n := by
      rw [hpoly] at hval
      have hz : (q : ℤ) ^ m = (p : ℤ) ^ n := by simpa using hval.symm
      exact_mod_cast hz
    have hmod : q ^ m ≡ p ^ n [MOD p ^ (n + 1)] := by
      rw [heq]
    exact prime_power_witness_unique_mod hp hq hn hmod

end Apostol_Ch7_Ex8
