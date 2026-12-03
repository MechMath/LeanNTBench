/- @problem
id:          NT-0067
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch7_Ex7.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/76
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics

namespace Apostol_Ch7_Ex7

private noncomputable def nextPrime (M bound : ℕ) (hM : 0 < M) : ℕ :=
  Classical.choose (Nat.forall_exists_prime_gt_and_modEq bound
    (q := M) (a := M - 1) hM.ne' (by
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]
      simp))

private lemma nextPrime_spec (M bound : ℕ) (hM : 0 < M) :
    bound < nextPrime M bound hM ∧ (nextPrime M bound hM).Prime ∧
      nextPrime M bound hM ≡ M - 1 [MOD M] := by
  exact Classical.choose_spec (Nat.forall_exists_prime_gt_and_modEq bound
    (q := M) (a := M - 1) hM.ne' (by
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]
      simp))

private noncomputable def state : ℕ → ℕ × ℕ :=
  Nat.rec (5, 3) (fun _ s =>
    let M := s.1 + 1
    let q := nextPrime M s.2 (by omega)
    (M * q * (q - 1) - 1, q))

private noncomputable def primeSeq (n : ℕ) : ℕ := (state n).2

private lemma state_prime (n : ℕ) : (primeSeq n).Prime := by
  cases n with
  | zero => norm_num [primeSeq, state]
  | succ n =>
      dsimp [primeSeq, state]
      exact (nextPrime_spec ((state n).1 + 1) (state n).2
        (Nat.succ_pos _)).2.1

private lemma state_increasing (n : ℕ) : primeSeq n < primeSeq (n + 1) := by
  dsimp [primeSeq, state]
  exact (nextPrime_spec ((state n).1 + 1) (state n).2 (Nat.succ_pos _)).1

private lemma state_modulus_step (n : ℕ) :
    (state (n + 1)).1 + 1 = ((state n).1 + 1) * primeSeq (n + 1) * (primeSeq (n + 1) - 1) := by
  dsimp [primeSeq, state]
  let q := nextPrime ((state n).1 + 1) (state n).2 (Nat.succ_pos _)
  have hq := nextPrime_spec ((state n).1 + 1) (state n).2 (Nat.succ_pos _)
  have hqprime : q.Prime := by simpa [q] using hq.2.1
  change ((state n).1 + 1) * q * (q - 1) - 1 + 1 = _
  have hqpos : 1 < q := hqprime.one_lt
  have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hqpos
  exact Nat.sub_add_cancel (by
    have hN : 0 < ((state n).1 + 1) * q * (q - 1) := by positivity
    omega)

private lemma state_modulus_mono {i j : ℕ} (hij : i ≤ j) :
    (state i).1 + 1 ∣ (state j).1 + 1 := by
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst i
      exact dvd_rfl
  | succ j ih =>
      by_cases h : i ≤ j
      · exact dvd_trans (ih h) (by
          rw [state_modulus_step]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_rfl : (state j).1 + 1 ∣ (state j).1 + 1) _) _)
      · have : i = j + 1 := by omega
        subst i
        exact dvd_rfl

private lemma nextPrime_add_one_dvd (M bound : ℕ) (hM : 0 < M) :
    M ∣ nextPrime M bound hM + 1 := by
  have hrem : nextPrime M bound hM % M = M - 1 := by
    simpa [Nat.ModEq] using (nextPrime_spec M bound hM).2.2
  refine ⟨nextPrime M bound hM / M + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  calc
    nextPrime M bound hM + 1 =
        (nextPrime M bound hM % M + M * (nextPrime M bound hM / M)) + 1 := by
          rw [Nat.mod_add_div]
    _ = M * (nextPrime M bound hM / M) + M := by rw [hrem]; omega

private lemma state_factors (n : ℕ) :
    primeSeq n ∣ (state n).1 + 1 ∧
      primeSeq n - 1 ∣ (state n).1 + 1 := by
  cases n with
  | zero => norm_num [primeSeq, state]
  | succ n =>
      rw [state_modulus_step]
      constructor
      · exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
      · exact Nat.dvd_mul_left _ _

private lemma modulus_dvd_new_prime_add_one (n : ℕ) :
    (state n).1 + 1 ∣ primeSeq (n + 1) + 1 := by
  dsimp [primeSeq, state]
  exact nextPrime_add_one_dvd ((state n).1 + 1) (state n).2 (Nat.succ_pos _)

private lemma modulus_dvd_later_prime_add_one {i j : ℕ} (hij : i < j) :
    (state i).1 + 1 ∣ primeSeq j + 1 := by
  have hmono : (state i).1 + 1 ∣ (state (j - 1)).1 + 1 := by
    apply state_modulus_mono
    omega
  have hnext := modulus_dvd_new_prime_add_one (j - 1)
  have hj : j - 1 + 1 = j := by omega
  rw [hj] at hnext
  exact dvd_trans hmono hnext

private lemma primeSeq_strictMono : StrictMono primeSeq :=
  strictMono_nat_of_lt_succ state_increasing

private lemma primeSeq_ge_three (n : ℕ) : 3 ≤ primeSeq n := by
  induction n with
  | zero => norm_num [primeSeq, state]
  | succ n ih => exact le_trans ih (le_of_lt (state_increasing n))

private lemma pair_coprime_half {i j : ℕ} (hij : i < j) :
    Nat.Coprime ((primeSeq i - 1) / 2) ((primeSeq j - 1) / 2) := by
  let d := (primeSeq i - 1) / 2
  let e := (primeSeq j - 1) / 2
  have hpi : (primeSeq i).Prime := state_prime i
  have hpj : (primeSeq j).Prime := state_prime j
  have hpiOdd : Odd (primeSeq i) := hpi.odd_of_ne_two (by
    intro h
    have := primeSeq_ge_three i
    omega)
  have hpjOdd : Odd (primeSeq j) := hpj.odd_of_ne_two (by
    intro h
    have := primeSeq_ge_three j
    omega)
  have hdiv : primeSeq i - 1 ∣ primeSeq j + 1 :=
    dvd_trans (state_factors i).2 (modulus_dvd_later_prime_add_one hij)
  obtain ⟨k, hk⟩ := hdiv
  have hpi_eq : primeSeq i - 1 = 2 * d := by
    dsimp [d]
    have hmod : (primeSeq i - 1) % 2 = 0 := by
      have hn := Nat.odd_iff.mp hpiOdd
      omega
    have hdivision := Nat.mod_add_div (primeSeq i - 1) 2
    rw [hmod] at hdivision
    omega
  have hpj_eq : primeSeq j - 1 = 2 * e := by
    dsimp [e]
    have hmod : (primeSeq j - 1) % 2 = 0 := by
      have hn := Nat.odd_iff.mp hpjOdd
      omega
    have hdivision := Nat.mod_add_div (primeSeq j - 1) 2
    rw [hmod] at hdivision
    omega
  have hk' : primeSeq j + 1 = 2 * (d * k) := by
    rw [hpi_eq] at hk
    nlinarith [hk]
  have hdouble : 2 * (e + 1) = 2 * (d * k) := by
    calc
      2 * (e + 1) = primeSeq j - 1 + 2 := by
        calc
          2 * (e + 1) = 2 * e + 2 := by omega
          _ = primeSeq j - 1 + 2 := by rw [← hpj_eq]
      _ = primeSeq j + 1 := by have := primeSeq_ge_three j; omega
      _ = 2 * (d * k) := hk'
  have heq : e + 1 = d * k := by omega
  have hgdivD : Nat.gcd d e ∣ d := Nat.gcd_dvd_left _ _
  have hgdivE : Nat.gcd d e ∣ e := Nat.gcd_dvd_right _ _
  have hgdivProd : Nat.gcd d e ∣ d * k := dvd_mul_of_dvd_left hgdivD k
  have hgdivSucc : Nat.gcd d e ∣ e + 1 := by simpa [heq] using hgdivProd
  have hone : Nat.gcd d e ∣ 1 := by
    have := Nat.dvd_sub hgdivSucc hgdivE
    simpa using this
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hone)

private lemma pair_coprime_prime_sub {i j : ℕ} (hij : i < j) :
    Nat.Coprime (primeSeq i) (primeSeq j - 1) := by
  have hpi := state_prime i
  have hpj := state_prime j
  have hdivplus : primeSeq i ∣ primeSeq j + 1 :=
    dvd_trans (state_factors i).1 (modulus_dvd_later_prime_add_one hij)
  have hnot : ¬ primeSeq i ∣ primeSeq j - 1 := by
    intro hdivminus
    have hdiv2 : primeSeq i ∣ 2 := by
      have h := Nat.dvd_sub hdivplus hdivminus
      have hj3 := primeSeq_ge_three j
      have heq : primeSeq j + 1 - (primeSeq j - 1) = 2 := by omega
      rw [heq] at h
      exact h
    have hcases := (Nat.dvd_prime Nat.prime_two).mp hdiv2
    have hi3 := primeSeq_ge_three i
    rcases hcases with h | h <;> omega
  exact hpi.coprime_iff_not_dvd.mpr hnot

private lemma pair_coprime_sub_prime {i j : ℕ} (hij : i < j) :
    Nat.Coprime (primeSeq i - 1) (primeSeq j) := by
  have hpj := state_prime j
  have hpi3 : 3 ≤ primeSeq i := by
    exact primeSeq_ge_three i
  have hlt : primeSeq i - 1 < primeSeq j := by
    have := primeSeq_strictMono hij
    have := primeSeq_ge_three i
    omega
  have hnot : ¬ primeSeq j ∣ primeSeq i - 1 :=
    Nat.not_dvd_of_pos_of_lt (by omega) hlt
  exact hpj.coprime_iff_not_dvd.mpr hnot |>.symm

/-- **Apostol Ch. 7, Ex. 7.**
Construct an infinite set `S` of primes with the following property: if `p ∈ S`
and `q ∈ S` then
`(½(p−1), ½(q−1)) = (p, q−1) = (p−1, q) = 1`.

Each prime in `S` is odd (so `p − 1` and `q − 1` are even), and Apostol's first
gcd is the gcd of the *halves* `½(p−1)` and `½(q−1)`, formalized as `(p−1)/2`
and `(q−1)/2`.  The three gcd conditions are required for distinct primes `p ≠ q`
(for `p = q` they would force `p = 3`, contradicting infinitude). -/
theorem statement :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, p.Prime) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = 1 ∧
        Nat.gcd p (q - 1) = 1 ∧
        Nat.gcd (p - 1) q = 1) := by
  refine ⟨Set.range primeSeq, ?_, ?_, ?_⟩
  · exact Set.infinite_range_of_injective primeSeq_strictMono.injective
  · intro p hp
    obtain ⟨n, rfl⟩ := Set.mem_range.mp hp
    exact state_prime n
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hp
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hq
    have hij : i ≠ j := by
      intro h
      subst j
      exact hpq rfl
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h1 := pair_coprime_half hij
      have h2 := pair_coprime_prime_sub hij
      have h3 := pair_coprime_sub_prime hij
      exact ⟨(Nat.coprime_iff_gcd_eq_one.mp h1),
        (Nat.coprime_iff_gcd_eq_one.mp h2),
        (Nat.coprime_iff_gcd_eq_one.mp h3)⟩
    · have h1 := pair_coprime_half hji
      have h2 := pair_coprime_prime_sub hji
      have h3 := pair_coprime_sub_prime hji
      exact ⟨(Nat.coprime_iff_gcd_eq_one.mp h1.symm),
        (Nat.coprime_iff_gcd_eq_one.mp h3.symm),
        (Nat.coprime_iff_gcd_eq_one.mp h2.symm)⟩

end Apostol_Ch7_Ex7
