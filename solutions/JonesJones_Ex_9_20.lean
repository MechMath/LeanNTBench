import Mathlib

namespace JonesJones_Ex_9_20
namespace ENT_9_ex20

noncomputable def q (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => Squarefree m)).card

noncomputable def primePi (x : ℝ) : ℕ := Nat.primeCounting ⌊x⌋₊

private lemma upper_bound (x : ℝ) : q x ≤ 2 ^ primePi x := by
  let n := ⌊x⌋₊
  let s := (Finset.Icc 1 n).filter (fun m => Squarefree m)
  let t := Nat.primesBelow (n + 1)
  have hmaps : Set.MapsTo Nat.primeFactors (s : Set ℕ) (t.powerset : Set (Finset ℕ)) := by
    intro m hm
    simp only [Finset.coe_powerset]
    intro p hp
    have hpm := (Nat.mem_primeFactors).mp hp
    have hmI : m ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hm).1
    have hmle : m ≤ n := (Finset.mem_Icc.mp hmI).2
    have hple : p ≤ n := (Nat.le_of_dvd (by omega) hpm.2.1).trans hmle
    exact (Nat.mem_primesBelow).mpr ⟨by omega, hpm.1⟩
  have hinj : (s : Set ℕ).InjOn Nat.primeFactors := by
    intro a ha b hb heq
    have ha' : Squarefree a := (Finset.mem_filter.mp ha).2
    have hb' : Squarefree b := (Finset.mem_filter.mp hb).2
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha').symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [heq]
      _ = b := Nat.prod_primeFactors_of_squarefree hb'
  have hc := Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj
  simpa only [q, primePi, s, t, Finset.card_powerset,
    Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting] using hc

private lemma odd_square_sum_bound (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 3) ^ 2) ≤
      (1 / 4 : ℝ) * (1 - 1 / (N + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) < N + 1 := by positivity
      have hk' : (0 : ℝ) < N + 2 := by positivity
      have hden : (0 : ℝ) < 2 * (N : ℝ) + 3 := by positivity
      have hterm : (1 : ℝ) / (2 * (N : ℝ) + 3) ^ 2 ≤
          1 / (4 * (N + 1) * (N + 2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have htel : (1 / 4 : ℝ) * (1 - 1 / (N + 1)) +
          1 / (4 * (N + 1) * (N + 2)) =
          (1 / 4 : ℝ) * (1 - 1 / (N + 1 + 1)) := by
        field_simp
        ring
      calc
        _ ≤ (1 / 4 : ℝ) * (1 - 1 / (N + 1)) +
            1 / (4 * (N + 1) * (N + 2)) := add_le_add ih hterm
        _ = _ := by simpa [Nat.cast_add] using htel

private lemma multiples_count (n d : ℕ) :
    ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  rw [← Nat.card_multiples']
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  omega

private def squareDivisor (i : ℕ) : ℕ := if i = 0 then 2 else 2 * i + 1

private lemma bad_covered (n m : ℕ) (hm : m ∈ Finset.Icc 1 n)
    (hbad : ¬ Squarefree m) :
    m ∈ (Finset.range (n + 1)).biUnion
      (fun i => (Finset.Icc 1 n).filter (fun m => squareDivisor i ^ 2 ∣ m)) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p, hp, hdiv⟩ := hbad
  rcases hp.eq_two_or_odd' with hp2 | ⟨k, hk⟩
  · refine Finset.mem_biUnion.mpr ⟨0, by simp, ?_⟩
    simp only [Finset.mem_filter, squareDivisor, ↓reduceIte]
    exact ⟨hm, by simpa [hp2] using hdiv⟩
  · have hkpos : 0 < k := by have := hp.two_le; omega
    have hkle : k ≤ n := by
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hpm : p ≤ m := Nat.le_of_dvd hmpos (dvd_of_mul_left_dvd hdiv)
      have hmle := (Finset.mem_Icc.mp hm).2
      omega
    refine Finset.mem_biUnion.mpr ⟨k, by simp; omega, ?_⟩
    simp only [Finset.mem_filter]
    refine ⟨hm, ?_⟩
    simpa [squareDivisor, Nat.ne_of_gt hkpos, hk, pow_two] using hdiv

private lemma square_divisor_sum_bound (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (squareDivisor i : ℝ) ^ 2) ≤ 1 / 2 := by
  rw [Finset.sum_range_succ']
  have h := odd_square_sum_bound n
  have hle : (1 / 4 : ℝ) * (1 - 1 / (n + 1)) ≤ 1 / 4 := by
    have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    linarith
  have hident :
      (∑ k ∈ Finset.range n,
        (1 : ℝ) / (squareDivisor (k + 1) : ℝ) ^ 2) =
      ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 3) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [squareDivisor, Nat.cast_add]
    ring
  rw [hident]
  have hzero : (1 : ℝ) / (squareDivisor 0 : ℝ) ^ 2 = 1 / 4 := by
    norm_num [squareDivisor]
  rw [hzero]
  linarith

private lemma squarefree_half_bound (n : ℕ) :
    (n : ℝ) / 2 ≤ ((Finset.Icc 1 n).filter (fun m => Squarefree m)).card := by
  classical
  let s := Finset.Icc 1 n
  let bad := s.filter (fun m => ¬ Squarefree m)
  let cover (i : ℕ) := s.filter (fun m => squareDivisor i ^ 2 ∣ m)
  have hbadsubset : bad ⊆ (Finset.range (n + 1)).biUnion cover := by
    intro m hm
    exact bad_covered n m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have hbadcard : bad.card ≤ ∑ i ∈ Finset.range (n + 1), n / squareDivisor i ^ 2 := by
    calc
      bad.card ≤ ((Finset.range (n + 1)).biUnion cover).card := Finset.card_le_card hbadsubset
      _ ≤ ∑ i ∈ Finset.range (n + 1), (cover i).card := Finset.card_biUnion_le
      _ = _ := by apply Finset.sum_congr rfl; intro i hi; exact multiples_count n _
  have hbadreal : (bad.card : ℝ) ≤ (n : ℝ) / 2 := by
    calc
      (bad.card : ℝ) ≤ ∑ i ∈ Finset.range (n + 1),
          ((n / squareDivisor i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hbadcard
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n : ℝ) * ((1 : ℝ) / (squareDivisor i : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro i hi
            have hcast := (Nat.cast_div_le (α := ℝ) (m := n)
              (n := squareDivisor i ^ 2))
            convert hcast using 1; push_cast; ring
      _ = (n : ℝ) * ∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) / (squareDivisor i : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (n : ℝ) / 2 := by
          nlinarith [square_divisor_sum_bound n, show (0 : ℝ) ≤ n by positivity]
  have hcard : (s.filter (fun m => Squarefree m)).card + bad.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := s) (fun m => Squarefree m)
    simpa [bad, s, Nat.card_Icc] using h
  have hreal := congrArg (fun k : ℕ => (k : ℝ)) hcard
  simp only [Nat.cast_add] at hreal
  nlinarith

private lemma coefficient_bounds :
    0 < 2 - Real.pi ^ 2 / 6 ∧ 2 - Real.pi ^ 2 / 6 ≤ (3 / 8 : ℝ) := by
  have hlo := Real.pi_gt_d2
  have hhi := Real.pi_lt_d2
  constructor <;> nlinarith

private lemma lower_bound (x : ℝ) (hx : 1 ≤ x) :
    x * (2 - Real.pi ^ 2 / 6) ≤ (q x : ℝ) := by
  classical
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hfloorle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloorlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcpos := coefficient_bounds.1
  have hcup := coefficient_bounds.2
  have hqhalf : (n : ℝ) / 2 ≤ (q x : ℝ) := by
    simpa only [q, n] using squarefree_half_bound n
  by_cases hlarge : 3 ≤ n
  · calc
      x * (2 - Real.pi ^ 2 / 6) ≤ x * (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hcup (by linarith)
      _ ≤ ((n : ℝ) + 1) * (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hfloorlt.le (by norm_num)
      _ ≤ (n : ℝ) / 2 := by
        have hnreal : (3 : ℝ) ≤ n := by exact_mod_cast hlarge
        linarith
      _ ≤ (q x : ℝ) := hqhalf
  · have hsmall : n = 1 ∨ n = 2 := by omega
    rcases hsmall with h1 | h2
    · have hq : q x = 1 := by
        change ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => Squarefree m)).card = 1
        rw [show ⌊x⌋₊ = 1 from h1]
        rw [Finset.filter_true_of_mem]
        · simp
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          have : m = 1 := by omega
          subst m
          exact squarefree_one
      rw [hq]
      have hlt : x < 2 := by norm_num [h1] at hfloorlt ⊢; exact hfloorlt
      nlinarith
    · have hq : q x = 2 := by
        change ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => Squarefree m)).card = 2
        rw [show ⌊x⌋₊ = 2 from h2]
        have hs : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
        rw [hs]
        rw [Finset.filter_true_of_mem]
        · simp
        · intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact squarefree_one
          · exact Nat.prime_two.squarefree
      rw [hq]
      have hlt : x < 3 := by norm_num [h2] at hfloorlt ⊢; exact hfloorlt
      nlinarith

theorem statement_a (x : ℝ) (hx : 1 ≤ x) :
    (q x : ℝ) ≤ 2 ^ primePi x ∧ x * (2 - Real.pi ^ 2 / 6) ≤ (q x : ℝ) := by
  constructor
  · exact_mod_cast upper_bound x
  · exact lower_bound x hx

theorem statement_b (x : ℝ) (hx : 1 ≤ x) :
    Real.logb 2 x + Real.logb 2 (2 - Real.pi ^ 2 / 6) ≤ (primePi x : ℝ) := by
  have hparts := statement_a x hx
  have hxpos : 0 < x := by linarith
  have hcpos := coefficient_bounds.1
  have hqpos : 0 < (q x : ℝ) := lt_of_lt_of_le (mul_pos hxpos hcpos) hparts.2
  have hqle : (q x : ℝ) ≤ (2 : ℝ) ^ (primePi x : ℝ) := by
    simpa using hparts.1
  have hlog : Real.logb 2 (x * (2 - Real.pi ^ 2 / 6)) ≤
      Real.logb 2 ((2 : ℝ) ^ (primePi x : ℝ)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (mul_pos hxpos hcpos)
    exact hparts.2.trans hqle
  rw [Real.logb_mul hxpos.ne' hcpos.ne', Real.logb_rpow (by norm_num)
    (by norm_num)] at hlog
  simpa using hlog

end ENT_9_ex20
end JonesJones_Ex_9_20
