import Mathlib

/-! Proof of Murty--Esmonde, Exercise 2.5.8. The positive-parameter argument
follows the odd-square interval and modulo-eight obstruction in the book's solution.
The negative-parameter bound is adapted from `.workspace/tmp/NT9014Scratch.lean`. -/

namespace AlgNTex_2_5_8

abbrev IsNormEuclidean (d : ℤ) : Prop :=
  ∀ (a b : ℤ√d), b ≠ 0 →
    ∃ (q r : ℤ√d), a = q * b + r ∧
      (r = 0 ∨ (Zsqrtd.norm r).natAbs < (Zsqrtd.norm b).natAbs)

private lemma square_mod_eight (x : ℤ) :
    x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  have hx : x % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have hx0 : 0 ≤ x % 8 := Int.emod_nonneg _ (by norm_num)
  have hmod : x * x % 8 = (x % 8) * (x % 8) % 8 := by simp [Int.mul_emod]
  rw [hmod]
  interval_cases x % 8 <;> norm_num at *

private lemma odd_square_mod_eight (t : ℤ) (ht : t % 2 = 1) :
    t * t % 8 = 1 := by
  have hsq := square_mod_eight t
  have hodd : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases hodd with h | h | h | h <;> simp [Int.mul_emod, h] at *

private lemma obstruction_mod_eight (d t x z : ℤ)
    (hd : d % 4 = 2 ∨ d % 4 = 3) (ht : t % 2 = 1) :
    (d % 4 = 2 → z * z - d * x * x ≠ t * t - 2 * d ∧
      z * z - d * x * x ≠ t * t - 3 * d) ∧
    (d % 4 = 3 → z * z - d * x * x ≠ t * t - 5 * d ∧
      z * z - d * x * x ≠ t * t - 6 * d) := by
  have hz := square_mod_eight z
  have hx := square_mod_eight x
  have ht8 := odd_square_mod_eight t ht
  have hmul : (d * x * x) % 8 = ((d % 8) * (x * x % 8)) % 8 := by
    calc
      _ = (d * (x * x)) % 8 := by ring
      _ = _ := Int.mul_emod _ _ _
  constructor
  · intro hd2
    have hdm : d % 8 = 2 ∨ d % 8 = 6 := by omega
    constructor <;> intro heq <;>
      have hm := congrArg (fun u : ℤ => u % 8) heq <;>
      dsimp only at hm <;>
      rw [Int.sub_emod, Int.sub_emod, hmul] at hm <;>
      rcases hz with hz | hz | hz <;>
      rcases hx with hx | hx | hx <;>
      rcases hdm with hdm | hdm <;>
      simp only [hz, hx, hdm, ht8] at hm <;> omega
  · intro hd3
    have hdm : d % 8 = 3 ∨ d % 8 = 7 := by omega
    constructor <;> intro heq <;>
      have hm := congrArg (fun u : ℤ => u % 8) heq <;>
      dsimp only at hm <;>
      rw [Int.sub_emod, Int.sub_emod, hmul] at hm <;>
      rcases hz with hz | hz | hz <;>
      rcases hx with hx | hx | hx <;>
      rcases hdm with hdm | hdm <;>
      simp only [hz, hx, hdm, ht8] at hm <;> omega

private lemma exists_odd_square_window (k d : ℕ) (hk : k ≤ 5) (hd : 1000 ≤ d) :
    ∃ t : ℕ, t % 2 = 1 ∧ k * d < t * t ∧ t * t < (k + 1) * d := by
  let m := Nat.sqrt (k * d)
  have hm2 : m * m ≤ k * d := Nat.sqrt_le _
  have hmsucc : k * d < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  have hm5 : m * m ≤ 5 * d := by nlinarith
  have hm8 : 8 * m < d := by
    by_contra hnot
    have hle : d ≤ 8 * m := by omega
    have hsq : d * d ≤ 64 * (m * m) := by nlinarith
    have hprod : 1000 * d ≤ d * d := Nat.mul_le_mul_right d hd
    nlinarith
  let t := if m % 2 = 0 then m + 1 else m + 2
  have htodd : t % 2 = 1 := by
    dsimp [t]
    split_ifs with h <;> omega
  have htlo : m + 1 ≤ t := by
    dsimp [t]
    split_ifs <;> omega
  have hthi : t ≤ m + 2 := by
    dsimp [t]
    split_ifs <;> omega
  refine ⟨t, htodd, ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma euclidean_remainder_mod (d t : ℤ) (hd : 0 < d)
    (he : IsNormEuclidean d) :
    ∃ x z : ℤ, |z * z - d * x * x| < d ∧
      (z * z - d * x * x) % d = t * t % d := by
  obtain ⟨q, r, hr, hsmall⟩ := he (t : ℤ√d) Zsqrtd.sqrtd (by
    intro hz
    have h := congrArg Zsqrtd.im hz
    norm_num at h)
  have hre : r.re = t - d * q.im := by
    have h := congrArg Zsqrtd.re hr
    simp [Zsqrtd.re_add, Zsqrtd.re_mul] at h
    nlinarith only [h]
  have hnorm_sqrt : (Zsqrtd.norm (Zsqrtd.sqrtd : ℤ√d)).natAbs = d.natAbs := by
    simp [Zsqrtd.norm]
  have hnorm_lt : |Zsqrtd.norm r| < d := by
    rcases hsmall with hz | hlt
    · simp [hz, hd]
    · rw [hnorm_sqrt] at hlt
      have hc : ((Zsqrtd.norm r).natAbs : ℤ) < (d.natAbs : ℤ) := by
        exact_mod_cast hlt
      simpa [Int.natCast_natAbs, abs_of_pos hd] using hc
  have hmod : Zsqrtd.norm r % d = t * t % d := by
    have hrr : r.re % d = t % d := by
      rw [hre]
      simp [Int.sub_emod, Int.mul_emod]
    rw [Zsqrtd.norm_def]
    calc
      (r.re * r.re - d * r.im * r.im) % d = (r.re * r.re) % d := by
        simp [Int.sub_emod, Int.mul_emod, mul_assoc]
      _ = (t * t) % d := by
        calc
          (r.re * r.re) % d = ((r.re % d) * (r.re % d)) % d := Int.mul_emod _ _ _
          _ = ((t % d) * (t % d)) % d := by rw [hrr]
          _ = (t * t) % d := (Int.mul_emod _ _ _).symm
  refine ⟨r.im, r.re, ?_, ?_⟩
  · simpa [Zsqrtd.norm_def, mul_assoc] using hnorm_lt
  · simpa [Zsqrtd.norm_def, mul_assoc] using hmod

private lemma remainder_two_values (d t x z k : ℤ) (hd : 0 < d)
    (hwindow : k * d < t * t ∧ t * t < (k + 1) * d)
    (hnorm : |z * z - d * x * x| < d)
    (hmod : (z * z - d * x * x) % d = t * t % d) :
    z * z - d * x * x = t * t - k * d ∨
      z * z - d * x * x = t * t - (k + 1) * d := by
  let a := t * t - k * d
  have ha0 : 0 ≤ a := by dsimp [a]; omega
  have had : a < d := by dsimp [a]; nlinarith [hwindow.2]
  have htm : t * t % d = a := by
    calc
      t * t % d = (t * t - k * d) % d := by simp [Int.sub_emod, Int.mul_emod]
      _ = a := Int.emod_eq_of_lt ha0 had
  have hnmod : (z * z - d * x * x) % d = a := hmod.trans htm
  have hbetween := abs_lt.mp hnorm
  by_cases hn : 0 ≤ z * z - d * x * x
  · left
    have hself := Int.emod_eq_of_lt hn hbetween.2
    omega
  · right
    have hlo : 0 ≤ z * z - d * x * x + d := by omega
    have hhi : z * z - d * x * x + d < d := by omega
    have hself := Int.emod_eq_of_lt hlo hhi
    have hadd : (z * z - d * x * x + d) % d = (z * z - d * x * x) % d := by simp
    nlinarith

private theorem no_euclidean_of_window_two (d t : ℤ)
    (hd : 0 < d) (hmod : d % 4 = 2) (ht : t % 2 = 1)
    (hwindow : 2 * d < t * t ∧ t * t < 3 * d) :
    ¬ IsNormEuclidean d := by
  intro he
  obtain ⟨x, z, hnorm, hrem⟩ := euclidean_remainder_mod d t hd he
  have hcases := remainder_two_values d t x z 2 hd (by simpa using hwindow) hnorm hrem
  have hobs := (obstruction_mod_eight d t x z (Or.inl hmod) ht).1 hmod
  rcases hcases with h | h
  · exact hobs.1 h
  · exact hobs.2 (by convert h using 1 <;> ring)

private theorem no_euclidean_of_window_five (d t : ℤ)
    (hd : 0 < d) (hmod : d % 4 = 3) (ht : t % 2 = 1)
    (hwindow : 5 * d < t * t ∧ t * t < 6 * d) :
    ¬ IsNormEuclidean d := by
  intro he
  obtain ⟨x, z, hnorm, hrem⟩ := euclidean_remainder_mod d t hd he
  have hcases := remainder_two_values d t x z 5 hd (by simpa using hwindow) hnorm hrem
  have hobs := (obstruction_mod_eight d t x z (Or.inr hmod) ht).2 hmod
  rcases hcases with h | h
  · exact hobs.1 h
  · exact hobs.2 (by convert h using 1 <;> ring)

private theorem no_euclidean_large (d : ℤ) (hd : 1000 ≤ d)
    (hmod : d % 4 = 2 ∨ d % 4 = 3) : ¬ IsNormEuclidean d := by
  have hdpos : 0 < d := by omega
  have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hdnat : 1000 ≤ d.toNat := by omega
  rcases hmod with h2 | h3
  · obtain ⟨t, ht, htlo, hthi⟩ := exists_odd_square_window 2 d.toNat (by omega) hdnat
    have htodd : (t : ℤ) % 2 = 1 := by exact_mod_cast ht
    have hw : 2 * d < (t : ℤ) * t ∧ (t : ℤ) * t < 3 * d := by
      constructor
      · rw [← hdcast]
        exact_mod_cast htlo
      · rw [← hdcast]
        exact_mod_cast hthi
    exact no_euclidean_of_window_two d t hdpos h2 htodd hw
  · obtain ⟨t, ht, htlo, hthi⟩ := exists_odd_square_window 5 d.toNat (by omega) hdnat
    have htodd : (t : ℤ) % 2 = 1 := by exact_mod_cast ht
    have hw : 5 * d < (t : ℤ) * t ∧ (t : ℤ) * t < 6 * d := by
      constructor
      · rw [← hdcast]
        exact_mod_cast htlo
      · rw [← hdcast]
        exact_mod_cast hthi
    exact no_euclidean_of_window_five d t hdpos h3 htodd hw

private theorem lower_bound_of_negative (d : ℤ) (hd : d ≤ -4)
    (he : IsNormEuclidean d) : False := by
  obtain ⟨q, r, hr, hsmall⟩ := he Zsqrtd.sqrtd (2 : ℤ√d) (by
    intro h
    have := congrArg Zsqrtd.re h
    norm_num at this)
  have him : r.im = 1 - 2 * q.im := by
    have hi := congrArg Zsqrtd.im hr
    norm_num [Zsqrtd.im_add, Zsqrtd.im_mul] at hi
    omega
  have him_ne : r.im ≠ 0 := by omega
  have him_sq : 1 ≤ r.im * r.im := by
    have hp : 0 < r.im * r.im := mul_self_pos.mpr him_ne
    omega
  have hre_sq : 0 ≤ r.re * r.re := mul_self_nonneg _
  have hnorm : 4 ≤ Zsqrtd.norm r := by
    rw [Zsqrtd.norm_def]
    nlinarith
  have hr_ne : r ≠ 0 := by
    intro hz
    simp [hz] at him_ne
  rcases hsmall with hz | hlt
  · exact hr_ne hz
  · have hb_norm : (Zsqrtd.norm (2 : ℤ√d)).natAbs = 4 := by norm_num [Zsqrtd.norm]
    rw [hb_norm] at hlt
    have hnonneg : 0 ≤ Zsqrtd.norm r := by omega
    have hcast : ((Zsqrtd.norm r).natAbs : ℤ) = Zsqrtd.norm r := by
      simp [abs_of_nonneg hnonneg]
    omega

/-- Only finitely many rings `ℤ[√d]` with `d ≡ 2, 3 (mod 4)` are norm Euclidean. -/
theorem algNTex_2_5_8 :
    Set.Finite {d : ℤ | (d ≡ 2 [ZMOD 4] ∨ d ≡ 3 [ZMOD 4]) ∧ IsNormEuclidean d} := by
  apply Set.Finite.subset (Set.finite_Icc (-3 : ℤ) 999)
  intro d hd
  simp only [Set.mem_setOf_eq, Set.mem_Icc] at hd ⊢
  have hmod : d % 4 = 2 ∨ d % 4 = 3 := by
    rcases hd.1 with h | h
    · left
      exact h
    · right
      exact h
  constructor
  · by_contra hlow
    exact lower_bound_of_negative d (by omega) hd.2
  · by_contra hhigh
    exact no_euclidean_large d (by omega) hmod hd.2

end AlgNTex_2_5_8
