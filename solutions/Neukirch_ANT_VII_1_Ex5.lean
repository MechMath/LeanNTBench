/- @problem
id:          NT-0368
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 1.Ex5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_1_Ex5.lean
status:      proved
targets:     exercise_1_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/377

Proof assembled in LeanNTBench, October 2026. The theta transformation and
Jacobi multiplier descent lemmas were developed across the NT-0368 proof agents.
-/
import Mathlib

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

noncomputable def legendreFactorU (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

private theorem odd_of_coprime_of_four_dvd
    (c d : ℤ) (hcd : IsCoprime c d) (hc : 4 ∣ c) : Odd d := by
  rw [← Int.not_even_iff_odd]
  intro hd
  have h2c : (2 : ℤ) ∣ c := dvd_trans (by norm_num) hc
  have hunit : IsUnit (2 : ℤ) := hcd.isUnit_of_dvd' h2c (by simpa only [even_iff_two_dvd] using hd)
  have hn : ¬ IsUnit (2 : ℤ) := by
    rw [Int.isUnit_iff]
    norm_num
  exact hn hunit

private theorem upper_eps (c d k : ℤ) (hc : 4 ∣ c) :
    (if (d + k*c) % 4 = 1 then (1 : ℂ) else Complex.I⁻¹) =
      (if d % 4 = 1 then 1 else Complex.I⁻¹) := by
  have hm : (d + k*c) % 4 = d % 4 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨q, rfl⟩ := hc
    exact ⟨k*q, by ring⟩
  rw [hm]

private theorem natAbs_mod_eq_of_same_sign (c d k : ℤ)
    (hs : (0 ≤ d ∧ 0 ≤ d+k*c) ∨ (d < 0 ∧ d+k*c < 0)) :
    (d+k*c).natAbs % c.natAbs = d.natAbs % c.natAbs := by
  rw [← Nat.ModEq, Nat.modEq_iff_dvd]
  rcases hs with hs | hs
  · rw [Int.natCast_natAbs, Int.natAbs_of_nonneg hs.1, Int.natAbs_of_nonneg hs.2]
    convert dvd_mul_of_dvd_right (Int.natAbs_dvd_self (a := c)) (-k) using 1 <;>
      norm_cast <;> ring
  · rw [Int.natCast_natAbs]
    have hd : (d.natAbs : ℤ) = -d := by omega
    have hd' : ((d+k*c).natAbs : ℤ) = -(d+k*c) := by omega
    rw [hd, hd']
    convert dvd_mul_of_dvd_right (Int.natAbs_dvd_self (a := c)) k using 1 <;>
      norm_cast <;> ring

private theorem jacobi_upper_same_sign (c d k : ℤ)
    (hc : 4 ∣ c) (hodd : Odd d) (hodd' : Odd (d+k*c))
    (hs : (0 ≤ d ∧ 0 ≤ d+k*c) ∨ (d < 0 ∧ d+k*c < 0)) :
    jacobiSym c (d+k*c).natAbs = jacobiSym c d.natAbs := by
  have hcmod : c % 4 = 0 := Int.emod_eq_zero_of_dvd hc
  have hoN : Odd d.natAbs := by
    rw [Nat.odd_iff, Int.natAbs_emod_two, Int.odd_iff.mp hodd]
    norm_num
  have hoN' : Odd (d+k*c).natAbs := by
    rw [Nat.odd_iff, Int.natAbs_emod_two, Int.odd_iff.mp hodd']
    norm_num
  obtain ⟨q, hq⟩ := hc
  have hcq : c / 4 = q := by omega
  have habs : 4 * (c / 4).natAbs = c.natAbs := by
    rw [hcq, hq]
    simp [Int.natAbs_mul]
  have hmod := natAbs_mod_eq_of_same_sign c d k hs
  calc
    jacobiSym c (d+k*c).natAbs = jacobiSym (c/4) (d+k*c).natAbs :=
      (jacobiSym.div_four_left hcmod (Nat.odd_iff.mp hoN')).symm
    _ = jacobiSym (c/4) ((d+k*c).natAbs % (4*(c/4).natAbs)) :=
      jacobiSym.mod_right (c/4) hoN'
    _ = jacobiSym (c/4) (d.natAbs % (4*(c/4).natAbs)) := by
      rw [habs, hmod]
    _ = jacobiSym (c/4) d.natAbs := (jacobiSym.mod_right (c/4) hoN).symm
    _ = jacobiSym c d.natAbs := jacobiSym.div_four_left hcmod (Nat.odd_iff.mp hoN)


#print axioms jacobi_upper_same_sign

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

/-- On every upper shear that does not cross zero, the complete discrete theta
multiplier is unchanged.  The proof includes both negative and nonnegative
halves; in particular the sign convention for negative `c,d` is preserved. -/
private theorem legendreFactorU_upper_same_sign
    (c d k : ℤ) (hcd : IsCoprime c d) (hc : 4 ∣ c)
    (hs : (0 ≤ d ∧ 0 ≤ d + k*c) ∨ (d < 0 ∧ d + k*c < 0)) :
    legendreFactorU c (d + k*c) = legendreFactorU c d := by
  have hodd : Odd d := odd_of_coprime_of_four_dvd c d hcd hc
  have hcop' : IsCoprime c (d + k*c) := hcd.add_mul_right_right k
  have hodd' : Odd (d + k*c) := odd_of_coprime_of_four_dvd c (d+k*c) hcop' hc
  unfold legendreFactorU
  rw [jacobi_upper_same_sign c d k hc hodd hodd' hs, upper_eps c d k hc]
  rcases hs with hs | hs
  · have hd : ¬ d < 0 := not_lt.mpr hs.1
    have hd' : ¬ d + k*c < 0 := not_lt.mpr hs.2
    simp only [hd, hd', and_false, ↓reduceIte]
  · simp only [hs.1, hs.2, and_self]

#print axioms legendreFactorU_upper_same_sign

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

end Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

namespace Neukirch.Chapter7.Section1

private theorem odd_natAbs_of_odd (d : ℤ) (hd : Odd d) : Odd d.natAbs := by
  rw [Nat.odd_iff, Int.natAbs_emod_two, Int.odd_iff.mp hd]
  norm_num

private theorem chi4_neg_residue {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (h4 : (4 : ℤ) ∣ (r : ℤ) + n) : ZMod.χ₄ r = -ZMod.χ₄ n := by
  have hnmod : n % 4 = 1 ∨ n % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn)
  have hrmod : r % 4 = 1 ∨ r % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hr)
  rcases hnmod with hn1 | hn3 <;> rcases hrmod with hr1 | hr3
  · exfalso
    rw [Int.dvd_iff_emod_eq_zero] at h4
    omega
  · rw [ZMod.χ₄_nat_one_mod_four hn1, ZMod.χ₄_nat_three_mod_four hr3]
  · rw [ZMod.χ₄_nat_three_mod_four hn3, ZMod.χ₄_nat_one_mod_four hr1]
    norm_num
  · exfalso
    rw [Int.dvd_iff_emod_eq_zero] at h4
    omega

private theorem jacobi_reflect_pos (a n r : ℕ) (ha : 0 < a)
    (hn : Odd n) (hr : Odd r)
    (hdiv : (4 * (a : ℤ)) ∣ (r : ℤ) + n) :
    jacobiSym (a : ℤ) r = jacobiSym (a : ℤ) n := by
  induction a using Nat.strong_induction_on generalizing n r with
  | h a ih =>
    by_cases haodd : Odd a
    · have hn2 := Nat.odd_iff.mp hn
      have hr2 := Nat.odd_iff.mp hr
      have hmoda : (r : ℤ) % a = (-n : ℤ) % a := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        have ha_dvd : (a : ℤ) ∣ (r : ℤ) + n := dvd_trans (by exact ⟨4, by ring⟩) hdiv
        convert ha_dvd using 1 <;> ring
      have hjmod : jacobiSym (r : ℤ) a = jacobiSym (-n : ℤ) a := by
        apply jacobiSym.mod_left'
        exact hmoda
      have hneg := jacobiSym.neg (n : ℤ) haodd
      have h4 : (4 : ℤ) ∣ (r : ℤ) + n := dvd_trans (dvd_mul_right 4 (a : ℤ)) hdiv
      have hchi := chi4_neg_residue hn hr h4
      have ha2 := Nat.odd_iff.mp haodd
      have hcoef :
          (if a % 4 = 3 ∧ r % 4 = 3 then
              -(ZMod.χ₄ a * jacobiSym (n : ℤ) a)
            else ZMod.χ₄ a * jacobiSym (n : ℤ) a) =
          (if a % 4 = 3 ∧ n % 4 = 3 then
              -jacobiSym (n : ℤ) a
            else jacobiSym (n : ℤ) a) := by
        rcases Nat.odd_mod_four_iff.mp ha2 with ha1 | ha3
        · rw [ZMod.χ₄_nat_one_mod_four ha1]
          simp [ha1]
        · rw [ZMod.χ₄_nat_three_mod_four ha3]
          rcases Nat.odd_mod_four_iff.mp hn2 with hn1 | hn3
          · have hr3 : r % 4 = 3 := by
              rcases Nat.odd_mod_four_iff.mp hr2 with hr1 | hr3
              · exfalso; omega
              · exact hr3
            simp [ha3, hn1, hr3]
          · have hr1 : r % 4 = 1 := by
              rcases Nat.odd_mod_four_iff.mp hr2 with hr1 | hr3
              · exact hr1
              · exfalso; omega
            simp [ha3, hn3, hr1]
      calc
        jacobiSym (a : ℤ) r =
            (if a % 4 = 3 ∧ r % 4 = 3 then
              -jacobiSym (r : ℤ) a else jacobiSym (r : ℤ) a) := by
                rw [jacobiSym.quadratic_reciprocity_if ha2 hr2]
        _ = (if a % 4 = 3 ∧ r % 4 = 3 then
              -(ZMod.χ₄ a * jacobiSym (n : ℤ) a)
            else ZMod.χ₄ a * jacobiSym (n : ℤ) a) := by rw [hjmod, hneg]
        _ = (if a % 4 = 3 ∧ n % 4 = 3 then
              -jacobiSym (n : ℤ) a else jacobiSym (n : ℤ) a) := hcoef
        _ = jacobiSym (a : ℤ) n := jacobiSym.quadratic_reciprocity_if ha2 hn2

    · have haeven : Even a := Nat.not_odd_iff_even.mp haodd
      obtain ⟨b, rfl⟩ := haeven
      have hbpos : 0 < b := by omega
      have hba : b < b + b := by omega
      have hdiv' : (4 * (b : ℤ)) ∣ (r : ℤ) + n := by
        apply dvd_trans ?_ hdiv
        exact ⟨2, by push_cast; ring⟩
      have hrefl := ih b hba n r hbpos hn hr hdiv'
      have hn2 := Nat.odd_iff.mp hn
      have hr2 := Nat.odd_iff.mp hr
      have h8 : (8 : ℤ) ∣ (r : ℤ) + n := by
        apply dvd_trans ?_ hdiv
        exact ⟨(b : ℤ), by push_cast; ring⟩
      have hs : (r % 8 = 3 ∨ r % 8 = 5) ↔ (n % 8 = 3 ∨ n % 8 = 5) := by
        have hnmod := Nat.mod_lt n (by omega : 0 < 8)
        have hrmod := Nat.mod_lt r (by omega : 0 < 8)
        have hsumI : ((r : ℤ) % 8 + (n : ℤ) % 8) % 8 = 0 := by
          rw [← Int.add_emod]
          exact Int.emod_eq_zero_of_dvd h8
        have hsum : (r % 8 + n % 8) % 8 = 0 := by exact_mod_cast hsumI
        omega
      rw [show b + b = 2 * b by omega]
      change jacobiSym ((2 * b : ℕ) : ℤ) r = jacobiSym ((2 * b : ℕ) : ℤ) n
      rw [← jacobiSym.even_odd (a := ((2 * b : ℕ) : ℤ)) (b := r) (by push_cast; omega) hr2]
      rw [← jacobiSym.even_odd (a := ((2 * b : ℕ) : ℤ)) (b := n) (by push_cast; omega) hn2]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat, Int.mul_ediv_cancel_left]
      rw [if_congr hs rfl rfl, hrefl]

#print axioms jacobi_reflect_pos


private theorem jacobi_upper_crossing (c d k : ℤ)
    (hc : 4 ∣ c) (hodd : Odd d) (hodd' : Odd (d + k*c))
    (hs : (d < 0 ∧ 0 ≤ d+k*c) ∨ (0 ≤ d ∧ d+k*c < 0)) :
    jacobiSym c (d+k*c).natAbs =
      (if c < 0 then -jacobiSym c d.natAbs else jacobiSym c d.natAbs) := by
  have hc0 : c ≠ 0 := by
    intro hc0
    subst c
    simp only [mul_zero, add_zero] at hs
    omega
  have hcabs4 : 4 ∣ c.natAbs := by
    obtain ⟨q, hq⟩ := hc
    refine ⟨q.natAbs, ?_⟩
    rw [hq, Int.natAbs_mul]
    norm_num
  obtain ⟨a, haeq⟩ := hcabs4
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at haeq
    exact hc0 (Int.natAbs_eq_zero.mp haeq)
  have hn := odd_natAbs_of_odd d hodd
  have hr := odd_natAbs_of_odd (d+k*c) hodd'
  have habsSum : ((d+k*c).natAbs : ℤ) + d.natAbs =
      (if (d < 0) then k*c else -(k*c)) := by
    rcases hs with hs | hs
    · rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hs.2,
        abs_of_neg hs.1, if_pos hs.1]
      ring
    · rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_neg hs.2,
        abs_of_nonneg hs.1, if_neg (not_lt.mpr hs.1)]
      ring
  have habsdvd : (c.natAbs : ℤ) ∣ ((d+k*c).natAbs : ℤ) + d.natAbs := by
    rw [habsSum]
    by_cases hd : d < 0
    · rw [if_pos hd]
      exact dvd_mul_of_dvd_right (Int.natAbs_dvd_self (a := c)) k
    · rw [if_neg hd]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natAbs_dvd_self (a := c)) k)
  have hdiva : (4 * (a : ℤ)) ∣ ((d+k*c).natAbs : ℤ) + d.natAbs := by
    have heq : (c.natAbs : ℤ) = 4 * (a : ℤ) := by exact_mod_cast haeq
    rwa [← heq]
  have href := jacobi_reflect_pos a d.natAbs (d+k*c).natAbs ha_pos hn hr hdiva
  have hcabsmod : (c.natAbs : ℤ) % 4 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    exact ⟨(a : ℤ), by exact_mod_cast haeq⟩
  have hdiv_eq : (c.natAbs : ℤ) / 4 = a := by
    have heq : (c.natAbs : ℤ) = 4 * (a : ℤ) := by exact_mod_cast haeq
    rw [heq]
    omega
  have hposfactor : jacobiSym (c.natAbs : ℤ) (d+k*c).natAbs =
      jacobiSym (c.natAbs : ℤ) d.natAbs := by
    rw [← jacobiSym.div_four_left hcabsmod (Nat.odd_iff.mp hr),
      ← jacobiSym.div_four_left hcabsmod (Nat.odd_iff.mp hn), hdiv_eq]
    exact href
  by_cases hcneg : c < 0
  · rw [if_pos hcneg]
    have hcform : c = -(c.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_neg hcneg]
      ring
    rw [hcform] at hposfactor habsdvd hdiva href hr hodd' hs ⊢
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hposfactor
    have hleft := jacobiSym.neg (c.natAbs : ℤ) hr
    have hright := jacobiSym.neg (c.natAbs : ℤ) hn
    rw [hleft, hright, hposfactor]
    have h4 : (4 : ℤ) ∣ ((d+k*(-(c.natAbs : ℤ))).natAbs : ℤ) + d.natAbs := by
      apply dvd_trans (b := (c.natAbs : ℤ))
      · exact ⟨(a : ℤ), by exact_mod_cast haeq⟩
      · simpa using habsdvd
    have hchi := chi4_neg_residue hn hr h4
    rw [hchi]
    ring
  · rw [if_neg hcneg]
    have hcpos : 0 ≤ c := not_lt.mp hcneg
    have hcform : c = (c.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hcpos]
    rw [hcform] at hposfactor ⊢
    exact hposfactor

#print axioms jacobi_upper_crossing


noncomputable def reflectionLegendreFactor (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

private theorem epsilon_upper_shear (c d k : ℤ) (hc : 4 ∣ c) :
    (if (d + k*c) % 4 = 1 then (1 : ℂ) else Complex.I⁻¹) =
      (if d % 4 = 1 then 1 else Complex.I⁻¹) := by
  have hm : (d + k*c) % 4 = d % 4 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨q, rfl⟩ := hc
    exact ⟨k*q, by ring⟩
  rw [hm]

private theorem legendreFactor_upper_crossing
    (c d k : ℤ) (hc : 4 ∣ c) (hodd : Odd d) (hodd' : Odd (d+k*c))
    (hs : (d < 0 ∧ 0 ≤ d+k*c) ∨ (0 ≤ d ∧ d+k*c < 0)) :
    reflectionLegendreFactor c (d+k*c) = reflectionLegendreFactor c d := by
  unfold reflectionLegendreFactor
  rw [jacobi_upper_crossing c d k hc hodd hodd' hs,
    epsilon_upper_shear c d k hc]
  by_cases hcneg : c < 0
  · rw [if_pos hcneg]
    rcases hs with hs | hs
    · simp only [hcneg, hs.1, and_self, hs.2, not_lt.mpr, and_false,
        ↓reduceIte]
      push_cast
      ring
    · simp only [hcneg, hs.1, not_lt.mpr, and_false, hs.2, and_self,
        ↓reduceIte]
      push_cast
      ring
  · rw [if_neg hcneg]
    simp only [hcneg, false_and, ↓reduceIte]

#print axioms legendreFactor_upper_crossing

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

private theorem legendreFactorU_upper
    (c d k : ℤ) (hcd : IsCoprime c d) (hc : 4 ∣ c) :
    legendreFactorU c (d + k*c) = legendreFactorU c d := by
  have hodd : Odd d := odd_of_coprime_of_four_dvd c d hcd hc
  have hcop' : IsCoprime c (d + k*c) := hcd.add_mul_right_right k
  have hodd' : Odd (d + k*c) := odd_of_coprime_of_four_dvd c (d+k*c) hcop' hc
  by_cases hs : (0 ≤ d ∧ 0 ≤ d + k*c) ∨ (d < 0 ∧ d+k*c < 0)
  · exact legendreFactorU_upper_same_sign c d k hcd hc hs
  · have hcross : (d < 0 ∧ 0 ≤ d+k*c) ∨ (0 ≤ d ∧ d+k*c < 0) := by
      omega
    change reflectionLegendreFactor c (d+k*c) = reflectionLegendreFactor c d
    exact legendreFactor_upper_crossing c d k hc hodd hodd' hcross

#print axioms legendreFactorU_upper

end Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

namespace Neukirch.Chapter7.Section1

noncomputable def legendreFactor (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

private theorem jacobiSym_lower_shear (c d k : ℤ) :
    jacobiSym (c + 2 * k * d) d.natAbs = jacobiSym c d.natAbs := by
  apply jacobiSym.mod_left'
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdvd : (d.natAbs : ℤ) ∣
      (c + 2 * k * d) - c := by
    rw [Int.natAbs_dvd]
    exact ⟨2 * k, by ring⟩
  exact Int.emod_eq_zero_of_dvd hdvd

private theorem legendreFactor_lower_shear_of_sign
    (c d k : ℤ)
    (hsign : (c + 2 * k * d < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0)) :
    legendreFactor (c + 2 * k * d) d = legendreFactor c d := by
  unfold legendreFactor
  rw [if_congr hsign rfl rfl, jacobiSym_lower_shear]

private theorem legendreFactor_lower_shear_sign_change
    (c d k : ℤ) (hd : d < 0)
    (hsign : ¬ ((c + 2 * k * d < 0) ↔ (c < 0))) :
    legendreFactor (c + 2 * k * d) d = -legendreFactor c d := by
  unfold legendreFactor
  rw [jacobiSym_lower_shear]
  push Not at hsign
  rcases hsign with hsign | hsign
  · have hc : ¬ c < 0 := not_lt.mpr hsign.2
    simp only [hsign.1, hd, and_self, hc, false_and, ↓reduceIte]
    ring
  · have hc' : ¬ c + 2 * k * d < 0 := not_lt.mpr hsign.1
    simp only [hc', false_and, ↓reduceIte, hsign.2, hd, and_self]
    ring

#print axioms legendreFactor_lower_shear_sign_change

end Neukirch.Chapter7.Section1

open Complex

private theorem sqrt_mul_eq_or_neg (x y : ℂ) :
    Complex.sqrt x * Complex.sqrt y = Complex.sqrt (x * y) ∨
      Complex.sqrt x * Complex.sqrt y = -Complex.sqrt (x * y) := by
  have hsx : (Complex.sqrt x) ^ 2 = x := by
    change (x ^ ((2 : ℕ) : ℂ)⁻¹) ^ (2 : ℕ) = x
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hsy : (Complex.sqrt y) ^ 2 = y := by
    change (y ^ ((2 : ℕ) : ℂ)⁻¹) ^ (2 : ℕ) = y
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hsxy : (Complex.sqrt (x * y)) ^ 2 = x * y := by
    change ((x * y) ^ ((2 : ℕ) : ℂ)⁻¹) ^ (2 : ℕ) = x * y
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hsq : (Complex.sqrt x * Complex.sqrt y) ^ 2 =
      (Complex.sqrt (x * y)) ^ 2 := by
    rw [mul_pow, hsx, hsy, hsxy]
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp hsq

#print axioms sqrt_mul_eq_or_neg

private theorem sqrt_mul_eq_of_arg {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.sqrt x * Complex.sqrt y = Complex.sqrt (x * y) := by
  rw [Complex.sqrt, Complex.sqrt, Complex.sqrt]
  rw [Complex.cpow_def_of_ne_zero hx, Complex.cpow_def_of_ne_zero hy,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hx hy),
    Complex.log_mul hx hy harg, ← Complex.exp_add]
  congr 1
  ring

private theorem sqrt_mul_eq_neg_of_arg_gt {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : Real.pi < x.arg + y.arg) :
    Complex.sqrt x * Complex.sqrt y = -Complex.sqrt (x * y) := by
  rw [Complex.sqrt, Complex.sqrt, Complex.sqrt]
  rw [Complex.cpow_def_of_ne_zero hx, Complex.cpow_def_of_ne_zero hy,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hx hy)]
  have hsum_le : x.arg + y.arg ≤ 2 * Real.pi := by
    linarith [Complex.arg_le_pi x, Complex.arg_le_pi y]
  have hsum_gt : x.arg + y.arg - 2 * Real.pi > -Real.pi := by linarith
  have hsum_le' : x.arg + y.arg - 2 * Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hprodarg : (x * y).arg = x.arg + y.arg - 2 * Real.pi := by
    have hangle : ((x * y).arg : Real.Angle) =
        ((x.arg + y.arg - 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle hx hy]
      push_cast
      simp
    calc
      (x * y).arg = Real.Angle.toReal ((x * y).arg : Real.Angle) :=
        (Complex.arg_coe_angle_toReal_eq_arg (x * y)).symm
      _ = Real.Angle.toReal ((x.arg + y.arg - 2 * Real.pi : ℝ) : Real.Angle) :=
        congrArg Real.Angle.toReal hangle
      _ = x.arg + y.arg - 2 * Real.pi :=
        (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).2 ⟨hsum_gt, hsum_le'⟩
  rw [Complex.log, Complex.log, Complex.log, hprodarg]
  rw [← Complex.exp_add]
  rw [show -Complex.exp
      ((↑(Real.log ‖x * y‖) + ↑(x.arg + y.arg - 2 * Real.pi) * Complex.I) * (2 : ℂ)⁻¹) =
      Complex.exp (Complex.I * Real.pi +
        ((↑(Real.log ‖x * y‖) + ↑(x.arg + y.arg - 2 * Real.pi) * Complex.I) *
          (2 : ℂ)⁻¹)) by
    rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, one_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  have hlog : Real.log ‖x * y‖ = Real.log ‖x‖ + Real.log ‖y‖ := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  rw [hlog]
  push_cast
  norm_num
  ring

#print axioms sqrt_mul_eq_neg_of_arg_gt

private theorem sqrt_mul_eq_neg_of_arg_lt {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : x.arg + y.arg ≤ -Real.pi) :
    Complex.sqrt x * Complex.sqrt y = -Complex.sqrt (x * y) := by
  rw [Complex.sqrt, Complex.sqrt, Complex.sqrt]
  rw [Complex.cpow_def_of_ne_zero hx, Complex.cpow_def_of_ne_zero hy,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hx hy)]
  have hsum_gt : -2 * Real.pi < x.arg + y.arg := by
    linarith [Complex.neg_pi_lt_arg x, Complex.neg_pi_lt_arg y]
  have hsum_gt' : -Real.pi < x.arg + y.arg + 2 * Real.pi := by linarith
  have hsum_le' : x.arg + y.arg + 2 * Real.pi ≤ Real.pi := by linarith
  have hprodarg : (x * y).arg = x.arg + y.arg + 2 * Real.pi := by
    have hangle : ((x * y).arg : Real.Angle) =
        ((x.arg + y.arg + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle hx hy]
      push_cast
      simp
    calc
      (x * y).arg = Real.Angle.toReal ((x * y).arg : Real.Angle) :=
        (Complex.arg_coe_angle_toReal_eq_arg (x * y)).symm
      _ = Real.Angle.toReal ((x.arg + y.arg + 2 * Real.pi : ℝ) : Real.Angle) :=
        congrArg Real.Angle.toReal hangle
      _ = x.arg + y.arg + 2 * Real.pi :=
        (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).2 ⟨hsum_gt', hsum_le'⟩
  rw [Complex.log, Complex.log, Complex.log, hprodarg]
  rw [← Complex.exp_add]
  rw [show -Complex.exp
      ((↑(Real.log ‖x * y‖) + ↑(x.arg + y.arg + 2 * Real.pi) * Complex.I) * (2 : ℂ)⁻¹) =
      Complex.exp (-Complex.I * Real.pi +
        ((↑(Real.log ‖x * y‖) + ↑(x.arg + y.arg + 2 * Real.pi) * Complex.I) *
          (2 : ℂ)⁻¹)) by
    rw [Complex.exp_add, show Complex.exp (-Complex.I * Real.pi) = -1 by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num]
    ring]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, one_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  have hlog : Real.log ‖x * y‖ = Real.log ‖x‖ + Real.log ‖y‖ := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  rw [hlog]
  push_cast
  norm_num
  ring

#print axioms sqrt_mul_eq_neg_of_arg_lt

open Complex

private theorem lower_denom_ne_zero (k : ℤ) (z : UpperHalfPlane) :
    2 * (k : ℂ) * (z : ℂ) + 1 ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num
  · intro h
    have him := congrArg Complex.im h
    norm_num [Complex.mul_im] at him
    rcases him with hk' | hz'
    · exact hk hk'
    · exact (ne_of_gt z.im_pos) hz'

private theorem lower_denom_im (k : ℤ) (z : UpperHalfPlane) :
    (2 * (k : ℂ) * (z : ℂ) + 1).im = 2 * (k : ℝ) * z.im := by
  norm_num [Complex.mul_im]

private theorem lower_denom_im_sign (k : ℤ) (z : UpperHalfPlane) :
    0 < (2 * (k : ℂ) * (z : ℂ) + 1).im ↔ 0 < k := by
  rw [lower_denom_im]
  constructor
  · intro h
    have hkR : (0 : ℝ) < k := by nlinarith [z.im_pos]
    exact_mod_cast hkR
  · intro hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    positivity

private theorem mobius_lower_factor_im (c d k : ℤ) (z : UpperHalfPlane) :
    (((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d).im) =
      (c : ℝ) * z.im / Complex.normSq (2 * (k : ℂ) * (z : ℂ) + 1) := by
  let w : ℂ := 2 * (k : ℂ) * (z : ℂ) + 1
  have hw := lower_denom_ne_zero k z
  have hre : w.re = 2 * (k : ℝ) * z.re + 1 := by
    dsimp [w]
    norm_num [Complex.mul_re]
  have him : w.im = 2 * (k : ℝ) * z.im := by
    dsimp [w]
    exact lower_denom_im k z
  rw [Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im]
  norm_num
  field_simp [Complex.normSq, hw]
  norm_num [Complex.mul_re, Complex.mul_im]

private theorem mobius_lower_factor_im_sign (c d k : ℤ) (z : UpperHalfPlane) :
    0 ≤ (((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d).im) ↔ 0 ≤ c := by
  rw [mobius_lower_factor_im]
  have hp : 0 < z.im / Complex.normSq (2 * (k : ℂ) * (z : ℂ) + 1) :=
    div_pos z.im_pos (Complex.normSq_pos.mpr (lower_denom_ne_zero k z))
  rw [mul_div_assoc, mul_nonneg_iff_of_pos_right hp]
  exact_mod_cast Iff.rfl

private theorem lower_product_im (c d k : ℤ) (z : UpperHalfPlane) :
    (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d).im =
      ((c + 2 * k * d : ℤ) : ℝ) * z.im := by
  norm_num [Complex.mul_im]

private theorem lower_product_im_sign (c d k : ℤ) (z : UpperHalfPlane) :
    (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d).im < 0 ↔ c + 2 * k * d < 0 := by
  rw [lower_product_im]
  constructor
  · intro h
    have : (((c + 2 * k * d : ℤ) : ℝ)) < 0 := by nlinarith [z.im_pos]
    exact_mod_cast this
  · intro h
    have : (((c + 2 * k * d : ℤ) : ℝ)) < 0 := by exact_mod_cast h
    exact mul_neg_of_neg_of_pos this z.im_pos

#print axioms mobius_lower_factor_im_sign

private theorem arg_sum_not_principal_of_product_im_neg
    {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) (hxy : (x * y).im < 0) :
    Real.pi < x.arg + y.arg := by
  have hax : 0 ≤ x.arg := Complex.arg_nonneg_iff.2 hx
  have hay : 0 ≤ y.arg := Complex.arg_nonneg_iff.2 hy
  have hnmem : x.arg + y.arg ∉ Set.Ioc (-Real.pi) Real.pi := by
    intro hm
    have ha := Complex.arg_mul hx0 hy0 hm
    have hp : 0 ≤ (x * y).arg := by rw [ha]; positivity
    have him : 0 ≤ (x * y).im := Complex.arg_nonneg_iff.mp hp
    exact (not_le_of_gt hxy) him
  rw [Set.mem_Ioc, not_and_or] at hnmem
  rcases hnmem with hn | hp
  · linarith [Real.pi_pos]
  · exact lt_of_not_ge hp

private theorem arg_sum_not_principal_of_product_im_pos
    {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x.im < 0) (hy : y.im < 0) (hxy : 0 ≤ (x * y).im) :
    x.arg + y.arg ≤ -Real.pi := by
  have hax : x.arg < 0 := Complex.arg_neg_iff.2 hx
  have hay : y.arg < 0 := Complex.arg_neg_iff.2 hy
  have hnmem : x.arg + y.arg ∉ Set.Ioc (-Real.pi) Real.pi := by
    intro hm
    have ha := Complex.arg_mul hx0 hy0 hm
    have hp : (x * y).arg < 0 := by rw [ha]; linarith
    have him : (x * y).im < 0 := Complex.arg_neg_iff.mp hp
    exact (not_lt_of_ge hxy) him
  rw [Set.mem_Ioc, not_and_or] at hnmem
  rcases hnmem with hn | hp
  · exact le_of_not_gt hn
  · exfalso
    exact hp (by linarith [Real.pi_pos])

#print axioms arg_sum_not_principal_of_product_im_neg

private theorem lower_shear_denom_mul
    (c d k : ℤ) (z : UpperHalfPlane) :
    ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
        (2 * (k : ℂ) * (z : ℂ) + 1) =
      ((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d := by
  have hden := lower_denom_ne_zero k z
  calc
    ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
        (2 * (k : ℂ) * (z : ℂ) + 1) =
      (c : ℂ) * (z : ℂ) + d * (2 * (k : ℂ) * (z : ℂ) + 1) := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    _ = ((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d := by push_cast; ring

private theorem lower_shear_factor_ne_zero
    (c d k : ℤ) (hcd : IsCoprime c d) (z : UpperHalfPlane) :
    (c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [mobius_lower_factor_im] at him
  have hc : c = 0 := by
    have hp : 0 < z.im / Complex.normSq (2 * (k : ℂ) * (z : ℂ) + 1) :=
      div_pos z.im_pos (Complex.normSq_pos.mpr (lower_denom_ne_zero k z))
    have : (c : ℝ) = 0 := by
      have hnorm : 0 < Complex.normSq (2 * (k : ℂ) * (z : ℂ) + 1) :=
        Complex.normSq_pos.mpr (lower_denom_ne_zero k z)
      have hdiv : (c : ℝ) * z.im / Complex.normSq
          (2 * (k : ℂ) * (z : ℂ) + 1) = 0 := by simpa using him
      have hmul : (c : ℝ) * z.im = 0 :=
        (div_eq_zero_iff).mp hdiv |>.resolve_right (ne_of_gt hnorm)
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt z.im_pos)
    exact_mod_cast this
  subst c
  rw [isCoprime_zero_left, Int.isUnit_iff] at hcd
  rcases hcd with rfl | rfl <;> norm_num at h

private theorem lower_product_ne_zero
    (c d k : ℤ) (hcd : IsCoprime c d) (z : UpperHalfPlane) :
    ((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [lower_product_im] at him
  have hc' : c + 2 * k * d = 0 := by
    have : (((c + 2 * k * d : ℤ) : ℝ)) = 0 :=
      (mul_eq_zero.mp him).resolve_right (ne_of_gt z.im_pos)
    exact_mod_cast this
  have hd : d = 1 ∨ d = -1 := by
    have : IsCoprime (c + 2 * k * d) d := by
      exact hcd.add_mul_right_left (2 * k)
    rw [hc', isCoprime_zero_left, Int.isUnit_iff] at this
    exact this
  rcases hd with rfl | rfl
  · rw [hc'] at h
    norm_num at h
  · rw [hc'] at h
    norm_num at h

private theorem lower_shear_sqrt_crossing
    (c d k : ℤ) (hcd : IsCoprime c d) (z : UpperHalfPlane)
    (hd : d < 0)
    (hsign : ¬ ((c + 2 * k * d < 0) ↔ (c < 0))) :
    Complex.sqrt
        ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
      Complex.sqrt (2 * (k : ℂ) * (z : ℂ) + 1) =
      -Complex.sqrt (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d) := by
  let x : ℂ := (c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d
  let y : ℂ := 2 * (k : ℂ) * (z : ℂ) + 1
  have hx0 : x ≠ 0 := lower_shear_factor_ne_zero c d k hcd z
  have hy0 : y ≠ 0 := lower_denom_ne_zero k z
  have hxy : x * y = ((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d :=
    lower_shear_denom_mul c d k z
  push Not at hsign
  rcases hsign with hpos | hneg
  · have hk : 0 < k := by nlinarith
    have hx : 0 ≤ x.im := by
      rw [show x = (c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d by rfl,
        mobius_lower_factor_im_sign]
      omega
    have hy : 0 ≤ y.im := (lower_denom_im_sign k z).2 hk |>.le
    have hxyim : (x * y).im < 0 := by
      rw [hxy, lower_product_im_sign]
      exact hpos.1
    rw [← hxy]
    exact sqrt_mul_eq_neg_of_arg_gt hx0 hy0
      (arg_sum_not_principal_of_product_im_neg hx0 hy0 hx hy hxyim)
  · have hk : k < 0 := by nlinarith
    have hx : x.im < 0 := by
      have := (mobius_lower_factor_im_sign c d k z).not
      simp only [not_le] at this
      exact this.mpr hneg.2
    have hy : y.im < 0 := by
      rw [lower_denom_im]
      have hkR : (k : ℝ) < 0 := by exact_mod_cast hk
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hkR) z.im_pos
    have hxyim : 0 ≤ (x * y).im := by
      rw [hxy, lower_product_im]
      have hcR : (0 : ℝ) ≤ (c + 2 * k * d : ℤ) := by exact_mod_cast hneg.1
      positivity
    rw [← hxy]
    exact sqrt_mul_eq_neg_of_arg_lt hx0 hy0
      (arg_sum_not_principal_of_product_im_pos hx0 hy0 hx hy hxyim)



private theorem arg_sum_principal_unless_crossing
    {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hnpos : ¬ (0 ≤ x.im ∧ 0 ≤ y.im ∧ (x * y).im < 0))
    (hnneg : ¬ (x.im < 0 ∧ y.im < 0 ∧ 0 ≤ (x * y).im))
    (hyim0 : y.im ≠ 0) :
    x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  by_contra hmem
  have hcases :
      x.arg + y.arg ≤ -Real.pi ∨ Real.pi < x.arg + y.arg := by
    simpa only [Set.mem_Ioc, not_and_or, not_lt, not_le] using hmem
  rcases hcases with hsum | hsum
  · have hxarg : x.arg < 0 := by
      by_contra hx
      have hx' : 0 ≤ x.arg := le_of_not_gt hx
      linarith [Complex.neg_pi_lt_arg y]
    have hyarg : y.arg < 0 := by
      by_contra hy
      have hy' : 0 ≤ y.arg := le_of_not_gt hy
      linarith [Complex.neg_pi_lt_arg x]
    have hx : x.im < 0 := Complex.arg_neg_iff.mp hxarg
    have hy : y.im < 0 := Complex.arg_neg_iff.mp hyarg
    apply hnneg
    refine ⟨hx, hy, ?_⟩
    by_contra hp
    have hp' : (x * y).im < 0 := lt_of_not_ge hp
    have hargprod : (x * y).arg < 0 := Complex.arg_neg_iff.2 hp'
    have hangle : ((x * y).arg : Real.Angle) =
        ((x.arg + y.arg + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle hx0 hy0]
      push_cast
      simp
    have hsum_gt : -2 * Real.pi < x.arg + y.arg := by
      linarith [Complex.neg_pi_lt_arg x, Complex.neg_pi_lt_arg y]
    have hsum_gt' : -Real.pi < x.arg + y.arg + 2 * Real.pi := by linarith
    have hsum_le' : x.arg + y.arg + 2 * Real.pi ≤ Real.pi := by linarith
    have hprodarg : (x * y).arg = x.arg + y.arg + 2 * Real.pi := by
      calc
        (x * y).arg = Real.Angle.toReal ((x * y).arg : Real.Angle) :=
          (Complex.arg_coe_angle_toReal_eq_arg (x * y)).symm
        _ = Real.Angle.toReal ((x.arg + y.arg + 2 * Real.pi : ℝ) : Real.Angle) :=
          congrArg Real.Angle.toReal hangle
        _ = x.arg + y.arg + 2 * Real.pi :=
          (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).2 ⟨hsum_gt', hsum_le'⟩
    rw [hprodarg] at hargprod
    linarith
  · have hxarg : 0 ≤ x.arg := by
      by_contra hx
      linarith [Complex.arg_le_pi y]
    have hyarg : 0 ≤ y.arg := by
      by_contra hy
      linarith [Complex.arg_le_pi x]
    have hx : 0 ≤ x.im := Complex.arg_nonneg_iff.mp hxarg
    have hy : 0 ≤ y.im := Complex.arg_nonneg_iff.mp hyarg
    apply hnpos
    refine ⟨hx, hy, ?_⟩
    by_contra hp
    have hp' : 0 ≤ (x * y).im := le_of_not_gt hp
    have hargprod : 0 ≤ (x * y).arg := Complex.arg_nonneg_iff.2 hp'
    have hsum_le : x.arg + y.arg ≤ 2 * Real.pi := by
      linarith [Complex.arg_le_pi x, Complex.arg_le_pi y]
    have hsum_gt : x.arg + y.arg - 2 * Real.pi > -Real.pi := by linarith
    have hsum_le' : x.arg + y.arg - 2 * Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hangle : ((x * y).arg : Real.Angle) =
        ((x.arg + y.arg - 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle hx0 hy0]
      push_cast
      simp
    have hprodarg : (x * y).arg = x.arg + y.arg - 2 * Real.pi := by
      calc
        (x * y).arg = Real.Angle.toReal ((x * y).arg : Real.Angle) :=
          (Complex.arg_coe_angle_toReal_eq_arg (x * y)).symm
        _ = Real.Angle.toReal ((x.arg + y.arg - 2 * Real.pi : ℝ) : Real.Angle) :=
          congrArg Real.Angle.toReal hangle
        _ = x.arg + y.arg - 2 * Real.pi :=
          (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).2 ⟨hsum_gt, hsum_le'⟩
    rw [hprodarg] at hargprod
    have hyarglt : y.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hyim0)
    linarith [Complex.arg_le_pi x]


private theorem lower_shear_sqrt_nocrossing
    (c d k : ℤ) (hcd : IsCoprime c d) (z : UpperHalfPlane)
    (hsign : (c + 2 * k * d < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0)) :
    Complex.sqrt
        ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
      Complex.sqrt (2 * (k : ℂ) * (z : ℂ) + 1) =
      Complex.sqrt (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d) := by
  by_cases hk0 : k = 0
  · subst k
    norm_num
  let x : ℂ := (c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d
  let y : ℂ := 2 * (k : ℂ) * (z : ℂ) + 1
  have hx0 : x ≠ 0 := lower_shear_factor_ne_zero c d k hcd z
  have hy0 : y ≠ 0 := lower_denom_ne_zero k z
  have hxy : x * y = ((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d :=
    lower_shear_denom_mul c d k z
  rw [← hxy]
  apply sqrt_mul_eq_of_arg hx0 hy0
  apply arg_sum_principal_unless_crossing hx0 hy0
  · rintro ⟨hx, hy, hprod⟩
    have hc : 0 ≤ c := (mobius_lower_factor_im_sign c d k z).mp (by simpa [x] using hx)
    have hk : 0 ≤ k := by
      rw [show y = 2 * (k : ℂ) * (z : ℂ) + 1 by rfl, lower_denom_im] at hy
      have hkR : (0 : ℝ) ≤ k := by nlinarith [z.im_pos]
      exact_mod_cast hkR
    have hc' : c + 2 * k * d < 0 := by
      rw [hxy, lower_product_im_sign] at hprod
      exact hprod
    have hd : d < 0 := by nlinarith
    have := hsign.mpr ⟨by omega, hd⟩
    omega
  · rintro ⟨hx, hy, hprod⟩
    have hc : c < 0 := by
      have h := (mobius_lower_factor_im_sign c d k z).not
      simp only [not_le] at h
      exact h.mp (by simpa [x] using hx)
    have hk : k < 0 := by
      rw [show y = 2 * (k : ℂ) * (z : ℂ) + 1 by rfl, lower_denom_im] at hy
      have hkR : (k : ℝ) < 0 := by nlinarith [z.im_pos]
      exact_mod_cast hkR
    have hc' : 0 ≤ c + 2 * k * d := by
      rw [hxy, lower_product_im] at hprod
      have hcR : (0 : ℝ) ≤ (c + 2 * k * d : ℤ) := by
        nlinarith [z.im_pos]
      exact_mod_cast hcR
    have hd : d < 0 := by nlinarith
    have hfalse := hsign.mpr ⟨hc, hd⟩
    omega
  · rw [show y = 2 * (k : ℂ) * (z : ℂ) + 1 by rfl, lower_denom_im]
    intro h
    have hkR : (k : ℝ) = 0 := by
      have hz : z.im ≠ 0 := ne_of_gt z.im_pos
      rcases mul_eq_zero.mp h with htwo | hrest
      · have : (k : ℝ) = 0 := by nlinarith
        exact this
      · exact False.elim (hz hrest)
    exact hk0 (by exact_mod_cast hkR)

#print axioms lower_shear_sqrt_nocrossing


namespace Neukirch.Chapter7.Section1

/-- The discrete Jacobi multiplier and the principal square-root branch acquire
exactly the same minus sign when a lower shear crosses the negative real ray.
This is the cocycle identity used by the lower-shear induction. -/
private theorem legendreFactor_lower_shear_mul_sqrt
    (c d k : ℤ) (hcd : IsCoprime c d) (z : UpperHalfPlane) :
    legendreFactor c d *
        (Complex.sqrt
          ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
        Complex.sqrt (2 * (k : ℂ) * (z : ℂ) + 1)) =
      legendreFactor (c + 2 * k * d) d *
        Complex.sqrt (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d) := by
  by_cases hd : d < 0
  · by_cases hs : (c + 2 * k * d < 0) ↔ (c < 0)
    · have hsign :
          (c + 2 * k * d < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0) := by
        simp only [hd, and_true]
        exact hs
      rw [lower_shear_sqrt_nocrossing c d k hcd z hsign,
        legendreFactor_lower_shear_of_sign c d k hsign]
    · rw [lower_shear_sqrt_crossing c d k hcd z hd hs,
        legendreFactor_lower_shear_sign_change c d k hd hs]
      ring
  · have hsign :
        (c + 2 * k * d < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0) := by
      simp [hd]
    rw [lower_shear_sqrt_nocrossing c d k hcd z hsign,
      legendreFactor_lower_shear_of_sign c d k hsign]

#print axioms legendreFactor_lower_shear_mul_sqrt

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory


open Complex

/-- The principal square root is multiplicative on two points of the open
right half plane.  This is the branch calculation used in the theta cocycle. -/
private theorem sqrt_mul_right_half_plane (x y : ℂ)
    (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.sqrt (x * y) = Complex.sqrt x * Complex.sqrt y := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy
  have hax : |x.arg| < Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hx)
  have hay : |y.arg| < Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hy)
  have harg : x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    constructor <;> have h₁ := (abs_lt.mp hax) <;> have h₂ := (abs_lt.mp hay) <;> linarith
  rw [sqrt_eq_exp (mul_ne_zero hx0 hy0),
    sqrt_eq_exp hx0, sqrt_eq_exp hy0,
    Complex.log_mul hx0 hy0 harg]
  rw [add_div, Complex.exp_add]

private theorem theta_lower_shear_sqrt (k : ℤ) (z : UpperHalfPlane) :
    (-Complex.I * ((↑(ModularGroup.S • z) : ℂ) - 2 * (k : ℂ))) ^ (1 / 2 : ℂ) *
        (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) =
      (2 * (k : ℂ) * (z : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  have hx : 0 < (-Complex.I * ((↑(ModularGroup.S • z) : ℂ) - 2 * (k : ℂ))).re := by
    simpa [Complex.mul_re, Complex.sub_im] using (ModularGroup.S • z).im_pos
  have hy : 0 < (-Complex.I * (z : ℂ)).re := by
    simpa [Complex.mul_re] using z.im_pos
  have hmul :
      (-Complex.I * ((↑(ModularGroup.S • z) : ℂ) - 2 * (k : ℂ))) *
        (-Complex.I * (z : ℂ)) = 2 * (k : ℂ) * (z : ℂ) + 1 := by
    have hz : (z : ℂ) ≠ 0 := by
      intro h
      have : (z : ℂ).im = 0 := by simp [h]
      exact (ne_of_gt z.im_pos) (by simpa using this)
    rw [show (↑(ModularGroup.S • z) : ℂ) = -(z : ℂ)⁻¹ by
      rw [UpperHalfPlane.modular_S_smul]
      simp]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
  change Complex.sqrt _ * Complex.sqrt _ = Complex.sqrt _
  rw [← sqrt_mul_right_half_plane _ _ hx hy, hmul]

private theorem modular_S_inv_smul (z : UpperHalfPlane) :
    ModularGroup.S⁻¹ • z = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.modular_S_smul]
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    ModularGroup.coe_S]

private theorem jacobiTheta_lower_shear (k : ℤ) (z : UpperHalfPlane) :
    jacobiTheta
        (↑((ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) ^ (-k) * ModularGroup.S) • z) : ℂ) =
      (2 * (k : ℂ) * (z : ℂ) + 1) ^ (1 / 2 : ℂ) * jacobiTheta (z : ℂ) := by
  rw [mul_smul, mul_smul, modular_S_inv_smul,
    jacobiTheta_S_smul]
  have hshift :
      ((ModularGroup.T ^ 2) ^ (-k)) • (ModularGroup.S • z) =
        (-2 * (k : ℝ)) +ᵥ (ModularGroup.S • z) := by
    rw [show (ModularGroup.T ^ 2) ^ (-k) = ModularGroup.T ^ (-2 * k) by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring]
    simpa using UpperHalfPlane.modular_T_zpow_smul (ModularGroup.S • z) (-2 * k)
  rw [hshift]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show (-2 : ℂ) * (k : ℂ) + (↑(ModularGroup.S • z) : ℂ) =
      (↑(ModularGroup.S • z) : ℂ) - 2 * (k : ℂ) by ring]
  rw [show jacobiTheta ((↑(ModularGroup.S • z) : ℂ) - 2 * (k : ℂ)) =
      jacobiTheta (↑(ModularGroup.S • z) : ℂ) by
    convert
      (Function.Periodic.int_mul
        (fun w => by simpa [add_comm] using jacobiTheta_two_add w) ((-k : ℤ))
        (↑(ModularGroup.S • z) : ℂ)) using 1 <;>
      push_cast <;> ring]
  rw [jacobiTheta_S_smul]
  rw [← mul_assoc, theta_lower_shear_sqrt]

#print axioms jacobiTheta_lower_shear

namespace Neukirch.Chapter7.Section1

/-- Bottom rows obtained from `(0,1)` by the two theta-group generators:
an even shear and the quarter-turn. -/
private inductive ThetaRow : ℤ → ℤ → Prop
  | one : ThetaRow 0 1
  | neg {x y} : ThetaRow x y → ThetaRow (-x) (-y)
  | shear (k : ℤ) {x y} : ThetaRow x y → ThetaRow (x + 2 * k * y) y
  | turn {x y} : ThetaRow x y → ThetaRow (-y) x

private def thetaWordSubgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Subgroup.closure {ModularGroup.S, ModularGroup.T ^ 2}

private theorem thetaWord_S : ModularGroup.S ∈ thetaWordSubgroup := by
  exact Subgroup.subset_closure (by simp)

private theorem thetaWord_T_sq : ModularGroup.T ^ 2 ∈ thetaWordSubgroup := by
  exact Subgroup.subset_closure (by simp)

private theorem coe_S_inv : (ModularGroup.S⁻¹).1 = !![0, 1; -1, 0] := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ModularGroup.coe_S]

private theorem coe_S_sq : (ModularGroup.S ^ 2).1 = !![-1, 0; 0, -1] := by
  simp [pow_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S]

private theorem coe_even_T_zpow (k : ℤ) :
    ((ModularGroup.T ^ 2) ^ k).1 = !![1, 2 * k; 0, 1] := by
  rw [← zpow_natCast, ← zpow_mul]
  simpa [Int.reduceNeg, mul_comm] using ModularGroup.coe_T_zpow (2 * k)

private theorem coe_lower_shear (k : ℤ) :
    (ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) ^ (-k) * ModularGroup.S).1 =
      !![1, 0; 2 * k, 1] := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_even_T_zpow,
    ModularGroup.coe_S]

private theorem thetaRow_has_word {x y : ℤ} (h : ThetaRow x y) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      g ∈ thetaWordSubgroup ∧ g 1 0 = x ∧ g 1 1 = y ∧
        g 0 0 % 2 = y % 2 ∧ g 0 1 % 2 = x % 2 := by
  induction h with
  | one =>
      exact ⟨1, (thetaWordSubgroup).one_mem, by simp, by simp, by simp, by simp⟩
  | neg h ih =>
      obtain ⟨g, hg, hx, hy, ha, hb⟩ := ih
      refine ⟨g * ModularGroup.S ^ 2, thetaWordSubgroup.mul_mem hg
        (thetaWordSubgroup.pow_mem thetaWord_S 2), ?_, ?_, ?_, ?_⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_sq]
        simp [Matrix.mul_apply,
          Fin.sum_univ_two, hx, hy]
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_sq]
        simp [Matrix.mul_apply,
          Fin.sum_univ_two, hx, hy]
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_sq]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        omega
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_sq]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        omega
  | shear k h ih =>
      obtain ⟨g, hg, hx, hy, ha, hb⟩ := ih
      let U := ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) ^ (-k) * ModularGroup.S
      have hU : U ∈ thetaWordSubgroup :=
        thetaWordSubgroup.mul_mem
          (thetaWordSubgroup.mul_mem (thetaWordSubgroup.inv_mem thetaWord_S)
            (thetaWordSubgroup.zpow_mem thetaWord_T_sq (-k))) thetaWord_S
      refine ⟨g * U, thetaWordSubgroup.mul_mem hg hU, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, show U.1 = !![1, 0; 2*k, 1] by
          exact coe_lower_shear k]
        simp [
          Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
        ring
      · rw [Matrix.SpecialLinearGroup.coe_mul, show U.1 = !![1, 0; 2*k, 1] by
          exact coe_lower_shear k]
        simp [
          Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      · rw [Matrix.SpecialLinearGroup.coe_mul, show U.1 = !![1, 0; 2*k, 1] by
          exact coe_lower_shear k]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        have heven : (2 * k * g.1 0 1) % 2 = 0 := by
          apply Int.emod_eq_zero_of_dvd
          exact ⟨k * g.1 0 1, by ring⟩
        have heven' : (g.1 0 1 * (2 * k)) % 2 = 0 := by simpa [mul_comm] using heven
        omega
      · rw [Matrix.SpecialLinearGroup.coe_mul, show U.1 = !![1, 0; 2*k, 1] by
          exact coe_lower_shear k]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        have heven : (2 * k * g.1 1 1) % 2 = 0 := by
          apply Int.emod_eq_zero_of_dvd
          exact ⟨k * g.1 1 1, by ring⟩
        rw [hy] at heven
        omega
  | turn h ih =>
      obtain ⟨g, hg, hx, hy, ha, hb⟩ := ih
      refine ⟨g * ModularGroup.S⁻¹, thetaWordSubgroup.mul_mem hg
        (thetaWordSubgroup.inv_mem thetaWord_S), ?_, ?_, ?_, ?_⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_inv]
        simp [
          Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_inv]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_inv]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        simpa only [Int.neg_emod_two] using hb
      · rw [Matrix.SpecialLinearGroup.coe_mul, coe_S_inv]
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using ha

private theorem even_quotient_reduce_abs (x y : ℤ) (hy : y ≠ 0)
    (hpar : x % 2 ≠ y % 2) :
    ∃ k : ℤ, |x - (2 * k) * y| < |y| := by
  let n : ℤ := |y|
  have hn : 0 < n := abs_pos.mpr hy
  have hr0 : 0 ≤ x % (2 * n) := Int.emod_nonneg _ (by omega)
  have hr1 : x % (2 * n) < 2 * n := Int.emod_lt_of_pos _ (by omega)
  have hmod : x % (2 * n) ≠ n := by
    intro heq
    have hdecomp := Int.emod_add_mul_ediv x (2 * n)
    have habs : n = y ∨ n = -y := (abs_choice y)
    obtain ⟨q, hx⟩ : ∃ q : ℤ, x = n + 2 * q :=
      ⟨n * (x / (2 * n)), by nlinarith⟩
    apply hpar
    rcases habs with h | h
    · omega
    · omega
  have hdecomp := Int.emod_add_mul_ediv x (2 * n)
  have habs : n = y ∨ n = -y := (abs_choice y)
  by_cases hsmall : x % (2 * n) < n
  · rcases habs with h | h
    · refine ⟨x / (2 * n), ?_⟩
      have hy' : y = n := h.symm
      rw [hy']
      have he : x - 2 * (x / (2 * n)) * n = x % (2 * n) := by nlinarith
      rw [he, abs_of_pos hn]
      exact (abs_lt.mpr ⟨by omega, by omega⟩)
    · refine ⟨-(x / (2 * n)), ?_⟩
      have hy' : y = -n := by omega
      rw [hy']
      have he : x - 2 * (-(x / (2 * n))) * -n = x % (2 * n) := by nlinarith
      rw [he, abs_neg, abs_of_pos hn]
      exact (abs_lt.mpr ⟨by omega, by omega⟩)
  · rcases habs with h | h
    · refine ⟨x / (2 * n) + 1, ?_⟩
      have hy' : y = n := h.symm
      rw [hy']
      have he : x - 2 * (x / (2 * n) + 1) * n = x % (2 * n) - 2 * n := by
        nlinarith
      rw [he, abs_of_pos hn]
      exact (abs_lt.mpr ⟨by omega, by omega⟩)
    · refine ⟨-(x / (2 * n) + 1), ?_⟩
      have hy' : y = -n := by omega
      rw [hy']
      have he : x - 2 * (-(x / (2 * n) + 1)) * -n = x % (2 * n) - 2 * n := by
        nlinarith
      rw [he, abs_neg, abs_of_pos hn]
      exact (abs_lt.mpr ⟨by omega, by omega⟩)

private theorem thetaRow_of_coprime_opposite_parity (x y : ℤ)
    (hc : IsCoprime x y) (hpar : x % 2 ≠ y % 2) : ThetaRow x y := by
  have main : ∀ n : ℕ, ∀ (x y : ℤ), y.natAbs = n →
      IsCoprime x y → x % 2 ≠ y % 2 → ThetaRow x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hnorm hc hpar
      by_cases hy : y = 0
      · subst y
        rw [isCoprime_zero_right, Int.isUnit_iff] at hc
        rcases hc with rfl | rfl
        · simpa using ThetaRow.neg (ThetaRow.turn ThetaRow.one)
        · exact ThetaRow.turn ThetaRow.one
      · obtain ⟨k, hk⟩ := even_quotient_reduce_abs x y hy hpar
        let r := x - 2 * k * y
        have hr : r.natAbs < y.natAbs := by
          simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using
            (show |r| < |y| by simpa [r] using hk)
        have hcop : IsCoprime (-y) r := by
          apply IsCoprime.neg_left
          rw [show r = x + y * (-2 * k) by dsimp [r]; ring]
          exact hc.symm.add_mul_left_right (-2 * k)
        have hpar' : (-y) % 2 ≠ r % 2 := by
          intro heq
          apply hpar
          dsimp [r] at heq
          have heven : (2 * k * y) % 2 = 0 := by
            apply Int.emod_eq_zero_of_dvd
            exact ⟨k * y, by ring⟩
          omega
        have hrec : ThetaRow (-y) r := ih r.natAbs (hnorm ▸ hr) (-y) r rfl hcop hpar'
        have hturn : ThetaRow (-r) (-y) := ThetaRow.turn hrec
        have hneg : ThetaRow r y := by simpa using ThetaRow.neg hturn
        have hs := ThetaRow.shear k hneg
        convert hs using 1 <;> dsimp [r] <;> ring
  exact main y.natAbs x y rfl hc hpar

private theorem matrix_eq_even_T_mul_of_bottom_row_eq
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : A 1 0 = B 1 0) (hd : A 1 1 = B 1 1)
    (hbA : A 0 1 % 2 = 0) (hbB : B 0 1 % 2 = 0) :
    ∃ k : ℤ, A = ModularGroup.T ^ (2 * k) * B := by
  let C := A * B⁻¹
  have hc0 : C 1 0 = 0 := by
    simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
    ring
  have hd1 : C 1 1 = 1 := by
    have hdet := B.2
    rw [Matrix.det_fin_two] at hdet
    simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
    nlinarith
  have ha1 : C 0 0 = 1 := by
    have hdet := C.2
    rw [Matrix.det_fin_two, hc0, hd1] at hdet
    simpa using hdet
  have hb0 : C 0 1 % 2 = 0 := by
    have he : C 0 1 = -(A 0 0) * B 0 1 + A 0 1 * B 0 0 := by
      simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [he]
    obtain ⟨u, hu⟩ := (Int.dvd_iff_emod_eq_zero).2 hbA
    obtain ⟨v, hv⟩ := (Int.dvd_iff_emod_eq_zero).2 hbB
    rw [hu, hv]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-(A 0 0) * v + u * B 0 0, ?_⟩
    ring
  obtain ⟨k, hk⟩ : 2 ∣ C 0 1 := by
    rw [Int.dvd_iff_emod_eq_zero]
    exact hb0
  have hC : C = ModularGroup.T ^ (2 * k) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ha1, hc0, hd1, ← hk, ModularGroup.coe_T_zpow]
  refine ⟨k, ?_⟩
  calc A = C * B := by simp [C]
    _ = ModularGroup.T ^ (2 * k) * B := by rw [hC]

private theorem mem_thetaWordSubgroup_of_entries
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : A 1 0 % 2 = 0) (hd : A 1 1 % 2 = 1)
    (hb : A 0 1 % 2 = 0) : A ∈ thetaWordSubgroup := by
  have hpar : A 1 0 % 2 ≠ A 1 1 % 2 := by omega
  have hrow := thetaRow_of_coprime_opposite_parity (A 1 0) (A 1 1)
    (Matrix.SpecialLinearGroup.isCoprime_row A 1) hpar
  obtain ⟨B, hB, hcB, hdB, _, hbB⟩ := thetaRow_has_word hrow
  have hdpar : B 1 1 % 2 = 1 := by simpa [hdB] using hd
  have hbB0 : B 0 1 % 2 = 0 := by omega
  obtain ⟨k, hk⟩ := matrix_eq_even_T_mul_of_bottom_row_eq A B
    hcB.symm hdB.symm hb hbB0
  rw [hk]
  exact thetaWordSubgroup.mul_mem (by
    rw [show ModularGroup.T ^ (2 * k) = (ModularGroup.T ^ 2) ^ k by
      exact zpow_mul _ 2 k]
    exact thetaWordSubgroup.zpow_mem thetaWord_T_sq k) hB

private theorem gamma_zero_four_lift
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ.1 1 0) :
    ∃ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      δ ∈ thetaWordSubgroup ∧
      δ 0 0 = γ 0 0 ∧ δ 0 1 = 2 * γ 0 1 ∧
      δ 1 0 = γ 1 0 / 2 ∧ δ 1 1 = γ 1 1 := by
  obtain ⟨q, hq⟩ := hc
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  let δ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![γ 0 0, 2 * γ 0 1; 2 * q, γ 1 1], by
      rw [Matrix.det_fin_two]
      simp
      calc
        γ 0 0 * γ 1 1 - 2 * γ 0 1 * (2 * q) =
            γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by rw [hq]; ring
        _ = 1 := hdet⟩
  have hδc : δ 1 0 % 2 = 0 := by
    simp [δ]
  have hδd : δ 1 1 % 2 = 1 := by
    have hodd : Odd (γ 1 1) := by
      have hone : Odd (γ 0 0 * γ 1 1) := by
        have heven : Even (γ 0 1 * γ 1 0) := by
          rw [hq]
          convert Even.mul_left (even_two_mul (2 * q)) (γ 0 1) using 1 <;> ring
        have heq : γ 0 0 * γ 1 1 = γ 0 1 * γ 1 0 + 1 := by omega
        rw [heq]
        exact heven.add_odd odd_one
      exact Int.Odd.of_mul_right hone
    simpa [δ, Int.odd_iff] using hodd
  have hδb : δ 0 1 % 2 = 0 := by simp [δ]
  refine ⟨δ, mem_thetaWordSubgroup_of_entries δ hδc hδd hδb, ?_, ?_, ?_, ?_⟩
  · simp [δ]
  · simp [δ]
  · simp [δ]
    omega
  · simp [δ]

private theorem gamma_zero_four_lift_action
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ.1 1 0) (z : UpperHalfPlane) :
    ∃ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      δ ∈ thetaWordSubgroup ∧
      δ 0 0 = γ 0 0 ∧ δ 0 1 = 2 * γ 0 1 ∧
      δ 1 0 = γ 1 0 / 2 ∧ δ 1 1 = γ 1 1 ∧
      (↑(δ • ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z)) : ℂ) = 2 * (↑(γ • z) : ℂ) := by
  obtain ⟨δ, hδ, ha, hb, hcδ, hd⟩ := gamma_zero_four_lift γ hc
  refine ⟨δ, hδ, ha, hb, hcδ, hd, ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, Complex.ofReal_ofNat]
  rw [ha, hb, hcδ, hd]
  obtain ⟨q, hq⟩ := hc
  have hcdiv : γ 1 0 / 2 = 2 * q := by omega
  rw [hcdiv]
  rw [hq]
  push_cast
  norm_num
  ring

#print axioms gamma_zero_four_lift_action

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

private def lowerShear (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) ^ (-k) * ModularGroup.S

private theorem lowerShear_coe (k : ℤ) :
    (lowerShear k).1 = !![1, 0; 2*k, 1] := coe_lower_shear k

private theorem lowerShear_neg_mul (k : ℤ) : lowerShear (-k) * lowerShear k = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, lowerShear_coe,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The two arithmetic pieces needed by the final theta descent: the full
upper-shear multiplier recurrence and the branch-correct lower-shear cocycle. -/
theorem final_theta_descent_recurrences
    (c d k : ℤ) (hcd : IsCoprime c d) (hc : 4 ∣ c) (z : UpperHalfPlane) :
    legendreFactorU c (d + k*c) = legendreFactorU c d ∧
      legendreFactor c d *
          (Complex.sqrt
            ((c : ℂ) * ((z : ℂ) / (2 * (k : ℂ) * (z : ℂ) + 1)) + d) *
          Complex.sqrt (2 * (k : ℂ) * (z : ℂ) + 1)) =
        legendreFactor (c + 2 * k * d) d *
          Complex.sqrt (((c + 2 * k * d : ℤ) : ℂ) * (z : ℂ) + d) :=
  ⟨legendreFactorU_upper c d k hcd hc,
    legendreFactor_lower_shear_mul_sqrt c d k hcd z⟩

#print axioms final_theta_descent_recurrences

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

private def scaledThetaGood (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∀ z : UpperHalfPlane,
    jacobiTheta (↑(g • ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z)) : ℂ) =
      legendreFactorU (2 * g 1 0) (g 1 1) *
        Complex.sqrt (((2 * g 1 0 : ℤ) : ℂ) * (z : ℂ) + g 1 1) *
          jacobiTheta (2 * (z : ℂ))

private theorem scaledThetaGood_one : scaledThetaGood 1 := by
  intro z
  simp [scaledThetaGood, legendreFactorU, jacobiSym.one_right]

private def upperEven (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  (ModularGroup.T ^ 2) ^ k

private theorem upperEven_coe (k : ℤ) :
    (upperEven k).1 = !![1, 2*k; 0, 1] := coe_even_T_zpow k

private theorem scaledThetaGood_mul_upper (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hg : scaledThetaGood g) (hc : g 1 0 % 2 = 0) (k : ℤ) : scaledThetaGood (g * upperEven k) := by
  intro z
  have hcop : IsCoprime (2 * g 1 0) (g 1 1) := by
    have hr := Matrix.SpecialLinearGroup.isCoprime_row g 1
    rw [IsCoprime.mul_left_iff]
    refine ⟨?_, hr⟩
    have hodd : Odd (g 1 1) := by
      have hp : Odd (g 0 0 * g 1 1) := by
        have hdet := g.2
        rw [Matrix.det_fin_two] at hdet
        have he : Even (g 0 1 * g 1 0) := by
          obtain ⟨q, hq⟩ := (Int.dvd_iff_emod_eq_zero).2 hc
          exact ⟨g 0 1 * q, by rw [hq]; ring⟩
        rw [show g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 by omega]
        exact odd_one.add_even he
      exact Int.Odd.of_mul_right hp
    rcases hodd with ⟨q, hq⟩
    exact ⟨-q, 1, by rw [hq]; ring⟩
  have hfour : (4 : ℤ) ∣ 2 * g 1 0 := by
    obtain ⟨q, hq⟩ := (Int.dvd_iff_emod_eq_zero).2 hc
    exact ⟨q, by rw [hq]; ring⟩
  rw [mul_smul]
  have hact : upperEven k • ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z) =
      (⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • ((k : ℝ) +ᵥ z) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [upperEven_coe, Matrix.mul_apply, Fin.sum_univ_two,
      UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [hact, hg]
  have hper : jacobiTheta (2 * (((k : ℝ) +ᵥ z : UpperHalfPlane) : ℂ)) =
      jacobiTheta (2 * (z : ℂ)) := by
    simp only [UpperHalfPlane.coe_vadd]
    convert (Function.Periodic.int_mul
      (fun w => by simpa [add_comm] using jacobiTheta_two_add w) k
      (2 * (z : ℂ))) using 1 <;> push_cast <;> ring
  rw [hper]
  have hleg := legendreFactorU_upper (2 * g 1 0) (g 1 1) k hcop hfour
  simp only [UpperHalfPlane.coe_vadd]
  simp [Matrix.SpecialLinearGroup.coe_mul, upperEven_coe,
    Matrix.mul_apply, Fin.sum_univ_two]
  have heqd : g 1 0 * (2*k) + g 1 1 = g 1 1 + k * (2 * g 1 0) := by ring
  rw [heqd, hleg]
  congr 2
  ring
  exact Or.inl trivial

private theorem scaledThetaGood_mul_lower (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hg : scaledThetaGood g) (hc : g 1 0 % 2 = 0) (k : ℤ) : scaledThetaGood (g * lowerShear k) := by
  intro z
  have hcop : IsCoprime (2 * g 1 0) (g 1 1) := by
    have hr := Matrix.SpecialLinearGroup.isCoprime_row g 1
    rw [IsCoprime.mul_left_iff]
    refine ⟨?_, hr⟩
    have hodd : Odd (g 1 1) := by
      have hp : Odd (g 0 0 * g 1 1) := by
        have hdet := g.2
        rw [Matrix.det_fin_two] at hdet
        have he : Even (g 0 1 * g 1 0) := by
          obtain ⟨q, hq⟩ := (Int.dvd_iff_emod_eq_zero).2 hc
          exact ⟨g 0 1 * q, by rw [hq]; ring⟩
        rw [show g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 by omega]
        exact odd_one.add_even he
      exact Int.Odd.of_mul_right hp
    rcases hodd with ⟨q, hq⟩
    exact ⟨-q, 1, by rw [hq]; ring⟩
  rw [mul_smul]
  let w : UpperHalfPlane := (⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z
  have hden : (2 * (k : ℂ) * (w : ℂ) + 1) = 4 * (k : ℂ) * (z : ℂ) + 1 := by
    simp [w, UpperHalfPlane.coe_pos_real_smul]
    ring
  have hpos : 0 < ((z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1)).im := by
    have him := (lowerShear k • w).im_pos
    have heq : ((lowerShear k • w : UpperHalfPlane) : ℂ) =
        2 * ((z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [lowerShear_coe, Matrix.mul_apply, Fin.sum_univ_two, w,
        UpperHalfPlane.coe_pos_real_smul]
      ring
    have him' : 0 < (2 * ((z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1))).im := by
      simpa only [← heq] using him
    simpa using him'
  have hact : lowerShear k • w =
      (⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) •
        ⟨(z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1), hpos⟩ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [lowerShear_coe, Matrix.mul_apply, Fin.sum_univ_two, w,
      UpperHalfPlane.coe_pos_real_smul]
    ring
  rw [show lowerShear k • ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z) = lowerShear k • w by rfl]
  rw [hact, hg]
  have htheta := jacobiTheta_lower_shear k w
  rw [hden] at htheta
  have htheta' : jacobiTheta
      (2 * (↑(⟨(z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1), hpos⟩ : UpperHalfPlane) : ℂ)) =
      (4 * (k : ℂ) * (z : ℂ) + 1) ^ (1 / 2 : ℂ) * jacobiTheta (2 * (z : ℂ)) := by
    change jacobiTheta
      (↑((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) •
        (⟨(z : ℂ) / (4 * (k : ℂ) * (z : ℂ) + 1), hpos⟩ : UpperHalfPlane)) : ℂ) = _
    rw [← hact]
    simpa [lowerShear, w, UpperHalfPlane.coe_pos_real_smul] using htheta
  rw [htheta']
  simp only [UpperHalfPlane.coe_pos_real_smul, Complex.sqrt]
  rw [← mul_assoc]
  have hrec := legendreFactor_lower_shear_mul_sqrt
    (2 * g 1 0) (g 1 1) (2*k) hcop z
  simp only [ofReal_intCast] at hrec
  simp only [Complex.sqrt] at hrec
  have hden' : 2 * ((2*k : ℤ) : ℂ) * (z : ℂ) + 1 =
      4 * (k : ℂ) * (z : ℂ) + 1 := by push_cast; ring
  rw [hden'] at hrec
  have hlu (a b : ℤ) : legendreFactorU a b = legendreFactor a b := rfl
  rw [hlu, hlu]
  rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
  rw [mul_assoc (legendreFactor (2 * g 1 0) (g 1 1)), hrec]
  simp [Matrix.SpecialLinearGroup.coe_mul, lowerShear_coe,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring
  exact Or.inl trivial

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

private def negOneSL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

private theorem negOneSL_smul (z : UpperHalfPlane) : negOneSL • z = z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [negOneSL, Matrix.mul_apply, Fin.sum_univ_two]

private theorem scaledThetaGood_negOne : scaledThetaGood negOneSL := by
  intro z
  rw [negOneSL_smul]
  simp [negOneSL, legendreFactorU, jacobiSym.one_right,
    UpperHalfPlane.coe_pos_real_smul, Complex.sqrt_neg_one]

private theorem scaledThetaGood_of_parity
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : A 1 0 % 2 = 0) (hd : A 1 1 % 2 = 1)
    (hb : A 0 1 % 2 = 0) : scaledThetaGood A := by
  have main : ∀ n : ℕ, ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (A 1 0).natAbs + (A 1 1).natAbs = n →
      A 1 0 % 2 = 0 → A 1 1 % 2 = 1 → A 0 1 % 2 = 0 → scaledThetaGood A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hc hd hb
      let c := A 1 0
      let d := A 1 1
      by_cases hc0 : c = 0
      · have hdunit : IsUnit d := by
          have hr := Matrix.SpecialLinearGroup.isCoprime_row A 1
          dsimp [c, d] at hc0 ⊢
          rw [hc0, isCoprime_zero_left] at hr
          exact hr
        rw [Int.isUnit_iff] at hdunit
        rcases hdunit with hd1 | hdm1
        · have ha1 : A 0 0 = 1 := by
            have hdet := A.2
            rw [Matrix.det_fin_two] at hdet
            dsimp [c, d] at hc0 hd1
            rw [hc0, hd1] at hdet
            simpa using hdet
          obtain ⟨k, hk⟩ : 2 ∣ A 0 1 := by
            rw [Int.dvd_iff_emod_eq_zero]
            exact hb
          have hA : A = upperEven k := by
            dsimp [c, d] at hc0 hd1
            apply Matrix.SpecialLinearGroup.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [upperEven_coe, ha1, hc0, hd1, ← hk]
          rw [hA]
          simpa using scaledThetaGood_mul_upper 1 scaledThetaGood_one (by simp) k
        · have ham1 : A 0 0 = -1 := by
            have hdet := A.2
            rw [Matrix.det_fin_two] at hdet
            dsimp [c, d] at hc0 hdm1
            rw [hc0, hdm1] at hdet
            omega
          obtain ⟨k, hk⟩ : 2 ∣ A 0 1 := by
            rw [Int.dvd_iff_emod_eq_zero]
            exact hb
          have hA : A = negOneSL * upperEven (-k) := by
            dsimp [c, d] at hc0 hdm1
            apply Matrix.SpecialLinearGroup.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.SpecialLinearGroup.coe_mul, negOneSL, upperEven_coe,
                Matrix.mul_apply, Fin.sum_univ_two, ham1, hc0, hdm1, ← hk]
          rw [hA]
          exact scaledThetaGood_mul_upper negOneSL scaledThetaGood_negOne (by simp [negOneSL]) (-k)
      · by_cases hlarge : |d| ≤ |c|
        · obtain ⟨k, hk⟩ := even_quotient_reduce_abs c d (by
              intro hd0
              have hr := Matrix.SpecialLinearGroup.isCoprime_row A 1
              dsimp [c, d] at hd0 hc0
              rw [hd0, isCoprime_zero_right, Int.isUnit_iff] at hr
              omega) (by
                dsimp [c, d]
                omega)
          let B := A * lowerShear (-k)
          have hBc : B 1 0 = c - 2*k*d := by
            simp [B, Matrix.SpecialLinearGroup.coe_mul, lowerShear_coe,
              Matrix.mul_apply, Fin.sum_univ_two, c, d]
            ring
          have hBd : B 1 1 = d := by
            simp [B, Matrix.SpecialLinearGroup.coe_mul, lowerShear_coe,
              Matrix.mul_apply, Fin.sum_univ_two, d]
          have hBn : (B 1 0).natAbs + (B 1 1).natAbs < n := by
            rw [hBc, hBd, ← hn]
            have hk' : (c - 2 * k * d).natAbs < d.natAbs := by
              simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using hk
            have hlarge' : d.natAbs ≤ c.natAbs := by
              simpa only [Int.abs_eq_natAbs, Int.ofNat_le] using hlarge
            exact Nat.add_lt_add_right (lt_of_lt_of_le hk' hlarge') _
          have hBparc : B 1 0 % 2 = 0 := by
            rw [hBc]
            have he : (2*k*d) % 2 = 0 := Int.emod_eq_zero_of_dvd ⟨k*d, by ring⟩
            omega
          have hBpard : B 1 1 % 2 = 1 := by simpa [hBd] using hd
          have hBparb : B 0 1 % 2 = 0 := by
            have heq : B 0 1 = A 0 1 := by
              simp [B, Matrix.SpecialLinearGroup.coe_mul, lowerShear_coe,
                Matrix.mul_apply, Fin.sum_univ_two]
            simpa [heq] using hb
          have hgoodB := ih _ hBn B rfl hBparc hBpard hBparb
          have hAB : A = B * lowerShear k := by
            dsimp [B]
            rw [mul_assoc, lowerShear_neg_mul]
            simp
          rw [hAB]
          exact scaledThetaGood_mul_lower B hgoodB hBparc k
        · obtain ⟨k, hk⟩ := even_quotient_reduce_abs d c hc0 (by
              dsimp [c, d]
              omega)
          let B := A * upperEven (-k)
          have hBc : B 1 0 = c := by
            simp [B, Matrix.SpecialLinearGroup.coe_mul, upperEven_coe,
              Matrix.mul_apply, Fin.sum_univ_two, c]
          have hBd : B 1 1 = d - 2*k*c := by
            simp [B, Matrix.SpecialLinearGroup.coe_mul, upperEven_coe,
              Matrix.mul_apply, Fin.sum_univ_two, c, d]
            ring
          have hBn : (B 1 0).natAbs + (B 1 1).natAbs < n := by
            rw [hBc, hBd, ← hn]
            have hk' : (d - 2 * k * c).natAbs < c.natAbs := by
              simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using hk
            have hlarge' : c.natAbs < d.natAbs := by
              simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using lt_of_not_ge hlarge
            exact Nat.add_lt_add_left (lt_trans hk' hlarge') _
          have hBparc : B 1 0 % 2 = 0 := by simpa [hBc] using hc
          have hBpard : B 1 1 % 2 = 1 := by
            rw [hBd]
            have he : (2*k*c) % 2 = 0 := Int.emod_eq_zero_of_dvd ⟨k*c, by ring⟩
            omega
          have hBparb : B 0 1 % 2 = 0 := by
            rw [← Int.dvd_iff_emod_eq_zero] at hb ⊢
            obtain ⟨q, hq⟩ := hb
            refine ⟨A 0 0 * (-k) + q, ?_⟩
            simp [B, Matrix.SpecialLinearGroup.coe_mul, upperEven_coe,
              Matrix.mul_apply, Fin.sum_univ_two, hq]
            ring
          have hgoodB := ih _ hBn B rfl hBparc hBpard hBparb
          have hAB : A = B * upperEven k := by
            apply Matrix.SpecialLinearGroup.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [B, Matrix.SpecialLinearGroup.coe_mul, upperEven_coe,
                Matrix.mul_apply, Fin.sum_univ_two] <;> ring
          rw [hAB]
          exact scaledThetaGood_mul_upper B hgoodB hBparc k
  exact main ((A 1 0).natAbs + (A 1 1).natAbs) A rfl hc hd hb

end Neukirch.Chapter7.Section1

namespace Neukirch.Chapter7.Section1
open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

noncomputable def def_exercise_5_legendreFactor (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

noncomputable def def_exercise_5_automorphy (c d : ℤ) (z : ℂ) : ℂ :=
  def_exercise_5_legendreFactor c d * ((c : ℂ) * z + d) ^ (1 / 2 : ℂ)

private theorem gamma_zero_four_parities
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ 1 0) :
    (γ 1 0 / 2) % 2 = 0 ∧ γ 1 1 % 2 = 1 ∧ (2 * γ 0 1) % 2 = 0 := by
  obtain ⟨q, hq⟩ := hc
  have hcdiv : γ 1 0 / 2 = 2*q := by omega
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  have hodd : Odd (γ 1 1) := by
    have heven : Even (γ 0 1 * γ 1 0) := by
      rw [hq]
      exact ⟨2 * γ 0 1 * q, by ring⟩
    have hprod : Odd (γ 0 0 * γ 1 1) := by
      rw [show γ 0 0 * γ 1 1 = 1 + γ 0 1 * γ 1 0 by omega]
      exact odd_one.add_even heven
    exact Int.Odd.of_mul_right hprod
  constructor
  · rw [hcdiv]
    exact Int.emod_eq_zero_of_dvd ⟨q, by ring⟩
  constructor
  · simpa [Int.odd_iff] using hodd
  · exact Int.emod_eq_zero_of_dvd ⟨γ 0 1, by ring⟩

theorem exercise_1_5
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ.1 1 0)
    (z : UpperHalfPlane) :
    jacobiTheta (2 * (↑(γ • z) : ℂ)) =
      def_exercise_5_automorphy (γ.1 1 0) (γ.1 1 1) (z : ℂ) *
        jacobiTheta (2 * (z : ℂ)) := by
  obtain ⟨δ, _, ha, hb, hcδ, hd, hact⟩ := gamma_zero_four_lift_action γ hc z
  obtain ⟨hpc, hpd, hpb⟩ := gamma_zero_four_parities γ hc
  have hgood := scaledThetaGood_of_parity δ
    (by simpa [hcδ] using hpc) (by simpa [hd] using hpd) (by simpa [hb] using hpb)
  have hcdiv : 2 * (γ 1 0 / 2) = γ 1 0 := by
    obtain ⟨q, hq⟩ := hc
    omega
  calc
    jacobiTheta (2 * (↑(γ • z) : ℂ)) =
        jacobiTheta (↑(δ • ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • z)) : ℂ) := by rw [hact]
    _ = legendreFactorU (2 * δ 1 0) (δ 1 1) *
          Complex.sqrt (((2 * δ 1 0 : ℤ) : ℂ) * (z : ℂ) + δ 1 1) *
            jacobiTheta (2 * (z : ℂ)) := hgood z
    _ = def_exercise_5_automorphy (γ 1 0) (γ 1 1) (z : ℂ) *
          jacobiTheta (2 * (z : ℂ)) := by
      rw [hcδ, hd, hcdiv]
      simp only [Complex.sqrt]
      simp [def_exercise_5_automorphy, def_exercise_5_legendreFactor, legendreFactorU]

#print axioms exercise_1_5

end Neukirch.Chapter7.Section1

end Neukirch.Chapter7.Section1

-- Exact benchmark namespace and public definitions.


namespace Neukirch_ANT_VII_1_Ex5




namespace Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

/-- The automorphy factor `j(γ, z) = (c/d)·ε_d⁻¹·(cz + d)^{1/2}` for
`γ = (a b; c d) ∈ Γ₀(4)`, used in Exercise 5.  Here `(c/d)` is the (generalized)
Legendre symbol — `−(c/|d|)` if `c < 0, d < 0`, else `(c/|d|)` — and
`ε_d = 1` if `d ≡ 1 mod 4`, `ε_d = i` if `d ≡ 3 mod 4`.  We package the magnitude
`(cz + d)^{1/2}` together with the sign/unit data as an explicit complex factor;
`legendreFactor` holds the discrete `(c/d)·ε_d⁻¹` part. -/
noncomputable def def_exercise_5_legendreFactor (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

/-- The full weight-`1/2` automorphy factor `j(γ,z) = (c/d)·ε_d⁻¹·(cz+d)^{1/2}`. -/
noncomputable def def_exercise_5_automorphy (c d : ℤ) (z : ℂ) : ℂ :=
  def_exercise_5_legendreFactor c d * ((c : ℂ) * z + d) ^ (1 / 2 : ℂ)

/-- Exercise 5.  Let `ϑ(z) = θ(2z) = ∑_{n∈ℤ} e^{2π i n² z}`.  Then for every
matrix `γ = (a b; c d) ∈ Γ₀(4) = {(a b; c d) ∈ SL₂(ℤ) | c ≡ 0 mod 4}` one has the
transformation `ϑ((az + b)/(cz + d)) = j(γ,z)·ϑ(z)` for `z ∈ ℍ`, with the
automorphy factor `j(γ,z)` above; i.e. `ϑ` is a modular form of weight `1/2` for
`Γ₀(4)`.  We state the transformation law with `γ ∈ SL₂(ℤ)` and the congruence
`4 ∣ c` as an explicit hypothesis. -/
theorem exercise_1_5
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ.1 1 0)
    (z : UpperHalfPlane) :
    jacobiTheta (2 * (↑(γ • z) : ℂ)) =
      def_exercise_5_automorphy (γ.1 1 0) (γ.1 1 1) (z : ℂ) * jacobiTheta (2 * (z : ℂ)) := by
  exact _root_.Neukirch.Chapter7.Section1.Neukirch.Chapter7.Section1.exercise_1_5 γ hc z

end Neukirch.Chapter7.Section1

end Neukirch_ANT_VII_1_Ex5

#print axioms Neukirch_ANT_VII_1_Ex5.Neukirch.Chapter7.Section1.exercise_1_5
