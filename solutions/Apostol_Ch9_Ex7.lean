/- @problem
id:          NT-0047
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex7.lean
status:      staging
targets:     statement_a, statement_b, statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/56
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 7 -/

namespace Apostol_Ch9_Ex7

private def R (p : ℕ) := Finset.Icc 1 (p - 1)

private def M (p k : ℕ) [Fact p.Prime] : ℤ :=
  ∑ r ∈ R p, (r : ℤ) ^ k * legendreSym p r

private lemma chi_sum_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ r ∈ R p, legendreSym p (r : ℤ) = 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let s : Finset (ZMod p) := Finset.univ.erase 0
  have hs : (∑ z ∈ s, quadraticChar (ZMod p) z) =
      ∑ z : ZMod p, quadraticChar (ZMod p) z := by
    have hz : (quadraticChar (ZMod p) (0 : ZMod p)) = 0 := quadraticChar_zero
    rw [← Finset.sum_erase_add Finset.univ (quadraticChar (ZMod p)) (Finset.mem_univ 0), hz,
      add_zero]
  have hb : ∑ r ∈ R p, legendreSym p (r : ℤ) = ∑ z ∈ s, quadraticChar (ZMod p) z := by
    refine Finset.sum_bij (fun r hr => (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [s, Finset.mem_erase, Finset.mem_univ]
      have hr' : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
      constructor
      · intro he
        have this := congrArg ZMod.val he
        have hv : ((r : ZMod p).val) = r := by
          apply ZMod.val_cast_of_lt
          exact Nat.lt_of_le_pred (by omega) hr'.2
        rw [hv] at this
        simp at this
        omega
      · trivial
    · intro a ha b hb hab
      have hla : 1 ≤ a ∧ a ≤ p - 1 := Finset.mem_Icc.mp ha
      have hlb : 1 ≤ b ∧ b ≤ p - 1 := Finset.mem_Icc.mp hb
      have ha' : a < p := Nat.lt_of_le_pred (by omega) hla.2
      have hb' : b < p := Nat.lt_of_le_pred (by omega) hlb.2
      have hval := congrArg ZMod.val hab
      simpa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] using hval
    · intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      refine ⟨z.val, ?_, ?_⟩
      · apply Finset.mem_Icc.mpr
        constructor
        · exact (ZMod.val_pos).2 hz0
        · exact Nat.le_sub_one_of_lt (ZMod.val_lt z)
      · exact ZMod.natCast_zmod_val z
    · intro r hr
      simp [legendreSym]
  calc
    (∑ r ∈ R p, legendreSym p (r : ℤ)) = ∑ z ∈ s, quadraticChar (ZMod p) z := hb
    _ = ∑ z : ZMod p, quadraticChar (ZMod p) z := hs
    _ = 0 := quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact_mod_cast hp)

private lemma reflect_sum (p : ℕ) (hp : 1 < p) (f : ℕ → ℤ) :
    (∑ r ∈ R p, f r) = ∑ r ∈ R p, f (p - r) := by
  classical
  refine Finset.sum_bij (fun r hr => p - r) ?_ ?_ ?_ ?_
  · intro r hr
    apply Finset.mem_Icc.mpr
    have hr : 1 ≤ r ∧ r ≤ p - 1 := by simpa [R] using hr
    have hrlt : r < p := Nat.lt_of_le_pred (by omega) hr.2
    constructor
    · exact (Nat.sub_pos_iff_lt).2 hrlt
    · exact Nat.le_sub_one_of_lt (Nat.sub_lt (by omega) hr.1)
  · intro a ha b hb heq
    have ha : 1 ≤ a ∧ a ≤ p - 1 := by simpa [R] using ha
    have hb : 1 ≤ b ∧ b ≤ p - 1 := by simpa [R] using hb
    have haa : a ≤ p := by omega
    have hbb : b ≤ p := by omega
    have heq' := congrArg (fun x : ℕ => p - x) heq
    simpa [Nat.sub_sub_self haa, Nat.sub_sub_self hbb] using heq'
  · intro b hb
    refine ⟨p - b, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      have hb : 1 ≤ b ∧ b ≤ p - 1 := by simpa [R] using hb
      have hblt : b < p := Nat.lt_of_le_pred (by omega) hb.2
      constructor
      · exact (Nat.sub_pos_iff_lt).2 hblt
      · exact Nat.le_sub_one_of_lt (Nat.sub_lt (by omega) hb.1)
    · have hb : 1 ≤ b ∧ b ≤ p - 1 := by simpa [R] using hb
      exact Nat.sub_sub_self (by omega)
  · intro r hr
    have hr : 1 ≤ r ∧ r ≤ p - 1 := by simpa [R] using hr
    congr 1
    symm
    exact Nat.sub_sub_self (by omega)

private lemma chi_reflect (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hmod : p % 4 = 1) (r : ℕ)
    (hr : r ∈ R p) : legendreSym p ((p - r : ℕ) : ℤ) = legendreSym p r := by
  have hr' : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
  have hcast : ((p - r : ℕ) : ℤ) = (p : ℤ) - r := by exact_mod_cast Nat.cast_sub (by omega)
  have hmod' : ((p : ℤ) - r) % p = (- (r : ℤ)) % p := by
    apply (Int.emod_eq_emod_iff_emod_sub_eq_zero).2
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [hpz]
  rw [hcast, legendreSym.mod, hmod', ← legendreSym.mod]
  rw [show -(r : ℤ) = (-1) * r by ring, legendreSym.mul, legendreSym.at_neg_one hp,
    ZMod.χ₄_nat_one_mod_four hmod]
  norm_num

private lemma chi_reflect_three (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hmod : p % 4 = 3) (r : ℕ)
    (hr : r ∈ R p) : legendreSym p ((p - r : ℕ) : ℤ) = -legendreSym p r := by
  have hr' : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
  have hcast : ((p - r : ℕ) : ℤ) = (p : ℤ) - r := by exact_mod_cast Nat.cast_sub (by omega)
  have hmod' : ((p : ℤ) - r) % p = (- (r : ℤ)) % p := by
    apply (Int.emod_eq_emod_iff_emod_sub_eq_zero).2
    simp
  rw [hcast, legendreSym.mod, hmod', ← legendreSym.mod]
  rw [show -(r : ℤ) = (-1) * r by ring, legendreSym.mul, legendreSym.at_neg_one hp,
    ZMod.χ₄_nat_three_mod_four hmod]
  norm_num

private lemma pairM_one (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hmod : p % 4 = 1) :
    M p k = ∑ r ∈ R p, ((p : ℤ) - r) ^ k * legendreSym p (r : ℤ) := by
  have hprime : 1 < p := (Fact.out : p.Prime).one_lt
  calc
    M p k = ∑ r ∈ R p, ((p - r : ℕ) : ℤ) ^ k * legendreSym p ((p - r : ℕ) : ℤ) := by
      exact reflect_sum p hprime (fun r => (r : ℤ) ^ k * legendreSym p (r : ℤ))
    _ = ∑ r ∈ R p, ((p - r : ℕ) : ℤ) ^ k * legendreSym p (r : ℤ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [chi_reflect p hp hmod r hr]
    _ = ∑ r ∈ R p, ((p : ℤ) - r) ^ k * legendreSym p (r : ℤ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.cast_sub (by
        have hh : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
        omega)]

private lemma pairM_three (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hmod : p % 4 = 3) :
    M p k = -∑ r ∈ R p, ((p : ℤ) - r) ^ k * legendreSym p (r : ℤ) := by
  have hprime : 1 < p := (Fact.out : p.Prime).one_lt
  calc
    M p k = ∑ r ∈ R p, ((p - r : ℕ) : ℤ) ^ k * legendreSym p ((p - r : ℕ) : ℤ) := by
      exact reflect_sum p hprime (fun r => (r : ℤ) ^ k * legendreSym p (r : ℤ))
    _ = ∑ r ∈ R p, -(((p - r : ℕ) : ℤ) ^ k * legendreSym p (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [chi_reflect_three p hp hmod r hr]
      ring
    _ = -∑ r ∈ R p, ((p - r : ℕ) : ℤ) ^ k * legendreSym p (r : ℤ) := by
      rw [Finset.sum_neg_distrib]
    _ = -∑ r ∈ R p, ((p : ℤ) - r) ^ k * legendreSym p (r : ℤ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.cast_sub (by
        have hh : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
        omega)]

private lemma expand_m1 (p : ℕ) [Fact p.Prime] :
    ∑ r ∈ R p, ((p : ℤ) - r) * legendreSym p (r : ℤ) =
      (p : ℤ) * M p 0 - M p 1 := by
  classical
  calc
    _ = ∑ r ∈ R p, ((p : ℤ) * legendreSym p (r : ℤ) -
          (r : ℤ) * legendreSym p (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (p : ℤ) * M p 0 - M p 1 := by
      simp only [Finset.sum_sub_distrib]
      rw [← Finset.mul_sum]
      simp [M]

private lemma expand_m2 (p : ℕ) [Fact p.Prime] :
    ∑ r ∈ R p, ((p : ℤ) - r) ^ 2 * legendreSym p (r : ℤ) =
      (p : ℤ) ^ 2 * M p 0 - 2 * (p : ℤ) * M p 1 + M p 2 := by
  classical
  calc
    _ = ∑ r ∈ R p, ((p : ℤ) ^ 2 * legendreSym p (r : ℤ) -
          2 * (p : ℤ) * ((r : ℤ) * legendreSym p (r : ℤ)) +
          (r : ℤ) ^ 2 * legendreSym p (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (p : ℤ) ^ 2 * M p 0 - 2 * (p : ℤ) * M p 1 + M p 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp [M, pow_one]

private lemma expand_m3 (p : ℕ) [Fact p.Prime] :
    ∑ r ∈ R p, ((p : ℤ) - r) ^ 3 * legendreSym p (r : ℤ) =
      (p : ℤ) ^ 3 * M p 0 - 3 * (p : ℤ) ^ 2 * M p 1 +
        3 * (p : ℤ) * M p 2 - M p 3 := by
  classical
  calc
    _ = ∑ r ∈ R p, ((p : ℤ) ^ 3 * legendreSym p (r : ℤ) -
          3 * (p : ℤ) ^ 2 * ((r : ℤ) * legendreSym p (r : ℤ)) +
          3 * (p : ℤ) * ((r : ℤ) ^ 2 * legendreSym p (r : ℤ)) -
          (r : ℤ) ^ 3 * legendreSym p (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (p : ℤ) ^ 3 * M p 0 - 3 * (p : ℤ) ^ 2 * M p 1 +
          3 * (p : ℤ) * M p 2 - M p 3 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp [M, pow_one]

private lemma expand_m4 (p : ℕ) [Fact p.Prime] :
    ∑ r ∈ R p, ((p : ℤ) - r) ^ 4 * legendreSym p (r : ℤ) =
      (p : ℤ) ^ 4 * M p 0 - 4 * (p : ℤ) ^ 3 * M p 1 +
        6 * (p : ℤ) ^ 2 * M p 2 - 4 * (p : ℤ) * M p 3 + M p 4 := by
  classical
  calc
    _ = ∑ r ∈ R p, ((p : ℤ) ^ 4 * legendreSym p (r : ℤ) -
          4 * (p : ℤ) ^ 3 * ((r : ℤ) * legendreSym p (r : ℤ)) +
          6 * (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 * legendreSym p (r : ℤ)) -
          4 * (p : ℤ) * ((r : ℤ) ^ 3 * legendreSym p (r : ℤ)) +
          (r : ℤ) ^ 4 * legendreSym p (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (p : ℤ) ^ 4 * M p 0 - 4 * (p : ℤ) ^ 3 * M p 1 +
          6 * (p : ℤ) ^ 2 * M p 2 - 4 * (p : ℤ) * M p 3 + M p 4 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp [M, pow_one]

private lemma m0_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : M p 0 = 0 := by
  simpa [M, R] using chi_sum_zero p hp

private lemma m1_zero_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hmod : p % 4 = 1) :
    M p 1 = 0 := by
  have hpair := pairM_one p 1 hp hmod
  have hexp := expand_m1 p
  have hpair' : M p 1 = ∑ r ∈ R p, ((p : ℤ) - r) * legendreSym p (r : ℤ) := by
    simpa only [pow_one] using hpair
  have heq : M p 1 = (p : ℤ) * M p 0 - M p 1 := hpair'.trans hexp
  have hm0 := m0_zero p hp
  nlinarith [heq, hm0]

private lemma sum_r_twice (p : ℕ) (hp : 1 < p) :
    2 * (∑ r ∈ R p, (r : ℤ)) = (p : ℤ) * ((p : ℤ) - 1) := by
  classical
  let T : ℤ := ∑ r ∈ R p, (r : ℤ)
  have hreflectNat := reflect_sum p hp (fun r => (r : ℤ))
  have hreflect : T = ∑ r ∈ R p, ((p : ℤ) - r) := by
    dsimp [T] at *
    calc
      (∑ r ∈ R p, (r : ℤ)) = ∑ r ∈ R p, ((p - r : ℕ) : ℤ) := hreflectNat
      _ = ∑ r ∈ R p, ((p : ℤ) - r) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Nat.cast_sub (by
          have hh : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
          omega)]
  have hsum : T + T = ∑ r ∈ R p, ((r : ℤ) + ((p : ℤ) - r)) := by
    calc
      T + T = T + ∑ r ∈ R p, ((p : ℤ) - r) := congrArg (T + ·) hreflect
      _ = (∑ r ∈ R p, (r : ℤ)) + ∑ r ∈ R p, ((p : ℤ) - r) := by rfl
      _ = ∑ r ∈ R p, ((r : ℤ) + ((p : ℤ) - r)) := by rw [← Finset.sum_add_distrib]
  have hconst : (∑ r ∈ R p, ((r : ℤ) + ((p : ℤ) - r))) =
      (p : ℤ) * ((p : ℤ) - 1) := by
    calc
      _ = ∑ _r ∈ R p, (p : ℤ) := by
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = (p : ℤ) * ((p : ℤ) - 1) := by
        rw [Finset.sum_const, Int.nsmul_eq_mul]
        simp [R, Nat.card_Icc, hp]
        rw [Nat.cast_sub (by omega)]
        ring
  calc
    2 * (∑ r ∈ R p, (r : ℤ)) = T + T := by simp [T]; ring
    _ = ∑ r ∈ R p, ((r : ℤ) + ((p : ℤ) - r)) := hsum
    _ = (p : ℤ) * ((p : ℤ) - 1) := hconst

/-- **Exercise 7(a)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then
`∑_{r=1}^{p-1} r·(r | p) = 0`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r = 0 := by
  have h := m1_zero_one p hp h1
  simpa [M, R, pow_one] using h

/-- **Exercise 7(b)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then the sum of the quadratic
residues `r` in `{1, …, p-1}` (those `r` with `(r | p) = 1`) is `p(p-1)/4`:
`∑_{r=1, (r|p)=1}^{p-1} r = p(p-1)/4`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    ∑ r ∈ (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => legendreSym p (r : ℤ) = 1),
        (r : ℤ) =
      (p : ℤ) * (p - 1) / 4 := by
  classical
  let Q := (R p).filter (fun r : ℕ => legendreSym p (r : ℤ) = 1)
  let T : ℤ := ∑ r ∈ R p, (r : ℤ)
  have hm1 : M p 1 = 0 := by
    simpa [M, R, pow_one] using statement_a p hp h1
  have hdouble : 2 * (∑ r ∈ Q, (r : ℤ)) =
      ∑ r ∈ R p, (legendreSym p (r : ℤ) + 1) * (r : ℤ) := by
    calc
      2 * (∑ r ∈ Q, (r : ℤ)) = ∑ r ∈ Q, 2 * (r : ℤ) := by rw [Finset.mul_sum]
      _ = ∑ r ∈ R p, if legendreSym p (r : ℤ) = 1 then 2 * (r : ℤ) else 0 := by
        simpa [Q] using (Finset.sum_filter (s := R p)
          (p := fun r : ℕ => legendreSym p (r : ℤ) = 1) (f := fun r => 2 * (r : ℤ)))
      _ = ∑ r ∈ R p, (legendreSym p (r : ℤ) + 1) * (r : ℤ) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : 1 ≤ r ∧ r ≤ p - 1 := Finset.mem_Icc.mp hr
        have hnonzero : (r : ZMod p) ≠ 0 := by
          intro he
          have hv := congrArg ZMod.val he
          have hrlt : r < p := Nat.lt_of_le_pred (by omega) hr'.2
          rw [ZMod.val_cast_of_lt hrlt] at hv
          simp at hv
          omega
        have hchi := legendreSym.eq_one_or_neg_one p (a := (r : ℤ)) (by
          simpa [Int.cast_natCast, legendreSym] using hnonzero)
        rcases hchi with hchi | hchi
        · simp [hchi]
        · simp [hchi]
  have hsum : 2 * (∑ r ∈ Q, (r : ℤ)) = M p 1 + T := by
    calc
      _ = ∑ r ∈ R p, ((r : ℤ) * legendreSym p (r : ℤ) + (r : ℤ)) := by
        rw [hdouble]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = M p 1 + T := by simp [M, T, Finset.sum_add_distrib, pow_one]
  have h2sum := sum_r_twice p (Fact.out : 1 < p)
  have h2Q : 2 * (∑ r ∈ Q, (r : ℤ)) = T := by
    rw [hm1] at hsum
    dsimp [T] at hsum ⊢
    nlinarith [hsum]
  have h4Q : 4 * (∑ r ∈ Q, (r : ℤ)) = (p : ℤ) * ((p : ℤ) - 1) := by
    dsimp [T] at h2Q
    nlinarith [h2Q, h2sum]
  have hdiv : ((p : ℤ) * ((p : ℤ) - 1)) / 4 = ∑ r ∈ Q, (r : ℤ) :=
    Int.ediv_eq_of_eq_mul_left (by norm_num) (by nlinarith [h4Q])
  simpa [Q, R, Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)] using hdiv.symm

/-- **Exercise 7(c)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 3 (mod 4)` then
`∑_{r=1}^{p-1} r²·(r | p) = p·∑_{r=1}^{p-1} r·(r | p)`. -/
theorem statement_c (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r =
      (p : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r := by
  have hpair := pairM_three p 2 hp h3
  have hpair' : M p 2 = -∑ r ∈ R p, ((p : ℤ) - r) ^ 2 * legendreSym p (r : ℤ) := by
    simpa only [pow_two] using hpair
  have hexp := expand_m2 p
  have heq : M p 2 = -((p : ℤ) ^ 2 * M p 0 - 2 * (p : ℤ) * M p 1 + M p 2) := by
    calc
      M p 2 = -∑ r ∈ R p, ((p : ℤ) - r) ^ 2 * legendreSym p (r : ℤ) := hpair'
      _ = -((p : ℤ) ^ 2 * M p 0 - 2 * (p : ℤ) * M p 1 + M p 2) := by rw [hexp]
  have hm0 := m0_zero p hp
  have hresult : M p 2 = (p : ℤ) * M p 1 := by
    nlinarith [heq, hm0]
  simpa [M, R, pow_one, pow_two] using hresult

/-- **Exercise 7(d)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then
`∑_{r=1}^{p-1} r³·(r | p) = (3/2)·p·∑_{r=1}^{p-1} r²·(r | p)`.

Formalization: stated in cleared-denominator form
`2·∑ r³(r|p) = 3p·∑ r²(r|p)` to avoid rational division (equivalent to Apostol's). -/
theorem statement_d (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    (2 : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 3 * legendreSym p r =
      3 * (p : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r := by
  have hpair := pairM_one p 3 hp h1
  have hpair' : M p 3 = ∑ r ∈ R p, ((p : ℤ) - r) ^ 3 * legendreSym p (r : ℤ) := by
    simpa only [pow_succ, pow_one] using hpair
  have hexp := expand_m3 p
  have heq : M p 3 = (p : ℤ) ^ 3 * M p 0 - 3 * (p : ℤ) ^ 2 * M p 1 +
      3 * (p : ℤ) * M p 2 - M p 3 := hpair'.trans hexp
  have hm0 := m0_zero p hp
  have hm1 := m1_zero_one p hp h1
  have hresult : 2 * M p 3 = 3 * (p : ℤ) * M p 2 := by
    linear_combination heq + (p : ℤ) ^ 3 * hm0 - 3 * (p : ℤ) ^ 2 * hm1
  simpa [M, R, pow_one, pow_two, pow_succ] using hresult

/-- **Exercise 7(e)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 3 (mod 4)` then
`∑_{r=1}^{p-1} r⁴·(r | p) = 2p·∑_{r=1}^{p-1} r³·(r | p) - p²·∑_{r=1}^{p-1} r²·(r | p)`. -/
theorem statement_e (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 4 * legendreSym p r =
      2 * (p : ℤ) * (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 3 * legendreSym p r)
        - (p : ℤ) ^ 2 * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r := by
  have hpair := pairM_three p 4 hp h3
  have hpair' : M p 4 = -∑ r ∈ R p, ((p : ℤ) - r) ^ 4 * legendreSym p (r : ℤ) := by
    simpa only [pow_succ] using hpair
  have hexp := expand_m4 p
  have heq : M p 4 = -((p : ℤ) ^ 4 * M p 0 - 4 * (p : ℤ) ^ 3 * M p 1 +
      6 * (p : ℤ) ^ 2 * M p 2 - 4 * (p : ℤ) * M p 3 + M p 4) := by
    calc
      M p 4 = -∑ r ∈ R p, ((p : ℤ) - r) ^ 4 * legendreSym p (r : ℤ) := hpair'
      _ = -((p : ℤ) ^ 4 * M p 0 - 4 * (p : ℤ) ^ 3 * M p 1 +
          6 * (p : ℤ) ^ 2 * M p 2 - 4 * (p : ℤ) * M p 3 + M p 4) := by rw [hexp]
  have hm0 := m0_zero p hp
  have hc : M p 2 = (p : ℤ) * M p 1 := by
    simpa [M, R, pow_one, pow_two] using statement_c p hp h3
  have htwice : 2 * (M p 4 - 2 * (p : ℤ) * M p 3 + (p : ℤ) ^ 2 * M p 2) = 0 := by
    linear_combination heq - (p : ℤ) ^ 4 * hm0 - 4 * (p : ℤ) ^ 2 * hc
  have hresult : M p 4 = 2 * (p : ℤ) * M p 3 - (p : ℤ) ^ 2 * M p 2 := by
    nlinarith [htwice]
  simpa [M, R, pow_one, pow_two, pow_succ] using hresult

end Apostol_Ch9_Ex7
