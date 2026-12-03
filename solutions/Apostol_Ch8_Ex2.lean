import Mathlib

set_option autoImplicit false

open scoped Real

namespace Apostol_Ch8_Ex2

open Classical in
noncomputable def saw (x : ℝ) : ℝ :=
  if (∃ z : ℤ, (z : ℝ) = x) then 0 else x - ⌊x⌋ - 1 / 2

private lemma sum_cos_root (n j : ℕ) (hn : 0 < n) (hj : 0 < j) (hjn : j < n) :
    ∑ m ∈ Finset.Icc 1 (n - 1), Real.cos (2 * Real.pi * (j : ℝ) * m / n) = -1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hne : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hj.ne' hjn
  have hp : (ζ ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : ∑ m ∈ Finset.range n, (ζ ^ j) ^ m = 0 := by
    have hz : (1 - ζ ^ j) * ∑ m ∈ Finset.range n, (ζ ^ j) ^ m = 0 := by
      rw [mul_neg_geom_sum, hp, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hcos (m : ℕ) :
      Real.cos (2 * Real.pi * (j : ℝ) * m / n) = ((ζ ^ j) ^ m).re := by
    rw [← pow_mul, show ζ ^ (j * m) = Complex.exp ((j * m : ℕ) *
      (2 * Real.pi * Complex.I / n)) by simp [ζ, ← Complex.exp_nat_mul]]
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 1
    push_cast
    ring
  have hset : insert 0 (Finset.Icc 1 (n - 1)) = Finset.range n := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [← hset, Finset.sum_insert (by simp)] at hsum
  simp only [pow_zero] at hsum
  have hreal := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.re_sum] at hreal
  simp_rw [← hcos] at hreal
  linarith

private lemma cot_sin_step (x y : ℝ) (hy : Real.sin y ≠ 0) :
    Real.cos y / Real.sin y *
      (Real.sin (x + 2 * y) - Real.sin x) =
      Real.cos x + Real.cos (x + 2 * y) := by
  rw [Real.sin_sub_sin, Real.cos_add_cos]
  have h₁ : (x + 2 * y - x) / 2 = y := by ring
  have h₂ : (x + 2 * y + x) / 2 = x + y := by ring
  have h₃ : (x + (x + 2 * y)) / 2 = x + y := by ring
  have h₄ : (x - (x + 2 * y)) / 2 = -y := by ring
  rw [h₁, h₂, h₃, h₄, Real.cos_neg]
  field_simp

private noncomputable def cotSum (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (n - 1),
    (Real.cos (Real.pi * m / n) / Real.sin (Real.pi * m / n)) *
      Real.sin (2 * Real.pi * (k : ℝ) * m / n)

private lemma cotSum_step (n k : ℕ) (hn : 0 < n) :
    cotSum n (k + 1) - cotSum n k =
      (∑ m ∈ Finset.Icc 1 (n - 1), Real.cos (2 * Real.pi * (k : ℝ) * m / n)) +
      (∑ m ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * m / n)) := by
  unfold cotSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmlo : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hmhi : m < n := by have := (Finset.mem_Icc.mp hm).2; omega
  have hypos : 0 < Real.pi * m / n := by positivity
  have hylt : Real.pi * m / n < Real.pi := by
    apply (div_lt_iff₀ (by exact_mod_cast hn)).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hmhi) Real.pi_pos
  have hy : Real.sin (Real.pi * m / n) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hypos hylt).ne'
  have ha : (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * m / n) =
      (2 * Real.pi * (k : ℝ) * m / n) + 2 * (Real.pi * m / n) := by
    push_cast
    ring
  rw [ha]
  convert cot_sin_step (2 * Real.pi * (k : ℝ) * m / n) (Real.pi * m / n) hy using 1
  ring

private lemma sum_cos_zero (n : ℕ) (hn : 1 < n) :
    ∑ m ∈ Finset.Icc 1 (n - 1),
      Real.cos (2 * Real.pi * (0 : ℝ) * m / n) = (n : ℝ) - 1 := by
  simp only [mul_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const]
  simp only [Nat.card_Icc]
  have h : n - 1 + 1 - 1 = n - 1 := by omega
  rw [h]
  simp [Nat.cast_sub (by omega : 1 ≤ n)]

private lemma cotSum_zero (n : ℕ) : cotSum n 0 = 0 := by
  simp [cotSum]

private lemma cotSum_nat (n k : ℕ) (hn : 0 < n) (hk : k < n) :
    cotSum n k = if k = 0 then 0 else (n : ℝ) - 2 * k := by
  induction k with
  | zero => simp [cotSum_zero]
  | succ k ih =>
      have hn2 : 1 < n := by omega
      have hk' : k < n := by omega
      have hstep := cotSum_step n k hn
      have hnext := sum_cos_root n (k + 1) hn (by omega) (by omega)
      have hcur : (∑ m ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (k : ℝ) * m / n)) =
          if k = 0 then (n : ℝ) - 1 else -1 := by
        split_ifs with hzero
        · subst k
          simpa using sum_cos_zero n hn2
        · exact sum_cos_root n k hn (by omega) hk'
      rw [hcur, hnext, ih hk'] at hstep
      simp only [Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hzero : k = 0
      · subst k
        simp only [↓reduceIte, sub_zero] at hstep
        norm_num at hstep ⊢
        linarith
      · simp only [if_neg hzero] at hstep
        linarith

private lemma saw_add_int (x : ℝ) (q : ℤ) : saw (x + q) = saw x := by
  classical
  simp only [saw]
  have hiff : (∃ z : ℤ, (z : ℝ) = x + q) ↔ ∃ z : ℤ, (z : ℝ) = x := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z - q, by push_cast; linarith⟩
    · rintro ⟨z, hz⟩
      exact ⟨z + q, by push_cast; linarith⟩
  by_cases hx : ∃ z : ℤ, (z : ℝ) = x
  · simp [hiff.mpr hx, hx]
  · simp only [if_neg (mt hiff.mp hx), if_neg hx]
    rw [Int.floor_add_intCast]
    push_cast
    ring

private lemma saw_small (n r : ℕ) (hn : 0 < n) (hr : r < n) :
    saw ((r : ℝ) / n) = if r = 0 then 0 else (r : ℝ) / n - 1 / 2 := by
  by_cases hzero : r = 0
  · subst r
    simp [saw]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hzero
    have hxpos : 0 < (r : ℝ) / n := by positivity
    have hxlt : (r : ℝ) / n < 1 := by
      exact (div_lt_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hr)
    have hfloor : ⌊(r : ℝ) / n⌋ = (0 : ℤ) :=
      Int.floor_eq_zero_iff.mpr ⟨hxpos.le, hxlt⟩
    have hnonint : ¬∃ z : ℤ, (z : ℝ) = (r : ℝ) / n := by
      rintro ⟨z, hz⟩
      have hz0 : z = 0 := by
        have h := congrArg Int.floor hz
        simpa [hfloor] using h
      subst z
      norm_num at hz
      linarith
    simp [saw, hzero, hnonint, hfloor]

private lemma integer_remainder (k : ℤ) (n : ℕ) (hn : 0 < n) :
    let r := (k % (n : ℤ)).toNat
    let q := k / (n : ℤ)
    r < n ∧ ((r : ℝ) + (n : ℝ) * (q : ℝ) = (k : ℝ)) := by
  dsimp
  have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  have hrlt : (k % (n : ℤ)).toNat < n := by omega
  refine ⟨hrlt, ?_⟩
  have hdecomp : ((k % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (k / (n : ℤ)) = k := by
    simpa [Int.toNat_of_nonneg hnonneg, mul_comm] using Int.emod_add_ediv_mul k (n : ℤ)
  exact_mod_cast hdecomp

private lemma saw_mod (k : ℤ) (n : ℕ) (hn : 0 < n) :
    saw ((k : ℝ) / n) = saw (((k % (n : ℤ)).toNat : ℝ) / n) := by
  obtain ⟨hrlt, hdecomp⟩ := integer_remainder k n hn
  have hx : (k : ℝ) / n = ((k % (n : ℤ)).toNat : ℝ) / n +
      ((k / (n : ℤ) : ℤ) : ℝ) := by
    rw [← hdecomp]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  rw [hx, saw_add_int]

private lemma sin_mod (k : ℤ) (n m : ℕ) (hn : 0 < n) :
    Real.sin (2 * Real.pi * (k : ℝ) * m / n) =
      Real.sin (2 * Real.pi * ((k % (n : ℤ)).toNat : ℝ) * m / n) := by
  obtain ⟨hrlt, hdecomp⟩ := integer_remainder k n hn
  have ha : 2 * Real.pi * (k : ℝ) * m / n =
      2 * Real.pi * ((k % (n : ℤ)).toNat : ℝ) * m / n +
        (((k / (n : ℤ) : ℤ) * (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hdecomp]
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  rw [ha, Real.sin_add_int_mul_two_pi]

/-- Apostol, Introduction to Analytic Number Theory, Chapter 8, Exercise 2. -/
theorem statement (k : ℤ) (n : ℕ) (hn : 0 < n) :
    saw ((k : ℝ) / (n : ℝ))
      = -(1 / (2 * (n : ℝ))) *
          ∑ m ∈ Finset.Icc 1 (n - 1),
            (Real.cos (π * m / n) / Real.sin (π * m / n)) *
              Real.sin (2 * π * (k : ℝ) * m / n) := by
  let r : ℕ := (k % (n : ℤ)).toNat
  have hr : r < n := (integer_remainder k n hn).1
  have hsaw : saw ((k : ℝ) / n) = saw ((r : ℝ) / n) := saw_mod k n hn
  have hsum : (∑ m ∈ Finset.Icc 1 (n - 1),
      (Real.cos (π * m / n) / Real.sin (π * m / n)) *
        Real.sin (2 * π * (k : ℝ) * m / n)) = cotSum n r := by
    unfold cotSum
    apply Finset.sum_congr rfl
    intro m hm
    rw [sin_mod k n m hn]
  rw [hsaw, saw_small n r hn hr, hsum, cotSum_nat n r hn hr]
  by_cases hzero : r = 0
  · simp [hzero]
  · simp only [if_neg hzero]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring

end Apostol_Ch8_Ex2
