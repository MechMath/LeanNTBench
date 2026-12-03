/- @problem
id:          NT-0049
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex9.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/58
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 9 -/




namespace Apostol_Ch9_Ex9

/-- The Gauss sum `G(n, χ)` associated with the quadratic character `χ(m) = (m | p)`:
`G(n, χ) = ∑_{m mod p} χ(m) · e^{2π i m n / p} = ∑_{m=0}^{p-1} (m | p)·e^{2π i m n / p}`. -/
noncomputable def gaussSumChi (p : ℕ) [Fact p.Prime] (n : ℤ) : ℂ :=
  ∑ m ∈ Finset.range p,
    (legendreSym p m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * n / p)

/-- The quadratic Gauss sum `G(n; p) = ∑_{r=1}^{p} e^{2π i n r² / p}` (Apostol, Ex. 8.16). -/
noncomputable def quadGaussSum (n : ℤ) (p : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 p, Complex.exp (2 * Real.pi * Complex.I * n * (r : ℂ) ^ 2 / p)

/-- **Exercise 9** (Apostol Ch.9, Ex. 9).
If `p` is an odd prime, let `χ(n) = (n | p)`.  Then, provided `(n, p) = 1`
(equivalently `p ∤ n`), the Gauss sum `G(n, χ)` associated with `χ` equals the
quadratic Gauss sum `G(n; p)`:
`G(n, χ) = ∑_{m mod p} χ(m) e^{2π i m n / p} = ∑_{r=1}^{p} e^{2π i n r² / p} = G(n; p)`. -/
private noncomputable def phase (p : ℕ) (n : ℤ) (m : ℕ) : ℂ :=
  Complex.exp ((m : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I) / p)

private lemma phase_mul_form (p : ℕ) (n : ℤ) (m : ℕ) :
    phase p n m = Complex.exp (2 * Real.pi * Complex.I * m * n / p) := by
  simp only [phase]
  congr 1
  ring

private lemma phase_sq_form (p : ℕ) (n : ℤ) (m : ℕ) :
    phase p n (m ^ 2) = Complex.exp (2 * Real.pi * Complex.I * n * (m : ℂ) ^ 2 / p) := by
  rw [phase_mul_form]
  congr 1
  push_cast
  ring

private lemma phase_period_at_p (p : ℕ) [Fact p.Prime] (n : ℤ) :
    phase p n p = 1 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [phase]
  have he : (p : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I) / p =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hp]
  rw [he]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma phase_as_pow (p : ℕ) (n : ℤ) (m : ℕ) :
    phase p n m = (phase p n 1) ^ m := by
  rw [phase, phase]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma phase_power_p (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (phase p n 1) ^ p = 1 := by
  rw [← phase_as_pow]
  exact phase_period_at_p p n

private lemma phase_mod (p : ℕ) [Fact p.Prime] (n : ℤ) (m : ℕ) :
    phase p n (m % p) = phase p n m := by
  calc
    phase p n (m % p) = (phase p n 1) ^ (m % p) := phase_as_pow p n (m % p)
    _ = (phase p n 1) ^ (m % p) * (phase p n 1) ^ (p * (m / p)) := by
      rw [pow_mul, phase_power_p, one_pow, mul_one]
    _ = (phase p n 1) ^ (m % p + p * (m / p)) := by rw [← pow_add]
    _ = (phase p n 1) ^ m := by rw [Nat.mod_add_div]
    _ = phase p n m := (phase_as_pow p n m).symm

private lemma sum_range_shift (p : ℕ) (f : ℕ → ℂ) (hfp : f p = f 0) :
    (∑ m ∈ Finset.range p, f (m + 1)) = (∑ m ∈ Finset.range p, f m) := by
  have hs := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ f p)
  have hs' : (∑ m ∈ Finset.range p, f (m + 1)) + f 0 =
      (∑ m ∈ Finset.range p, f m) + f p := by simpa using hs
  rw [hfp] at hs'
  exact add_right_cancel hs'

private lemma sum_Icc_as_range (p : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 p, f m) = (∑ m ∈ Finset.range p, f (m + 1)) := by
  have hIcc : Finset.Icc 1 p = Finset.Ico 1 (p + 1) := by
    ext m
    simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private lemma sum_range_toZMod (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) :
    (∑ m ∈ Finset.range p, f (m : ZMod p)) = (∑ x : ZMod p, f x) := by
  refine Finset.sum_bij (s := Finset.range p) (t := Finset.univ)
    (f := fun m : ℕ => f (m : ZMod p)) (g := f)
    (fun m hm => (m : ZMod p)) ?_ ?_ ?_ ?_
  · intro m hm
    simp
  · intro m hm k hk hmk
    have hm' : m < p := Finset.mem_range.mp hm
    have hk' : k < p := Finset.mem_range.mp hk
    have hval := congrArg ZMod.val hmk
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hk'] using hval
  · intro x hx
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, by simp⟩
  · intro m hm
    rfl

private lemma phase_sq_val (p : ℕ) [Fact p.Prime] (n : ℤ) (x : ZMod p) :
    phase p n (x.val ^ 2) = phase p n (x ^ 2).val := by
  rw [show x ^ 2 = x * x by ring, ZMod.val_mul, pow_two]
  exact (phase_mod p n (x.val * x.val)).symm

private lemma square_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℤ) :
    (∑ x : ZMod p, phase p n (x.val ^ 2)) =
      (∑ y : ZMod p, ((legendreSym p (y.val : ℤ) : ℂ) + 1) * phase p n y.val) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let roots (y : ZMod p) : Finset (ZMod p) := Finset.univ.filter (fun x => x ^ 2 = y)
  have hcard (y : ZMod p) : ((roots y).card : ℂ) =
      (legendreSym p (y.val : ℤ) : ℂ) + 1 := by
    have hset : roots y = {x : ZMod p | x ^ 2 = (y.val : ℤ)}.toFinset := by
      ext x
      simp [roots, ZMod.natCast_val]
    rw [hset]
    exact_mod_cast (legendreSym.card_sqrts (p := p) hp (y.val : ℤ))
  have hinner (y : ZMod p) :
      (∑ x ∈ roots y, phase p n (x ^ 2).val) =
        ((legendreSym p (y.val : ℤ) : ℂ) + 1) * phase p n y.val := by
    calc
      _ = ∑ x ∈ roots y, phase p n y.val := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ^ 2 = y := by simpa [roots] using hx
        rw [hx']
      _ = _ := by
        rw [Finset.sum_const]
        simp [hcard]

  calc
    _ = (∑ x : ZMod p, phase p n (x ^ 2).val) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact phase_sq_val p n x
    _ = ∑ y : ZMod p, ∑ x ∈ roots y, phase p n (x ^ 2).val := by
      symm
      simpa [roots] using (Finset.sum_fiberwise (Finset.univ : Finset (ZMod p))
        (fun x : ZMod p => x ^ 2) (fun x => phase p n (x ^ 2).val))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hinner y

private lemma phase_sum_zero (p : ℕ) [Fact p.Prime] (n : ℤ)
    (hn : (n : ZMod p) ≠ 0) :
    (∑ m ∈ Finset.range p, phase p n m) = 0 := by
  let q : ℂ := phase p n 1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hqpow : q ^ p = 1 := by
    rw [show q = phase p n 1 by rfl, phase]
    rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_one, one_mul]
    have he : (p : ℂ) * ((n : ℂ) * (2 * Real.pi * Complex.I) / p) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hp0]
    rw [he]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have hqne : q ≠ 1 := by
    intro hq
    have hk := (Complex.exp_eq_one_iff.mp (show Complex.exp
      ((1 : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I) / p) = 1 by
        simpa [q, phase] using hq))
    obtain ⟨k, hk⟩ := hk
    have hfac : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hmul : (n : ℂ) = (k : ℂ) * p := by
      have ht : (n : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) / p =
          (k : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) := by
        simpa [mul_assoc] using hk
      field_simp [hp0] at ht
      simpa [mul_comm] using ht
    have hdiv : (n : ℤ) = k * p := by exact_mod_cast hmul
    apply hn
    rw [hdiv]
    simp
  have hsumShift :
      (∑ m ∈ Finset.range p, q ^ (m + 1)) + 1 =
        (∑ m ∈ Finset.range p, q ^ m) + q ^ p := by
    calc
      _ = ∑ m ∈ Finset.range (p + 1), q ^ m := by
        simpa [pow_zero] using (Finset.sum_range_succ' (fun m : ℕ => q ^ m) p).symm
      _ = _ := Finset.sum_range_succ (fun m : ℕ => q ^ m) p
  have hmul : (∑ m ∈ Finset.range p, q ^ (m + 1)) =
      q * (∑ m ∈ Finset.range p, q ^ m) := by
    rw [show (fun m : ℕ => q ^ (m + 1)) = (fun m => q * q ^ m) by
      funext m; rw [pow_succ]; ring]
    rw [Finset.mul_sum]
  have hS : (∑ m ∈ Finset.range p, q ^ m) = 0 := by
    have heq := hsumShift
    rw [hmul, hqpow] at heq
    have heq' : q * (∑ m ∈ Finset.range p, q ^ m) =
        (∑ m ∈ Finset.range p, q ^ m) := add_right_cancel heq
    have hz : (q - 1) * (∑ m ∈ Finset.range p, q ^ m) = 0 := by
      calc
        _ = q * (∑ m ∈ Finset.range p, q ^ m) - (∑ m ∈ Finset.range p, q ^ m) := by ring
        _ = 0 := sub_eq_zero.mpr heq'
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim ((sub_ne_zero.mpr hqne) h)
    · exact h
  calc
    _ = ∑ m ∈ Finset.range p, q ^ m := by
      apply Finset.sum_congr rfl
      intro m hm
      simpa [q] using phase_as_pow p n m
    _ = 0 := hS

theorem statement (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℤ) (hn : (n : ZMod p) ≠ 0) :
    gaussSumChi p n = quadGaussSum n p := by
  have hchi : gaussSumChi p n =
      (∑ x : ZMod p, (legendreSym p (x.val : ℤ) : ℂ) * phase p n x.val) := by
    unfold gaussSumChi
    simp_rw [← phase_mul_form p n]
    let f : ZMod p → ℂ := fun x =>
      (legendreSym p (x.val : ℤ) : ℂ) * phase p n x.val
    calc
      (∑ m ∈ Finset.range p,
          (legendreSym p m : ℂ) * phase p n m) =
          (∑ m ∈ Finset.range p, f (m : ZMod p)) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hv : ((m : ZMod p).val : ℕ) = m := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
        change (legendreSym p (m : ℤ) : ℂ) * phase p n m =
          (legendreSym p (((m : ZMod p).val : ℕ) : ℤ) : ℂ) *
            phase p n (m : ZMod p).val
        rw [hv]
      _ = ∑ x : ZMod p, f x := sum_range_toZMod p f
      _ = _ := rfl
  have hpp : phase p n (p ^ 2) = 1 := by
    rw [phase_as_pow, pow_two, pow_mul, phase_power_p, one_pow]
  have hshift : phase p n (p ^ 2) = phase p n (0 ^ 2) := by
    simpa [phase] using hpp
  have hquad : quadGaussSum n p =
      (∑ x : ZMod p, phase p n (x.val ^ 2)) := by
    unfold quadGaussSum
    simp_rw [← phase_sq_form p n]
    rw [sum_Icc_as_range]
    calc
      (∑ r ∈ Finset.range p, phase p n ((r + 1) ^ 2)) =
          (∑ r ∈ Finset.range p, phase p n (r ^ 2)) :=
        sum_range_shift p (fun r => phase p n (r ^ 2)) hshift
      _ = ∑ r ∈ Finset.range p,
          phase p n (((r : ZMod p).val) ^ 2) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      _ = ∑ x : ZMod p, phase p n (x.val ^ 2) :=
        sum_range_toZMod p (fun x : ZMod p => phase p n (x.val ^ 2))
  have hzero : (∑ x : ZMod p, phase p n x.val) = 0 := by
    have hconv : (∑ m ∈ Finset.range p, phase p n m) =
        (∑ x : ZMod p, phase p n x.val) := by
      calc
        _ = ∑ m ∈ Finset.range p, phase p n ((m : ZMod p).val) := by
          apply Finset.sum_congr rfl
          intro m hm
          simpa [ZMod.val_natCast] using (phase_mod p n m).symm
        _ = _ := sum_range_toZMod p (fun x : ZMod p => phase p n x.val)
    rw [← hconv]
    exact phase_sum_zero p n hn
  have hsplit :
      (∑ y : ZMod p, ((legendreSym p (y.val : ℤ) : ℂ) + 1) * phase p n y.val) =
        (∑ y : ZMod p, (legendreSym p (y.val : ℤ) : ℂ) * phase p n y.val) +
          (∑ y : ZMod p, phase p n y.val) := by
    calc
      _ = ∑ y : ZMod p,
          ((legendreSym p (y.val : ℤ) : ℂ) * phase p n y.val + phase p n y.val) := by
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = _ := Finset.sum_add_distrib
  calc
    gaussSumChi p n =
        (∑ y : ZMod p, (legendreSym p (y.val : ℤ) : ℂ) * phase p n y.val) := hchi
    _ = quadGaussSum n p := by
      rw [hquad, square_sum p hp n, hsplit, hzero]
      ring

end Apostol_Ch9_Ex9
