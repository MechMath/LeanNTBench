import Mathlib

namespace JonesJones_Ex_10_25

private abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

private lemma eis_norm_nonneg (z : Eis) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

private lemma eis_norm_pos {z : Eis} (hz : z ≠ 0) : 0 < QuadraticAlgebra.norm z := by
  have hne : QuadraticAlgebra.norm z ≠ 0 := by
    intro h
    have hre : z.re = 0 := by
      rw [QuadraticAlgebra.norm_def] at h
      nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.im]
    have him : z.im = 0 := by
      rw [QuadraticAlgebra.norm_def] at h
      nlinarith [sq_nonneg (z.re - z.im)]
    exact hz (QuadraticAlgebra.ext hre him)
  exact lt_of_le_of_ne (eis_norm_nonneg z) (Ne.symm hne)

private lemma eis_norm_eq_zero_iff (z : Eis) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (eis_norm_pos hn).ne' h
  · rintro rfl
    simp

private lemma round_error_norm_lt_one (u v : ℚ) :
    (u - (round u : ℚ)) ^ 2 -
      (u - (round u : ℚ)) * (v - (round v : ℚ)) +
      (v - (round v : ℚ)) ^ 2 < 1 := by
  let r := u - (round u : ℚ)
  let s := v - (round v : ℚ)
  have hr := abs_sub_round u
  have hs := abs_sub_round v
  have hrlo : -(1 / 2 : ℚ) ≤ r := (abs_le.mp hr).1
  have hrhi : r ≤ (1 / 2 : ℚ) := (abs_le.mp hr).2
  have hslo : -(1 / 2 : ℚ) ≤ s := (abs_le.mp hs).1
  have hshi : s ≤ (1 / 2 : ℚ) := (abs_le.mp hs).2
  have hr2 : r ^ 2 ≤ 1 / 4 := by
    have h := mul_nonneg (show (0 : ℚ) ≤ 1 / 2 - r by linarith)
      (show (0 : ℚ) ≤ 1 / 2 + r by linarith)
    nlinarith
  have hs2 : s ^ 2 ≤ 1 / 4 := by
    have h := mul_nonneg (show (0 : ℚ) ≤ 1 / 2 - s by linarith)
      (show (0 : ℚ) ≤ 1 / 2 + s by linarith)
    nlinarith
  dsimp [r, s] at *
  nlinarith [sq_nonneg (r + s)]

private noncomputable def eisQuot (x y : Eis) : Eis :=
  ⟨round (((x * star y).re : ℚ) / ((QuadraticAlgebra.norm y : ℤ) : ℚ)),
   round (((x * star y).im : ℚ) / ((QuadraticAlgebra.norm y : ℤ) : ℚ))⟩

private noncomputable def eisRem (x y : Eis) : Eis := x - y * eisQuot x y

private lemma eis_norm_rem_identity (x y : Eis) :
    QuadraticAlgebra.norm y * QuadraticAlgebra.norm (eisRem x y) =
      QuadraticAlgebra.norm
        (x * star y - ((QuadraticAlgebra.norm y : ℤ) : Eis) * eisQuot x y) := by
  let n : ℤ := QuadraticAlgebra.norm y
  let q := eisQuot x y
  have hstar : star y * y = (n : Eis) := by
    simpa [n, mul_comm] using (QuadraticAlgebra.algebraMap_norm_eq_mul_star y).symm
  have hring : star y * eisRem x y =
      x * star y - (n : Eis) * q := by
    dsimp [eisRem, q]
    rw [mul_sub, ← mul_assoc, hstar, mul_comm (star y) x]
  calc
    n * QuadraticAlgebra.norm (eisRem x y) =
        QuadraticAlgebra.norm (star y) * QuadraticAlgebra.norm (eisRem x y) := by
          simp [n]
    _ = QuadraticAlgebra.norm (star y * eisRem x y) :=
      (map_mul QuadraticAlgebra.norm _ _).symm
    _ = QuadraticAlgebra.norm (x * star y - (n : Eis) * q) := by rw [hring]

private lemma eis_norm_scaled_error (z q : Eis) (n : ℤ) (hn : n ≠ 0) :
    ((QuadraticAlgebra.norm (z - (n : Eis) * q) : ℤ) : ℚ) =
      (n : ℚ) ^ 2 *
        (((z.re : ℚ) / n - q.re) ^ 2 -
          ((z.re : ℚ) / n - q.re) * ((z.im : ℚ) / n - q.im) +
          ((z.im : ℚ) / n - q.im) ^ 2) := by
  have hcoord : QuadraticAlgebra.norm (z - (n : Eis) * q) =
      (z.re - n * q.re) ^ 2 - (z.re - n * q.re) * (z.im - n * q.im) +
        (z.im - n * q.im) ^ 2 := by
    simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  rw [hcoord]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp

private lemma eis_norm_rem_lt (x : Eis) {y : Eis} (hy : y ≠ 0) :
    QuadraticAlgebra.norm (eisRem x y) < QuadraticAlgebra.norm y := by
  let n : ℤ := QuadraticAlgebra.norm y
  let z := x * star y
  let q := eisQuot x y
  let u : ℚ := (z.re : ℚ) / n
  let v : ℚ := (z.im : ℚ) / n
  have hnpos : 0 < n := eis_norm_pos hy
  have hn : n ≠ 0 := ne_of_gt hnpos
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hnqpos : (0 : ℚ) < n := by exact_mod_cast hnpos
  have herr : (u - (q.re : ℚ)) ^ 2 -
      (u - (q.re : ℚ)) * (v - (q.im : ℚ)) +
      (v - (q.im : ℚ)) ^ 2 < 1 := by
    simpa [u, v, q, eisQuot, z, n] using
      round_error_norm_lt_one ((z.re : ℚ) / n) ((z.im : ℚ) / n)
  have hident := eis_norm_rem_identity x y
  have hscaled := eis_norm_scaled_error z q n hn
  have heq : ((QuadraticAlgebra.norm (eisRem x y) : ℤ) : ℚ) =
      (n : ℚ) * ((u - (q.re : ℚ)) ^ 2 -
        (u - (q.re : ℚ)) * (v - (q.im : ℚ)) +
        (v - (q.im : ℚ)) ^ 2) := by
    apply (mul_left_cancel₀ hnq)
    have hidentq := congrArg (fun k : ℤ => (k : ℚ)) hident
    simpa [n, z, q, u, v, mul_assoc, pow_two] using hidentq.trans hscaled
  have hlt : ((QuadraticAlgebra.norm (eisRem x y) : ℤ) : ℚ) < (n : ℚ) := by
    rw [heq]
    nlinarith [mul_lt_mul_of_pos_left herr hnqpos]
  exact_mod_cast hlt

private lemma eis_norm_eq_one_iff (z : Eis) :
    QuadraticAlgebra.norm z = 1 ↔ IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  constructor
  · intro h
    rw [h]
    exact isUnit_one
  · intro h
    rcases (Int.isUnit_iff.mp h) with h | h
    · exact h
    · have hn := eis_norm_nonneg z
      omega

private lemma eis_norm_le_mul (x : Eis) {y : Eis} (hy : y ≠ 0) :
    QuadraticAlgebra.norm x ≤ QuadraticAlgebra.norm (x * y) := by
  rw [map_mul]
  have hny : 1 ≤ QuadraticAlgebra.norm y := eis_norm_pos hy
  nlinarith [eis_norm_nonneg x]

private noncomputable instance : EuclideanDomain Eis :=
  { (inferInstance : CommRing Eis), (inferInstance : Nontrivial Eis) with
    quotient := eisQuot
    remainder := eisRem
    quotient_zero := by
      intro a
      apply QuadraticAlgebra.ext <;> simp [eisQuot]
    quotient_mul_add_remainder_eq := fun a b => by simp [eisRem]
    r := fun a b => (QuadraticAlgebra.norm a).natAbs < (QuadraticAlgebra.norm b).natAbs
    r_wellFounded := (measure (Int.natAbs ∘ QuadraticAlgebra.norm)).wf
    remainder_lt := by
      intro a b hb
      have h := eis_norm_rem_lt a hb
      have h1 := eis_norm_nonneg (eisRem a b)
      have h2 := eis_norm_nonneg b
      omega
    mul_left_not_lt := by
      intro a b hb
      have h := eis_norm_le_mul a hb
      change ¬(QuadraticAlgebra.norm (a * b)).natAbs <
        (QuadraticAlgebra.norm a).natAbs
      have h1 := eis_norm_nonneg a
      have h2 := eis_norm_nonneg (a * b)
      omega }

private lemma exists_eisenstein_root (p : ℕ) (hp : p.Prime) (hpmod : p % 3 = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 + r + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ∣ p - 1 := by omega
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  letI : NeZero (p - 1) := ⟨hp1⟩
  letI : HasEnoughRootsOfUnity (ZMod p) 3 :=
    HasEnoughRootsOfUnity.of_dvd (ZMod p) hp3
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod p) 3
  have hpoly : ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      calc
        (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
        _ = 0 := by rw [hζ.pow_eq_one]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  refine ⟨ζ.val, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa using hpoly

private lemma eis_not_irreducible (p : ℕ) (hp : p.Prime) (hpmod : p % 3 = 1) :
    ¬ Irreducible (p : Eis) := by
  obtain ⟨r, hr⟩ := exists_eisenstein_root p hp hpmod
  let a : Eis := QuadraticAlgebra.omega - (r : Eis)
  let b : Eis := QuadraticAlgebra.omega + ((1 + r : ℤ) : Eis)
  have homega : (QuadraticAlgebra.omega : Eis) ^ 2 + QuadraticAlgebra.omega + 1 = 0 := by
    apply QuadraticAlgebra.ext
    · norm_num [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.omega_re,
        QuadraticAlgebra.omega_im, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]
    · norm_num [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_re,
        QuadraticAlgebra.omega_im, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]
  have hab : a * b = -((r ^ 2 + r + 1 : ℤ) : Eis) := by
    dsimp [a, b]
    have hcast : ((r ^ 2 + r + 1 : ℤ) : Eis) = (r : Eis) ^ 2 + (r : Eis) + 1 := by
      push_cast
      ring
    rw [hcast]
    calc
      (QuadraticAlgebra.omega - (r : Eis)) *
          (QuadraticAlgebra.omega + ((1 + r : ℤ) : Eis)) =
        (QuadraticAlgebra.omega : Eis) ^ 2 + QuadraticAlgebra.omega -
          (r : Eis) ^ 2 - (r : Eis) := by push_cast; ring
      _ = -((r : Eis) ^ 2 + (r : Eis) + 1) := by linear_combination homega
  have hdiv : (p : Eis) ∣ a * b := by
    obtain ⟨k, hk⟩ := hr
    rw [hab, hk]
    refine ⟨-(k : Eis), ?_⟩
    push_cast
    ring
  have haim : a.im = 1 := by simp [a]
  have hbim : b.im = 1 := by simp [b, QuadraticAlgebra.im_one]
  have hnot (z : Eis) (hz : z.im = 1) : ¬ (p : Eis) ∣ z := by
    rintro ⟨k, hk⟩
    have hi := congrArg QuadraticAlgebra.im hk
    rw [hz] at hi
    simp [QuadraticAlgebra.im_mul] at hi
    have hpnot : ¬ (p : ℤ) ∣ 1 := by
      intro hh
      have hnat : p ∣ 1 := by exact_mod_cast hh
      have := Nat.le_of_dvd (by decide : 0 < 1) hnat
      have := hp.two_le
      omega
    apply hpnot
    refine ⟨k.im, ?_⟩
    simpa using hi
  intro hirr
  rcases hirr.prime.dvd_mul.mp hdiv with h | h
  · exact hnot a haim h
  · exact hnot b hbim h

private lemma eis_norm_representation (p : ℕ) (hp : p.Prime)
    (hpi : ¬ Irreducible (p : Eis)) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + y ^ 2 := by
  have hpu : ¬ IsUnit (p : Eis) := by
    intro hu
    have hn := (eis_norm_eq_one_iff (p : Eis)).mpr hu
    rw [QuadraticAlgebra.norm_natCast] at hn
    have := hp.two_le
    nlinarith
  have hab : ∃ a b : Eis, (p : Eis) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    simpa [irreducible_iff, hpu, not_forall, not_or] using hpi
  obtain ⟨a, b, hpab, hau, hbu⟩ := hab
  have hna : (QuadraticAlgebra.norm a).natAbs ≠ 1 := by
    intro hn
    have hn' : QuadraticAlgebra.norm a = 1 := by
      have := eis_norm_nonneg a
      omega
    exact hau ((eis_norm_eq_one_iff a).mp hn')
  have hnb : (QuadraticAlgebra.norm b).natAbs ≠ 1 := by
    intro hn
    have hn' : QuadraticAlgebra.norm b = 1 := by
      have := eis_norm_nonneg b
      omega
    exact hbu ((eis_norm_eq_one_iff b).mp hn')
  have hnormprod : (QuadraticAlgebra.norm a).natAbs *
      (QuadraticAlgebra.norm b).natAbs = p ^ 2 := by
    rw [← Int.natAbs_mul, ← map_mul, ← hpab, QuadraticAlgebra.norm_natCast]
    simp
  have hnaeq : (QuadraticAlgebra.norm a).natAbs = p :=
    ((hp.mul_eq_prime_sq_iff hna hnb).mp (by simpa [pow_two] using hnormprod)).1
  have hnainteger : QuadraticAlgebra.norm a = (p : ℤ) := by
    have := eis_norm_nonneg a
    omega
  refine ⟨a.re, -a.im, ?_⟩
  rw [← hnainteger, QuadraticAlgebra.norm_def]
  ring

namespace ENT_10_ex25

private lemma residue_of_representation (p : ℕ) (hp : p.Prime)
    (x y : ℤ) (h : (p : ℤ) = x ^ 2 + x * y + y ^ 2) :
    p = 3 ∨ p % 3 = 1 := by
  have hmod : (p : ZMod 3) = ((x - y : ℤ) : ZMod 3) ^ 2 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) h
    calc
      (p : ZMod 3) = (x : ZMod 3) ^ 2 + (x : ZMod 3) * y + (y : ZMod 3) ^ 2 := by
        simpa using hcast
      _ = ((x - y : ℤ) : ZMod 3) ^ 2 := by
        have hid : (x : ZMod 3) ^ 2 + (x : ZMod 3) * y + (y : ZMod 3) ^ 2 =
            ((x : ZMod 3) - y) ^ 2 + 3 * (x : ZMod 3) * y := by ring
        have hthree : (3 : ZMod 3) = 0 := by decide
        rw [hthree, zero_mul, zero_mul, add_zero] at hid
        simpa using hid
  have hsq : ∀ z : ZMod 3, z ^ 2 = 0 ∨ z ^ 2 = 1 := by decide
  rcases hsq ((x - y : ℤ) : ZMod 3) with h0 | h1
  · have hp0 : (p : ZMod 3) = 0 := hmod.trans h0
    have hdiv : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).1 hp0
    rcases (Nat.dvd_prime hp).1 hdiv with h | h
    · norm_num at h
    · exact Or.inl h.symm
  · right
    have hp1 : (p : ZMod 3) = 1 := hmod.trans h1
    have hv := congrArg ZMod.val hp1
    simpa using hv

theorem statement (p : ℕ) (hp : p.Prime) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + y ^ 2) ↔ (p = 3 ∨ p % 3 = 1) := by
  constructor
  · rintro ⟨x, y, h⟩
    exact residue_of_representation p hp x y h
  · rintro (rfl | hpmod)
    · refine ⟨1, 1, ?_⟩
      norm_num
    · exact eis_norm_representation p hp (eis_not_irreducible p hp hpmod)

end ENT_10_ex25

end JonesJones_Ex_10_25
