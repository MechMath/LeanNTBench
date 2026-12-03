import Mathlib
import AlgNTex_7_6_23

namespace NT9013ProofSupport

open NT9035ProofSupport

private theorem mod8_even (a b : ZMod 8) (h : a ^ 2 + 11 = b ^ 3) :
    ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) a = 0 := by
  fin_cases a <;> fin_cases b <;> (first | decide | (exfalso; exact absurd h (by decide)))

theorem even_x {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) : 2 ∣ x := by
  have hz : (x : ZMod 8) ^ 2 + 11 = (y : ZMod 8) ^ 3 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 8)) h
  have he := mod8_even (x : ZMod 8) (y : ZMod 8) hz
  have hx : (x : ZMod 2) = 0 := by simpa using he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx

theorem eleven_not_dvd_x {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) : ¬ 11 ∣ x := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro hx
  have hz : (x : ZMod 11) ^ 2 + 11 = (y : ZMod 11) ^ 3 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 11)) h
  have hxz : (x : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mpr hx
  rw [hxz] at hz
  norm_num at hz
  have hyz : (y : ZMod 11) = 0 := by
    by_contra hyne
    exact (pow_ne_zero 3 hyne) hz.symm
  have hy : (11 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mp hyz
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hdiv : (121 : ℤ) ∣ 11 := by
    refine ⟨11 * b ^ 3 - a ^ 2, ?_⟩
    nlinarith [h]
  norm_num at hdiv

def alpha (x : ℤ) : NT9035ProofSupport.R := ⟨x - 1, 2⟩

theorem N_alpha (x : ℤ) : N (alpha x) = x ^ 2 + 11 := by
  rw [N_def]
  dsimp [alpha]
  ring

theorem alpha_mul_star (x : ℤ) : alpha x * star (alpha x) = (x ^ 2 + 11 : R) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  change (algebraMap ℤ R) (N (alpha x)) = _
  rw [N_alpha, map_add, map_pow]
  norm_num

theorem N_alpha_sub_star (x : ℤ) : N (alpha x - star (alpha x)) = 44 := by
  rw [N_def]
  simp [alpha]

theorem odd_y {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) : ¬ 2 ∣ y := by
  intro hy
  obtain ⟨a, rfl⟩ := even_x h
  obtain ⟨b, rfl⟩ := hy
  have hdiv : (4 : ℤ) ∣ 11 := by
    refine ⟨2 * b ^ 3 - a ^ 2, ?_⟩
    nlinarith [h]
  norm_num at hdiv

theorem eleven_not_dvd_y {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) : ¬ 11 ∣ y := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro hy
  have hz : (x : ZMod 11) ^ 2 + 11 = (y : ZMod 11) ^ 3 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 11)) h
  have hyz : (y : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mpr hy
  rw [hyz] at hz
  have h11 : (11 : ZMod 11) = 0 := ZMod.natCast_self 11
  have hzsq : (x : ZMod 11) ^ 2 = 0 := by simpa [h11] using hz
  have hxz : (x : ZMod 11) = 0 := by
    by_contra hxne
    exact (pow_ne_zero 2 hxne) hzsq
  exact eleven_not_dvd_x h ((ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp hxz)

theorem isCoprime_y_cube_44 {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) :
    IsCoprime (y ^ 3) (44 : ℤ) := by
  have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hp11 : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hc2 : IsCoprime (2 : ℤ) y := hp2.coprime_iff_not_dvd.mpr (odd_y h)
  have hc11 : IsCoprime (11 : ℤ) y := hp11.coprime_iff_not_dvd.mpr (eleven_not_dvd_y h)
  have hc44 : IsCoprime (44 : ℤ) y := by
    have hc4 : IsCoprime ((2 : ℤ) ^ 2) y := hc2.pow_left
    convert hc4.mul_left hc11 using 1
  exact hc44.symm.pow_left

theorem common_divisor_isUnit {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3)
    {d : R} (hd₁ : d ∣ alpha x) (hd₂ : d ∣ star (alpha x)) : IsUnit d := by
  have hnorm₁ : N d ∣ y ^ 3 := by
    obtain ⟨c, hc⟩ := hd₁
    rw [← h, ← N_alpha, hc, N_mul]
    exact dvd_mul_right _ _
  have hnorm₂ : N d ∣ (44 : ℤ) := by
    have hd : d ∣ alpha x - star (alpha x) := dvd_sub hd₁ hd₂
    obtain ⟨c, hc⟩ := hd
    rw [← N_alpha_sub_star x, hc, N_mul]
    exact dvd_mul_right _ _
  have hu : IsUnit (N d) := (isCoprime_y_cube_44 h).isUnit_of_dvd' hnorm₁ hnorm₂
  exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hu

theorem alpha_coprime_star {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) :
    IsCoprime (alpha x) (star (alpha x)) :=
  isRelPrime_iff_isCoprime.mp (fun _ hd₁ hd₂ => common_divisor_isUnit h hd₁ hd₂)

theorem unit_eq_one_or_neg_one {u : R} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have hNu : IsUnit (N u) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
  have hN : N u = 1 := by
    rcases Int.isUnit_iff.mp hNu with h | h
    · exact h
    · have := N_nonneg u
      omega
  have him : u.im = 0 := by
    by_contra hb
    have hb2 : (1 : ℤ) ≤ u.im ^ 2 := by
      rcases lt_or_gt_of_ne hb with hn | hp
      · have : u.im ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ u.im := by omega
        nlinarith
    have hsq : (2 * u.re + u.im) ^ 2 + 11 * u.im ^ 2 = 4 := by
      rw [N_def] at hN
      nlinarith
    nlinarith [sq_nonneg (2 * u.re + u.im)]
  have hre : u.re = 1 ∨ u.re = -1 := by
    rw [N_def, him] at hN
    have hs : (u.re - 1) * (u.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hs with h | h
    · left; omega
    · right; omega
  rcases hre with h | h
  · left
    apply QuadraticAlgebra.ext
    · simpa using h
    · simpa using him
  · right
    apply QuadraticAlgebra.ext
    · simpa using h
    · simpa using him

theorem unit_cube {u : R} (hu : IsUnit u) : u ^ 3 = u := by
  rcases unit_eq_one_or_neg_one hu with h | h <;> rw [h] <;> norm_num

theorem alpha_is_cube {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) :
    ∃ z : R, z ^ 3 = alpha x := by
  have hprod : alpha x * star (alpha x) = (y : R) ^ 3 := by
    rw [alpha_mul_star]
    simpa only [map_add, map_pow, map_intCast] using congrArg (Int.castRingHom R) h
  obtain ⟨z, hz⟩ := exists_associated_pow_of_mul_eq_pow' (alpha_coprime_star h) hprod
  obtain ⟨u, hu⟩ := hz
  refine ⟨z * u, ?_⟩
  rw [mul_pow, unit_cube u.isUnit]
  exact hu

theorem im_cube (z : R) :
    (z ^ 3).im = z.im * (3 * z.re ^ 2 + 3 * z.re * z.im - 2 * z.im ^ 2) := by
  simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  ring

theorem re_cube (z : R) :
    (z ^ 3).re = z.re ^ 3 - 9 * z.re * z.im ^ 2 - 3 * z.im ^ 3 := by
  simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  ring

theorem solution_candidates {x y : ℤ} (h : x ^ 2 + 11 = y ^ 3) :
    (x = 4 ∧ y = 3) ∨ (x = -4 ∧ y = 3) ∨
      (x = 58 ∧ y = 15) ∨ (x = -58 ∧ y = 15) := by
  obtain ⟨z, hz⟩ := alpha_is_cube h
  have him : z.im * (3 * z.re ^ 2 + 3 * z.re * z.im - 2 * z.im ^ 2) = 2 := by
    have hi := congrArg QuadraticAlgebra.im hz
    simpa [im_cube, alpha] using hi
  have hre : z.re ^ 3 - 9 * z.re * z.im ^ 2 - 3 * z.im ^ 3 = x - 1 := by
    have hr := congrArg QuadraticAlgebra.re hz
    simpa [re_cube, alpha] using hr
  have hy : y = N z := by
    apply (show Odd (3 : ℕ) by decide).pow_injective
    calc
      y ^ 3 = N (alpha x) := by rw [N_alpha, h]
      _ = N (z ^ 3) := by rw [hz]
      _ = (N z) ^ 3 := by simp [N, map_pow]
  have hdiv : z.im ∣ (2 : ℤ) := by
    refine ⟨3 * z.re ^ 2 + 3 * z.re * z.im - 2 * z.im ^ 2, ?_⟩
    exact him.symm
  have hbound : -2 ≤ z.im ∧ z.im ≤ 2 := by
    have ha := Int.natAbs_le_of_dvd_ne_zero hdiv (by norm_num : (2 : ℤ) ≠ 0)
    omega
  have hb : z.im = -2 ∨ z.im = -1 ∨ z.im = 0 ∨ z.im = 1 ∨ z.im = 2 := by
    omega
  rcases hb with hb | hb | hb | hb | hb
  · rw [hb] at him
    omega
  · rw [hb] at him hre
    have ha : z.re = 0 ∨ z.re = 1 := by
      have hs : z.re * (z.re - 1) = 0 := by nlinarith [him]
      rcases mul_eq_zero.mp hs with ha | ha
      · exact Or.inl ha
      · exact Or.inr (by omega)
    rcases ha with ha | ha
    · left
      rw [N_def, hb, ha] at hy
      constructor
      · rw [ha] at hre
        norm_num at hre
        omega
      · simpa using hy
    · right; left
      rw [N_def, hb, ha] at hy
      constructor
      · rw [ha] at hre
        norm_num at hre
        omega
      · simpa using hy
  · rw [hb] at him
    norm_num at him
  · rw [hb] at him
    omega
  · rw [hb] at him hre
    have ha : z.re = 1 ∨ z.re = -3 := by
      have hs : (z.re - 1) * (z.re + 3) = 0 := by nlinarith [him]
      rcases mul_eq_zero.mp hs with ha | ha
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases ha with ha | ha
    · right; right; right
      rw [N_def, hb, ha] at hy
      constructor
      · rw [ha] at hre
        norm_num at hre
        omega
      · simpa using hy
    · right; right; left
      rw [N_def, hb, ha] at hy
      constructor
      · rw [ha] at hre
        norm_num at hre
        omega
      · simpa using hy

end NT9013ProofSupport
