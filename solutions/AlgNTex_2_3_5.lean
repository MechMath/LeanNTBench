import Mathlib

namespace AlgNTex_2_3_5
open Complex

noncomputable abbrev ρ : ℂ := (-1 + I * Real.sqrt 3) / 2
abbrev EisensteinRing : Subring ℂ := Subring.closure {ρ}
noncomputable abbrev lambda : EisensteinRing :=
  1 - ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩

private lemma rho_sq : ρ ^ 2 + ρ + 1 = 0 := by
  unfold ρ
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsC : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hs
  calc
    ((-1 + I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 +
        ((-1 + I * (Real.sqrt 3 : ℂ)) / 2) + 1 =
        3 / 4 + (I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = 0 := by rw [I_sq, hsC]; ring

private lemma repr (x : EisensteinRing) :
    ∃ a b : ℤ, (x : ℂ) = (a : ℂ) + (b : ℂ) * ρ := by
  rcases x with ⟨x, hx⟩
  induction hx using Subring.closure_induction with
  | mem z hz =>
      have hz' : z = ρ := Set.mem_singleton_iff.mp hz
      refine ⟨0, 1, ?_⟩
      simp [hz']
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨a, b, ha⟩ := ihx
      obtain ⟨c, d, hc⟩ := ihy
      change x = (a : ℂ) + (b : ℂ) * ρ at ha
      change y = (c : ℂ) + (d : ℂ) * ρ at hc
      refine ⟨a + c, b + d, ?_⟩
      simp only [Subring.coe_add, Int.cast_add]
      rw [ha, hc]
      ring
  | neg x hx ihx =>
      obtain ⟨a, b, ha⟩ := ihx
      change x = (a : ℂ) + (b : ℂ) * ρ at ha
      refine ⟨-a, -b, ?_⟩
      simp only [Subring.coe_neg, Int.cast_neg]
      rw [ha]
      ring
  | mul x y hx hy ihx ihy =>
      obtain ⟨a, b, ha⟩ := ihx
      obtain ⟨c, d, hc⟩ := ihy
      change x = (a : ℂ) + (b : ℂ) * ρ at ha
      change y = (c : ℂ) + (d : ℂ) * ρ at hc
      refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
      simp only [Subring.coe_mul, Int.cast_sub, Int.cast_mul]
      rw [ha, hc]
      push_cast
      linear_combination b * d * rho_sq

private lemma rho_im : im ρ = Real.sqrt 3 / 2 := by
  simp [ρ, Complex.add_im, Complex.mul_im]

private lemma rho_im_ne_zero : im ρ ≠ 0 := by
  rw [rho_im]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  positivity

private lemma coeff_unique {a b c d : ℤ}
    (h : (a : ℂ) + (b : ℂ) * ρ = (c : ℂ) + (d : ℂ) * ρ) :
    a = c ∧ b = d := by
  have him := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im, rho_im] at him
  have hbd : b = d := him
  constructor
  · rw [hbd] at h
    have : (a : ℂ) = (c : ℂ) := add_right_cancel h
    exact_mod_cast this
  · exact hbd

private lemma lambda_dvd_int {n : ℤ} (h : lambda ∣ (n : EisensteinRing)) : 3 ∣ n := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, b, hab⟩ := repr x
  have hcomplex : (n : ℂ) = ((a + b : ℤ) : ℂ) +
      ((2 * b - a : ℤ) : ℂ) * ρ := by
    have he := congrArg (fun x : EisensteinRing => (x : ℂ)) hx
    change (n : ℂ) = (1 - ρ) * (x : ℂ) at he
    rw [hab] at he
    rw [he]
    push_cast
    unfold ρ
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    ring_nf
    rw [I_sq, hs]
    ring
  have hcoord := coeff_unique (a := n) (b := 0) (c := a + b) (d := 2 * b - a)
    (by simpa using hcomplex)
  obtain ⟨hn, hb⟩ := hcoord
  use b
  omega

private lemma lambda_dvd_three : lambda ∣ (3 : EisensteinRing) := by
  let r : EisensteinRing := ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩
  use 2 + r
  apply Subtype.ext
  change (3 : ℂ) = (1 - ρ) * (2 + ρ)
  linear_combination rho_sq

private lemma repr_ring (x : EisensteinRing) :
    ∃ a b : ℤ, x = (a : EisensteinRing) + (b : EisensteinRing) *
      (⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩ : EisensteinRing) := by
  obtain ⟨a, b, hab⟩ := repr x
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  simpa using hab

private lemma coprime_sum_not_div3 (x : EisensteinRing) (h : IsCoprime x lambda)
    {a b : ℤ} (hx : x = (a : EisensteinRing) + (b : EisensteinRing) *
      (⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩ : EisensteinRing)) :
    ¬ (3 : ℤ) ∣ a + b := by
  intro h3
  obtain ⟨k, hk⟩ := h3
  have hdint : lambda ∣ ((a + b : ℤ) : EisensteinRing) := by
    rw [hk]
    push_cast
    exact dvd_mul_of_dvd_left lambda_dvd_three _
  have hdx : lambda ∣ x := by
    have he : x = ((a + b : ℤ) : EisensteinRing) - (b : EisensteinRing) * lambda := by
      rw [hx]
      simp only [Int.cast_add]
      dsimp [lambda]
      ring
    rw [he]
    exact dvd_sub hdint (dvd_mul_of_dvd_right (dvd_refl lambda) _)
  have hu : IsUnit lambda := h.symm.isUnit_of_dvd hdx
  have hd1 : lambda ∣ (1 : EisensteinRing) := isUnit_iff_dvd_one.mp hu
  have hbad : (3 : ℤ) ∣ 1 := lambda_dvd_int (n := 1) (by simpa using hd1)
  norm_num at hbad

private def A (a b : ℤ) : ℤ := a ^ 3 - 3 * a * b ^ 2 + b ^ 3
private def B (a b : ℤ) : ℤ := 3 * a * b * (a - b)

private lemma cube_repr (a b : ℤ) :
    ((a : EisensteinRing) + (b : EisensteinRing) *
      (⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩ : EisensteinRing)) ^ 3 =
      (A a b : EisensteinRing) + (B a b : EisensteinRing) *
        (⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩ : EisensteinRing) := by
  apply Subtype.ext
  change ((a : ℂ) + (b : ℂ) * ρ) ^ 3 = (A a b : ℂ) + (B a b : ℂ) * ρ
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  dsimp [A, B]
  push_cast
  unfold ρ
  have hi2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hi3 : (I : ℂ) ^ 3 = -I := by calc
    _ = I ^ 2 * I := by ring
    _ = -I := by rw [hi2]; ring
  have hs3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
    calc
      _ = (Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) := by ring
      _ = _ := by rw [hs]
  ring_nf
  simp only [hi2, hi3, hs, hs3]
  ring

private lemma cube_mod_nine (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hbound : 0 ≤ x % 9 ∧ x % 9 < 9 := ⟨Int.emod_nonneg _ (by norm_num),
    Int.emod_lt_of_pos _ (by norm_num)⟩
  have hx3 : x % 3 ≠ 0 := by
    intro hz
    exact hx (Int.dvd_of_emod_eq_zero hz)
  have hpow : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := by
    conv_lhs => rw [show x ^ 3 = x * x * x by ring]
    conv_rhs => rw [show (x % 9) ^ 3 = (x % 9) * (x % 9) * (x % 9) by ring]
    simp only [Int.mul_emod, Int.emod_emod]
  have h3mod : x % 3 = (x % 9) % 3 := by omega
  have hcases : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨
      x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;>
    simp [hpow, h, h3mod] at *

private lemma three_cubes_contra
    (a b c d e f : ℤ)
    (hA : A a b + A c d + A e f = 0)
    (hB : B a b + B c d + B e f = 0)
    (ha : ¬ (3 : ℤ) ∣ a + b)
    (hc : ¬ (3 : ℤ) ∣ c + d)
    (he : ¬ (3 : ℤ) ∣ e + f) : False := by
  have hdiv : (9 : ℤ) ∣ (a + b) ^ 3 + (c + d) ^ 3 + (e + f) ^ 3 := by
    dsimp [A, B] at hA hB
    have poly : (a + b) ^ 3 + (c + d) ^ 3 + (e + f) ^ 3 =
        (a ^ 3 - 3 * a * b ^ 2 + b ^ 3) +
        (c ^ 3 - 3 * c * d ^ 2 + d ^ 3) +
        (e ^ 3 - 3 * e * f ^ 2 + f ^ 3) +
        (3 * a * b * (a - b) + 3 * c * d * (c - d) +
          3 * e * f * (e - f)) + 9 * (a * b ^ 2 + c * d ^ 2 + e * f ^ 2) := by ring
    rw [poly, hA, hB]
    simp
  have hmod : ((a + b) ^ 3 + (c + d) ^ 3 + (e + f) ^ 3) % 9 = 0 :=
    Int.emod_eq_zero_of_dvd hdiv
  have hra := cube_mod_nine (a + b) ha
  have hrc := cube_mod_nine (c + d) hc
  have hre := cube_mod_nine (e + f) he
  have hsum : (((a + b) ^ 3 % 9) + ((c + d) ^ 3 % 9) +
      ((e + f) ^ 3 % 9)) % 9 = 0 := by
    simpa only [Int.add_emod, Int.emod_emod] using hmod
  rcases hra with hra | hra <;> rcases hrc with hrc | hrc <;>
    rcases hre with hre | hre <;> omega

theorem algNTex_2_3_5 (α β γ : EisensteinRing)
    (hα : IsCoprime α lambda)
    (hβ : IsCoprime β lambda)
    (hγ : IsCoprime γ lambda) :
    α ^ 3 + β ^ 3 + γ ^ 3 = 0 → False := by
  intro heq
  obtain ⟨a, b, hab⟩ := repr_ring α
  obtain ⟨c, d, hcd⟩ := repr_ring β
  obtain ⟨e, f, hef⟩ := repr_ring γ
  have ha : ¬ (3 : ℤ) ∣ a + b := coprime_sum_not_div3 α hα hab
  have hc : ¬ (3 : ℤ) ∣ c + d := coprime_sum_not_div3 β hβ hcd
  have he : ¬ (3 : ℤ) ∣ e + f := coprime_sum_not_div3 γ hγ hef
  rw [hab, hcd, hef, cube_repr a b, cube_repr c d, cube_repr e f] at heq
  have hcomplex := congrArg (fun x : EisensteinRing => (x : ℂ)) heq
  have hcoord :
      ((A a b + A c d + A e f : ℤ) : ℂ) +
        ((B a b + B c d + B e f : ℤ) : ℂ) * ρ = 0 := by
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_zero,
      Int.cast_add, Int.cast_mul] at hcomplex ⊢
    linear_combination hcomplex
  have hzero : A a b + A c d + A e f = 0 ∧
      B a b + B c d + B e f = 0 :=
    coeff_unique (a := A a b + A c d + A e f)
      (b := B a b + B c d + B e f) (c := 0) (d := 0) (by simpa using hcoord)
  exact three_cubes_contra a b c d e f hzero.1 hzero.2 ha hc he

end AlgNTex_2_3_5
