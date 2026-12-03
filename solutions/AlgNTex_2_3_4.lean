import Mathlib
set_option synthInstance.maxHeartbeats 200000

namespace AlgNTex_2_3_4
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

private abbrev L : Ideal EisensteinRing := Ideal.span {lambda}
private abbrev Q := EisensteinRing ⧸ L

private lemma quotient_nontrivial : Nontrivial Q := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro htop
  have hmem : (1 : EisensteinRing) ∈ L := by rw [htop]; trivial
  have hdiv : lambda ∣ (1 : EisensteinRing) := Ideal.mem_span_singleton.mp hmem
  have hthree : (3 : ℤ) ∣ 1 :=
    lambda_dvd_int (n := 1) (by simpa using hdiv)
  norm_num at hthree

private lemma quotient_char : CharP Q 3 := by
  letI : Nontrivial Q := quotient_nontrivial
  have h3 : (3 : Q) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr lambda_dvd_three
  exact ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Nat.prime_three h3)

private lemma quotient_card : Nat.card Q = 3 := by
  letI : Nontrivial Q := quotient_nontrivial
  letI : CharP Q 3 := quotient_char
  let r : EisensteinRing := ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩
  have hl0 : Ideal.Quotient.mk L lambda = (0 : Q) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton lambda)
  have hr : Ideal.Quotient.mk L r = (1 : Q) := by
    have he : r = 1 - lambda := by
      apply Subtype.ext
      change ρ = 1 - (1 - ρ)
      ring
    rw [he, map_sub (Ideal.Quotient.mk L), map_one (Ideal.Quotient.mk L), hl0, sub_zero]
  let φ : ZMod 3 →+* Q := ZMod.castHom (dvd_refl 3) Q
  have hinj : Function.Injective φ := φ.injective
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, b, hab⟩ := repr x
    have hx : x = (a : EisensteinRing) + (b : EisensteinRing) * r := by
      apply Subtype.ext
      simpa [r] using hab
    refine ⟨((a + b : ℤ) : ZMod 3), ?_⟩
    rw [hx]
    simp only [map_intCast, map_add, map_mul, hr, mul_one, Int.cast_add]
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  let e : ZMod 3 ≃+* Q := RingEquiv.ofBijective φ hbij
  rw [← Nat.card_congr e.toEquiv]
  norm_num

/-- The Eisenstein integer quotient by `1 - ρ` has three elements. -/
theorem algNTex_2_3_4 :
    Nat.card (EisensteinRing ⧸ Ideal.span {lambda}) = 3 := quotient_card

end AlgNTex_2_3_4
