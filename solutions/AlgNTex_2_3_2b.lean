import Mathlib

namespace AlgNTex_2_3_2b
open Complex

noncomputable abbrev ρ : ℂ := (-1 + I * Real.sqrt 3) / 2
abbrev EisensteinRing : Subring ℂ := Subring.closure {ρ}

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
      simp only [Int.cast_add]
      rw [ha, hc]
      ring
  | neg x hx ihx =>
      obtain ⟨a, b, ha⟩ := ihx
      change x = (a : ℂ) + (b : ℂ) * ρ at ha
      refine ⟨-a, -b, ?_⟩
      simp only [Int.cast_neg]
      rw [ha]
      ring
  | mul x y hx hy ihx ihy =>
      obtain ⟨a, b, ha⟩ := ihx
      obtain ⟨c, d, hc⟩ := ihy
      change x = (a : ℂ) + (b : ℂ) * ρ at ha
      change y = (c : ℂ) + (d : ℂ) * ρ at hc
      refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
      simp only [Int.cast_sub, Int.cast_mul]
      rw [ha, hc]
      push_cast
      linear_combination b * d * rho_sq

private lemma norm_formula (a b : ℤ) :
    normSq ((a : ℂ) + (b : ℂ) * ρ) = (a ^ 2 - a * b + b ^ 2 : ℤ) := by
  unfold ρ
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  nlinarith

theorem algNTex_2_3_2b (x : EisensteinRing) :
    IsUnit x ↔ (x : ℂ) ∈ ({1, -1, ρ, -ρ, ρ^2, -ρ^2} : Set ℂ) := by
  constructor
  · intro hx
    obtain ⟨a, b, hab⟩ := repr x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨c, d, hcd⟩ := repr ((y⁻¹ : EisensteinRingˣ) : EisensteinRing)
    have hprod : (a ^ 2 - a * b + b ^ 2) *
        (c ^ 2 - c * d + d ^ 2) = 1 := by
      have he : (x : ℂ) * ((y⁻¹ : EisensteinRingˣ) : EisensteinRing) = 1 := by
        rw [← hy]
        exact congrArg (fun t : EisensteinRing => (t : ℂ)) (Units.mul_inv y)
      have hn := congrArg normSq he
      rw [normSq_mul, hab, hcd, norm_formula, norm_formula] at hn
      norm_num at hn ⊢
      exact_mod_cast hn
    have hn : a ^ 2 - a * b + b ^ 2 = 1 := by
      have hnonneg : 0 ≤ c ^ 2 - c * d + d ^ 2 := by
        have hh := normSq_nonneg ((c : ℂ) + (d : ℂ) * ρ)
        rw [norm_formula] at hh
        exact_mod_cast hh
      have hnonneg' : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
        have hh := normSq_nonneg ((a : ℂ) + (b : ℂ) * ρ)
        rw [norm_formula] at hh
        exact_mod_cast hh
      have hp : 0 < a ^ 2 - a * b + b ^ 2 := by
        by_contra h
        have hz : a ^ 2 - a * b + b ^ 2 = 0 := by omega
        simp [hz] at hprod
      have hq : 0 < c ^ 2 - c * d + d ^ 2 := by
        by_contra h
        have hz : c ^ 2 - c * d + d ^ 2 = 0 := by omega
        simp [hz] at hprod
      nlinarith [mul_nonneg (show 0 ≤ a ^ 2 - a * b + b ^ 2 - 1 by omega)
        (show 0 ≤ c ^ 2 - c * d + d ^ 2 - 1 by omega)]
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> by_contra h
      · have hh : a ≤ -2 := by omega
        nlinarith [sq_nonneg (a + 2), sq_nonneg (a - 2 * b)]
      · have hh : 2 ≤ a := by omega
        nlinarith [sq_nonneg (a - 2), sq_nonneg (a - 2 * b)]
    have hb : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> by_contra h
      · have hh : b ≤ -2 := by omega
        nlinarith [sq_nonneg (b + 2), sq_nonneg (b - 2 * a)]
      · have hh : 2 ≤ b := by omega
        nlinarith [sq_nonneg (b - 2), sq_nonneg (b - 2 * a)]
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have hrho : ρ ^ 2 = -1 - ρ := by linear_combination rho_sq
    interval_cases a <;> interval_cases b <;> norm_num at hn <;>
      simp_all [Set.mem_insert_iff, Set.mem_singleton_iff]
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    let r : EisensteinRing := ⟨ρ, Subring.subset_closure (Set.mem_singleton ρ)⟩
    have hr : r ^ 3 = 1 := by
      apply Subtype.ext
      change ρ ^ 3 = 1
      calc
        ρ ^ 3 = (ρ ^ 2 + ρ + 1) * (ρ - 1) + 1 := by ring
        _ = 1 := by rw [rho_sq]; ring
    have hur : IsUnit r := by
      apply isUnit_iff_dvd_one.mpr
      use r ^ 2
      simpa [pow_succ, mul_assoc] using hr.symm
    rcases hx with h | h | h | h | h | h
    · have : x = 1 := Subtype.ext h
      rw [this]; exact isUnit_one
    · have : x = -1 := Subtype.ext h
      rw [this]; exact isUnit_one.neg
    · have : x = r := Subtype.ext h
      rw [this]; exact hur
    · have : x = -r := Subtype.ext h
      rw [this]; exact hur.neg
    · have : x = r ^ 2 := Subtype.ext h
      rw [this]; exact hur.pow 2
    · have : x = -(r ^ 2) := Subtype.ext h
      rw [this]; exact (hur.pow 2).neg

end AlgNTex_2_3_2b
