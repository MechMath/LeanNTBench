/- @problem
id:          NT-0251
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.24
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_10_24.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/261
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

open Filter Topology


set_option maxHeartbeats 1000000

private theorem sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg _ (by norm_num)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  interval_cases h : x % 8 <;> rw [show x ^ 2 = x * x by ring, Int.mul_emod, h] <;> norm_num

private theorem rep_of_square_mod (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hs : IsSquare (-2 : ZMod p)) : ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hs
  let A := Nat.sqrt (2 * p)
  let B := p / (A + 1)
  have hA : A * A ≤ 2 * p := Nat.sqrt_le _
  have hroot : 2 * p < (A + 1) * (A + 1) := by
    simpa [A, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (2 * p)
  have hBdiv : B * (A + 1) ≤ p := by
    dsimp [B]
    exact Nat.div_mul_le_self _ _
  have h2B : 2 * B ≤ A := by
    by_contra h
    have hbad : A + 1 ≤ 2 * B := by omega
    have hmul : (A + 1) * (A + 1) ≤ (A + 1) * (2 * B) := Nat.mul_le_mul_left _ hbad
    nlinarith
  have hBsq_le : 2 * B ^ 2 ≤ p := by
    have hm : (2 * B) * B ≤ A * B := Nat.mul_le_mul_right B h2B
    have hab : A * B ≤ B * (A + 1) := by
      nlinarith
    nlinarith
  have hBsq_lt : 2 * B ^ 2 < p := by
    have hpodd := hp.odd_of_ne_two hodd
    rcases hpodd with ⟨k, hk⟩
    by_contra h
    have heq : 2 * B ^ 2 = p := by omega
    omega
  have hcount : p < (A + 1) * (B + 1) := by
    have hd : 0 < A + 1 := by omega
    have hh := Nat.lt_div_mul_add (a := p) hd
    dsimp [B]
    nlinarith
  let f : Fin (A + 1) × Fin (B + 1) → ZMod p := fun z =>
    (z.1.1 : ZMod p) - r * (z.2.1 : ZMod p)
  have hninj : ¬ Function.Injective f := by
    intro hinj
    have hc := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hc
    omega
  obtain ⟨u, v, huv, huvne⟩ := Function.not_injective_iff.mp hninj
  let X : ℤ := (u.1.1 : ℤ) - (v.1.1 : ℤ)
  let Y : ℤ := (u.2.1 : ℤ) - (v.2.1 : ℤ)
  have hXlo : -(A : ℤ) ≤ X := by dsimp [X]; omega
  have hXhi : X ≤ A := by dsimp [X]; omega
  have hYlo : -(B : ℤ) ≤ Y := by dsimp [Y]; omega
  have hYhi : Y ≤ B := by dsimp [Y]; omega
  have hxy : (X : ZMod p) = r * (Y : ZMod p) := by
    dsimp [X, Y, f] at huv ⊢
    push_cast at huv ⊢
    linear_combination huv
  have hNmod : ((X ^ 2 + 2 * Y ^ 2 : ℤ) : ZMod p) = 0 := by
    calc
      ((X ^ 2 + 2 * Y ^ 2 : ℤ) : ZMod p) = (X : ZMod p) ^ 2 + 2 * (Y : ZMod p) ^ 2 := by push_cast; ring
      _ = (r * (Y : ZMod p)) ^ 2 + 2 * (Y : ZMod p) ^ 2 := by rw [hxy]
      _ = 0 := by calc
        (r * (Y : ZMod p)) ^ 2 + 2 * (Y : ZMod p) ^ 2 = (r * r) * ((Y : ZMod p) ^ 2) + 2 * (Y : ZMod p) ^ 2 := by ring
        _ = 0 := by rw [← hr]; ring
  have hdiv : (p : ℤ) ∣ X ^ 2 + 2 * Y ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hNmod
  have hnotzero : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h
    push Not at h
    apply huvne
    apply Prod.ext
    · apply Fin.ext
      have : (u.1.1 : ℤ) = (v.1.1 : ℤ) := by dsimp [X] at h; omega
      exact_mod_cast this
    · apply Fin.ext
      have : (u.2.1 : ℤ) = (v.2.1 : ℤ) := by dsimp [Y] at h; omega
      exact_mod_cast this
  have hNpos : 0 < X ^ 2 + 2 * Y ^ 2 := by
    rcases hnotzero with hX | hY
    · have hsq : 0 < X ^ 2 := sq_pos_of_ne_zero hX
      nlinarith [sq_nonneg Y]
    · have hsq : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
      nlinarith [sq_nonneg X]
  have hNlt : X ^ 2 + 2 * Y ^ 2 < 3 * (p : ℤ) := by
    have hXs : X ^ 2 ≤ (A : ℤ) ^ 2 := by nlinarith
    have hYs : 2 * Y ^ 2 ≤ 2 * (B : ℤ) ^ 2 := by nlinarith
    have hAc : (A : ℤ) ^ 2 ≤ 2 * (p : ℤ) := by
      have : (A : ℤ) * A ≤ 2 * (p : ℤ) := by exact_mod_cast hA
      nlinarith
    have hBc : 2 * (B : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hBsq_lt
    nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have hp0 : 0 ≤ (p : ℤ) := by exact_mod_cast hp.pos.le
    have hle : (p : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hp0 hk0'
    rw [hk] at hNpos
    nlinarith
  have hklt : k < 3 := by
    by_contra hk3
    have hk3' : 3 ≤ k := by omega
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hle : 3 * (p : ℤ) ≤ (p : ℤ) * k := by simpa [mul_comm] using (Int.mul_le_mul_left hp0).2 hk3'
    rw [hk] at hNlt
    nlinarith
  have hkc : k = 1 ∨ k = 2 := by omega
  rcases hkc with hk1 | hk2
  · refine ⟨Y, X, ?_⟩
    rw [hk1] at hk
    nlinarith [hk]
  · rw [hk2] at hk
    have hxpow : X ^ 2 = 2 * ((p : ℤ) - Y ^ 2) := by linear_combination hk
    have hXdiv : (2 : ℤ) ∣ X := Int.prime_two.dvd_of_dvd_pow ⟨(p : ℤ) - Y ^ 2, hxpow⟩
    obtain ⟨u, hu⟩ := hXdiv
    refine ⟨u, Y, ?_⟩
    nlinarith [hk, hu]

private theorem rep_mod8 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hrep : ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨x, y, hxy⟩ := hrep
  have hpo : Odd (p : ℤ) := by
    rcases hp.odd_of_ne_two hodd with ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast hk⟩
  have hy : Odd y := by
    have hmod : (p : ℤ) % 2 = (2 * x ^ 2 + y ^ 2) % 2 := by rw [hxy]
    have hsum : (2 * x ^ 2 + y ^ 2) % 2 = y ^ 2 % 2 := by
      rw [Int.add_emod]
      norm_num [Int.mul_emod]
    rw [hsum, Int.odd_iff.mp hpo] at hmod
    have hy2 : y ^ 2 % 2 = 1 := hmod.symm
    have hoddSq : Odd (y ^ 2) := Int.odd_iff.mpr hy2
    exact (Int.odd_pow (n := 2)).mp hoddSq |>.resolve_right (by norm_num)
  have hyodd2 : y ^ 2 % 2 = 1 := by
    have hsqodd : Odd (y ^ 2) := (Int.odd_pow).2 (Or.inl hy)
    exact Int.odd_iff.mp hsqodd
  have hy8 : y ^ 2 % 8 = 1 := by
    have hrems : y ^ 2 % 2 = (y ^ 2 % 8) % 2 := by
      simp
    rcases sq_mod_eight y with h | h | h
    · rw [hrems, h] at hyodd2
      norm_num at hyodd2
    · exact h
    · rw [hrems, h] at hyodd2
      norm_num at hyodd2
  have hxsq := sq_mod_eight x
  have hmod8 : (p : ℤ) % 8 = (2 * x ^ 2 + y ^ 2) % 8 := by rw [hxy]
  rw [Int.add_emod, Int.mul_emod, hy8] at hmod8
  rcases hxsq with hx | hx | hx
  · rw [hx] at hmod8
    norm_num at hmod8
    have hp8 : (p : ℤ) % 8 = 1 := hmod8
    have : p % 8 = 1 := by exact_mod_cast hp8
    exact Or.inl this
  · rw [hx] at hmod8
    norm_num at hmod8
    have hp8 : (p : ℤ) % 8 = 3 := hmod8
    have : p % 8 = 3 := by exact_mod_cast hp8
    exact Or.inr this
  · rw [hx] at hmod8
    norm_num at hmod8
    have hp8 : (p : ℤ) % 8 = 1 := hmod8
    have : p % 8 = 1 := by exact_mod_cast hp8
    exact Or.inl this


/-! ### Exercise 10.24 -/
namespace ENT_10_ex24

/-- **J&J Exercise 10.24.** "[Here `Q_p` denotes the set of quadratic residues
mod `(p)`.]  Show that an odd prime `p` can be written in the form `2x² + y²`
if and only if `-2 ∈ Q_p`, or equivalently `p ≡ 1` or `3 mod (8)`.  (Hint: apply
Minkowski's Theorem, with `X` the interior of an ellipse.)"

For an odd prime `p`, `-2` is a nonzero residue, so membership in `Q_p` is
`IsSquare (-2 : ZMod p)`.  Both stated equivalences are recorded (the hint is
not formal content). -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ((∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) ↔ IsSquare (-2 : ZMod p)) ∧
    ((∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) ↔ (p % 8 = 1 ∨ p % 8 = 3)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hres : IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 :=
    ZMod.exists_sq_eq_neg_two_iff hodd
  have hrepmod : (∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2) ↔
      p % 8 = 1 ∨ p % 8 = 3 := by
    constructor
    · exact rep_mod8 p hp hodd
    · intro h
      exact rep_of_square_mod p hp hodd (hres.mpr h)
  constructor
  · constructor
    · intro h
      exact hres.mpr (rep_mod8 p hp hodd h)
    · exact rep_of_square_mod p hp hodd
  · exact hrepmod

end ENT_10_ex24
