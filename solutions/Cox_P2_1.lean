/- @problem
id:          NT-0169
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P2_1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/179
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P2-1] p odd prime, p ≠ 5: p = x² + 5y² ⟺ p ≡ 1, 9 (mod 20) ═══════════════ -/

namespace Cox_P2_1

set_option maxHeartbeats 1200000
private theorem sq_mod_four (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  have hlo := Int.emod_nonneg x (by norm_num : (4:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<4)
  interval_cases hx : x%4 <;> norm_num [pow_two,Int.mul_emod,hx]
private theorem sq_mod_eight (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have hlo := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<8)
  interval_cases hx : x%8 <;> norm_num [pow_two,Int.mul_emod,hx]
private theorem sq_mod_twenty (x : ℤ) :
    x^2%20=0 ∨ x^2%20=1 ∨ x^2%20=4 ∨ x^2%20=5 ∨ x^2%20=9 ∨ x^2%20=16 := by
  have hlo := Int.emod_nonneg x (by norm_num : (20:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<20)
  interval_cases hx : x%20 <;> norm_num [pow_two,Int.mul_emod,hx]

private theorem rep_of_neg_five_square (p : ℕ) (hp : p.Prime) (hpm : p%4=1)
    (hs : IsSquare (-5 : ZMod p)) : ∃ x y : ℤ, (p:ℤ)=x^2+5*y^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hs
  let A := Nat.sqrt p
  have hA : A * A ≤ p := Nat.sqrt_le _
  have hroot : p < (A + 1) * (A + 1) := by
    simpa [A, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt p
  have hAsq : A * A < p := by
    by_contra h
    have heq : A * A = p := by omega
    apply hp.not_isSquare
    exact ⟨A, by simpa [pow_two, mul_comm] using heq.symm⟩
  have hcount : p < (A + 1) * (A + 1) := hroot
  let f : Fin (A + 1) × Fin (A + 1) → ZMod p := fun z => (z.1.1 : ZMod p) - r * (z.2.1 : ZMod p)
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
  have hYlo : -(A : ℤ) ≤ Y := by dsimp [Y]; omega
  have hYhi : Y ≤ A := by dsimp [Y]; omega
  have hxy : (X : ZMod p) = r * (Y : ZMod p) := by
    dsimp [X, Y, f] at huv ⊢
    push_cast at huv ⊢
    linear_combination huv
  have hNmod : ((X ^ 2 + 5 * Y ^ 2 : ℤ) : ZMod p) = 0 := by
    calc
      ((X ^ 2 + 5 * Y ^ 2 : ℤ) : ZMod p) = (X : ZMod p) ^ 2 + 5 * (Y : ZMod p) ^ 2 := by push_cast; ring
      _ = (r * (Y : ZMod p)) ^ 2 + 5 * (Y : ZMod p) ^ 2 := by rw [hxy]
      _ = 0 := by calc
        (r * (Y : ZMod p)) ^ 2 + 5 * (Y : ZMod p) ^ 2 = (r * r) * ((Y : ZMod p) ^ 2) + 5 * (Y : ZMod p) ^ 2 := by ring
        _ = 0 := by rw [← hr]; ring
  have hdiv : (p : ℤ) ∣ X ^ 2 + 5 * Y ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hNmod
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
  have hNpos : 0 < X ^ 2 + 5 * Y ^ 2 := by
    rcases hnotzero with hX | hY
    · have hsq : 0 < X ^ 2 := sq_pos_of_ne_zero hX
      nlinarith [sq_nonneg Y]
    · have hsq : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
      nlinarith [sq_nonneg X]
  have hXs : X ^ 2 < (p : ℤ) := by
    have hA' : (A : ℤ) * A < p := by exact_mod_cast hAsq
    nlinarith
  have hYs : Y ^ 2 < (p : ℤ) := by
    have hA' : (A : ℤ) * A < p := by exact_mod_cast hAsq
    nlinarith
  have hNlt : X ^ 2 + 5 * Y ^ 2 < 6 * (p : ℤ) := by nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have hp0 : 0 ≤ (p : ℤ) := by exact_mod_cast hp.pos.le
    have hle : (p : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hp0 hk0'
    rw [hk] at hNpos
    nlinarith
  have hklt : k < 6 := by
    by_contra hk4
    have hk4' : 6 ≤ k := by omega
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hle : 6 * (p : ℤ) ≤ (p : ℤ) * k := by simpa [mul_comm] using (Int.mul_le_mul_left hp0).2 hk4'
    rw [hk] at hNlt
    nlinarith
  have hp4 : (p:ℤ)%4=1 := by exact_mod_cast hpm
  have hp8 : (2*(p:ℤ))%8=2 := by omega
  interval_cases k
  · exact ⟨X,Y,by nlinarith [hk]⟩
  · have hm := congrArg (fun z : ℤ => z%8) hk
    have hm' : (X^2+5*Y^2)%8=2 := by simpa [mul_comm] using hm.trans (by simpa [mul_comm] using hp8)
    rcases sq_mod_eight X with hx|hx|hx <;> rcases sq_mod_eight Y with hy|hy|hy <;>
      norm_num [Int.add_emod,Int.mul_emod,hx,hy] at hm'
  · have hm := congrArg (fun z : ℤ => z%4) hk
    rcases sq_mod_four X with hx|hx <;> rcases sq_mod_four Y with hy|hy <;>
      norm_num [Int.add_emod,Int.mul_emod,hx,hy,hp4] at hm
  · have hXY : (2:ℤ) ∣ X ∧ (2:ℤ) ∣ Y := by
      have hm := congrArg (fun z : ℤ => z%4) hk
      have hmods : X^2%4=0 ∧ Y^2%4=0 := by
        rcases sq_mod_four X with hx|hx <;> rcases sq_mod_four Y with hy|hy <;>
          norm_num [Int.add_emod,Int.mul_emod,hx,hy] at hm <;> simp [hx,hy]
      obtain ⟨hx,hy⟩ := hmods
      constructor
      · apply Int.prime_two.dvd_of_dvd_pow
        exact dvd_trans (by norm_num : (2:ℤ) ∣ 4) (Int.dvd_iff_emod_eq_zero.mpr hx)
      · apply Int.prime_two.dvd_of_dvd_pow
        exact dvd_trans (by norm_num : (2:ℤ) ∣ 4) (Int.dvd_iff_emod_eq_zero.mpr hy)
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hXY
    rw [hu,hv] at hk
    exact ⟨u,v,by nlinarith only [hk]⟩
  · have hXdvd : (5:ℤ) ∣ X := by
      have hsquare : (5:ℤ) ∣ X^2 := ⟨(p:ℤ)-Y^2, by nlinarith only [hk]⟩
      exact (show Prime (5:ℤ) from Int.prime_iff_natAbs_prime.mpr Nat.prime_five).dvd_of_dvd_pow hsquare
    obtain ⟨u,hu⟩ := hXdvd
    rw [hu] at hk
    exact ⟨Y,u,by nlinarith only [hk]⟩

/-- Cox, [P2-1]. Let `p` be an odd prime distinct from `5`. The equation `p = x² + 5y²` has an integer
solution if and only if `p ≡ 1, 9 (mod 20)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hp5 : p ≠ 5) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ↔ p % 20 = 1 ∨ p % 20 = 9 := by
  constructor
  · rintro ⟨x,y,hxy⟩
    have hp2 : p%2=1 := Nat.odd_iff.mp hodd
    have hp5mod : p%5≠0 := by
      intro he
      exact hp5 ((hp.dvd_iff_eq (by norm_num)).mp (Nat.dvd_iff_mod_eq_zero.mpr he))
    have hm := congrArg (fun z : ℤ => z%20) hxy
    have hpodd : (p:ℤ)%2=1 := by exact_mod_cast hp2
    have hp5Z : (p:ℤ)%5≠0 := by exact_mod_cast hp5mod
    have hmod : (p:ℤ)%20=1 ∨ (p:ℤ)%20=9 := by
      rcases sq_mod_twenty x with hx|hx|hx|hx|hx|hx <;>
        rcases sq_mod_twenty y with hy|hy|hy|hy|hy|hy <;>
          norm_num [Int.add_emod,Int.mul_emod,hx,hy] at hm <;> omega
    exact_mod_cast hmod
  · intro hmod
    have hp4 : p%4=1 := by omega
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hpcast : (p:ZMod 5)=1 ∨ (p:ZMod 5)=4 := by
      rcases hmod with h|h
      · left; apply (ZMod.natCast_eq_natCast_iff' p 1 5).mpr; omega
      · right; apply (ZMod.natCast_eq_natCast_iff' p 4 5).mpr; omega
    have hsp : IsSquare (p:ZMod 5) := by
      rcases hpcast with h|h
      · rw [h]; exact ⟨1,by decide⟩
      · rw [h]; exact ⟨2,by decide⟩
    have hs5 : IsSquare (5:ZMod p) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : 5≠2)).mpr hsp
    have hsm : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hs : IsSquare (-5:ZMod p) := by simpa using hsm.mul hs5
    exact rep_of_neg_five_square p hp hp4 hs

end Cox_P2_1

#print axioms Cox_P2_1.statement
