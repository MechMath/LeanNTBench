/- @problem
id:          NT-0166
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P2_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/176
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option maxHeartbeats 1000000

namespace Cox_P1_3

private theorem sq_mod_three (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have hlo : 0 ≤ x % 3 := Int.emod_nonneg _ (by norm_num)
  have hhi : x % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  interval_cases h : x % 3 <;> rw [show x ^ 2 = x * x by ring, Int.mul_emod, h] <;> norm_num

private theorem neg_three_square (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hmod : p % 3 = 1) : IsSquare (-3 : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h3 : p ≠ 3 := by intro he; simp [he] at hmod
  have hpodd := hp.odd_of_ne_two hodd
  have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := 3) hodd (by norm_num)
  have hleg3 : legendreSym 3 p = 1 := by
    change quadraticChar (ZMod 3) (p : ZMod 3) = 1
    have hpCast : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 3).2 hmod
    rw [hpCast]
    simp
  have hsign : (-1 : ℤ) ^ (p / 2) = legendreSym p (-1) := by
    rw [legendreSym.at_neg_one hodd, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hpodd)]
  have hsquare : ((-1 : ℤ) ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show p / 2 * 2 = 2 * (p / 2) by omega, pow_mul, neg_one_sq, one_pow]
  have hlegp : legendreSym p 3 = (-1 : ℤ) ^ (p / 2) := by
    have hqr' : 1 = (-1 : ℤ) ^ (p / 2) * legendreSym p 3 := by
      simpa [hleg3] using hqr
    have hprod : (-1 : ℤ) ^ (p / 2) * legendreSym p 3 =
        (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) := by
      calc
        _ = 1 := hqr'.symm
        _ = ((-1 : ℤ) ^ (p / 2)) ^ 2 := hsquare.symm
        _ = (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) := by rw [pow_two]
    have hne : (-1 : ℤ) ^ (p / 2) ≠ 0 := by
      intro hz
      rw [hz] at hsquare
      norm_num at hsquare
    exact mul_left_cancel₀ hne hprod
  have hneg3 : legendreSym p (-3) = 1 := by
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]
    calc
      legendreSym p (-1) * legendreSym p 3 = (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) := by rw [← hsign, hlegp]
      _ = ((-1 : ℤ) ^ (p / 2)) ^ 2 := by rw [pow_two]
      _ = 1 := hsquare
  simpa using (legendreSym.eq_one_iff p (by
    intro hz
    have : (p : ℤ) ∣ -3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hp3 : p ∣ 3 := (Int.natCast_dvd_natCast).mp (by simpa using this)
    have : p = 3 := (Nat.prime_three.eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one
    exact h3 this)).mp hneg3

private theorem rep_of_neg_three_square (p : ℕ) (hp : p.Prime) (hpm : p % 3 = 1)
    (hs : IsSquare (-3 : ZMod p)) : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 := by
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
  have hNmod : ((X ^ 2 + 3 * Y ^ 2 : ℤ) : ZMod p) = 0 := by
    calc
      ((X ^ 2 + 3 * Y ^ 2 : ℤ) : ZMod p) = (X : ZMod p) ^ 2 + 3 * (Y : ZMod p) ^ 2 := by push_cast; ring
      _ = (r * (Y : ZMod p)) ^ 2 + 3 * (Y : ZMod p) ^ 2 := by rw [hxy]
      _ = 0 := by calc
        (r * (Y : ZMod p)) ^ 2 + 3 * (Y : ZMod p) ^ 2 = (r * r) * ((Y : ZMod p) ^ 2) + 3 * (Y : ZMod p) ^ 2 := by ring
        _ = 0 := by rw [← hr]; ring
  have hdiv : (p : ℤ) ∣ X ^ 2 + 3 * Y ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hNmod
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
  have hNpos : 0 < X ^ 2 + 3 * Y ^ 2 := by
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
  have hNlt : X ^ 2 + 3 * Y ^ 2 < 4 * (p : ℤ) := by nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have hp0 : 0 ≤ (p : ℤ) := by exact_mod_cast hp.pos.le
    have hle : (p : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hp0 hk0'
    rw [hk] at hNpos
    nlinarith
  have hklt : k < 4 := by
    by_contra hk4
    have hk4' : 4 ≤ k := by omega
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hle : 4 * (p : ℤ) ≤ (p : ℤ) * k := by simpa [mul_comm] using (Int.mul_le_mul_left hp0).2 hk4'
    rw [hk] at hNlt
    nlinarith
  have hkc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hkc with hk1 | hk2 | hk3
  · refine ⟨X, Y, ?_⟩
    rw [hk1] at hk
    nlinarith [hk]
  · have hmod3 : (X ^ 2 + 3 * Y ^ 2) % 3 = (2 * (p : ℤ)) % 3 := by
      simpa [hk2, mul_comm] using congrArg (fun z : ℤ => z % 3) hk
    simp [Int.add_emod, Int.mul_emod] at hmod3
    have hpmod3 : (p : ℤ) % 3 = 1 := by exact_mod_cast hpm
    rw [hpmod3] at hmod3
    rcases sq_mod_three X with hX | hX <;> rw [hX] at hmod3 <;> norm_num at hmod3
  · have hmod3 : X ^ 2 % 3 = 0 := by
      have hm : (X ^ 2 + 3 * Y ^ 2) % 3 = (3 * (p : ℤ)) % 3 := by
        simpa [hk3, mul_comm] using congrArg (fun z : ℤ => z % 3) hk
      simpa [Int.add_emod, Int.mul_emod] using hm
    have hXdvd : (3 : ℤ) ∣ X := Int.prime_three.dvd_of_dvd_pow (Int.dvd_iff_emod_eq_zero.mpr hmod3)
    obtain ⟨u, hu⟩ := hXdvd
    refine ⟨Y, u, ?_⟩
    rw [hk3] at hk
    nlinarith [hk, hu]

/-- Cox, [P1-3]. Let `p` be an odd prime. The equation `p = x² + 3y²` has an integer
solution if and only if `p = 3` or `p ≡ 1 (mod 3)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2) ↔ p = 3 ∨ p % 3 = 1 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hm : (p : ℤ) % 3 = 0 ∨ (p : ℤ) % 3 = 1 := by
      rw [hxy, Int.add_emod, Int.mul_emod]
      rcases sq_mod_three x with hx | hx <;> simp [hx]
    have hm' : p % 3 = 0 ∨ p % 3 = 1 := by exact_mod_cast hm
    rcases hm' with hp0 | hp1
    · left
      have hdiv : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hp0
      exact (hp.dvd_iff_eq (by norm_num)).mp hdiv
    · exact Or.inr hp1
  · rintro (hp3 | hp1)
    · subst p
      exact ⟨0, 1, by norm_num⟩
    · have htwo : p ≠ 2 := by
        rcases hodd with ⟨k, hk⟩
        omega
      exact rep_of_neg_three_square p hp hp1 (neg_three_square p hp htwo hp1)

end Cox_P1_3



/- ═══════════════ [P2-3] p odd prime: p = x² + 27y² or 4x² + 2xy + 7y² ⟺ p ≡ 1 (mod 3) ═══════════════ -/

namespace Cox_P2_3

/-- Cox, [P2-3]. Let `p` be an odd prime. Then `p` can be expressed in the form
`x² + 27y²` or `4x² + 2xy + 7y²` with `x, y` integers, if and only if `p ≡ 1 (mod 3)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ∨
      (∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2)) ↔ p % 3 = 1 := by
  constructor
  · intro h
    have hp3 : p ≠ 3 := by
      intro he
      subst p
      rcases h with ⟨x,y,hxy⟩ | ⟨x,y,hxy⟩
      · norm_num at hxy
        have hy : y = 0 := by
          by_contra hy
          nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]
        subst y
        have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x+2),sq_nonneg (x-2)]
        obtain ⟨hxlo,hxhi⟩ := hx
        interval_cases x <;> norm_num at hxy
      · norm_num at hxy
        have heq : (4*x+y)^2+27*y^2=12 := by linear_combination 4*hxy.symm
        have hy : y = 0 := by
          by_contra hy
          nlinarith [sq_nonneg (4*x+y),sq_pos_of_ne_zero hy]
        subst y
        omega
    have hm : (p : ℤ) % 3 = 0 ∨ (p : ℤ) % 3 = 1 := by
      rcases h with ⟨x,y,hxy⟩ | ⟨x,y,hxy⟩
      · rw [hxy]
        have hx0 := Int.emod_nonneg x (by norm_num : (3:ℤ) ≠ 0)
        have hx3 := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<3)
        interval_cases hx : x % 3 <;> norm_num [Int.add_emod,Int.mul_emod,pow_two, Int.mul_emod,hx]
      · have heq : (4*x^2+2*x*y+7*y^2)%3=(x+y)^2%3 := by
          have hid : 4*x^2+2*x*y+7*y^2=(x+y)^2+3*(x^2+2*y^2) := by ring
          rw [hid]; simp [Int.add_emod]
        rw [hxy,heq]
        have hx0 := Int.emod_nonneg (x+y) (by norm_num : (3:ℤ) ≠ 0)
        have hx3 := Int.emod_lt_of_pos (x+y) (by norm_num : (0:ℤ)<3)
        interval_cases hx : (x+y) % 3 <;> norm_num [pow_two, Int.mul_emod,hx]
    have hmN : p%3=0 ∨ p%3=1 := by exact_mod_cast hm
    rcases hmN with hmN | hmN
    · exact False.elim (hp3 ((hp.dvd_iff_eq (by norm_num)).mp (Nat.dvd_iff_mod_eq_zero.mpr hmN)))
    · exact hmN
  · intro hmod
    obtain ⟨x,y,hxy⟩ := (Cox_P1_3.statement p hp hodd).mpr (Or.inr hmod)
    by_cases hy : (3:ℤ) ∣ y
    · obtain ⟨v,rfl⟩ := hy
      exact Or.inl ⟨x,v,by nlinarith [hxy]⟩
    · have hx3 : x%3≠0 := by
        intro hx
        have hm : (p:ℤ)%3=1 := by exact_mod_cast hmod
        rw [hxy] at hm
        norm_num [Int.add_emod,Int.mul_emod,pow_two, Int.mul_emod,hx] at hm
      have hy3 : y%3≠0 := fun h => hy (Int.dvd_iff_emod_eq_zero.mpr h)
      have hd : (3:ℤ) ∣ (x-y) ∨ (3:ℤ) ∣ (x+y) := by
        have hx0 := Int.emod_nonneg x (by norm_num : (3:ℤ) ≠ 0)
        have hxlt := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<3)
        have hy0 := Int.emod_nonneg y (by norm_num : (3:ℤ) ≠ 0)
        have hylt := Int.emod_lt_of_pos y (by norm_num : (0:ℤ)<3)
        have hx : x%3=1 ∨ x%3=2 := by omega
        have hy : y%3=1 ∨ y%3=2 := by omega
        simp only [Int.dvd_iff_emod_eq_zero]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          norm_num [Int.sub_emod,Int.add_emod,hx,hy]
      have make (y : ℤ) (hxy : (p:ℤ)=x^2+3*y^2) (hd : (3:ℤ) ∣ (x-y)) :
          ∃ u v : ℤ, (p:ℤ)=4*u^2+2*u*v+7*v^2 := by
        obtain ⟨v,hv⟩ := hd
        have hx : x = y+3*v := by omega
        rw [hx] at hxy
        exact ⟨-v-y,v,by nlinarith only [hxy]⟩
      rcases hd with hd | hd
      · exact Or.inr (make y hxy hd)
      · exact Or.inr (make (-y) (by nlinarith [hxy]) (by simpa using hd))

end Cox_P2_3

#print axioms Cox_P2_3.statement
