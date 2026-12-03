import Mathlib

/- ═══════════════ [P1-1] p odd prime: p = x² + y² ⟺ p ≡ 1 (mod 4) ═══════════════ -/

namespace Cox_P1_1

/-- Cox, [P1-1]. Let `p` be an odd prime. The equation `p = x² + y²` has an integer
solution if and only if `p ≡ 1 (mod 4)`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2) ↔ p % 4 = 1 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hsquare (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
      rcases Int.even_or_odd z with hz | hz
      · left
        obtain ⟨k, hk⟩ := hz.two_dvd
        have hd : (4 : ℤ) ∣ z ^ 2 := by
          refine ⟨k ^ 2, ?_⟩
          rw [hk]
          ring
        exact (Int.dvd_iff_emod_eq_zero.mp hd)
      · right
        exact Int.sq_mod_four_eq_one_of_odd hz
    have hnot3 : p % 4 ≠ 3 := by
      intro hp3
      have hp3z : (p : ℤ) % 4 = 3 := by exact_mod_cast hp3
      have hsum : (x ^ 2 + y ^ 2) % 4 = 3 := by rw [← hxy]; exact hp3z
      rw [Int.add_emod] at hsum
      rcases hsquare x with hx | hx <;> rcases hsquare y with hy | hy <;>
        rw [hx, hy] at hsum <;> norm_num at hsum
    have hmodlt : p % 4 < 4 := Nat.mod_lt _ (by decide)
    have hoddmod : p % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  · intro hp1
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    refine ⟨x, y, ?_⟩
    exact_mod_cast hxy.symm

end Cox_P1_1
