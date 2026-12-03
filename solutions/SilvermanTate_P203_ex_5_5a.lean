import Mathlib

/- ═══════════════ P203, Exercise 5.5(a) — x³+y³ = p solvable in ℤ ⟺ p = 3u²+3u+1 ═══════════════ -/

namespace P203_ex_5_5a

/-- **Silverman–Tate, Exercise 5.5(a).** Let `p` be an odd prime. Then the equation `x³ + y³ = p`
has a solution in integers if and only if `p = 3u² + 3u + 1` for some integer `u`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, x ^ 3 + y ^ 3 = (p : ℤ)) ↔ ∃ u : ℤ, (p : ℤ) = 3 * u ^ 2 + 3 * u + 1 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    let s : ℤ := x + y
    let q : ℤ := x ^ 2 - x * y + y ^ 2
    have hfac : (p : ℤ) = s * q := by
      dsimp [s, q]
      calc
        (p : ℤ) = x ^ 3 + y ^ 3 := hxy.symm
        _ = (x + y) * (x ^ 2 - x * y + y ^ 2) := by ring
    have hpint : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hqnonneg : 0 ≤ q := by
      dsimp [q]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
    have hqpos : 0 < q := by
      by_contra hn
      have hqzero : q = 0 := le_antisymm (le_of_not_gt hn) hqnonneg
      rw [hqzero, mul_zero] at hfac
      omega
    have hspos : 0 < s := by
      by_contra hn
      have hsle : s ≤ 0 := le_of_not_gt hn
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hsle hqnonneg
      rw [← hfac] at hnonpos
      omega
    have hnatfac : p = s.toNat * q.toNat := by
      have hcast : (p : ℤ) = (s.toNat : ℤ) * (q.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hspos), Int.toNat_of_nonneg (le_of_lt hqpos)]
        exact hfac
      exact_mod_cast hcast
    have hsdvd : s.toNat ∣ p := ⟨q.toNat, hnatfac⟩
    rcases hp.eq_one_or_self_of_dvd s.toNat hsdvd with hsone | hsp
    · have hs1 : s = 1 := by
        have hscast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (le_of_lt hspos)
        rw [← hscast]
        exact_mod_cast hsone
      have hsum : x + y = 1 := by simpa [s] using hs1
      have hpq : (p : ℤ) = q := by simpa [hs1] using hfac
      have hqform : q = 3 * x ^ 2 - 3 * x + 1 := by
        have hy : y = 1 - x := by omega
        dsimp [q]
        rw [hy]
        ring
      refine ⟨-x, ?_⟩
      calc
        (p : ℤ) = q := hpq
        _ = 3 * (-x) ^ 2 + 3 * (-x) + 1 := by rw [hqform]; ring
    · have hsEq : s = (p : ℤ) := by
        have hscast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (le_of_lt hspos)
        rw [← hscast]
        exact_mod_cast hsp
      have hqNatOne : q.toNat = 1 := by
        have hmul : p * q.toNat = p := by simpa [hsp] using hnatfac.symm
        apply Nat.mul_left_cancel hp.pos
        simpa using hmul
      have hqOne : q = 1 := by
        have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (le_of_lt hqpos)
        rw [← hqcast]
        exact_mod_cast hqNatOne
      have hidentity : 4 * q = s ^ 2 + 3 * (x - y) ^ 2 := by
        dsimp [s, q]
        ring
      have hp3 : 3 ≤ p := by
        have hpne2 : p ≠ 2 := by
          intro he
          subst p
          rcases hodd with ⟨k, hk⟩
          omega
        have hple : 2 ≤ p := hp.two_le
        omega
      have hs3 : (3 : ℤ) ≤ s := by rw [hsEq]; exact_mod_cast hp3
      have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
      have hcontradiction : False := by
        rw [hqOne] at hidentity
        nlinarith [sq_nonneg (s - 3)]
      exact hcontradiction.elim
  · rintro ⟨u, hpform⟩
    refine ⟨-u, u + 1, ?_⟩
    calc
      (-u) ^ 3 + (u + 1) ^ 3 = 3 * u ^ 2 + 3 * u + 1 := by ring
      _ = (p : ℤ) := hpform.symm

end P203_ex_5_5a
