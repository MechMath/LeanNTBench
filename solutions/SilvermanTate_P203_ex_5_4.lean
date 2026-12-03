import Mathlib

/- ═══════════════ P203, Exercise 5.4 — x³+y³ = m has at most d(m) solutions with x ≤ y ═══════════════ -/

namespace P203_ex_5_4

/-- **Silverman–Tate, Exercise 5.4.** Let `m ≥ 2` be an integer, and let `d(m)` denote the number
of distinct positive divisors of `m`. Then the equation `x³ + y³ = m` has no more than `d(m)`
solutions in pairs of integers `(x, y)` with `x ≤ y`.

FIDELITY: `d(m)` is `m.divisors.card` (`Nat.divisors`); "at most `d(m)` solutions" is encoded as:
every `Finset` of distinct solution pairs with `x ≤ y` has cardinality `≤ d(m)`. This is
equivalent to the solution set being finite with at most `d(m)` elements. -/
theorem statement (m : ℕ) (hm : 2 ≤ m) (S : Finset (ℤ × ℤ))
    (hS : ∀ P ∈ S, P.1 ^ 3 + P.2 ^ 3 = (m : ℤ) ∧ P.1 ≤ P.2) :
    S.card ≤ m.divisors.card := by
  let f : ℤ × ℤ → ℕ := fun P => (P.1 + P.2).toNat
  apply Finset.card_le_card_of_injOn f
  · intro P hP
    rcases hS P hP with ⟨hEq, hLe⟩
    change (P.1 + P.2).toNat ∈ m.divisors
    let q : ℤ := P.1 ^ 2 - P.1 * P.2 + P.2 ^ 2
    have hfac : (m : ℤ) = (P.1 + P.2) * q := by
      dsimp [q]
      nlinarith [hEq]
    have hqnonneg : 0 ≤ q := by
      dsimp [q]
      nlinarith [sq_nonneg (P.1 - P.2), sq_nonneg P.1, sq_nonneg P.2]
    have hqne : q ≠ 0 := by
      intro hq
      rw [hq] at hfac
      have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      norm_num at hfac
      omega
    have hqpos : 0 < q := by omega
    have hsumpos : 0 < P.1 + P.2 := by
      by_contra hnot
      have hsumle : P.1 + P.2 ≤ 0 := by omega
      have hprodle : (P.1 + P.2) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsumle hqnonneg
      have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      nlinarith
    have hnat : (P.1 + P.2).toNat * q.toNat = m := by
      have hcast : (((P.1 + P.2).toNat * q.toNat : ℕ) : ℤ) = m := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hsumpos.le, Int.toNat_of_nonneg hqnonneg]
        nlinarith [hfac]
      exact_mod_cast hcast
    apply (Nat.mem_divisors).2
    constructor
    · exact ⟨q.toNat, by simpa [Nat.mul_comm] using hnat.symm⟩
    · omega
  · intro P hP Q hQ hf
    rcases P with ⟨x, y⟩
    rcases Q with ⟨u, v⟩
    rcases hS (x, y) hP with ⟨hxy, hxyord⟩
    rcases hS (u, v) hQ with ⟨huv, huvord⟩
    change (x + y).toNat = (u + v).toNat at hf
    have hsumpos₁ : 0 < x + y := by
      let q : ℤ := x ^ 2 - x * y + y ^ 2
      have hfac : (m : ℤ) = (x + y) * q := by dsimp [q]; nlinarith [hxy]
      have hqnonneg : 0 ≤ q := by
        dsimp [q]
        nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
      have hqne : q ≠ 0 := by
        intro hq
        rw [hq] at hfac
        have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        norm_num at hfac
        omega
      have hqpos : 0 < q := by omega
      by_contra hnot
      have hsumle : x + y ≤ 0 := by omega
      have hprodle : (x + y) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsumle hqnonneg
      have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      nlinarith
    have hsumpos₂ : 0 < u + v := by
      let q : ℤ := u ^ 2 - u * v + v ^ 2
      have hfac : (m : ℤ) = (u + v) * q := by dsimp [q]; nlinarith [huv]
      have hqnonneg : 0 ≤ q := by
        dsimp [q]
        nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
      have hqne : q ≠ 0 := by
        intro hq
        rw [hq] at hfac
        have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        norm_num at hfac
        omega
      have hqpos : 0 < q := by omega
      by_contra hnot
      have hsumle : u + v ≤ 0 := by omega
      have hprodle : (u + v) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsumle hqnonneg
      have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      nlinarith
    have hsum : x + y = u + v := by
      have hcast : (((x + y).toNat : ℕ) : ℤ) = (((u + v).toNat : ℕ) : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) hf
      rw [Int.toNat_of_nonneg hsumpos₁.le, Int.toNat_of_nonneg hsumpos₂.le] at hcast
      exact hcast
    have hxyform : x ^ 3 + y ^ 3 = (x + y) ^ 3 - 3 * (x + y) * (x * y) := by ring
    have huvform : u ^ 3 + v ^ 3 = (u + v) ^ 3 - 3 * (u + v) * (u * v) := by ring
    rw [← hsum] at huvform
    have hscaled : (3 * (x + y)) * (x * y) = (3 * (x + y)) * (u * v) := by
      nlinarith [hxyform, huvform, hxy, huv, hsum]
    have hcoef : 3 * (x + y) ≠ 0 := by positivity
    have hprod : x * y = u * v := mul_left_cancel₀ hcoef hscaled
    have hroot : (x - u) * (x - v) = 0 := by nlinarith [hsum, hprod]
    rcases mul_eq_zero.mp hroot with hxu | hxv
    · have hyv : y = v := by omega
      have hxu' : x = u := by omega
      exact Prod.ext hxu' hyv
    · have hyu : y = u := by omega
      have huvEq : u = v := by omega
      have hxv' : x = v := by omega
      have hxu' : x = u := by omega
      have hyv : y = v := by omega
      exact Prod.ext hxu' hyv

end P203_ex_5_4
