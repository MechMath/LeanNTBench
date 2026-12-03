/- @problem
id:          NT-0240
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_23.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/250
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 7.23 -/
namespace ENT_7_ex23

/-- (J&J Ex 7.23)
"Show that if $n > 2$ then a quadratic residue mod $(n)$ cannot also be a
primitive root mod $(n)$."
(A quadratic residue mod `n` is a unit that is a square; a primitive root is
an element of order φ(n).) -/
theorem statement (n : ℕ) (hn : 2 < n) (a : ZMod n) (ha : IsUnit a)
    (hsq : IsSquare a) : orderOf a ≠ Nat.totient n := by
  intro horder
  obtain ⟨b, hb⟩ := hsq
  have hbunit : IsUnit b := by
    have hprod : IsUnit (b * b) := by rw [← hb]; exact ha
    exact (IsUnit.mul_iff.mp hprod).1
  let u := hbunit.unit
  have hbtot : b ^ Nat.totient n = 1 := by
    have hh := congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) (ZMod.pow_totient u)
    have h : (↑u : ZMod n) ^ Nat.totient n = 1 := by
      simpa only [map_pow] using hh
    simpa only [u, hbunit.unit_spec] using h
  have hphi_two : 2 ≤ Nat.totient n := by
    rcases (even_iff_two_dvd.mp (Nat.totient_even hn)) with ⟨k, hk⟩
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
    omega
  have heq : 2 * (Nat.totient n / 2) = Nat.totient n := by
    have he := Nat.even_iff.mp (Nat.totient_even hn)
    omega
  have haPow : a ^ (Nat.totient n / 2) = 1 := by
    calc
      a ^ (Nat.totient n / 2) = b ^ (2 * (Nat.totient n / 2)) := by
        rw [hb, ← pow_two, ← pow_mul]
      _ = b ^ Nat.totient n := by rw [heq]
      _ = 1 := hbtot
  have hdiv : Nat.totient n ∣ Nat.totient n / 2 := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (by simpa [horder] using haPow)
  apply (Nat.not_dvd_of_pos_of_lt (by omega : 0 < Nat.totient n / 2) (by omega : Nat.totient n / 2 < Nat.totient n)) hdiv

end ENT_7_ex23
