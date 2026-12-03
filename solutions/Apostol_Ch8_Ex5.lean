/- @problem
id:          NT-0044
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex5.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/53
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.5 -/
namespace Apostol_Ch8_Ex5

open DirichletCharacter

/-- A Dirichlet character `χ` is *real* (real-valued) if `(χ a).im = 0` for all `a`. -/
def IsReal {k : ℕ} (χ : DirichletCharacter ℂ k) : Prop := ∀ a : ZMod k, (χ a).im = 0

/-- Exercise 8.5.  There exists no real primitive character `χ` mod `k` if `k = 2m`
with `m` odd.

In LaTeX: there is no real primitive Dirichlet character `\chi \bmod k` when
`k = 2m` with `m` odd.

(Apostol Ch.8, Ex. 5) -/
theorem statement (m : ℕ) (hm : Odd m) (hm1 : 1 ≤ m) :
    ¬ ∃ χ : DirichletCharacter ℂ (2 * m), χ.IsPrimitive ∧ IsReal χ := by
  rintro ⟨χ, hprim, _⟩
  have hn : 2 * m ≠ 0 := by omega
  letI : NeZero (2 * m) := ⟨hn⟩
  have hfac : χ.FactorsThrough m := by
    apply (factorsThrough_iff_ker_unitsMap (χ := χ) (dvd_mul_left m 2)).2
    intro x hx
    have hmap : ZMod.unitsMap (dvd_mul_left m 2) x = 1 :=
      MonoidHom.mem_ker.mp hx
    have hred : (x.val.val : ZMod m) = (1 : ZMod m) := by
      have := congrArg Units.val hmap
      rw [ZMod.unitsMap_val, Units.val_one] at this
      change (ZMod.cast (x.val : ZMod (2 * m)) : ZMod m) = (1 : ZMod m) at this
      rw [← ZMod.natCast_zmod_val x.val,
        ZMod.cast_natCast (dvd_mul_left m 2)] at this
      exact this
    have hcong : x.val.val ≡ 1 [MOD m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast hred)
    have hmod : x.val.val % m = 1 % m := by
      change x.val.val % m = 1 % m
      exact hcong
    have hlt : x.val.val < 2 * m := ZMod.val_lt x.val
    have hcop : Nat.Coprime x.val.val (2 * m) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [ZMod.natCast_zmod_val] using x.isUnit)
    have hnot2 : ¬ 2 ∣ x.val.val := by
      intro h2
      have hd := Nat.dvd_gcd h2 (show 2 ∣ 2 * m from ⟨m, rfl⟩)
      simp [hcop] at hd
    have hxval : x.val.val = 1 := by
      have hxne : 1 ≤ x.val.val := by
        by_contra h
        have hz : x.val.val = 0 := by omega
        exact hnot2 (by simp [hz])
      obtain ⟨t, ht⟩ :=
        (Nat.modEq_iff_exists_eq_add (a := 1) (b := x.val.val) hxne).mp hcong.symm
      have hor : x.val.val = 1 ∨ x.val.val = m + 1 := by
        rw [ht]
        have htlt : t < 2 := by
          by_contra h
          have ht2 : 2 ≤ t := by omega
          have hprod : 2 * m ≤ m * t := by
            simpa [Nat.mul_comm] using Nat.mul_le_mul_left m ht2
          rw [ht] at hlt
          omega
        have : t = 0 ∨ t = 1 := by omega
        rcases this with h | h
        · left
          simp [h]
        · right
          simp [h, Nat.add_comm]
      rcases hor with h | h
      · exact h
      · have h2 : 2 ∣ m + 1 := by
          obtain ⟨k, hk⟩ := hm
          rw [hk]
          omega
        exact False.elim (hnot2 (h ▸ h2))
    have hxone : x = 1 := by
      apply Units.ext
      apply ZMod.val_injective
      simpa [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] using hxval
    apply MonoidHom.mem_ker.mpr
    simp [hxone]
  have hle : χ.conductor ≤ m :=
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).2 hfac)
  rw [DirichletCharacter.isPrimitive_def] at hprim
  omega

end Apostol_Ch8_Ex5
