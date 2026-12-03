import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Ring.Idempotent

/-! Idempotents lift through complete adic quotients. Used to show that the
residue algebra of a finite unramified Cohen field extension is a field. -/

namespace LeanNTBench.PAdicHodge
open Polynomial

variable {A : Type*} [CommRing A] (I : Ideal A) [IsAdicComplete I A]

theorem exists_idempotent_lift (e : A ⧸ I) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ Ideal.Quotient.mk I a = e := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective e
    let f : A[X] := X ^ 2 - X
    have hf : f.Monic := by
      exact (monic_X_pow 2).sub_of_left (by simp)
    have hroot : f.eval a₀ ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [f, pow_two, sub_eq_zero] using he
    have hderiv : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)) := by
      have hh : (2 * Ideal.Quotient.mk I a₀ - 1) *
          (2 * Ideal.Quotient.mk I a₀ - 1) = 1 := by
        have h : Ideal.Quotient.mk I a₀ * Ideal.Quotient.mk I a₀ = Ideal.Quotient.mk I a₀ := he
        calc
          _ = 4 * (Ideal.Quotient.mk I a₀ * Ideal.Quotient.mk I a₀) -
            4 * Ideal.Quotient.mk I a₀ + 1 := by ring
          _ = 1 := by rw [h]; ring
      have hu : IsUnit (2 * Ideal.Quotient.mk I a₀ - 1) :=
        isUnit_iff_exists_inv.mpr ⟨_, hh⟩
      simpa only [f, derivative_sub, derivative_X_pow, derivative_X,
        eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
        map_sub, map_mul, map_ofNat, map_one, Nat.reduceSub, pow_one] using hu
    obtain ⟨a, ha, hmod⟩ := HenselianRing.is_henselian f hf a₀ hroot hderiv
    refine ⟨a, ?_, ?_⟩
    · simpa [Polynomial.IsRoot, f, pow_two, sub_eq_zero] using ha
    · have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmod
      simpa only [map_sub, sub_eq_zero] using h

/-- A complete domain has no new idempotents in its adic residue quotient. -/
theorem residue_idempotent_eq_zero_or_one [IsDomain A]
    (e : A ⧸ I) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a, ha, rfl⟩ := exists_idempotent_lift I e he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp ha with h | h
  · left; simp [h]
  · right; simp [h]

end LeanNTBench.PAdicHodge
