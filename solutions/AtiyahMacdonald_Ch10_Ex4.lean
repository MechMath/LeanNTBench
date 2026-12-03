/- @problem
id:          NT-0098
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex4.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/107
upstream:
reviewed_by:
defects:
-/
import Mathlib

universe u

namespace AM_10_ex4

open scoped nonZeroDivisors

theorem statement_a (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (x : A) (hx : x ∈ nonZeroDivisors A) :
    algebraMap A (AdicCompletion a A) x ∈ nonZeroDivisors (AdicCompletion a A) := by
  classical
  have hreg : IsSMulRegular (AdicCompletion a A) x :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  apply hreg.right_eq_zero_of_smul
  simpa [Algebra.smul_def] using hy

theorem statement_b :
    ¬ ∀ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (a : Ideal A),
        IsDomain A → IsDomain (AdicCompletion a A) := by
  intro h
  let A := ℤ
  letI : CommRing A := inferInstance
  letI : IsNoetherianRing A := inferInstance
  let a : Ideal A := ⊤
  have hcomp : IsDomain (AdicCompletion a A) := h A inferInstance inferInstance a inferInstance
  letI : IsDomain (AdicCompletion a A) := hcomp
  have hpow (n : ℕ) : (a ^ n : Ideal A) • (⊤ : Submodule A A) = ⊤ := by
    simp [a]
  haveI : Subsingleton (AdicCompletion a A) := by
    refine ⟨fun x y ↦ ?_⟩
    apply AdicCompletion.ext
    intro n
    haveI : Subsingleton (A ⧸ (a ^ n • (⊤ : Submodule A A))) := by
      rw [hpow n]
      infer_instance
    exact Subsingleton.elim _ _
  exact (zero_ne_one : (0 : AdicCompletion a A) ≠ 1) (Subsingleton.elim _ _)

end AM_10_ex4
