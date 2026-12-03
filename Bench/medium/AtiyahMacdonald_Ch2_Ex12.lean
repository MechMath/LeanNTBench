/- @problem
id:          NT-0091
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/AtiyahMacdonald_Ch2_Ex12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/100
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch2_Ex12




/- ═══════════════ [AM 2.12] kernel of a surjection M ↠ Aⁿ is f.g. ═══════════════ -/

namespace AM_2_ex12

/-- **A&M Ch 2, Ex 12.** "Let `M` be a finitely generated `A`-module and `φ : M → Aⁿ` a
surjective homomorphism.  Show that `Ker(φ)` is finitely generated." -/
theorem statement {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] {n : ℕ} (φ : M →ₗ[A] (Fin n → A))
    (hφ : Function.Surjective φ) :
    (LinearMap.ker φ).FG := by
  sorry

end AM_2_ex12

end AtiyahMacdonald_Ch2_Ex12
