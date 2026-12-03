/- @problem
id:          NT-0093
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex14
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/AtiyahMacdonald_Ch5_Ex14.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/102
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex14




/- ═══════════ [AM 5.14] Galois descent for the integral closure (Ch 5, Ex 14) ═══════════ -/

namespace AM_5_ex14

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Algebra A L] [IsScalarTower A K L]

/-- **A&M, Ch 5, Ex 14, first part.** "Let `A` be an integrally closed domain,
`K` its field of fractions and `L` a finite normal separable extension of `K`.
Let `G` be the Galois group of `L` over `K` and let `B` be the integral closure
of `A` in `L`. Show that `σ(B) = B` for all `σ ∈ G`."

`G = L ≃ₐ[K] L`, `B = integralClosure A L`; `σ(B)` is the image of `B` under
`σ` viewed as an `A`-algebra homomorphism. -/
theorem statement_a (σ : L ≃ₐ[K] L) :
    (integralClosure A L).map (σ.toAlgHom.restrictScalars A)
      = integralClosure A L := by
  sorry

/-- **A&M, Ch 5, Ex 14, second part.** "… and that `A = B^G` [where `B^G`
denotes the subring of `G`-invariants of `B`]."

Elementwise: an element `x` of `L` lies in `B` and is fixed by every `σ ∈ G`
if and only if it comes from `A`. -/
theorem statement_b (x : L) :
    (x ∈ integralClosure A L ∧ ∀ σ : L ≃ₐ[K] L, σ x = x)
      ↔ x ∈ (algebraMap A L).range := by
  sorry

end AM_5_ex14

end AtiyahMacdonald_Ch5_Ex14
