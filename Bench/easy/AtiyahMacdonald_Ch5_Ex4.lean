/- @problem
id:          NT-0082
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/91
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex4




/- ═══════════ [AM 5.4] localization at a maximal ideal need not stay integral
   (Ch 5, Ex 4) ═══════════ -/

namespace AM_5_ex4

/-- **A&M, Ch 5, Ex 4.** "Let `A` be a subring of a ring `B` such that `B` is
integral over `A`. Let `𝔫` be a maximal ideal of `B` and let `𝔪 = 𝔫 ∩ A` be the
corresponding maximal ideal of `A`. Is `B_𝔫` necessarily integral over `A_𝔪`?
[Consider the subring `k[x² − 1]` of `k[x]`, where `k` is a field, and let
`𝔫 = (x − 1)`. Can the element `1/(x + 1)` be integral?]"

The answer is **no**; we formalize the exercise as the negation of the
universal statement (over rings in `Type`): it is not true that for every
integral ring extension `A ⊆ B` (encoded as an algebra with injective
structure map) and every maximal ideal `𝔫` of `B`, the induced local
homomorphism `A_𝔪 → B_𝔫` (with `𝔪 = 𝔫 ∩ A`) is integral. -/
theorem statement :
    ¬ ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
        Function.Injective (algebraMap A B) → Algebra.IsIntegral A B →
        ∀ (n : Ideal B), n.IsMaximal →
          ∀ (_ : n.IsPrime) (_ : (n.comap (algebraMap A B)).IsPrime),
            RingHom.IsIntegral
              (Localization.localRingHom (n.comap (algebraMap A B)) n
                (algebraMap A B) rfl) := by
  sorry

end AM_5_ex4

end AtiyahMacdonald_Ch5_Ex4
