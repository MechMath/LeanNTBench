/- @problem
id:          NT-0085
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch6_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/94
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch6_Ex2




/- ═══════════ [AM 6.2] maximal condition on f.g. submodules ⟹ Noetherian
   (Ch 6, Ex 2) ═══════════ -/

namespace AM_6_ex2

/-- **A&M, Ch 6, Ex 2.** "Let `M` be an `A`-module. If every non-empty set of
finitely generated submodules of `M` has a maximal element, then `M` is
Noetherian." -/
theorem statement {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ S : Set (Submodule A M), S.Nonempty → (∀ N ∈ S, N.FG) →
      ∃ N ∈ S, ∀ N' ∈ S, N ≤ N' → N' = N) :
    IsNoetherian A M := by
  sorry

end AM_6_ex2

end AtiyahMacdonald_Ch6_Ex2
