/- @problem
id:          NT-0088
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch7_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/97
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch7_Ex2




/- ═══════════ [AM 7.2] nilpotency in A[[x]] over a Noetherian ring
   (Ch 7, Ex 2) ═══════════ -/

namespace AM_7_ex2

/-- **A&M, Ch 7, Ex 2.** "Let `A` be a Noetherian ring and let
`f = Σ_{n=0}^∞ aₙ xⁿ ∈ A[[x]]`. Prove that `f` is nilpotent if and only if each
`aₙ` is nilpotent." -/
theorem statement {A : Type*} [CommRing A] [IsNoetherianRing A]
    (f : PowerSeries A) :
    IsNilpotent f ↔ ∀ n : ℕ, IsNilpotent (PowerSeries.coeff n f) := by
  sorry

end AM_7_ex2

end AtiyahMacdonald_Ch7_Ex2
