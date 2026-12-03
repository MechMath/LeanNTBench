/- @problem
id:          NT-0103
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch8_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/112
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch8_Ex2



universe u


/- ═══════════════ AM 8.2 — Noetherian: Artinian ⟺ Spec discrete & finite ⟺ Spec discrete ═══════════════ -/

namespace AM_8_ex2

/-- **A&M, Chapter 8, Exercise 2.** "Let `A` be a Noetherian ring. Prove that the
following are equivalent: (i) `A` is Artinian; (ii) `Spec(A)` is discrete and
finite; (iii) `Spec(A)` is discrete."

`Spec(A)` is `PrimeSpectrum A` with its Zariski topology. -/
theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] :
    [IsArtinianRing A,
     DiscreteTopology (PrimeSpectrum A) ∧ Finite (PrimeSpectrum A),
     DiscreteTopology (PrimeSpectrum A)].TFAE := by
  sorry

end AM_8_ex2

end AtiyahMacdonald_Ch8_Ex2
