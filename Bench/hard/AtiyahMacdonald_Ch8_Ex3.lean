/- @problem
id:          NT-0104
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch8_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/113
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch8_Ex3



universe u


/- ═══════════════ AM 8.3 — f.g. k-algebra: Artinian ⟺ finite k-algebra ═══════════════ -/

namespace AM_8_ex3

/-- **A&M, Chapter 8, Exercise 3.** "Let `k` be a field and `A` a finitely
generated `k`-algebra. Prove that the following are equivalent: (i) `A` is
Artinian; (ii) `A` is a finite `k`-algebra."

"Finite `k`-algebra" means finitely generated as a `k`-module
(`Module.Finite k A`); "finitely generated `k`-algebra" is
`Algebra.FiniteType k A`. -/
theorem statement (k : Type u) (A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] :
    IsArtinianRing A ↔ Module.Finite k A := by
  sorry

end AM_8_ex3

end AtiyahMacdonald_Ch8_Ex3
