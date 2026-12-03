/- @problem
id:          NT-0071
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch2_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/80
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch2_Ex5




/- ═══════════════ [AM 2.5] A[x] is a flat A-algebra ═══════════════ -/

namespace AM_2_ex5

/-- **A&M Ch 2, Ex 5.** "Let `A[x]` be the ring of polynomials in one indeterminate over
a ring `A`. Prove that `A[x]` is a flat `A`-algebra."  (`A[x]` is an `A`-algebra; flatness
of the algebra means flatness as an `A`-module, i.e. `Module.Flat A A[x]`.) -/
theorem statement (A : Type*) [CommRing A] : Module.Flat A (Polynomial A) := by
  sorry

end AM_2_ex5

end AtiyahMacdonald_Ch2_Ex5
