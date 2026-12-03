/- @problem
id:          NT-0087
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex12
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch7_Ex12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/96
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch7_Ex12




/- ═══════════ [AM 7.12] faithfully flat descent of Noetherianity
   (Ch 7, Ex 12) ═══════════ -/

namespace AM_7_ex12

/-- **A&M, Ch 7, Ex 12.** "Let `A` be a ring and `B` a faithfully flat
`A`-algebra [i.e., a flat `A`-algebra such that, equivalently: `𝔞^{ec} = 𝔞` for
every ideal `𝔞` of `A`; `Spec(B) → Spec(A)` is surjective; or `M ⊗_A B = 0`
implies `M = 0` for every `A`-module `M`]. If `B` is Noetherian, show that `A`
is Noetherian."

Faithful flatness is Mathlib's `Module.FaithfullyFlat A B`. -/
theorem statement {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] :
    IsNoetherianRing A := by
  sorry

end AM_7_ex12

end AtiyahMacdonald_Ch7_Ex12
