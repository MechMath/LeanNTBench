/- @problem
id:          NT-0079
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/88
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex1




/- ═══════════ [AM 5.1] integral ⟹ Spec map closed (Ch 5, Ex 1) ═══════════ -/

namespace AM_5_ex1

/-- **A&M, Ch 5, Ex 1.** "Let `f : A → B` be an integral homomorphism of rings
[i.e., a ring homomorphism such that `B` is integral over the subring `f(A)`].
Show that `f* : Spec(B) → Spec(A)` is a closed mapping, i.e. that it maps
closed sets to closed sets. (This is a geometrical equivalent of (5.10).)"

`RingHom.IsIntegral f` says every element of `B` is integral over `f(A)`. -/
theorem statement {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.IsIntegral) :
    IsClosedMap (PrimeSpectrum.comap f) := by
  sorry

end AM_5_ex1

end AtiyahMacdonald_Ch5_Ex1
