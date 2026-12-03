/- @problem
id:          NT-0102
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch5_Ex15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/111
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex15




/- ═══════════ [AM 5.15] finiteness of the fibers of Spec(B) → Spec(A)
   (Ch 5, Ex 15) ═══════════ -/

namespace AM_5_ex15

/-- **A&M, Ch 5, Ex 15.** "Let `A`, `K` be as in Exercise 14 [`A` an integrally
closed domain and `K` its field of fractions], let `L` be any finite extension
field of `K`, and let `B` be the integral closure of `A` in `L`. Show that, if
`𝔭` is any prime ideal of `A`, then the set of prime ideals `𝔮` of `B` which
contract to `𝔭` is finite (in other words, that `Spec(B) → Spec(A)` has finite
fibers)." -/
theorem statement (A K L : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra A L] [IsScalarTower A K L]
    (p : Ideal A) (hp : p.IsPrime) :
    {q : Ideal (integralClosure A L) |
      q.IsPrime ∧ q.comap (algebraMap A (integralClosure A L)) = p}.Finite := by
  sorry

end AM_5_ex15

end AtiyahMacdonald_Ch5_Ex15
