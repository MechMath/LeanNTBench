/- @problem
id:          NT-0081
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex13
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex13.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/90
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch5_Ex13




/- ═══════════ [AM 5.13] transitivity of G on the fiber over 𝔭 (Ch 5, Ex 13) ═══════════ -/

namespace AM_5_ex13

/-- The set `P` of prime ideals of `A` whose contraction to `A^G` is `𝔭`. -/
def P (G A : Type*) [Group G] [CommRing A] [MulSemiringAction G A]
    (p : Ideal (FixedPoints.subring A G)) : Set (Ideal A) :=
  {q | q.IsPrime ∧ q.comap (FixedPoints.subring A G).subtype = p}

/-- **A&M, Ch 5, Ex 13, first part.** "In the situation of Exercise 12 [`G` a
finite group of automorphisms of a ring `A`, `A^G` the subring of
`G`-invariants], let `𝔭` be a prime ideal of `A^G`, and let `P` be the set of
prime ideals of `A` whose contraction is `𝔭`. Show that `G` acts transitively
on `P`."

`σ • q` is realized as the image ideal `q.map (MulSemiringAction.toRingHom G A σ)`. -/
theorem statement_a (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (p : Ideal (FixedPoints.subring A G))
    (hp : p.IsPrime) (q₁ q₂ : Ideal A) (h₁ : q₁ ∈ P G A p) (h₂ : q₂ ∈ P G A p) :
    ∃ σ : G, q₁.map (MulSemiringAction.toRingHom G A σ) = q₂ := by
  sorry

/-- **A&M, Ch 5, Ex 13, second part.** "In particular, `P` is finite." -/
theorem statement_b (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (p : Ideal (FixedPoints.subring A G))
    (hp : p.IsPrime) :
    (P G A p).Finite := by
  sorry

end AM_5_ex13

end AtiyahMacdonald_Ch5_Ex13
