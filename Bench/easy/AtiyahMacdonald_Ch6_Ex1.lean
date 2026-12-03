/- @problem
id:          NT-0084
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch6_Ex1.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/93
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch6_Ex1




/- ═══════════ [AM 6.1] surjective/injective endomorphisms of Noetherian/Artinian
   modules (Ch 6, Ex 1) ═══════════ -/

namespace AM_6_ex1

/-- **A&M, Ch 6, Ex 1(a).** "Let `M` be a Noetherian `A`-module and
`u : M → M` a module homomorphism. If `u` is surjective, then `u` is an
isomorphism." -/
theorem statement_a {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsNoetherian A M] (u : M →ₗ[A] M) (hu : Function.Surjective u) :
    Function.Bijective u := by
  sorry

/-- **A&M, Ch 6, Ex 1(b).** "If `M` is Artinian and `u` is injective, then
again `u` is an isomorphism." -/
theorem statement_b {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsArtinian A M] (u : M →ₗ[A] M) (hu : Function.Injective u) :
    Function.Bijective u := by
  sorry

end AM_6_ex1

end AtiyahMacdonald_Ch6_Ex1
