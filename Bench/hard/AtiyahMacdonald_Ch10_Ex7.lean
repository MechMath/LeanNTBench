/- @problem
id:          NT-0100
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/109
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch10_Ex7



open scoped Topology TensorProduct

universe u


/- ═══════════════ AM 10.7 — Â faithfully flat over A ⟺ A is a Zariski ring ═══════════════ -/

namespace AM_10_ex7

/-- **A&M, Chapter 10, Exercise 7.** "Let `A` be a Noetherian ring, `𝔞` an
ideal of `A`, and `Â` the `𝔞`-adic completion. Prove that `Â` is faithfully
flat over `A` (Chapter 3, Exercise 16) [i.e., `Â` is flat over `A` and, for
every `A`-module `M`, the natural map `M → Â ⊗_A M` is injective] if and only
if `A` is a Zariski ring (for the `𝔞`-topology) [i.e., `𝔞` is contained in the
Jacobson radical of `A`; see Exercise 6]."

Faithful flatness is stated in the book's own Chapter 3, Exercise 16 form:
flatness of `Â = AdicCompletion a A` plus injectivity of
`m ↦ 1 ⊗ₜ m : M → Â ⊗[A] M` for every `A`-module `M` (with `M` ranging over
the universe of `A`). -/
theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A) :
    (Module.Flat A (AdicCompletion a A) ∧
      ∀ (M : Type u) (_ : AddCommGroup M) (_ : Module A M),
        Function.Injective (TensorProduct.mk A (AdicCompletion a A) M 1)) ↔
      a ≤ (⊥ : Ideal A).jacobson := by
  sorry

end AM_10_ex7

end AtiyahMacdonald_Ch10_Ex7
