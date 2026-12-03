/- @problem
id:          NT-0070
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex10
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch2_Ex10.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/79
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch2_Ex10




/- ═══════════════ [AM 2.10] 𝔞 ⊆ Jacobson radical, M/𝔞M → N/𝔞N onto ⇒ u onto ═══════════════ -/

namespace AM_2_ex10

/-- **A&M Ch 2, Ex 10.** "Let `A` be a ring, `𝔞` an ideal contained in the Jacobson
radical of `A`; let `M` be an `A`-module and `N` a finitely generated `A`-module, and let
`u : M → N` be a homomorphism.  If the induced homomorphism `M/𝔞M → N/𝔞N` is surjective,
then `u` is surjective."

The Jacobson radical of `A` is `(⊥ : Ideal A).jacobson`; the submodule `𝔞M` is
`𝔞 • (⊤ : Submodule A M)`, and the induced homomorphism is `Submodule.mapQ`. -/
theorem statement {A : Type*} [CommRing A] (𝔞 : Ideal A)
    (h𝔞 : 𝔞 ≤ (⊥ : Ideal A).jacobson)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] (u : M →ₗ[A] N)
    (hu : Function.Surjective
      (Submodule.mapQ (𝔞 • (⊤ : Submodule A M)) (𝔞 • (⊤ : Submodule A N)) u
        (Submodule.map_le_iff_le_comap.mp
          (by rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)))) :
    Function.Surjective u := by
  sorry

end AM_2_ex10

end AtiyahMacdonald_Ch2_Ex10
