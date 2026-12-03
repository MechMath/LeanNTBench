/- @problem
id:          NT-0144
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.7.1.10
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_7_1_10.lean
status:      in-review
targets:     lem_7_1_10
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/154
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_7_1_10


namespace PAdicHodge.Section07

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

section BrinonConrad_7_1_10

/-- [lem:7.1.10] (Galois equivalence) Let `F` be a field, `G_F = Gal(F_s/F)`. The
functor `X ↦ X(F_s)` from finite étale `F`-schemes to finite `G_F`-sets is an equivalence of
categories, compatible with fiber products; restricting to group objects, `G ↦ G(F_s)` is an
equivalence between finite étale `F`-groups and finite `G_F`-modules.

Modeling.  We make the algebra side concrete: a finite étale `F`-scheme is `Spec A` for a
finite étale `F`-algebra `A` (carried as Mathlib's `Algebra.Etale F A`; over a field this is
equivalent to `Module.Finite F A ∧ Algebra.FormallyEtale F A`), its `F_s`-points are the `F`-algebra
homomorphisms `A →ₐ[F] F_s`, and the Galois action is post-composition by
`g : F_s ≃ₐ[F] F_s`.  The two halves of the equivalence become:

* **essential surjectivity** (the group version, applied to a finite `G_F`-module `M` whose
  action is discrete — `hdisc`: every element is fixed by the subgroup fixing some finite
  subextension): there is a finite étale `F`-algebra `A` together with a `G_F`-equivariant
  bijection `(A →ₐ[F] F_s) ≃ M`.  We realise `A` as a subalgebra of the function algebra
  `M → F_s` (the intended witness is the algebra of Galois-equivariant functions), which keeps
  the existential instance-friendly without quantifying over ring structures;
* **full faithfulness**: for finite étale `F`-algebras `A`, `B`, the contravariant map
  `f ↦ (ψ ↦ ψ ∘ f)` from `A →ₐ[F] B` to maps `(B →ₐ[F] F_s) → (A →ₐ[F] F_s)` is injective,
  and every *`G_F`-equivariant* map of points sets arises this way.

Scope: compatibility with fiber products is not encoded (it is formal from the equivalence,
as the book notes); the set-level (non-group) statement is the same assertion with the
`AddCommGroup` structures erased and is subsumed by the full-faithfulness clause, which is
stated for arbitrary finite étale algebras.  The fullness/faithfulness clause quantifies over
algebras in an auxiliary universe (`Type*`), which is harmless for the intended instance. -/
theorem lem_7_1_10 (F Fs : Type*) [Field F] [Field Fs] [Algebra F Fs] [IsSepClosure F Fs]
    (M : Type*) [AddCommGroup M] [Finite M] [DistribMulAction (Fs ≃ₐ[F] Fs) M]
    -- discreteness of the Galois action: each element is fixed by an open subgroup
    (hdisc : ∀ m : M, ∃ E : IntermediateField F Fs, FiniteDimensional F E ∧
        ∀ g : Fs ≃ₐ[F] Fs, (∀ x : E, g (x : Fs) = (x : Fs)) → g • m = m) :
    -- essential surjectivity: a finite étale `F`-algebra with equivariant points `≃ M`
    -- (`Algebra.Etale F ↥A` ⇔ `Module.Finite F A ∧ Algebra.FormallyEtale F A` over a field)
    (∃ A : Subalgebra F (M → Fs), Algebra.Etale F A ∧
      Nonempty { e : (A →ₐ[F] Fs) ≃ M // ∀ (g : Fs ≃ₐ[F] Fs) (φ : A →ₐ[F] Fs),
        e ((g : Fs →ₐ[F] Fs).comp φ) = g • e φ }) ∧
    -- full faithfulness of `A ↦ (A →ₐ[F] F_s)` on finite étale `F`-algebras
    (∀ (A B : Type*) [CommRing A] [CommRing B] [Algebra F A] [Algebra F B],
      ∀ [Algebra.Etale F A] [Algebra.Etale F B],
      -- faithfulness: a map of algebras is determined by its action on `F_s`-points
      (∀ f₁ f₂ : A →ₐ[F] B, (∀ ψ : B →ₐ[F] Fs, ψ.comp f₁ = ψ.comp f₂) → f₁ = f₂) ∧
      -- fullness: every equivariant map of `F_s`-points comes from a map of algebras
      (∀ h : (B →ₐ[F] Fs) → (A →ₐ[F] Fs),
        (∀ (g : Fs ≃ₐ[F] Fs) (ψ : B →ₐ[F] Fs),
          h ((g : Fs →ₐ[F] Fs).comp ψ) = (g : Fs →ₐ[F] Fs).comp (h ψ)) →
        ∃ f : A →ₐ[F] B, ∀ ψ : B →ₐ[F] Fs, ψ.comp f = h ψ)) := by
  sorry

end BrinonConrad_7_1_10

end PAdicHodge.Section07

end BrinonConrad_Lem_7_1_10
