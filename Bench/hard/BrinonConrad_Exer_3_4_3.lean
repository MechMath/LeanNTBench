/- @problem
id:          NT-0140
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.3.4.3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_3_4_3.lean
status:      in-review
targets:     exer_3_4_3_1, exer_3_4_3_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/150
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_3_4_3


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-! ## §3.0 Semilinear algebra preliminaries. -/

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

section Exercises

section BrinonConrad_3_4_3

/-- [exer:3.4.3(1)] (Restriction = completed scalar extension.) Under Fontaine's
equivalence, the restriction functor `Res : Rep_{Z_p}(G_E) → Rep_{Z_p}(G_{E'})`
becomes completed extension of scalars `D ↦ 𝒪_{ℰ'} ⊗_{𝒪_ℰ} D` with the *diagonal*
Frobenius `φ' ⊗ φ_D`, which is again étale. The base-change Frobenius `φbc` is now
pinned on elementary tensors (`φbc (c ⊗ d) = φ' c ⊗ φ_D d`). -/
theorem exer_3_4_3_1
    (p : ℕ) [Fact p.Prime]
    (𝒪 : Type*) [CommRing 𝒪] (φ : 𝒪 →+* 𝒪)
    (𝒪' : Type*) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] (φ' : 𝒪' →+* 𝒪')
    (hφ' : ∀ x : 𝒪, φ' (algebraMap 𝒪 𝒪' x) = algebraMap 𝒪 𝒪' (φ x))
    (D : Type*) [AddCommGroup D] [Module 𝒪 D] [Module.Finite 𝒪 D]
    (φD : SemilinearEnd 𝒪 φ D) (hD : IsEtaleSemilinear 𝒪 φ D φD) :
    ∃ φbc : SemilinearEnd 𝒪' φ' (𝒪' ⊗[𝒪] D),
      (∀ (c : 𝒪') (d : D), φbc.toFun (c ⊗ₜ[𝒪] d) = φ' c ⊗ₜ[𝒪] φD.toFun d) ∧
      IsEtaleSemilinear 𝒪' φ' (𝒪' ⊗[𝒪] D) φbc := by
  sorry

/-- [exer:3.4.3(2)] (Induction is right adjoint to restriction.) For an injection of
Galois groups `ι : G_{E'} ↪ G_E`, the induced module
`Ind_{G_{E'}}^{G_E}(V') = {f : G_E → V' | f (ι g' * g) = g' • f g}` carries the
`G_E`-action `(g • f) x = f (x * g)` and the counit `η : f ↦ f 1`; the adjunction
map `Hom_{Z_p[G_E]}(V, Ind V') → Hom_{Z_p[G_{E'}]}(Res V, V')`, `T ↦ η ∘ T`, is
bijective. Modelled concretely: the domain is the subtype of `Z_p`-linear maps
`T : V →ₗ Z_p (G_E → V')` whose values land in the transformation subspace and
which are `G_E`-equivariant for the translation action (both conditions written
out elementwise); the codomain is the subtype of `G_{E'}`-equivariant `Z_p`-linear
maps `V → V'`; `adj` is pinned by `(adj T) v = T v 1` (the counit `η`). As objects
of `Rep_{Z_p}`, `V` and `V'` are finitely generated `Z_p`-modules with `Z_p`-linear
Galois actions (`SMulCommClass`, `Module.Finite`) — required for the statement to
be true. -/
theorem exer_3_4_3_2
    (p : ℕ) [Fact p.Prime]
    (GE GE' : Type*) [Group GE] [Group GE'] (ι : GE' →* GE)
    (hι : Function.Injective ι)
    (V : Type*) [AddCommGroup V] [Module ℤ_[p] V] [DistribMulAction GE V]
    [SMulCommClass GE ℤ_[p] V] [Module.Finite ℤ_[p] V]
    (V' : Type*) [AddCommGroup V'] [Module ℤ_[p] V'] [DistribMulAction GE' V']
    [SMulCommClass GE' ℤ_[p] V'] [Module.Finite ℤ_[p] V']
    (adj : {T : V →ₗ[ℤ_[p]] (GE → V') //
              (∀ (v : V) (g' : GE') (g : GE), T v (ι g' * g) = g' • T v g) ∧
              (∀ (g : GE) (v : V) (x : GE), T (g • v) x = T v (x * g))} →
           {S : V →ₗ[ℤ_[p]] V' // ∀ (g' : GE') (v : V), S (ι g' • v) = g' • S v})
    (hadj : ∀ T (v : V), (adj T).1 v = T.1 v 1) :
    Function.Bijective adj := by
  sorry

end BrinonConrad_3_4_3

end Exercises

end PAdicHodge.Section03

end BrinonConrad_Exer_3_4_3
