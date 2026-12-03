/- @problem
id:          NT-0111
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.3.1.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Lem_3_1_3.lean
status:      in-review
targets:     lem_3_1_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/120
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_3_1_3


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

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

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

section BrinonConrad_3_1_3

/-- [lem:3.1.3] The category `ΦM_E^ét` is abelian; concretely, if `h : M' → M` is a
morphism of étale φ-modules (an `E`-linear map intertwining the Frobenii) then
`ker h`, `im h`, and `coker h` carry *induced* Frobenius endomorphisms that are again
étale. The induced Frobenii are pinned: on `ker h` and `im h` they agree with the
restrictions of `φ_{M'}` resp. `φ_M`, and on `coker h` with the map induced by `φ_M`
on residue classes. -/
theorem lem_3_1_3
    (M' M : Type*) [AddCommGroup M'] [Module E M'] [Module.Finite E M']
    [AddCommGroup M] [Module E M] [Module.Finite E M]
    (φM' : SemilinearEnd E (frobE p E) M') (φM : SemilinearEnd E (frobE p E) M)
    (hM' : IsEtaleSemilinear E (frobE p E) M' φM')
    (hM : IsEtaleSemilinear E (frobE p E) M φM)
    (h : M' →ₗ[E] M)
    (hcomm : ∀ x, h (φM'.toFun x) = φM.toFun (h x)) :
    (∃ φker : SemilinearEnd E (frobE p E) (LinearMap.ker h),
        (∀ x : LinearMap.ker h, (φker.toFun x : M') = φM'.toFun (x : M')) ∧
        IsEtaleSemilinear E (frobE p E) (LinearMap.ker h) φker) ∧
    (∃ φim : SemilinearEnd E (frobE p E) (LinearMap.range h),
        (∀ y : LinearMap.range h, (φim.toFun y : M) = φM.toFun (y : M)) ∧
        IsEtaleSemilinear E (frobE p E) (LinearMap.range h) φim) ∧
    (∃ φcoker : SemilinearEnd E (frobE p E) (M ⧸ LinearMap.range h),
        (∀ x : M, φcoker.toFun (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (φM.toFun x)) ∧
        IsEtaleSemilinear E (frobE p E) (M ⧸ LinearMap.range h) φcoker) := by
  sorry

end BrinonConrad_3_1_3

end pTorsion

end PAdicHodge.Section03

end BrinonConrad_Lem_3_1_3
