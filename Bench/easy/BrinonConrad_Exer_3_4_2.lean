/- @problem
id:          NT-0109
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.3.4.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Exer_3_4_2.lean
status:      in-review
targets:     exer_3_4_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/118
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_3_4_2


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

section BrinonConrad_3_4_2

/-- [exer:3.4.2] (Description of the dual Frobenius.) For an étale φ-module `M₀` over
`E`, there is a `φ_E`-semilinear endomorphism `φ_{M₀^∨}` of the `E`-linear dual,
pinned by the book's defining relation `φ_{M₀^∨}(ℓ)(φ_{M₀}(m)) = φ_E(ℓ(m))`: the
`E`-linearization of `φ_{M₀^∨}` is the composite
`φ_E^*(M₀^∨) ≃ (φ_E^*(M₀))^∨ ≃ M₀^∨`, the last map being inverse-transpose of the
linearization isomorphism of `φ_{M₀}`. Since `φ_{M₀}(M₀)` spans `M₀` (étaleness),
the relation determines `φdual` uniquely; we assert it exists and is again étale. -/
theorem exer_3_4_2 (M₀ : Type*) [AddCommGroup M₀] [Module E M₀] [Module.Finite E M₀]
    (φM : SemilinearEnd E (frobE p E) M₀) (het : IsEtaleSemilinear E (frobE p E) M₀ φM) :
    ∃ φdual : SemilinearEnd E (frobE p E) (Module.Dual E M₀),
      (∀ (ℓ : Module.Dual E M₀) (m : M₀),
        φdual.toFun ℓ (φM.toFun m) = frobE p E (ℓ m)) ∧
      IsEtaleSemilinear E (frobE p E) (Module.Dual E M₀) φdual := by
  sorry

end BrinonConrad_3_4_2

end pTorsion

end PAdicHodge.Section03

end BrinonConrad_Exer_3_4_2
