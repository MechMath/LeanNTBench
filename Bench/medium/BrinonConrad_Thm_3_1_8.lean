/- @problem
id:          NT-0137
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.3.1.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Thm_3_1_8.lean
status:      in-review
targets:     thm_3_1_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/147
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_3_1_8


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

/-- The `R`-submodule of `φ`-fixed points `{ x | φ x = x }` of an `R`-module `N`
equipped with an additive endomorphism `ψ : N → N` that is `R`-linear over a ring
endomorphism `φ₀ : R → R` *fixing the scalars in question*. For the φ-invariants used to
define `V_E`/`V_ℰ` (over `F_p` resp. `Z_p`, where the relevant scalars are φ-fixed) we
take `ψ` additive and require `R`-linearity, so the kernel of `ψ - id` is an
`R`-submodule. -/
def phiInvariantsSubmodule (R : Type*) [CommRing R]
    (N : Type*) [AddCommGroup N] [Module R N] (ψ : N →ₗ[R] N) : Submodule R N :=
  LinearMap.ker (ψ - LinearMap.id)

/-! ## §3.1 p-torsion representations

Throughout: `E` a field of characteristic `p > 0` with separable closure `E_s`,
`G_E = Gal(E_s/E)`, Frobenius `φ_E : x ↦ x^p`. -/

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

/-! ### The functors `D_E` and `V_E` (Definition 3.1.4) and their properties.

We carry the period ring `E_s` abstractly: an `E`-algebra that is a field of char `p`,
also a `ZMod p`-algebra, equipped with a `G`-action (`G = G_E`) by ring automorphisms
and the `p`-power Frobenius `φ_{E_s}`, satisfying `E_s^{G_E} = E`, `E_s^{φ=1} = F_p`. -/

variable (Es : Type*) [Field Es] [Algebra E Es] [CharP Es p] [Algebra (ZMod p) Es]
  [IsSepClosure E Es]

/-- The actual absolute Galois group of `E`, realized on its chosen separable closure `Es`. -/
local notation "G_E" => Gal(Es/E)

/-- The `p`-power Frobenius `φ_{E_s} : E_s → E_s`. -/
noncomputable def frobEs : Es →+* Es := frobenius Es p

universe uM

section BrinonConrad_3_1_8

/-- [thm:3.1.8] Via `V_E ∘ D_E ≃ id` and `D_E ∘ V_E ↪ id`, the covariant functors
`D_E` and `V_E` are exact rank-preserving quasi-inverse equivalences between
`Rep_{F_p}(G_E)` and `ΦM_E^ét`, each naturally compatible with tensor products and
duality.

Source-correct parameterization: `E_s` is a separable closure of `E`, and `G_E`
is definitionally its full group of `E`-algebra automorphisms with the Krull topology.
The representations quantified below have discrete continuous action, expressed exactly
as in the source by requiring every vector stabilizer to be open.  The Frobenius fixed
field axiom `E_s^{φ=1} = F_p` is retained as `hφfix`. The diagonal `G_E`-actions on
`E_s ⊗_E M₀` and `E_s ⊗_{F_p} V₁`, the total Frobenius `φTot = φ_{E_s} ⊗ φ_{M₀}`,
and the presentation `ν` of `V₁ = V_E(M₀)` as the `φ`-invariants (with its
`G`-equivariance) are all pinned on elementary tensors. We state:

* the numerical core upgrading Lemma 3.1.7's inequality to the equality
  `dim_{F_p} V_E(M₀) = dim_E M₀`;
* the quasi-inverse natural isomorphism `D_E(V_E(M₀)) ≃ M₀` in `ΦM_E^ét`, with
  `D_E(V_E(M₀))` presented as the `G`-invariants of `E_s ⊗_{F_p} V₁` (injective
  `ιDV` onto the fixed points, étale φ-structure `φDV` pinned through the total
  Frobenius `φTotV = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₁` by `ιDV ∘ φDV = φTotV ∘ ιDV`,
  and a Frobenius-compatible `E`-linear isomorphism `θ` onto `M₀`);
* the SYMMETRIC quasi-inverse natural isomorphism `V_E(D_E(V₀)) ≃ V₀` in
  `Rep_{F_p}(G_E)`, for an arbitrary `V₀ ∈ Rep_{F_p}(G_E)`: `D_E(V₀)` is presented
  as the `G`-invariants of `E_s ⊗_{F_p} V₀` (injective `ιDV0` onto the fixed points,
  étale φ-structure `φDV0` pinned through `φTotV0 = φ_{E_s} ⊗ 1`), and then
  `V_E(D_E(V₀)) = (E_s ⊗_E D_E(V₀))^{φ=1}` (`φ = φ_{E_s} ⊗ φDV0` pinned by `φTotD0`,
  with its restricted `G`-action) is asserted `G`-equivariantly `F_p`-linearly
  isomorphic to `V₀`. Together with the previous block, this is the genuine pair of
  natural isos `D_E ∘ V_E ≅ id` and `V_E ∘ D_E ≅ id` of the quasi-inverse equivalence;
* tensor-compatibility and duality-compatibility as `F_p`-rank identities, the
  numerical shadows of `V_E(M₀) ⊗ V_E(M₀') ≃ V_E(M₀ ⊗ M₀')` and
  `V_E(M₀^∨) ≃ V_E(M₀)^∨` (deviation: the isomorphisms themselves are not carried). -/
theorem thm_3_1_8
    (hφfix : ∀ x : Es, frobEs p Es x = x → ∃ c : ZMod p, algebraMap (ZMod p) Es c = x)
    (M₀ : Type uM) [AddCommGroup M₀] [Module E M₀] [Module.Finite E M₀]
    (φM : SemilinearEnd E (frobE p E) M₀) (hM : IsEtaleSemilinear E (frobE p E) M₀ φM)
    -- the diagonal `G`-action on `E_s ⊗_E M₀` (trivial on `M₀`), pinned.
    [instGMTensor : DistribMulAction G_E (Es ⊗[E] M₀)]
    (hGdiag : ∀ (g : G_E) (a : Es) (m : M₀),
      instGMTensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[E] m) = (g • a) ⊗ₜ[E] m)
    -- the genuine total Frobenius `φTot = φ_{E_s} ⊗ φ_{M₀}`, pinned.
    (φTot : (Es ⊗[E] M₀) →ₗ[ZMod p] (Es ⊗[E] M₀))
    (hφTot : ∀ (a : Es) (m : M₀),
      φTot (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] φM.toFun m)
    -- `V₁ := V_E(M₀)` with its `G_E`-action, presented by a pinned `G`-equivariant
    -- equivalence onto the `φ`-invariants of `E_s ⊗_E M₀`.
    (V₁ : Type*) [AddCommGroup V₁] [Module (ZMod p) V₁] [DistribMulAction G_E V₁]
    (ν : V₁ ≃ₗ[ZMod p] (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot))
    (hν : ∀ (g : G_E) (v : V₁),
      (↑(ν (g • v)) : Es ⊗[E] M₀) = instGMTensor.toDistribSMul.toSMul.smul g (↑(ν v) : Es ⊗[E] M₀))
    -- the diagonal `G`-action on `E_s ⊗_{F_p} V₁`, pinned.
    [instGV1Tensor : DistribMulAction G_E (Es ⊗[ZMod p] V₁)]
    (hGdiagV : ∀ (g : G_E) (a : Es) (v : V₁),
      instGV1Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
    -- the total Frobenius `φTotV = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₁`, pinned.
    (φTotV : (Es ⊗[ZMod p] V₁) →ₗ[ZMod p] (Es ⊗[ZMod p] V₁))
    (hφTotV : ∀ (a : Es) (v : V₁),
      φTotV (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v) :
    Module.finrank (ZMod p) (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot) =
      Module.finrank E M₀ ∧
    -- quasi-inverse natural iso `D_E(V_E(M₀)) ≃ M₀` in `ΦM_E^ét`.
    (∃ (DV : Type uM) (_ : AddCommGroup DV) (_ : Module E DV),
      ∃ (ιDV : DV →ₗ[E] (Es ⊗[ZMod p] V₁)), Function.Injective ιDV ∧
        (∀ d, ιDV d ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₁)) ∧
        (∀ t ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₁), ∃ d, ιDV d = t) ∧
        (∃ φDV : SemilinearEnd E (frobE p E) DV,
          (∀ d : DV, ιDV (φDV.toFun d) = φTotV (ιDV d)) ∧
          IsEtaleSemilinear E (frobE p E) DV φDV ∧
          ∃ θ : DV ≃ₗ[E] M₀, ∀ x, θ (φDV.toFun x) = φM.toFun (θ x))) ∧
    -- SYMMETRIC quasi-inverse natural iso `V_E(D_E(V₀)) ≃ V₀` in `Rep_{F_p}(G_E)`: for an
    -- arbitrary `V₀ ∈ Rep_{F_p}(G_E)` (a finite `F_p`-module with a `G`-action), present
    -- `D_E(V₀) = (E_s ⊗_{F_p} V₀)^{G}` (injective `ιDV0` onto the `G`-fixed points, with
    -- its étale φ-structure `φDV0` pinned through the total Frobenius `φTotV0 = φ_{E_s} ⊗ 1`
    -- on `E_s ⊗_{F_p} V₀`), then `V_E(D_E(V₀)) = (E_s ⊗_E D_E(V₀))^{φ=1}` (the φ-invariants
    -- of `E_s ⊗_E DV0`, with `φ = φ_{E_s} ⊗ φDV0` pinned by `φTotD0`, and the `G`-action
    -- restricting the diagonal action on `E_s ⊗_E DV0`) is `G`-equivariantly `F_p`-linearly
    -- isomorphic to `V₀`. This is the second of the two natural isos of the quasi-inverse
    -- equivalence (`V_E ∘ D_E ≃ id`).
    (∀ (V₀ : Type*) [AddCommGroup V₀] [Module (ZMod p) V₀] [Module.Finite (ZMod p) V₀]
        [DistribMulAction G_E V₀] [TopologicalSpace V₀] [DiscreteTopology V₀]
        -- Continuity of the representation for the discrete topology.  By
        -- `continuousSMul_iff_stabilizer_isOpen`, this is precisely the source's
        -- condition that every vector has open stabilizer.
        [ContinuousSMul G_E V₀]
        -- the diagonal `G`-action on `E_s ⊗_{F_p} V₀`, pinned on elementary tensors.
        [instGV0Tensor : DistribMulAction G_E (Es ⊗[ZMod p] V₀)]
        (hGdiagV0 : ∀ (g : G_E) (a : Es) (v : V₀),
          instGV0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[ZMod p] v) = (g • a) ⊗ₜ[ZMod p] (g • v))
        -- the total Frobenius `φTotV0 = φ_{E_s} ⊗ 1` on `E_s ⊗_{F_p} V₀`, pinned.
        (φTotV0 : (Es ⊗[ZMod p] V₀) →ₗ[ZMod p] (Es ⊗[ZMod p] V₀))
        (_ : ∀ (a : Es) (v : V₀), φTotV0 (a ⊗ₜ[ZMod p] v) = frobEs p Es a ⊗ₜ[ZMod p] v)
        -- `DV0 = D_E(V₀) = (E_s ⊗_{F_p} V₀)^{G}`, injective `ιDV0` onto the `G`-fixed
        -- points, with its étale φ-structure `φDV0` pinned through `φTotV0`.
        (DV0 : Type*) [AddCommGroup DV0] [Module E DV0]
        (ιDV0 : DV0 →ₗ[E] (Es ⊗[ZMod p] V₀)) (_ : Function.Injective ιDV0)
        (_ : ∀ d, ιDV0 d ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀))
        (_ : ∀ t ∈ MulAction.fixedPoints G_E (Es ⊗[ZMod p] V₀), ∃ d, ιDV0 d = t)
        (φDV0 : SemilinearEnd E (frobE p E) DV0)
        (_ : ∀ d : DV0, ιDV0 (φDV0.toFun d) = φTotV0 (ιDV0 d))
        (_ : IsEtaleSemilinear E (frobE p E) DV0 φDV0)
        -- the diagonal `G`-action on `E_s ⊗_E D_E(V₀)` (trivial on `DV0`), pinned.
        [instGD0Tensor : DistribMulAction G_E (Es ⊗[E] DV0)]
        (hGdiagD0 : ∀ (g : G_E) (a : Es) (d : DV0),
          instGD0Tensor.toDistribSMul.toSMul.smul g (a ⊗ₜ[E] d) = (g • a) ⊗ₜ[E] d)
        -- the total Frobenius `φTotD0 = φ_{E_s} ⊗ φDV0` on `E_s ⊗_E D_E(V₀)`, pinned;
        -- `V_E(D_E(V₀))` is its `φ=1` invariants, carrying the restricted `G`-action.
        (φTotD0 : (Es ⊗[E] DV0) →ₗ[ZMod p] (Es ⊗[E] DV0))
        (_ : ∀ (a : Es) (d : DV0), φTotD0 (a ⊗ₜ[E] d) = frobEs p Es a ⊗ₜ[E] φDV0.toFun d)
        [instGInv : DistribMulAction G_E (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0)]
        (hGinv : ∀ (g : G_E) (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
          ((instGInv.toDistribSMul.toSMul.smul g x :
              phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) : Es ⊗[E] DV0)
            = instGD0Tensor.toDistribSMul.toSMul.smul g (x : Es ⊗[E] DV0)),
        -- the `G`-equivariant `F_p`-linear isomorphism `V_E(D_E(V₀)) ≃ V₀`.
        ∃ ε : (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0) ≃ₗ[ZMod p] V₀,
          ∀ (g : G_E) (x : phiInvariantsSubmodule (ZMod p) (Es ⊗[E] DV0) φTotD0),
            ε (g • x) = g • ε x) ∧
    -- tensor-compatibility (binary case): for a second étale `M₀'`, with total
    -- Frobenius `φTot'`, the `F_p`-rank of `V_E(M₀ ⊗_E M₀')` equals that of
    -- `V_E(M₀) ⊗_{F_p} V_E(M₀')`, i.e. `rk V_E(M₀ ⊗ M₀') = rk V_E(M₀) · rk V_E(M₀')`.
    (∀ (M₀' : Type*) [AddCommGroup M₀'] [Module E M₀'] [Module.Finite E M₀']
        (φM' : SemilinearEnd E (frobE p E) M₀')
        (_ : IsEtaleSemilinear E (frobE p E) M₀' φM')
        (φTot' : (Es ⊗[E] M₀') →ₗ[ZMod p] (Es ⊗[E] M₀'))
        (_ : ∀ (a : Es) (m : M₀'),
          φTot' (a ⊗ₜ[E] m) = frobEs p Es a ⊗ₜ[E] φM'.toFun m)
        (φTotT : (Es ⊗[E] (M₀ ⊗[E] M₀')) →ₗ[ZMod p] (Es ⊗[E] (M₀ ⊗[E] M₀')))
        -- `φTotT = φ_{E_s} ⊗ (φ_{M₀} ⊗ φ_{M₀'})` is the genuine total Frobenius on
        -- `E_s ⊗ (M₀ ⊗ M₀')`, pinned on elementary tensors.
        (_ : ∀ (a : Es) (m : M₀) (m' : M₀'),
          φTotT (a ⊗ₜ[E] (m ⊗ₜ[E] m')) =
            frobEs p Es a ⊗ₜ[E] (φM.toFun m ⊗ₜ[E] φM'.toFun m')),
        Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] (M₀ ⊗[E] M₀')) φTotT) =
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot) *
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀') φTot')) ∧
    -- duality-compatibility: `dim_{F_p} V_E(M₀^∨) = dim_{F_p} V_E(M₀)`, with
    -- `φTotD = φ_{E_s} ⊗ φ_{M₀^∨}` pinned against an étale dual Frobenius `φDdual` on `M₀^∨`.
    (∀ (φDdual : SemilinearEnd E (frobE p E) (Module.Dual E M₀))
        (_ : IsEtaleSemilinear E (frobE p E) (Module.Dual E M₀) φDdual)
        (φTotD : (Es ⊗[E] Module.Dual E M₀) →ₗ[ZMod p] (Es ⊗[E] Module.Dual E M₀))
        (_ : ∀ (a : Es) (d : Module.Dual E M₀),
          φTotD (a ⊗ₜ[E] d) = frobEs p Es a ⊗ₜ[E] φDdual.toFun d),
        Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] Module.Dual E M₀) φTotD) =
          Module.finrank (ZMod p)
            (phiInvariantsSubmodule (ZMod p) (Es ⊗[E] M₀) φTot)) := by
  sorry

end BrinonConrad_3_1_8

end pTorsion

end PAdicHodge.Section03

end BrinonConrad_Thm_3_1_8
