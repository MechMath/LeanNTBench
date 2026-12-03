/- @problem
id:          NT-0134
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_8.lean
status:      in-review
targets:     prop_6_3_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/144
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_6_3_8


namespace PAdicHodge.Section06

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

/-- [def:6.2.x] A *filtered vector space* over a field `F` (an object of `Fil_F`, building on
Definition 4.1.1): a finite-dimensional `F`-vector space `D` with a decreasing `ℤ`-indexed
filtration by subspaces that is *exhaustive* (`Fil^i = D` for `i ≪ 0`) and *separated*
(`Fil^i = 0` for `i ≫ 0`). In the finite-dimensional setting these two finite conditions are
equivalent to `⨆ᵢ Fil^i = ⊤` and `⨅ᵢ Fil^i = ⊥`, and we record the latter sup/inf forms. -/
structure FilteredVectorSpace (F : Type*) [Field F]
    (D : Type*) [AddCommGroup D] [Module F D] [Module.Finite F D] where
  /-- the filtration `Fil^i(D)`. -/
  Fil : ℤ → Submodule F D
  /-- decreasing: `Fil^{i+1} ⊆ Fil^i`. -/
  decreasing : ∀ i : ℤ, Fil (i + 1) ≤ Fil i
  /-- exhaustive: `Fil^i = D` for sufficiently negative `i`. -/
  exhaustive : ∃ a : ℤ, ∀ i : ℤ, i ≤ a → Fil i = ⊤
  /-- separated: `Fil^i = 0` for sufficiently positive `i`. -/
  separated : ∃ b : ℤ, ∀ i : ℤ, b ≤ i → Fil i = ⊥

section DeRham
/-- The semilinear data underlying the diagonal `G_K`-action on `B_dR ⊗_{ℚ_p} V`:
the `G`-action `actB` on the period ring `B_dR` by `ℚ_p`-algebra automorphisms
(it is **not** `B_dR`-linear), the `p`-adic representation `ρ : G →* GL(V)`, and
the fixed-field axiom `fixK` recording `K ⊆ B_dR^{G_K}` (the subfield `K` of `B_dR`
is fixed pointwise, which is what makes the invariants a `K`-vector space). The
diagonal action `g(b ⊗ v) = g(b) ⊗ g(v)` is *defined* from these data in
`DiagonalAction.act`, so it is only `ℚ_p`-linear and genuinely `B_dR`-semilinear. -/
structure DiagonalAction (Qp : Type*) [Field Qp] (K : Type*) [Field K] [Algebra Qp K]
    (BdR : Type*) [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module Qp V] : Type _ where
  /-- the `G`-action on `B_dR` by `ℚ_p`-algebra automorphisms. -/
  actB : G →* (BdR ≃ₐ[Qp] BdR)
  /-- the representation of `G` on the `ℚ_p`-vector space `V`. -/
  ρ : G →* (V ≃ₗ[Qp] V)
  /-- `G` fixes the subfield `K ⊆ B_dR` pointwise (`B_dR^{G_K} ⊇ K`). -/
  fixK : ∀ (g : G) (c : K), actB g (algebraMap K BdR c) = algebraMap K BdR c

/-- The diagonal `G`-action on `B_dR ⊗_{ℚ_p} V`, `g(b ⊗ v) = g(b) ⊗ g(v)`. It is
`ℚ_p`-linear (and `B_dR`-**semilinear**, not `B_dR`-linear). -/
noncomputable def DiagonalAction.act {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) :
    (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] V) :=
  TensorProduct.map (A.actB g).toLinearMap (A.ρ g : V →ₗ[Qp] V)

/-- Defining property of the diagonal action on pure tensors. -/
theorem DiagonalAction.act_tmul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (b : BdR) (v : V) :
    A.act g (b ⊗ₜ[Qp] v) = A.actB g b ⊗ₜ[Qp] A.ρ g v := rfl

/-- `actB g` is `K`-linear (it fixes `K` pointwise and is multiplicative). -/
theorem DiagonalAction.actB_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (b : BdR) :
    A.actB g (c • b) = c • A.actB g b := by
  rw [Algebra.smul_def, map_mul, A.fixK, Algebra.smul_def]

/-- The diagonal action commutes with the `K`-scalar action on `B_dR ⊗_{ℚ_p} V`
(through `K ⊆ B_dR`), because `G` fixes `K` pointwise. -/
theorem DiagonalAction.act_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (x : BdR ⊗[Qp] V) :
    A.act g (c • x) = c • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [TensorProduct.smul_tmul', A.act_tmul, A.actB_smul, ← TensorProduct.smul_tmul',
        A.act_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The invariants `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}` for the diagonal (semilinear)
action. This is a `K`-subspace, **not** a `B_dR`-subspace: `smul_mem'` uses exactly
the fixed-field axiom `fixK` (via `act_smul`), and would be false for `B_dR`-scalars. -/
def D_dR {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Submodule K (BdR ⊗[Qp] V) where
  carrier := {x | ∀ g : G, A.act g x = x}
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by intro c x hx g; rw [A.act_smul, hx g]

/-- [def:6.1.x] The canonical `B_dR`-linear comparison map
`α_V : B_dR ⊗_K D_dR(V) → B_dR ⊗_{ℚ_p} V`, `b ⊗ d ↦ b • d` (the base change to
`B_dR` of the `K`-linear inclusion `D_dR(V) ↪ B_dR ⊗_{ℚ_p} V`); an honest
construction, not a free variable. -/
noncomputable def alphaV {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) :
    (BdR ⊗[K] (D_dR A)) →ₗ[BdR] (BdR ⊗[Qp] V) :=
  (D_dR A).subtype.liftBaseChange BdR

/-- [def:6.1.x] `V` is *de Rham* (`B_dR`-admissible) if the comparison map `α_V` is an
isomorphism, equivalently `dim_K D_dR(V) = dim_{ℚ_p} V`. With the genuinely semilinear
diagonal action this is a nontrivial condition (in general `dim_K D_dR(V) ≤ dim_{ℚ_p} V`,
with strict inequality possible). -/
def IsDeRham {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Prop :=
  Function.Bijective (alphaV A)

end DeRham

section Filtration

variable {Qp : Type*} [Field Qp]
variable {K : Type*} [Field K] [Algebra Qp K]
variable {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]

/-- The ambient filtration `Fil^i(B_dR) ⊗_{ℚ_p} V` on `B_dR ⊗_{ℚ_p} V` induced by a
filtration `FilB` on `B_dR` (over a base field `F`, used for both `K` and `K'`): the
`F`-span of the pure tensors `b ⊗ v` with `b ∈ Fil^i(B_dR)`. The canonical filtration
on `D_dR(V)` is its pullback along `D_dR(V) ↪ B_dR ⊗ V` (§6.3:
`Fil^i(D_dR(V)) = (t^i B_dR^+ ⊗_{ℚ_p} V)^{G_K}`). -/
def filAmb {F : Type*} [Field F] [Algebra Qp F] [Algebra F BdR] [IsScalarTower Qp F BdR]
    (FilB : ℤ → Submodule F BdR) (i : ℤ) : Submodule F (BdR ⊗[Qp] V) :=
  Submodule.span F {x : BdR ⊗[Qp] V | ∃ b ∈ FilB i, ∃ v : V, x = b ⊗ₜ[Qp] v}

section BrinonConrad_6_3_8

/-- [prop:6.3.8] For a complete discretely-valued extension `K'/K` inside `C_K` (carried
here as a finite extension `K'/K` of subfields of `B_dR`) and any `V ∈ Rep_{ℚ_p}(G_K)`,
the natural map `K' ⊗_K D_{dR,K}(V) → D_{dR,K'}(V)` is an isomorphism in `Fil_{K'}`; in
particular `V` is de Rham over `K` **iff** it is de Rham over `K'`.

Everything is tied together: `H = G_{K'}` is *defined* as the subgroup of `G` fixing
`K' ⊆ B_dR` pointwise (`hH`); `D_{dR,K'}(V)` is the `K'`-subspace of `H`-invariants
(`hDKpr`); the natural map `nat` is pinned on pure tensors by `c ⊗ d ↦ c • d` (`hnat`);
and both filtrations are pinned to the ambient `t`-adic one — `FilB` over `K` and its
`K'`-linear refinement `FilB'` with the *same* underlying subsets (`hFilBB'`), with
`Fil^i(D_{dR,K}) and Fil^i(D_{dR,K'})` the induced filtrations (`hFDK`, `hFDK'`). The
conclusions: `nat` is bijective, it carries the base-changed filtration
`K' ⊗_K Fil^i(D_{dR,K}(V))` onto `Fil^i(D_{dR,K'}(V))`, and the de Rham `↔`.

Deviation note: the book's proof (finite Galois case) uses classical Galois descent
(2.4.3) and the Tate–Sen equalities `B_dR^{G_K} = K`, `B_dR^{G_{K'}} = K'` — genuine
`B_dR` facts not derivable from the inclusion `fixK`. These are *hypothesized*:
`hfixK_full`, `hfixK'_full`, `[IsGalois K K']`, and the surjection of `G` onto
`Gal(K'/K)` through `actB` (`hGal_surj`). The completed-unramified-extension case
of the book is outside this finite-extension carrier (deviation already recorded). -/
theorem prop_6_3_8
    (K' : Type*) [Field K'] [Algebra K K'] [Algebra Qp K'] [IsScalarTower Qp K K']
    [Algebra K' BdR] [IsScalarTower K K' BdR] [IsScalarTower Qp K' BdR]
    [Module.Finite K K'] [IsGalois K K']
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    -- `H = G_{K'}`: *the* subgroup of `G` fixing `K' ⊆ B_dR` pointwise:
    (H : Subgroup G)
    (hH : ∀ g : G, g ∈ H ↔
      ∀ c : K', A.actB g (algebraMap K' BdR c) = algebraMap K' BdR c)
    -- Tate–Sen invariant-field *equalities* (genuine `B_dR` facts; `fixK` is only an
    -- inclusion): `B_dR^{G_K} = K` and `B_dR^{G_{K'}} = K'`:
    (hfixK_full : ∀ b : BdR,
      (∀ g : G, A.actB g b = b) → b ∈ (algebraMap K BdR).range)
    (hfixK'_full : ∀ b : BdR,
      (∀ g ∈ H, A.actB g b = b) → b ∈ (algebraMap K' BdR).range)
    -- Galois descent data: `K'/K` is finite Galois (`IsGalois K K'` above; the book
    -- reduces to this case) and `G` surjects onto `Gal(K'/K)` through its action on
    -- `B_dR`:
    (hGal_surj : ∀ τ : K' ≃ₐ[K] K', ∃ g : G,
      ∀ c : K', A.actB g (algebraMap K' BdR c) = algebraMap K' BdR (τ c))
    -- `D_{dR,K'}(V)`: the `K'`-subspace of `H`-invariants:
    (DKpr : Submodule K' (BdR ⊗[Qp] V))
    (hDKpr : (DKpr : Set (BdR ⊗[Qp] V)) = {x | ∀ g ∈ H, A.act g x = x})
    [Module.Finite K' DKpr]
    -- the ambient `t`-adic filtration over `K`, and over `K'` (same underlying subsets):
    (FilB : ℤ → Submodule K BdR) (FilB' : ℤ → Submodule K' BdR)
    (hFilBB' : ∀ i : ℤ, (FilB' i : Set BdR) = (FilB i : Set BdR))
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    -- the canonical filtrations on both invariant spaces:
    (FDK : FilteredVectorSpace K (D_dR A))
    (hFDK : ∀ i : ℤ, FDK.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (FDK' : FilteredVectorSpace K' DKpr)
    (hFDK' : ∀ i : ℤ, FDK'.Fil i = (filAmb (V := V) FilB' i).comap DKpr.subtype)
    -- the natural map, pinned on pure tensors to `c ⊗ d ↦ c • (d : B_dR ⊗ V)`:
    (nat : (K' ⊗[K] (D_dR A)) →ₗ[K'] DKpr)
    (hnat : ∀ (c : K') (d : D_dR A),
      (nat (c ⊗ₜ[K] d) : BdR ⊗[Qp] V) = c • (d : BdR ⊗[Qp] V)) :
    Function.Bijective nat ∧
    -- `nat` carries the base-changed filtration onto the `K'`-filtration:
    (∀ i : ℤ, Submodule.map nat
        (Submodule.span K' {x : K' ⊗[K] (D_dR A) |
          ∃ d ∈ FDK.Fil i, x = (1 : K') ⊗ₜ[K] d})
      = FDK'.Fil i) ∧
    -- de Rham over `K` iff de Rham over `K'`:
    (IsDeRham A ↔
      Function.Bijective ((DKpr.subtype.liftBaseChange BdR :
        (BdR ⊗[K'] DKpr) →ₗ[BdR] (BdR ⊗[Qp] V)))) := by
  sorry

end BrinonConrad_6_3_8

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Prop_6_3_8
