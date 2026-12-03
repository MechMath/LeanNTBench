/- @problem
id:          NT-0131
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_2.lean
status:      in-review
targets:     prop_6_3_2, prop_6_3_2_general
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/141
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_6_3_2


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

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D)/Fil^{i+1}(D)` of a filtered vector space. -/
abbrev grPiece {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (i : ℤ) : Type _ :=
  FD.Fil i ⧸ (Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1)))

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

section BrinonConrad_6_3_2
/-- [prop:6.3.2] If `V` is de Rham then `V` is Hodge-Tate and `gr(D_dR(V)) = D_HT(V)`.
We pin the natural map `γ i : gr^i(D_dR(V)) → D_HT(V)_i` by its defining compatibility
`hγ_nat` through an ambient graded period side `BHTamb` (a model for `B_HT`): an
*injective* comparison embedding `cmp i : gr^i(D_dR(V)) ↪ BHTamb i` (the
`gr(B_dR) ↪ B_HT` map of the proof, injective by left-exactness of `G_K`-invariants)
and an *injective* inclusion `embHT i : D_HT(V)_i ↪ BHTamb i`, with
`embHT i ∘ γ i = cmp i`. Since `D_HT` is carried abstractly, we *hypothesize* the §2
admissibility facts about it: finite support (`hfinDHT`) and the dimension bound
`∑ᵢ dim_K D_HT(V)_i ≤ dim_{ℚ_p} V` (`hDHT_le`). Injectivity of each `γ i` is already
forced by `hγ_nat` + `hcmp_inj`, so it is **not** restated; the conclusion is the
genuine de Rham content: each `γ i` is *bijective* (`gr(D_dR(V)) = D_HT(V)`) and
`dim_K D_dR(V) = ∑ᵢ dim_K gr^i(D_dR(V)) = dim_{ℚ_p} V`. -/
theorem prop_6_3_2
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (FD : FilteredVectorSpace K (D_dR A))
    -- `D_HT(V)` carried as a graded `K`-space `DHT : ℤ → Type*`:
    (DHT : ℤ → Type*) [∀ i, AddCommGroup (DHT i)] [∀ i, Module K (DHT i)]
    [∀ i, Module.Finite K (DHT i)]
    -- the ambient graded period side `B_HT`-component carrying both `gr(D_dR)` and `D_HT`:
    (BHTamb : ℤ → Type*) [∀ i, AddCommGroup (BHTamb i)] [∀ i, Module K (BHTamb i)]
    -- the natural `K`-linear map `γ i : gr^i(D_dR(V)) → D_HT(V)_i`:
    (γ : ∀ i, grPiece FD i →ₗ[K] DHT i)
    -- the injective comparison embedding `gr(B_dR) ↪ B_HT` and the injective `D_HT ↪ B_HT`:
    (cmp : ∀ i, grPiece FD i →ₗ[K] BHTamb i) (embHT : ∀ i, DHT i →ₗ[K] BHTamb i)
    (hcmp_inj : ∀ i, Function.Injective (cmp i))
    (hembHT_inj : ∀ i, Function.Injective (embHT i))
    -- `hγ_nat`: `γ i` is pinned through the injective comparison embedding:
    (hγ_nat : ∀ i, (embHT i).comp (γ i) = cmp i)
    -- §2 admissibility bounds for the abstractly-carried `D_HT(V)`:
    (hfinDHT : (Function.support fun i : ℤ => Module.finrank K (DHT i)).Finite)
    (hDHT_le : (∑' i : ℤ, Module.finrank K (DHT i)) ≤ Module.finrank Qp V)
    (hadm : IsDeRham A) :
    -- de Rham case: `gr(D_dR(V)) = D_HT(V)` (each `γ i` an isomorphism), and the
    -- dimension equality `dim_K D_dR(V) = dim_{ℚ_p} V` read off on graded pieces:
    (∀ i, Function.Bijective (γ i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) = Module.finrank Qp V := by
  sorry

/-- [prop:6.3.2-general] The general (not necessarily de Rham) statement: a natural
injection `gr(D_dR(V)) ↪ D_HT(V)` with the dimension chain
`dim_K D_dR(V) = dim_K gr(D_dR(V)) ≤ dim_K D_HT(V) ≤ dim_{ℚ_p} V`. Each `γ i` is
pinned exactly as in `prop_6_3_2` (so its injectivity is forced and not restated);
the `D_HT`-side bound `∑ᵢ dim_K D_HT(V)_i ≤ dim_{ℚ_p} V` is *hypothesized* (`hDHT_le`,
since `D_HT` is abstract here), and the conclusions are the book's dimension chain:
`dim_K D_dR(V) = ∑ᵢ dim_K gr^i`, `∑ᵢ dim_K gr^i ≤ ∑ᵢ dim_K D_HT(V)_i`, and
`∑ᵢ dim_K gr^i ≤ dim_{ℚ_p} V`. -/
theorem prop_6_3_2_general
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (FD : FilteredVectorSpace K (D_dR A))
    (DHT : ℤ → Type*) [∀ i, AddCommGroup (DHT i)] [∀ i, Module K (DHT i)]
    [∀ i, Module.Finite K (DHT i)]
    (BHTamb : ℤ → Type*) [∀ i, AddCommGroup (BHTamb i)] [∀ i, Module K (BHTamb i)]
    (γ : ∀ i, grPiece FD i →ₗ[K] DHT i)
    (cmp : ∀ i, grPiece FD i →ₗ[K] BHTamb i) (embHT : ∀ i, DHT i →ₗ[K] BHTamb i)
    (hcmp_inj : ∀ i, Function.Injective (cmp i))
    (hembHT_inj : ∀ i, Function.Injective (embHT i))
    (hγ_nat : ∀ i, (embHT i).comp (γ i) = cmp i)
    (hfinDHT : (Function.support fun i : ℤ => Module.finrank K (DHT i)).Finite)
    (hDHT_le : (∑' i : ℤ, Module.finrank K (DHT i)) ≤ Module.finrank Qp V) :
    Module.finrank K (D_dR A) = (∑' i : ℤ, Module.finrank K (grPiece FD i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) ≤ (∑' i : ℤ, Module.finrank K (DHT i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) ≤ Module.finrank Qp V := by
  sorry

end BrinonConrad_6_3_2

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Prop_6_3_2
