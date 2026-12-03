/- @problem
id:          NT-0132
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_3.lean
status:      in-review
targets:     prop_6_3_3, prop_6_3_3_tensor, prop_6_3_3_dual
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/142
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-! Structural repair: the abstract period field has fixed field exactly K.
For duality its filtration is multiplicative and Fil¹ intersects K trivially,
as in the actual t-adic B_dR of Brinon–Conrad §§4,6.
The existing explicit graded-dimension inputs remain unchanged; this is an
abstract filtered comparison benchmark, not a construction of B_dR. -/

namespace BrinonConrad_Prop_6_3_3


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

/-- [def:6.2.x] A *short exact sequence* in `Fil_F`,
`0 → D' →[i] D →[p] D'' → 0`: short exact as vector spaces, with for every `n ∈ ℤ` the induced
sequence `0 → Fil^n D' → Fil^n D → Fil^n D'' → 0` short exact (equation (6.2.1)). This is
equivalent to `D'` carrying the subspace filtration and `D''` the quotient filtration. -/
def IsFilteredSES {F : Type*} [Field F]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D'' : Type*} [AddCommGroup D''] [Module F D''] [Module.Finite F D'']
    (FD' : FilteredVectorSpace F D') (FD : FilteredVectorSpace F D)
    (FD'' : FilteredVectorSpace F D'')
    (i : D' →ₗ[F] D) (p : D →ₗ[F] D'') : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p ∧
  ∀ n : ℤ,
    (FD'.Fil n).map i = LinearMap.range i ⊓ FD.Fil n ∧
    (FD.Fil n).map p = FD''.Fil n

/-- [def:6.2.2] The *tensor product* `D ⊗ D'` in `Fil_F`: underlying space `D ⊗_F D'`, with
filtration `Fil^n(D ⊗ D') = ∑_{p+q=n} Fil^p(D) ⊗_F Fil^q(D')`. We define this filtration as
the supremum over pairs `(p,q)` with `p + q = n` of the images of `Fil^p D ⊗ Fil^q D'`. -/
noncomputable def tensorFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    ℤ → Submodule F (D ⊗[F] D') :=
  fun n => ⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
    LinearMap.range
      (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2))

/-- [def:6.2.2] The tensor product filtration is exhaustive and separated, so `D ⊗ D'`
is again an object of `Fil_F`. We package it as a `FilteredVectorSpace`. -/
noncomputable def def_6_2_2_tensor {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    {D' : Type*} [AddCommGroup D'] [Module F D'] [Module.Finite F D']
    (FD : FilteredVectorSpace F D) (FD' : FilteredVectorSpace F D') :
    FilteredVectorSpace F (D ⊗[F] D') where
  Fil := tensorFil FD FD'
  decreasing := by
    intro i
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i + 1)⟩
    -- map the summand `(p, q)` with `p+q=i+1` to the summand `(p, q-1)` with `p+(q-1)=i`
    have hmono :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil q))
          ≤ LinearMap.range (TensorProduct.mapIncl (FD.Fil p) (FD'.Fil (q - 1))) := by
      refine TensorProduct.range_mapIncl_mono le_rfl ?_
      have := FD'.decreasing (q - 1)
      simpa using this
    refine le_trans hmono ?_
    refine le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
      LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
      ⟨(p, q - 1), by omega⟩
  exhaustive := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    obtain ⟨aD', haD'⟩ := FD'.exhaustive
    refine ⟨aD + aD', ?_⟩
    intro i hi
    refine top_le_iff.mp ?_
    -- the single summand `(aD, i - aD)` is already `⊤`
    have hsum :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD)))
          ≤ tensorFil FD FD' i :=
      le_iSup (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = i} =>
        LinearMap.range (TensorProduct.mapIncl (FD.Fil pq.1.1) (FD'.Fil pq.1.2)))
        ⟨(aD, i - aD), by omega⟩
    have hFD : FD.Fil aD = ⊤ := haD aD le_rfl
    have hFD' : FD'.Fil (i - aD) = ⊤ := haD' (i - aD) (by omega)
    have htop :
        LinearMap.range (TensorProduct.mapIncl (FD.Fil aD) (FD'.Fil (i - aD))) = ⊤ := by
      rw [hFD, hFD', TensorProduct.range_mapIncl,
        TensorProduct.map₂_mk_top_top_eq_top]
    rw [htop] at hsum
    exact hsum
  separated := by
    obtain ⟨bD, hbD⟩ := FD.separated
    obtain ⟨bD', hbD'⟩ := FD'.separated
    refine ⟨bD + bD', ?_⟩
    intro i hi
    refine le_bot_iff.mp ?_
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, (hpq : p + q = i)⟩
    -- since `p + q = i ≥ bD + bD'`, either `p ≥ bD` or `q ≥ bD'`
    rcases le_or_gt bD p with hp | hp
    · have : FD.Fil p = ⊥ := hbD p hp
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_left]
    · have hq : bD' ≤ q := by omega
      have : FD'.Fil q = ⊥ := hbD' q hq
      rw [this, TensorProduct.range_mapIncl, Submodule.map₂_bot_right]

/-- [def:6.2.2] The *dual* `D^∨` of `D ∈ Fil_F`: underlying space `Hom_F(D, F)` with
`Fil^i(D^∨) = (Fil^{1-i} D)^⊥ = {ℓ | Fil^{1-i}(D) ⊆ ker ℓ}`. The shift `1 - i` (rather than
`-i`) ensures `F[0]^∨ = F[0]`. -/
noncomputable def dualFil {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) :
    FilteredVectorSpace F (Module.Dual F D) where
  Fil := fun i => (FD.Fil (1 - i)).dualAnnihilator
  decreasing := by
    intro i
    -- `1 - (i+1) ≤ 1 - i`, so `FD.Fil (1-(i+1)) ≤ FD.Fil (1-i)`; `dualAnnihilator` is antitone
    apply Submodule.dualAnnihilator_anti
    have := FD.decreasing (1 - (i + 1))
    have h : (1 : ℤ) - (i + 1) + 1 = 1 - i := by ring
    rw [h] at this
    exact this
  exhaustive := by
    obtain ⟨bD, hbD⟩ := FD.separated
    refine ⟨1 - bD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊥ := hbD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_bot]
  separated := by
    obtain ⟨aD, haD⟩ := FD.exhaustive
    refine ⟨1 - aD, ?_⟩
    intro i hi
    have : FD.Fil (1 - i) = ⊤ := haD (1 - i) (by omega)
    rw [this, Submodule.dualAnnihilator_top]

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

/-- The ambient filtration `Fil^i(B_dR) ⊗_{ℚ_p} V` on `B_dR ⊗_{ℚ_p} V` induced by a
filtration `FilB` on `B_dR` (over a base field `F`, used for both `K` and `K'`): the
`F`-span of the pure tensors `b ⊗ v` with `b ∈ Fil^i(B_dR)`. The canonical filtration
on `D_dR(V)` is its pullback along `D_dR(V) ↪ B_dR ⊗ V` (§6.3:
`Fil^i(D_dR(V)) = (t^i B_dR^+ ⊗_{ℚ_p} V)^{G_K}`). -/
def filAmb {F : Type*} [Field F] [Algebra Qp F] [Algebra F BdR] [IsScalarTower Qp F BdR]
    (FilB : ℤ → Submodule F BdR) (i : ℤ) : Submodule F (BdR ⊗[Qp] V) :=
  Submodule.span F {x : BdR ⊗[Qp] V | ∃ b ∈ FilB i, ∃ v : V, x = b ⊗ₜ[Qp] v}

section BrinonConrad_6_3_3

/-- [prop:6.3.3] The faithful functor `D_dR : Rep^{dR}_{ℚ_p}(G_K) → Fil_K` carries short
exact sequences to short exact sequences: for de Rham `V` and a `G`-equivariant short
exact sequence `0 → V' → V → V'' → 0` in `Rep_{ℚ_p}(G_K)`, the induced sequence
`0 → D_dR(V') → D_dR(V) → D_dR(V'') → 0` is short exact in `Fil_K` (`D_dR(V')` gets the
subspace filtration, `D_dR(V'')` the quotient filtration; equation (6.2.1)).

Everything is pinned: the three diagonal actions share the same period-ring action
(`hB'`, `hB''`); `iV`, `pV` form a genuine SES of `ℚ_p`-spaces and are `G`-equivariant
through the carried representations (`hiV_equiv`, `hpV_equiv`); the maps `Di`, `Dp` on
invariants are pinned to `id_{B_dR} ⊗ iV`, `id_{B_dR} ⊗ pV` through the injective
inclusions `D_dR(·) ↪ B_dR ⊗ (·)` (`hDi`, `hDp`); and **all three filtrations are
pinned to the ambient `t`-adic one**: `FilB` is a decreasing `G`-stable filtration on
`B_dR`, and `Fil^i(D_dR(·)) = D_dR(·) ∩ (Fil^i(B_dR) ⊗ ·)` (`hFD'`, `hFD`, `hFD''`),
the canonical filtration of §6.3.

Deviation note: the abstract `(BdR, FilB)` package does not know `gr(B_dR) = B_HT`
or Tate–Sen, which the book's proof uses (via `D_HT`-exactness, Prop 6.3.2). That
Hodge–Tate input is therefore *hypothesized* as the per-degree `Fil`-dimension
additivity `hgr_add`; the conclusions are the book's: `V'` and `V''` are de Rham
(Theorem 5.2.1(2)) and the sequence of `D_dR`'s is short exact in `Fil_K`. -/
theorem prop_6_3_3
    {V' V'' : Type*} [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    [AddCommGroup V''] [Module Qp V''] [Module.Finite Qp V'']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (A'' : DiagonalAction Qp K BdR G V'')
    (hB' : A'.actB = A.actB) (hB'' : A''.actB = A.actB)
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')] [Module.Finite K (D_dR A'')]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing and `G`-stable:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    -- the filtered structures on the three `D_dR`'s, pinned to the ambient filtration:
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FD : FilteredVectorSpace K (D_dR A))
    (FD'' : FilteredVectorSpace K (D_dR A''))
    (hFD' : ∀ i : ℤ, FD'.Fil i = (filAmb (V := V') FilB i).comap (D_dR A').subtype)
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFD'' : ∀ i : ℤ, FD''.Fil i = (filAmb (V := V'') FilB i).comap (D_dR A'').subtype)
    -- the `G`-equivariant SES of `ℚ_p[G]`-modules:
    (iV : V' →ₗ[Qp] V) (pV : V →ₗ[Qp] V'')
    (hi : Function.Injective iV) (hp : Function.Surjective pV)
    (hexact : LinearMap.range iV = LinearMap.ker pV)
    (hiV_equiv : ∀ (g : G) (v' : V'), iV (A'.ρ g v') = A.ρ g (iV v'))
    (hpV_equiv : ∀ (g : G) (v : V), pV (A.ρ g v) = A''.ρ g (pV v))
    (hadm : IsDeRham A)
    -- the induced `K`-linear maps on `D_dR`, pinned to `id ⊗ iV` / `id ⊗ pV` through
    -- the injective representatives `D_dR(·) ↪ B_dR ⊗ (·)`:
    (Di : (D_dR A') →ₗ[K] (D_dR A))
    (Dp : (D_dR A) →ₗ[K] (D_dR A''))
    (hDi : ∀ d : D_dR A',
      (Di d : BdR ⊗[Qp] V) = TensorProduct.map LinearMap.id iV (d : BdR ⊗[Qp] V'))
    (hDp : ∀ d : D_dR A,
      (Dp d : BdR ⊗[Qp] V'') = TensorProduct.map LinearMap.id pV (d : BdR ⊗[Qp] V))
    -- Hodge–Tate input, *hypothesized*: the book derives the surjectivity of
    -- `Fil^n(D_dR(V)) → Fil^n(D_dR(V''))` from exactness of `D_HT` on the (Hodge–Tate)
    -- de Rham terms, i.e. from `gr(B_dR) = B_HT` and Tate–Sen — facts about the genuine
    -- `B_dR` not derivable from the abstract `(BdR, FilB)` package. We carry its
    -- numerical output: per-degree dimension additivity of the pinned `Fil`-pieces:
    (hgr_add : ∀ n : ℤ,
      Module.finrank K (FD.Fil n) =
        Module.finrank K (FD'.Fil n) + Module.finrank K (FD''.Fil n)) :
    IsDeRham A' ∧ IsDeRham A'' ∧ IsFilteredSES FD' FD FD'' Di Dp := by
  sorry

/-- [prop:6.3.3-tensor] `D_dR` is compatible with tensor products: for de Rham `V`, `V'`,
the representation `V ⊗_{ℚ_p} V'` is de Rham and the canonical `K`-linear map
`D_dR(V) ⊗_K D_dR(V') → D_dR(V ⊗_{ℚ_p} V')` is an isomorphism in `Fil_K` (tensor-product
filtration on the left, canonical filtration on the right).

Everything is pinned: the three diagonal actions share the same period-ring action and
`AT.ρ` is the diagonal action on pure tensors (`hTρ`); the canonical map `φ` is pinned on
pure tensors through the multiplication-induced pairing
`μ : (B_dR ⊗ V) → (B_dR ⊗ V') → B_dR ⊗ (V ⊗ V')`, `(b ⊗ v, b' ⊗ v') ↦ bb' ⊗ (v ⊗ v')`
(`hμ`, `hφ`); the filtrations `FD`, `FD'`, `FDT` are pinned to the ambient `t`-adic one
(`hFD`, `hFD'`, `hFDT`), with `FilB` decreasing, `G`-stable and multiplicative. The
conclusions — `V ⊗ V'` de Rham, `φ` bijective, and `φ` carrying the tensor-product
filtration onto the canonical one — are the book's claims.

Deviation note: the Hodge–Tate graded comparison the book invokes (Theorem 2.4.11 via
`gr(D_dR) = D_HT`) is not available abstractly, so its dimension output is
*hypothesized* as `hgr_tensor`. -/
theorem prop_6_3_3_tensor
    {V' : Type*} [AddCommGroup V'] [Module Qp V'] [Module.Finite Qp V']
    (A : DiagonalAction Qp K BdR G V)
    (A' : DiagonalAction Qp K BdR G V')
    (AT : DiagonalAction Qp K BdR G (V ⊗[Qp] V'))
    (hB' : A'.actB = A.actB) (hTB : AT.actB = A.actB)
    (hTρ : ∀ (g : G) (v : V) (v' : V'),
      AT.ρ g (v ⊗ₜ[Qp] v') = A.ρ g v ⊗ₜ[Qp] A'.ρ g v')
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR A')] [Module.Finite K (D_dR AT)]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing, `G`-stable, multiplicative:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j, b * b' ∈ FilB (i + j))
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    (FD : FilteredVectorSpace K (D_dR A))
    (FD' : FilteredVectorSpace K (D_dR A'))
    (FDT : FilteredVectorSpace K (D_dR AT))
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFD' : ∀ i : ℤ, FD'.Fil i = (filAmb (V := V') FilB i).comap (D_dR A').subtype)
    (hFDT : ∀ i : ℤ,
      FDT.Fil i = (filAmb (V := V ⊗[Qp] V') FilB i).comap (D_dR AT).subtype)
    -- the multiplication-induced pairing, pinned on pure tensors:
    (μ : (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] V') →ₗ[Qp] (BdR ⊗[Qp] (V ⊗[Qp] V')))
    (hμ : ∀ (b : BdR) (v : V) (b' : BdR) (v' : V'),
      μ (b ⊗ₜ[Qp] v) (b' ⊗ₜ[Qp] v') = (b * b') ⊗ₜ[Qp] (v ⊗ₜ[Qp] v'))
    (hadm : IsDeRham A) (hadm' : IsDeRham A')
    -- the canonical map on invariants, pinned through `μ`:
    (φ : ((D_dR A) ⊗[K] (D_dR A')) →ₗ[K] (D_dR AT))
    (hφ : ∀ (d : D_dR A) (d' : D_dR A'),
      (φ (d ⊗ₜ[K] d') : BdR ⊗[Qp] (V ⊗[Qp] V'))
        = μ (d : BdR ⊗[Qp] V) (d' : BdR ⊗[Qp] V'))
    -- Hodge–Tate graded input, *hypothesized*: the book identifies `gr(D_dR) = D_HT`
    -- (Prop 6.3.2) and invokes the Hodge–Tate tensor comparison isomorphism in
    -- `Gr_{K,f}` (Theorem 2.4.11) — `gr(B_dR) = B_HT`/Tate–Sen facts not derivable
    -- from the abstract package. We carry its numerical output: the graded pieces of
    -- the canonical filtration on `D_dR(V ⊗ V')` have the convolution dimensions:
    (hgr_tensor : ∀ n : ℤ,
      Module.finrank K (grPiece FDT n)
        = ∑ᶠ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
            Module.finrank K (grPiece FD pq.1.1) *
              Module.finrank K (grPiece FD' pq.1.2)) :
    IsDeRham AT ∧ Function.Bijective φ ∧
    ∀ i : ℤ, ((def_6_2_2_tensor FD FD').Fil i).map φ = FDT.Fil i := by
  sorry

set_option synthInstance.maxHeartbeats 200000 in
/-- [prop:6.3.3-dual] `D_dR` is compatible with duals: for de Rham `V`, the dual `V^∨` is
de Rham and the canonical `K`-linear map `D_dR(V)^∨ → D_dR(V^∨)` is an isomorphism in
`Fil_K` (dual filtration on the left, canonical filtration on the right).

Everything is pinned: the action `AD` on `B_dR ⊗ V^∨` shares the period-ring action
(`hDB`) and is pinned as the *dual* action through the `B_dR`-valued evaluation pairing
`ev` (`hev` pins `ev` on pure tensors as `(b ⊗ ℓ, b' ⊗ v) ↦ ℓ(v)·bb'`; `hAD` is the
semilinear compatibility `ev(g·x, g·y) = g(ev(x,y))`, which forces `AD.ρ` to be the
contragredient of `A.ρ`); the comparison map `φ` is pinned through the induced perfect
pairing `D_dR(V^∨) × D_dR(V) → K` (`hφ`); the filtrations `FD`, `FDD` are pinned to the
ambient `t`-adic one (`hFD`, `hFDD`).

Deviation note: the Hodge–Tate duality comparison the book invokes is not available
abstractly, so its dimension output is *hypothesized* as `hgr_dual`. -/
theorem prop_6_3_3_dual
    (A : DiagonalAction Qp K BdR G V)
    (AD : DiagonalAction Qp K BdR G (Module.Dual Qp V))
    (hDB : AD.actB = A.actB)
    [Module.Finite K (D_dR A)] [Module.Finite K (D_dR AD)]
    -- the ambient `t`-adic filtration on `B_dR`: decreasing and `G`-stable:
    (FilB : ℤ → Submodule K BdR)
    (hFilB_dec : ∀ i : ℤ, FilB (i + 1) ≤ FilB i)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (hFilB_mul : ∀ i j : ℤ, ∀ b ∈ FilB i, ∀ b' ∈ FilB j, b * b' ∈ FilB (i + j))
    (hFixed : ∀ b : BdR, (∀ g : G, A.actB g b = b) →
      ∃ c : K, algebraMap K BdR c = b)
    (hFilB_one_disjoint : ∀ c : K, algebraMap K BdR c ∈ FilB 1 → c = 0)
    (FD : FilteredVectorSpace K (D_dR A))
    (FDD : FilteredVectorSpace K (D_dR AD))
    (hFD : ∀ i : ℤ, FD.Fil i = (filAmb (V := V) FilB i).comap (D_dR A).subtype)
    (hFDD : ∀ i : ℤ,
      FDD.Fil i = (filAmb (V := Module.Dual Qp V) FilB i).comap (D_dR AD).subtype)
    -- the `B_dR`-valued evaluation pairing, pinned on pure tensors:
    (ev : (BdR ⊗[Qp] Module.Dual Qp V) →ₗ[Qp] (BdR ⊗[Qp] V) →ₗ[Qp] BdR)
    (hev : ∀ (b : BdR) (ℓ : Module.Dual Qp V) (b' : BdR) (v : V),
      ev (b ⊗ₜ[Qp] ℓ) (b' ⊗ₜ[Qp] v) = ℓ v • (b * b'))
    -- `AD` is pinned as the dual action: the pairing is `G`-semilinear:
    (hAD : ∀ (g : G) (x : BdR ⊗[Qp] Module.Dual Qp V) (y : BdR ⊗[Qp] V),
      ev (AD.act g x) (A.act g y) = A.actB g (ev x y))
    (hadm : IsDeRham A)
    -- the comparison map, pinned through the `K`-valued duality pairing on invariants:
    (φ : Module.Dual K (D_dR A) →ₗ[K] (D_dR AD))
    (hφ : ∀ (ℓ : Module.Dual K (D_dR A)) (d : D_dR A),
      ev (φ ℓ : BdR ⊗[Qp] Module.Dual Qp V) (d : BdR ⊗[Qp] V) = algebraMap K BdR (ℓ d))
    -- Hodge–Tate graded input, *hypothesized*: the book invokes the Hodge–Tate duality
    -- comparison in `Gr_{K,f}` (Theorem 2.4.11 via `gr(D_dR) = D_HT`), not derivable
    -- abstractly. Numerical output: graded-dual dimension pinning, with the sign
    -- matching `dualFil`'s `1 - i` shift (`dim gr^n(D^∨) = dim gr^{-n}(D)`):
    (hgr_dual : ∀ n : ℤ,
      Module.finrank K (grPiece FDD n) = Module.finrank K (grPiece FD (-n))) :
    IsDeRham AD ∧ Function.Bijective φ ∧
    ∀ i : ℤ, ((dualFil FD).Fil i).map φ = FDD.Fil i := by
  sorry

end BrinonConrad_6_3_3

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Prop_6_3_3
