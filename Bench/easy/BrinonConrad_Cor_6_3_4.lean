/- @problem
id:          NT-0106
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Cor.6.3.4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Cor_6_3_4.lean
status:      in-review
targets:     cor_6_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/115
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Cor_6_3_4


namespace PAdicHodge.Section06

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped TensorProduct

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

section BrinonConrad_6_3_4

/-- [cor:6.3.4] For `V ∈ Rep_{ℚ_p}(G_K)` and `n ∈ ℤ`, `V` is de Rham **iff** the Tate
twist `V(n)` is de Rham. The twist is pinned through the semilinear framework: `A` and
`An` share the same period-ring action (`hnB`); the cyclotomic character `χ : G →* ℚ_pˣ`
is tied to the action on `B_dR` by the nonzero period `t` with `g(t) = χ(g)·t` (`ht`);
and the representation on `Vn = V(n)` is pinned through the `ℚ_p`-linear isomorphism
`φ : V(n) ≃ V` by `φ(g·v) = χ(g)^n · g·φ(v)` (`htwist`). Since the diagonal actions are
only semilinear, the de Rham condition is contentful on both sides and the equivalence
carries the genuine Tate-twist content (`D_dR(V(n)) = t^n · D_dR(V)` under `id ⊗ φ`). -/
theorem cor_6_3_4 (n : ℤ)
    (A : DiagonalAction Qp K BdR G V)
    -- `Vn` (`= V(n)`) is `V` with the `χ^n`-twisted action:
    {Vn : Type*} [AddCommGroup Vn] [Module Qp Vn] [Module.Finite Qp Vn]
    (An : DiagonalAction Qp K BdR G Vn)
    (hnB : An.actB = A.actB)
    -- the twist isomorphism `V(n) ≃ V` of `ℚ_p`-vector spaces:
    (φ : Vn ≃ₗ[Qp] V)
    -- the cyclotomic character `χ` and the period `t` with `g(t) = χ(g) • t`:
    (χ : G →* Qpˣ) (t : BdR) (ht_unit : IsUnit t)
    (ht : ∀ g : G, A.actB g t = (χ g : Qp) • t)
    -- `htwist`: the representation on `Vn` is the `χ^n`-twist of the one on `V`:
    (htwist : ∀ (g : G) (v : Vn),
      φ (An.ρ g v) = ((χ g ^ n : Qpˣ) : Qp) • A.ρ g (φ v)) :
    IsDeRham A ↔ IsDeRham An := by
  sorry

end BrinonConrad_6_3_4

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Cor_6_3_4
