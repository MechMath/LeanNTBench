/- @problem
id:          NT-0106
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Cor.6.3.4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Cor_6_3_4.lean
status:      staging
targets:     cor_6_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/115
upstream:
reviewed_by:
defects:
-/
import Mathlib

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
  classical
  let Wn := BdR ⊗[Qp] Vn
  let W := BdR ⊗[Qp] V
  let ψ : Wn →ₗ[BdR] W := {
    toFun := fun x => TensorProduct.map
      (LinearMap.id : BdR →ₗ[Qp] BdR) φ.toLinearMap x
    map_add' := by intro x y; simp
    map_smul' := by
      intro c x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b v =>
          change (c * b) ⊗ₜ[Qp] φ v = (c * b) ⊗ₜ[Qp] φ v
          rfl
      | add x y hx hy => simp [hx, hy]
  }
  let ψi : W →ₗ[BdR] Wn := {
    toFun := fun x => TensorProduct.map
      (LinearMap.id : BdR →ₗ[Qp] BdR) φ.symm.toLinearMap x
    map_add' := by intro x y; simp
    map_smul' := by
      intro c x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b v =>
          change (c * b) ⊗ₜ[Qp] φ.symm v = (c * b) ⊗ₜ[Qp] φ.symm v
          rfl
      | add x y hx hy => simp [hx, hy]
  }
  have hψi : Function.LeftInverse ψi ψ := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [ψi, ψ]
    | tmul b v => simp [ψi, ψ]
    | add x y hx hy => simp [hx, hy]
  have hψ : Function.LeftInverse ψ ψi := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [ψi, ψ]
    | tmul b v => simp [ψi, ψ]
    | add x y hx hy => simp [hx, hy]
  let ψe : Wn ≃ₗ[BdR] W := LinearEquiv.ofBijective ψ ⟨hψi.injective, hψ.surjective⟩
  let tu : BdRˣ := Units.mk0 t ht_unit.ne_zero
  let F : Wn ≃ₗ[BdR] W := ψe.trans (LinearEquiv.smulOfUnit (tu ^ n))

  have act_smul (g : G) (c : BdR) (x : W) :
      A.act g (c • x) = A.actB g c • A.act g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        rw [TensorProduct.smul_tmul', A.act_tmul]
        change A.actB g (c * b) ⊗ₜ[Qp] A.ρ g v =
          (A.actB g c * A.actB g b) ⊗ₜ[Qp] A.ρ g v
        rw [map_mul]
    | add x y hx hy => simp [smul_add, map_add, hx, hy]

  have hperiod (g : G) : A.actB g (t ^ n) = ((χ g : Qp) ^ n) • (t ^ n) := by
    calc
      A.actB g (t ^ n) = (A.actB g t) ^ n := map_zpow₀ _ _ _
      _ = (((χ g : Qp) • t)) ^ n := by rw [ht g]
      _ = ((χ g : Qp) ^ n) • t ^ n := by
        rw [Algebra.smul_def, mul_zpow, ← map_zpow₀ (algebraMap Qp BdR) (χ g : Qp) n,
          Algebra.smul_def]

  have hχpow (g : G) : ((χ g ^ n : Qpˣ) : Qp) = ((χ g : Qp) ^ n) := by
    simp

  have hψact (g : G) (x : Wn) :
      ψ (An.act g x) = ((χ g : Qp) ^ n) • A.act g (ψ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp [ψ]
    | tmul b v =>
        change An.actB g b ⊗ₜ[Qp] φ (An.ρ g v) =
          ((χ g : Qp) ^ n) • (A.actB g b ⊗ₜ[Qp] A.ρ g (φ v))
        rw [hnB, htwist g v, hχpow]
        simp
    | add x y hx hy => simp [ψ, map_add, smul_add, hx, hy]

  have hF_equiv (g : G) (x : Wn) :
      A.act g (F x) = F (An.act g x) := by
    have htuval : ((tu ^ n : BdRˣ) : BdR) = t ^ n := by
      simp [tu, Units.val_mk0]
    have hFapply (z : Wn) : F z = t ^ n • ψ z := by
      dsimp [F]
      change LinearEquiv.smulOfUnit (tu ^ n) (ψe z) = t ^ n • ψ z
      rw [LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
        Units.smul_def, htuval]
      change t ^ n • ψ z = t ^ n • ψ z
      rfl
    rw [hFapply x, act_smul, hperiod, hFapply (An.act g x), hψact]
    calc
      (((χ g : Qp) ^ n) • (t ^ n)) • A.act g (ψ x) =
          ((χ g : Qp) ^ n) • ((t ^ n) • A.act g (ψ x)) := smul_assoc _ _ _
      _ = (t ^ n) • (((χ g : Qp) ^ n) • A.act g (ψ x)) :=
        smul_comm _ _ _

  have hFinv_equiv (g : G) (x : W) :
      An.act g (F.symm x) = F.symm (A.act g x) := by
    apply F.injective
    calc
      F (An.act g (F.symm x)) = A.act g (F (F.symm x)) := (hF_equiv g (F.symm x)).symm
      _ = A.act g x := by rw [F.apply_symm_apply]
      _ = F (F.symm (A.act g x)) := by rw [F.apply_symm_apply]

  let DEquiv : D_dR An ≃ₗ[K] D_dR A := {
    toFun := fun x => ⟨F x.1, fun g => by
      rw [hF_equiv, x.2 g]⟩
    invFun := fun x => ⟨F.symm x.1, fun g => by
      rw [hFinv_equiv, x.2 g]⟩
    left_inv := by intro x; apply Subtype.ext; simp
    right_inv := by intro x; apply Subtype.ext; simp
    map_add' := by intro x y; apply Subtype.ext; simp
    map_smul' := by
      intro c x; apply Subtype.ext
      exact (LinearEquiv.restrictScalars K F).map_smul c x.1
  }
  let Ebase : (BdR ⊗[K] D_dR An) ≃ₗ[K] (BdR ⊗[K] D_dR A) :=
    TensorProduct.congr (LinearEquiv.refl K BdR) DEquiv
  let Fk := F.restrictScalars K
  have hcomm :
      (alphaV A).restrictScalars K ∘ₗ Ebase.toLinearMap =
        Fk.toLinearMap ∘ₗ (alphaV An).restrictScalars K := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [Ebase]
    | tmul b d =>
        simp [Ebase, alphaV, DEquiv, Fk, LinearMap.comp_apply,
          LinearMap.liftBaseChange_tmul]
    | add x y hx hy =>
        simp only [LinearMap.comp_apply, map_add, hx, hy]

  have hcomm_apply (z : BdR ⊗[K] D_dR An) :
      (alphaV A) (Ebase z) = Fk ((alphaV An) z) := by
    have h := LinearMap.congr_fun hcomm z
    simpa [LinearMap.comp_apply] using h

  constructor
  · intro hA
    have hαA : Function.Bijective (alphaV A) := hA
    have hαAn : Function.Bijective (alphaV An) := by
      constructor
      · intro x y hxy
        apply Ebase.injective
        apply hαA.injective
        calc
          (alphaV A) (Ebase x) = Fk ((alphaV An) x) := hcomm_apply x
          _ = Fk ((alphaV An) y) := congrArg Fk hxy
          _ = (alphaV A) (Ebase y) := (hcomm_apply y).symm
      · intro y
        obtain ⟨z, hz⟩ := hαA.surjective (Fk y)
        obtain ⟨x, hx⟩ := Ebase.surjective z
        refine ⟨x, ?_⟩
        apply Fk.injective
        calc
          Fk ((alphaV An) x) = (alphaV A) (Ebase x) := (hcomm_apply x).symm
          _ = (alphaV A) z := congrArg (alphaV A) hx
          _ = Fk y := hz
    exact hαAn
  · intro hAn
    have hαAn : Function.Bijective (alphaV An) := hAn
    have hαA : Function.Bijective (alphaV A) := by
      constructor
      · intro x y hxy
        obtain ⟨x', rfl⟩ := Ebase.surjective x
        obtain ⟨y', rfl⟩ := Ebase.surjective y
        have h' : Fk ((alphaV An) x') = Fk ((alphaV An) y') := by
          calc
            Fk ((alphaV An) x') = (alphaV A) (Ebase x') := (hcomm_apply x').symm
            _ = (alphaV A) (Ebase y') := hxy
            _ = Fk ((alphaV An) y') := hcomm_apply y'
        apply congrArg Ebase
        apply hαAn.injective
        exact Fk.injective h'
      · intro y
        obtain ⟨z, hz⟩ := hαAn.surjective (Fk.symm y)
        refine ⟨Ebase z, ?_⟩
        calc
          (alphaV A) (Ebase z) = Fk ((alphaV An) z) := hcomm_apply z
          _ = Fk (Fk.symm y) := congrArg Fk hz
          _ = y := Fk.apply_symm_apply y
    exact hαA

end BrinonConrad_6_3_4

end Filtration

end PAdicHodge.Section06
