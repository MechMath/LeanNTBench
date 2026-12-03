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
set_option maxHeartbeats 1000000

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

/-- Semilinearity for any second coefficient field embedded in `BdR`. -/
private theorem DiagonalAction.act_smul_extension {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {K' : Type*} [Field K'] [Algebra Qp K']
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c d : K')
    (hcd : A.actB g (algebraMap K' BdR c) = algebraMap K' BdR d)
    (x : BdR ⊗[Qp] V) : A.act g (c • x) = d • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [TensorProduct.smul_tmul', A.act_tmul, A.act_tmul]
      rw [Algebra.smul_def, map_mul, hcd, ← Algebra.smul_def]
      rw [← TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

private theorem DiagonalAction.act_mul {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g h : G) (x : BdR ⊗[Qp] V) :
    A.act (g * h) x = A.act g (A.act h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      simp only [A.act_tmul, map_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem DiagonalAction.act_one {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (x : BdR ⊗[Qp] V) :
    A.act 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [A.act_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem DiagonalAction.act_eq_of_same_restriction {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {K' : Type*} [Field K'] [Algebra K K']
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] [Algebra K' BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (H : Subgroup G)
    (hH : ∀ g : G, g ∈ H ↔
      ∀ c : K', A.actB g (algebraMap K' BdR c) = algebraMap K' BdR c)
    (x : BdR ⊗[Qp] V) (hx : ∀ k ∈ H, A.act k x = x)
    (g h : G) (f : K' → K')
    (hg : ∀ c, A.actB g (algebraMap K' BdR c) = algebraMap K' BdR (f c))
    (hh : ∀ c, A.actB h (algebraMap K' BdR c) = algebraMap K' BdR (f c)) :
    A.act g x = A.act h x := by
  have hker : g⁻¹ * h ∈ H := (hH _).2 (fun c => by
    apply (A.actB g).injective
    calc
      A.actB g (A.actB (g⁻¹ * h) (algebraMap K' BdR c)) =
          A.actB h (algebraMap K' BdR c) := by
            rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = algebraMap K' BdR (f c) := hh c
      _ = A.actB g (algebraMap K' BdR c) := (hg c).symm)
  calc
    A.act g x = A.act g (A.act (g⁻¹ * h) x) := by rw [hx _ hker]
    _ = A.act (g * (g⁻¹ * h)) x := (A.act_mul g (g⁻¹ * h) x).symm
    _ = A.act h x := by rw [mul_inv_cancel_left]

private noncomputable def DiagonalAction.actBK {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : G →* (BdR ≃ₐ[K] BdR) where
  toFun g := AlgEquiv.ofRingEquiv (f := (A.actB g).toRingEquiv) (A.fixK g)
  map_one' := by
    apply AlgEquiv.ext
    intro b
    simp
  map_mul' g h := by
    apply AlgEquiv.ext
    intro b
    simp

private noncomputable def DiagonalAction.restrictK' {Qp : Type*} [Field Qp]
    {K : Type*} [Field K] [Algebra Qp K]
    {K' : Type*} [Field K'] [Algebra K K'] [Normal K K']
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] [Algebra K' BdR] [IsScalarTower K K' BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : G →* (K' ≃ₐ[K] K') :=
  (AlgEquiv.restrictNormalHom K' : (BdR ≃ₐ[K] BdR) →* (K' ≃ₐ[K] K')).comp A.actBK

/- Adapted from the minimal-relation argument in
   `.workspace/tmp/nt0133/NT0133GradedIndependenceIntegration.lean`. -/
private theorem independent_fixed_vectors
    {K L M ι T : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    [Fintype ι] [DecidableEq ι]
    (v : ι → M) (hv : LinearIndependent K v)
    (actL : T → L → L) (honeL : ∀ τ, actL τ 1 = 1)
    (act : T → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (actL τ c) • act τ x)
    (hfixedL : ∀ c : L, (∀ τ, actL τ c = c) →
      ∃ k : K, algebraMap K L k = c)
    (hfix : ∀ τ i, act τ (v i) = v i) : LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → L),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → L := fun k => c k * (c i)⁻¹
    have hdi : d i = 1 := by simp [d, hci]
    have hdrel : (∑ k ∈ s, d k • v k) = 0 := by
      calc
        _ = (c i)⁻¹ • ∑ k ∈ s, c k • v k := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [d]
          rw [mul_comm (c k), mul_smul]
        _ = 0 := by rw [hrel, smul_zero]
    have hrelTrans (τ : T) :
        (∑ k ∈ s, (actL τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : T) : ∀ k ∈ s.erase i, actL τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (actL τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (actL τ (d i) - d i) • v i = 0 := by
        rw [hdi, honeL, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (actL τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actL τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actL τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : T, actL τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using honeL τ
      · exact hdiff τ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedL (d k) (hfixed k k.property)
    let q' : ι → K := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap K L (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        _ = ∑ k ∈ s, (algebraMap K L (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (IsScalarTower.algebraMap_smul L (q' k) (v k)).symm
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hv) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exact False.elim ((one_ne_zero (α := L)) (hdi ▸ hdizero))

private theorem finite_galois_fixed_span
    {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsGalois K L]
    [AddCommGroup M] [Module L M]
    (act : (L ≃ₐ[K] L) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    Submodule.span L {x : M | ∀ τ, act τ x = x} = ⊤ := by
  classical
  let U : Submodule L M := Submodule.span L {x : M | ∀ τ, act τ x = x}
  have hT (c : L) (x : M) :
      (∑ τ : L ≃ₐ[K] L, (τ c) • act τ x) ∈ U := by
    apply Submodule.subset_span
    intro σ
    rw [map_sum]
    simp_rw [hsemi, ← hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ)
      (fun τ : L ≃ₐ[K] L => (σ (τ c)) • act (σ * τ) x)
      (fun τ : L ≃ₐ[K] L => (τ c) • act τ x)
      (fun τ => rfl)
  apply (Submodule.dualAnnihilator_eq_bot_iff (W := U)).mp
  apply eq_bot_iff.mpr
  intro φ hφ
  have hLI : LinearIndependent L
      (fun τ : L ≃ₐ[K] L => (τ.toAlgHom : L →ₗ[K] L)) := by
    exact (linearIndependent_toLinearMap K L L).comp
      (fun τ : L ≃ₐ[K] L => τ.toAlgHom) AlgEquiv.coe_algHom_injective
  have hzero (x : M) (τ : L ≃ₐ[K] L) : φ (act τ x) = 0 := by
    have hrel : (∑ σ : L ≃ₐ[K] L,
        (φ (act σ x)) • (σ.toAlgHom : L →ₗ[K] L)) = 0 := by
      ext c
      have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _ (hT c x)
      simp only [map_sum, map_smul] at hz
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      simpa only [mul_comm] using hz
    exact (Fintype.linearIndependent_iff.mp hLI)
      (fun σ => φ (act σ x)) hrel τ
  apply LinearMap.ext
  intro x
  have hz := hzero x 1
  simpa only [hone] using hz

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

private theorem filAmb_mem_of_refinement
    {K' : Type*} [Field K'] [Algebra K K'] [Algebra Qp K']
    [IsScalarTower Qp K K'] [Algebra K' BdR]
    [IsScalarTower K K' BdR] [IsScalarTower Qp K' BdR]
    (FilB : ℤ → Submodule K BdR) (FilB' : ℤ → Submodule K' BdR)
    (hFil : ∀ i, (FilB' i : Set BdR) = (FilB i : Set BdR))
    (i : ℤ) (x : BdR ⊗[Qp] V) (hx : x ∈ filAmb (V := V) FilB i) :
    x ∈ filAmb (V := V) FilB' i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, v, rfl⟩ := hx
      have hb' : b ∈ FilB' i := by
        change b ∈ (FilB' i : Set BdR)
        rw [hFil i]
        exact hb
      exact Submodule.subset_span ⟨b, hb', v, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
      exact (IsScalarTower.algebraMap_smul K' c x) ▸
        Submodule.smul_mem _ (algebraMap K K' c) ih

private theorem filAmb_mem_of_coarsening
    {K' : Type*} [Field K'] [Algebra K K'] [Algebra Qp K']
    [IsScalarTower Qp K K'] [Algebra K' BdR]
    [IsScalarTower K K' BdR] [IsScalarTower Qp K' BdR]
    (FilB : ℤ → Submodule K BdR) (FilB' : ℤ → Submodule K' BdR)
    (hFil : ∀ i, (FilB' i : Set BdR) = (FilB i : Set BdR))
    (i : ℤ) (x : BdR ⊗[Qp] V) (hx : x ∈ filAmb (V := V) FilB' i) :
    x ∈ filAmb (V := V) FilB i := by
  have hstable (c : K') (y : BdR ⊗[Qp] V)
      (hy : y ∈ filAmb (V := V) FilB i) :
      c • y ∈ filAmb (V := V) FilB i := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨b, hb, v, rfl⟩ := hy
        rw [TensorProduct.smul_tmul']
        have hb' : b ∈ FilB' i := by
          change b ∈ (FilB' i : Set BdR)
          rw [hFil i]
          exact hb
        have hcb : c • b ∈ FilB i := by
          change c • b ∈ (FilB i : Set BdR)
          rw [← hFil i]
          exact Submodule.smul_mem _ c hb'
        exact Submodule.subset_span ⟨c • b, hcb, v, rfl⟩
    | zero => exact Submodule.zero_mem (filAmb (V := V) FilB i)
    | add y z hy hz ihy ihz => simpa only [smul_add] using Submodule.add_mem _ ihy ihz
    | smul a y hy ih =>
        rw [smul_comm]
        exact Submodule.smul_mem _ a ih
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, v, rfl⟩ := hx
      have hb' : b ∈ FilB i := by
        change b ∈ (FilB i : Set BdR)
        rw [← hFil i]
        exact hb
      exact Submodule.subset_span ⟨b, hb', v, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih => exact hstable c x ih

private theorem act_mem_filAmb
    (A : DiagonalAction Qp K BdR G V)
    (FilB : ℤ → Submodule K BdR)
    (hFilB_G : ∀ (g : G) (i : ℤ), ∀ b ∈ FilB i, A.actB g b ∈ FilB i)
    (g : G) (i : ℤ) (x : BdR ⊗[Qp] V)
    (hx : x ∈ filAmb (V := V) FilB i) : A.act g x ∈ filAmb (V := V) FilB i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, v, rfl⟩ := hx
      rw [A.act_tmul]
      exact Submodule.subset_span ⟨A.actB g b, hFilB_G g i b hb, A.ρ g v, rfl⟩
  | zero => exact Submodule.zero_mem (filAmb (V := V) FilB i)
  | add x y hx hy ihx ihy => simpa only [map_add] using Submodule.add_mem _ ihx ihy
  | smul c x hx ih => simpa only [A.act_smul] using Submodule.smul_mem _ c ih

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
  classical
  let β := Module.finBasis K (D_dR A)
  let v : Fin (Module.finrank K (D_dR A)) → BdR ⊗[Qp] V :=
    fun i => (β i : BdR ⊗[Qp] V)
  have hv : LinearIndependent K v := by
    exact β.linearIndependent.map' (D_dR A).subtype
      (LinearMap.ker_eq_bot.mpr (D_dR A).subtype_injective)
  let lift : (K' ≃ₐ[K] K') → G := fun τ => Classical.choose (hGal_surj τ)
  have hlift (τ : K' ≃ₐ[K] K') (c : K') :
      A.actB (lift τ) (algebraMap K' BdR c) = algebraMap K' BdR (τ c) :=
    Classical.choose_spec (hGal_surj τ) c
  have hrestrict (g : G) (c : K') :
      A.actB g (algebraMap K' BdR c) =
        algebraMap K' BdR ((A.restrictK' (K' := K') g) c) := by
    exact (A.actBK g).restrictNormal_commutes K' c |>.symm
  have hHker : H = (A.restrictK' (K' := K')).ker := by
    ext g
    constructor
    · intro hg
      apply (A.restrictK' (K' := K')).mem_ker.mpr
      apply AlgEquiv.ext
      intro c
      apply (algebraMap K' BdR).injective
      exact (hrestrict g c).symm.trans ((hH g).mp hg c)
    · intro hg
      apply (hH g).mpr
      intro c
      rw [hrestrict, (A.restrictK' (K' := K')).mem_ker.mp hg]
      rfl
  have hrestrict_lift (τ : K' ≃ₐ[K] K') : A.restrictK' (K' := K') (lift τ) = τ := by
    apply AlgEquiv.ext
    intro c
    apply (algebraMap K' BdR).injective
    exact (hrestrict (lift τ) c).symm.trans (hlift τ c)
  have hactH (g : G) (x : DKpr) (hg : g ∈ H) : A.act g (x : BdR ⊗[Qp] V) = x := by
    have hx : (x : BdR ⊗[Qp] V) ∈ {y | ∀ k ∈ H, A.act k y = y} := by
      rw [← hDKpr]
      exact x.property
    exact hx g hg
  have hactDKpr (g : G) (x : DKpr) : A.act g (x : BdR ⊗[Qp] V) ∈ DKpr := by
    change A.act g (x : BdR ⊗[Qp] V) ∈ (DKpr : Set (BdR ⊗[Qp] V))
    rw [hDKpr]
    intro h hh
    have hnormal : H.Normal := hHker ▸ MonoidHom.normal_ker (A.restrictK' (K' := K'))
    have hconj : g⁻¹ * h * g ∈ H := by
      simpa only [inv_inv] using hnormal.conj_mem h hh g⁻¹
    calc
      A.act h (A.act g (x : BdR ⊗[Qp] V)) =
          A.act (h * g) x := (A.act_mul h g x).symm
      _ = A.act (g * (g⁻¹ * h * g)) x := by
        congr 1
        group
      _ = A.act g (A.act (g⁻¹ * h * g) x) := A.act_mul g (g⁻¹ * h * g) x
      _ = A.act g x := by rw [hactH _ x hconj]
  have hsame (x : DKpr) (g h : G)
      (heq : A.restrictK' (K' := K') g = A.restrictK' (K' := K') h) :
      A.act g (x : BdR ⊗[Qp] V) = A.act h x := by
    apply A.act_eq_of_same_restriction H hH x (fun k hk => hactH k x hk)
      g h (fun c => (A.restrictK' (K' := K') g) c)
      (hrestrict g)
    intro c
    rw [hrestrict h, ← heq]
  let actGal (τ : K' ≃ₐ[K] K') : DKpr →+ DKpr := {
    toFun x := ⟨A.act (lift τ) x, hactDKpr (lift τ) x⟩
    map_zero' := Subtype.ext (map_zero (A.act (lift τ)))
    map_add' x y := by
      apply Subtype.ext
      exact map_add (A.act (lift τ)) (x : BdR ⊗[Qp] V) y
  }
  have hactGal_smul (τ : K' ≃ₐ[K] K') (c : K') (x : DKpr) :
      actGal τ (c • x) = (τ c) • actGal τ x := by
    apply Subtype.ext
    exact A.act_smul_extension (lift τ) c (τ c) (hlift τ c) x
  have hactGal_one (x : DKpr) : actGal 1 x = x := by
    apply Subtype.ext
    change A.act (lift 1) (x : BdR ⊗[Qp] V) = x
    rw [hsame x (lift 1) 1 (by simp [hrestrict_lift])]
    exact A.act_one x
  have hactGal_mul (τ σ : K' ≃ₐ[K] K') (x : DKpr) :
      actGal (τ * σ) x = actGal τ (actGal σ x) := by
    apply Subtype.ext
    change A.act (lift (τ * σ)) (x : BdR ⊗[Qp] V) =
      A.act (lift τ) (A.act (lift σ) x)
    rw [← A.act_mul]
    apply hsame x
    simp [hrestrict_lift]
  have hFixInRange (x : DKpr) (hx : ∀ τ, actGal τ x = x) : x ∈ nat.range := by
    have hd : (x : BdR ⊗[Qp] V) ∈ D_dR A := by
      intro g
      let τ := A.restrictK' (K' := K') g
      have heq : A.act g (x : BdR ⊗[Qp] V) = A.act (lift τ) x :=
        hsame x g (lift τ) (by simp [τ, hrestrict_lift])
      rw [heq]
      exact congrArg Subtype.val (hx τ)
    let d : D_dR A := ⟨x, hd⟩
    refine ⟨(1 : K') ⊗ₜ[K] d, ?_⟩
    apply Subtype.ext
    simpa [d] using hnat 1 d
  have hsurj : Function.Surjective nat := by
    apply LinearMap.range_eq_top.mp
    apply le_antisymm le_top
    rw [← finite_galois_fixed_span actGal hactGal_smul hactGal_one hactGal_mul]
    apply Submodule.span_le.mpr
    intro x hx
    exact hFixInRange x hx
  have hv' : LinearIndependent K' v :=
    independent_fixed_vectors v hv (fun τ c => τ c) (fun τ => map_one τ)
      (fun τ => (A.act (lift τ)).toAddMonoidHom)
      (fun τ c x => A.act_smul_extension (lift τ) c (τ c) (hlift τ c) x)
      (fun c hc => (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := K') c).2 hc)
      (fun τ i => (β i).property (lift τ))
  let β' := β.baseChange K'
  have hmap (i : Fin (Module.finrank K (D_dR A))) :
      (nat (β' i) : BdR ⊗[Qp] V) = v i := by
    rw [Module.Basis.baseChange_apply]
    simpa [v] using hnat 1 (β i)
  have hLI : LinearIndependent K' (fun i => nat (β' i)) := by
    apply LinearIndependent.of_comp DKpr.subtype
    convert hv' using 1
    funext i
    exact hmap i
  have hinj : Function.Injective nat := by
    intro x y hxy
    have hz : nat (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hr : Finsupp.linearCombination K' (fun i => nat (β' i)) (β'.repr (x-y)) = 0 := by
      change (Finsupp.linearCombination K' (nat ∘ β')) (β'.repr (x-y)) = 0
      rw [Finsupp.linearCombination_linear_comp]
      simpa only [LinearMap.comp_apply, β'.linearCombination_repr] using hz
    have hc : β'.repr (x-y) = 0 := hLI.finsuppLinearCombination_injective (by simpa using hr)
    exact sub_eq_zero.mp (β'.repr.injective (by simpa using hc))
  have hFilForward (i : ℤ) : Submodule.map nat
      (Submodule.span K' {x : K' ⊗[K] (D_dR A) |
        ∃ d ∈ FDK.Fil i, x = (1 : K') ⊗ₜ[K] d}) ≤ FDK'.Fil i := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro x ⟨d, hd, rfl⟩
    change nat ((1 : K') ⊗ₜ[K] d) ∈ FDK'.Fil i
    rw [hFDK']
    change (nat ((1 : K') ⊗ₜ[K] d) : BdR ⊗[Qp] V) ∈ filAmb (V := V) FilB' i
    rw [hnat, one_smul]
    apply filAmb_mem_of_refinement FilB FilB' hFilBB' i
    have hd' := hd
    rw [hFDK i] at hd'
    exact hd'
  have hFilGal (i : ℤ) (τ : K' ≃ₐ[K] K') (x : FDK'.Fil i) :
      actGal τ (x : DKpr) ∈ FDK'.Fil i := by
    have hout : A.act (lift τ) ((x : DKpr) : BdR ⊗[Qp] V) ∈
        filAmb (V := V) FilB' i := by
      apply filAmb_mem_of_refinement FilB FilB' hFilBB' i
      apply act_mem_filAmb A FilB hFilB_G (lift τ) i
      apply filAmb_mem_of_coarsening FilB FilB' hFilBB' i
      exact (hFDK' i).le x.property
    exact (hFDK' i).symm.le hout
  have hFilReverse (i : ℤ) : FDK'.Fil i ≤ Submodule.map nat
      (Submodule.span K' {x : K' ⊗[K] (D_dR A) |
        ∃ d ∈ FDK.Fil i, x = (1 : K') ⊗ₜ[K] d}) := by
    let U := Submodule.map nat
      (Submodule.span K' {x : K' ⊗[K] (D_dR A) |
        ∃ d ∈ FDK.Fil i, x = (1 : K') ⊗ₜ[K] d})
    let actFil (τ : K' ≃ₐ[K] K') : FDK'.Fil i →+ FDK'.Fil i := {
      toFun x := ⟨actGal τ x, hFilGal i τ x⟩
      map_zero' := Subtype.ext (map_zero (actGal τ))
      map_add' x y := by
        apply Subtype.ext
        exact map_add (actGal τ) (x : DKpr) y
    }
    have hs (τ : K' ≃ₐ[K] K') (c : K') (x : FDK'.Fil i) :
        actFil τ (c • x) = (τ c) • actFil τ x := by
      apply Subtype.ext
      exact hactGal_smul τ c x
    have ho (x : FDK'.Fil i) : actFil 1 x = x := by
      apply Subtype.ext
      exact hactGal_one x
    have hm (τ σ : K' ≃ₐ[K] K') (x : FDK'.Fil i) :
        actFil (τ * σ) x = actFil τ (actFil σ x) := by
      apply Subtype.ext
      exact hactGal_mul τ σ x
    intro x hx
    let xx : FDK'.Fil i := ⟨x, hx⟩
    have hspan : xx ∈ Submodule.span K' {y : FDK'.Fil i | ∀ τ, actFil τ y = y} := by
      rw [finite_galois_fixed_span actFil hs ho hm]
      exact Submodule.mem_top
    have hclaim : ∀ y : FDK'.Fil i,
        y ∈ Submodule.span K' {z : FDK'.Fil i | ∀ τ, actFil τ z = z} →
        (y : DKpr) ∈ Submodule.map nat
          (Submodule.span K' {w : K' ⊗[K] (D_dR A) |
            ∃ d ∈ FDK.Fil i, w = (1 : K') ⊗ₜ[K] d}) := by
      intro y hspan
      induction hspan using Submodule.span_induction with
      | mem y hy =>
          have hyd : ((((y : FDK'.Fil i) : DKpr) : BdR ⊗[Qp] V)) ∈ D_dR A := by
            intro g
            let τ := A.restrictK' (K' := K') g
            have heq : A.act g ((((y : FDK'.Fil i) : DKpr) : BdR ⊗[Qp] V)) =
                A.act (lift τ) y := hsame y g (lift τ) (by simp [τ, hrestrict_lift])
            rw [heq]
            exact congrArg
              (fun z : FDK'.Fil i => (((z : FDK'.Fil i) : DKpr) : BdR ⊗[Qp] V)) (hy τ)
          let d : D_dR A := ⟨y, hyd⟩
          have hdfil : d ∈ FDK.Fil i := by
            apply (hFDK i).symm.le
            apply filAmb_mem_of_coarsening FilB FilB' hFilBB' i
            exact (hFDK' i).le y.property
          refine ⟨(1 : K') ⊗ₜ[K] d, Submodule.subset_span ⟨d, hdfil, rfl⟩, ?_⟩
          apply Subtype.ext
          simpa [d] using hnat 1 d
      | zero => exact Submodule.zero_mem _
      | add y z hy hz ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul c y hy ih => exact Submodule.smul_mem _ c ih
    exact hclaim xx hspan
  have hFilEq (i : ℤ) : Submodule.map nat
      (Submodule.span K' {x : K' ⊗[K] (D_dR A) |
        ∃ d ∈ FDK.Fil i, x = (1 : K') ⊗ₜ[K] d}) = FDK'.Fil i :=
    le_antisymm (hFilForward i) (hFilReverse i)
  refine ⟨⟨hinj, hsurj⟩, hFilEq, ?_⟩
  let γ := Module.finBasis K (D_dR A)
  let w : Fin (Module.finrank K (D_dR A)) → BdR ⊗[Qp] V :=
    fun j => (γ j : BdR ⊗[Qp] V)
  have hwK : LinearIndependent K w := by
    exact γ.linearIndependent.map' (D_dR A).subtype
      (LinearMap.ker_eq_bot.mpr (D_dR A).subtype_injective)
  have hwB : LinearIndependent BdR w :=
    independent_fixed_vectors w hwK (fun g b => A.actB g b) (fun g => map_one (A.actB g))
      (fun g => (A.act g).toAddMonoidHom)
      (fun g b x => A.act_smul_extension g b (A.actB g b) rfl x)
      hfixK_full (fun g j => (γ j).property g)
  have halphaInj : Function.Injective (alphaV A) := by
    let γB := γ.baseChange BdR
    have hγ (j : Fin (Module.finrank K (D_dR A))) : alphaV A (γB j) = w j := by
      rw [Module.Basis.baseChange_apply]
      simp [alphaV, w]
    have hLIα : LinearIndependent BdR (fun j => alphaV A (γB j)) := by
      simpa only [hγ] using hwB
    intro x y hxy
    have hz : alphaV A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hr : Finsupp.linearCombination BdR (fun j => alphaV A (γB j))
        (γB.repr (x-y)) = 0 := by
      change (Finsupp.linearCombination BdR (alphaV A ∘ γB)) (γB.repr (x-y)) = 0
      rw [Finsupp.linearCombination_linear_comp]
      simpa only [LinearMap.comp_apply, γB.linearCombination_repr] using hz
    have hc : γB.repr (x-y) = 0 := hLIα.finsuppLinearCombination_injective (by
      rw [map_zero]
      exact hr)
    exact sub_eq_zero.mp (γB.repr.injective (by simpa using hc))
  let δ := Module.finBasis K' DKpr
  let z : Fin (Module.finrank K' DKpr) → BdR ⊗[Qp] V :=
    fun j => (δ j : BdR ⊗[Qp] V)
  have hzK' : LinearIndependent K' z := by
    exact δ.linearIndependent.map' DKpr.subtype
      (LinearMap.ker_eq_bot.mpr DKpr.subtype_injective)
  have hzB : LinearIndependent BdR z :=
    independent_fixed_vectors z hzK' (fun (h : H) b => A.actB (h : G) b)
      (fun (h : H) => map_one (A.actB (h : G)))
      (fun (h : H) => (A.act (h : G)).toAddMonoidHom)
      (fun (h : H) b x => A.act_smul_extension (K' := BdR) (h : G)
        b (A.actB (h : G) b) rfl x)
      (fun b hb => hfixK'_full b (fun h hh => hb ⟨h, hh⟩))
      (fun (h : H) j => hactH h (δ j) h.property)
  have hbetaInj : Function.Injective (DKpr.subtype.liftBaseChange BdR :
      (BdR ⊗[K'] DKpr) →ₗ[BdR] (BdR ⊗[Qp] V)) := by
    let δB := δ.baseChange BdR
    have hδ (j : Fin (Module.finrank K' DKpr)) :
        DKpr.subtype.liftBaseChange BdR (δB j) = z j := by
      rw [Module.Basis.baseChange_apply]
      simp [z]
    have hLIδ : LinearIndependent BdR
        (fun j => DKpr.subtype.liftBaseChange BdR (δB j)) := by
      simpa only [hδ] using hzB
    intro x y hxy
    have hz0 : DKpr.subtype.liftBaseChange BdR (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hr : Finsupp.linearCombination BdR
        (fun j => DKpr.subtype.liftBaseChange BdR (δB j)) (δB.repr (x-y)) = 0 := by
      change (Finsupp.linearCombination BdR (DKpr.subtype.liftBaseChange BdR ∘ δB))
        (δB.repr (x-y)) = 0
      rw [Finsupp.linearCombination_linear_comp]
      simpa only [LinearMap.comp_apply, δB.linearCombination_repr] using hz0
    have hc : δB.repr (x-y) = 0 := hLIδ.finsuppLinearCombination_injective (by
      rw [map_zero]
      exact hr)
    exact sub_eq_zero.mp (δB.repr.injective (by simpa using hc))
  have hdim : Module.finrank BdR (BdR ⊗[K] (D_dR A)) =
      Module.finrank BdR (BdR ⊗[K'] DKpr) := by
    rw [Module.finrank_baseChange, Module.finrank_baseChange]
    have e := LinearEquiv.ofBijective nat ⟨hinj, hsurj⟩
    simpa only [Module.finrank_baseChange] using e.finrank_eq
  constructor
  · intro hα
    refine ⟨hbetaInj, ?_⟩
    have hdα := (LinearEquiv.ofBijective (alphaV A) hα).finrank_eq
    have hdβ : Module.finrank BdR (BdR ⊗[K'] DKpr) =
        Module.finrank BdR (BdR ⊗[Qp] V) := hdim.symm.trans hdα
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdβ
      (f := (DKpr.subtype.liftBaseChange BdR :
        (BdR ⊗[K'] DKpr) →ₗ[BdR] (BdR ⊗[Qp] V)))).mp hbetaInj
  · intro hβ
    refine ⟨halphaInj, ?_⟩
    have hdβ := (LinearEquiv.ofBijective
      (DKpr.subtype.liftBaseChange BdR :
        (BdR ⊗[K'] DKpr) →ₗ[BdR] (BdR ⊗[Qp] V)) hβ).finrank_eq
    have hdα : Module.finrank BdR (BdR ⊗[K] (D_dR A)) =
        Module.finrank BdR (BdR ⊗[Qp] V) := hdim.trans hdβ
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdα
      (f := alphaV A)).mp halphaInj

end BrinonConrad_6_3_8

end Filtration

end PAdicHodge.Section06

end BrinonConrad_Prop_6_3_8

#print axioms BrinonConrad_Prop_6_3_8.PAdicHodge.Section06.prop_6_3_8




