/- @problem
id:          NT-0118
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.2.4.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Thm_2_4_6.lean
status:      in-review
targets:     thm_2_4_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/127
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.KrullAutContinuity
import Common.PAdicHodge.UnramifiedCompletion
import Common.PAdicHodge.CyclotomicCharacterAction
import Mathlib

/-! # NT-0118 final standalone solution: Brinon–Conrad, Theorem 2.4.6

This file is the standalone deliverable of task NT-0118. It imports only Mathlib and
the authority's `Common` modules (the import of the statement file
`Bench/hard_unproved/BrinonConrad_Thm_2_4_6.lean`, plus the Common modules
`KrullAutContinuity` and `CyclotomicCharacterAction` used by the development).

Contents:
* the `BrinonConrad_Thm_2_4_6.PAdicHodge.Section02` foundation (verbatim replica of the
  Bench preamble: `zpEmbed`, `PadicField.CK`, `PadicField.GK`, the isometry and the
  `MulSemiringAction (GK p K) (CK p)` instance — all proved, no `sorry`);
* `NT0118Development`: the general descent/comparison engine (finite Galois descent,
  eigenspace injectivity, `actual_finite_comparisons`,
  `actual_unramified_comparisons_of_surjective`);
* `NT0118Valuation` (Stages A/B1/B2/B3): the valuation bridge — `kΩ` algebraically
  closed, the value group of `K^un` equals that of `K`, the residue map `θ` on the
  integers of `C_p`, `G_K`-equivariance, the quotient `ΓK = G_K / I_K`;
* the lattice machine (`NT0118Valuation` continued): the `Γ`-stable lattice `Λ`,
  additive Hilbert 90 modulo `π` (via `NT0118Descent`), successive approximation
  (`exists_coboundary_lattice` : `H¹_cont(Γ, Λ) = 0`), fixed lifts, and the spanning
  theorem `exists_finite_set_fixed_span`;
* `NT0118Assembly`: continuity of the cyclotomic character from the `hχ_cyclo`
  pinning hypothesis, surjectivity of `φun`, and the final assembly;
* `BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.thm_2_4_6`: the full four-part
  statement of Brinon–Conrad, Theorem 2.4.6.

All proofs are complete: no `sorry`/`admit`; the final theorem depends only on
`[propext, Classical.choice, Quot.sound]` (see the `#print axioms` at the end).
-/

namespace BrinonConrad_Thm_2_4_6


namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-- The canonical ring embedding `ℤ_p →+* C_K` (through `ℚ_p`), used to interpret values
of the `p`-adic cyclotomic character (and its integer powers) as scalars of `C_K`. -/
noncomputable def zpEmbed (p : ℕ) [Fact p.Prime] (CK : Type*) [Field CK] [Algebra ℚ_[p] CK] :
    ℤ_[p] →+* CK :=
  (algebraMap ℚ_[p] CK).comp PadicInt.Coe.ringHom

section BrinonConrad_2_2_7

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

open scoped NNReal

/-! ## Foundation: `C_K` and its Galois action `MulSemiringAction G_K C_K`.
(Generalizes `Mathlib/NumberTheory/Padics/Complex.lean`; sorry-free, axiom-clean.) -/

namespace PadicField

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

/-- `PadicAlgCl p` is algebraic over the intermediate field `K`. -/
instance isAlgebraic_algClosure_over_K : Algebra.IsAlgebraic K (PadicAlgCl p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)

/-- `C_K = \widehat{\overline K}`, the `p`-adic complex field of `K` (defeq `ℂ_[p]`).
The `K`-algebra structure, scalar towers, norm, completeness, and algebraic closedness
all come from Mathlib's `ℂ_[p]` (`Mathlib/NumberTheory/Padics/Complex.lean`). -/
abbrev CK := ℂ_[p]

omit [FiniteDimensional ℚ_[p] K] in
/-- `G_K = Gal(\overline K / K)`, the absolute Galois group of `K`. -/
abbrev GK := PadicAlgCl p ≃ₐ[K] PadicAlgCl p

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
/-- Each `σ : G_K` is an isometry of `\overline K` (it preserves the spectral norm). -/
theorem isometry_smul (σ : GK p K) : Isometry (fun x : PadicAlgCl p => σ • x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm, AlgEquiv.smul_def]
  rw [← map_sub, ← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) (x - y)).symm

variable (p K)

instance uniformContinuousConstSMulGK : UniformContinuousConstSMul (GK p K) (PadicAlgCl p) :=
  ⟨fun σ => (isometry_smul σ).uniformContinuous⟩

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
theorem smul_coe (σ : GK p K) (x : PadicAlgCl p) :
    σ • (x : CK p) = ((σ • x : PadicAlgCl p) : CK p) :=
  (UniformSpace.Completion.coe_smul σ x).symm

variable (p K)

/-- The Galois action of `G_K` on `C_K`, extending the action on `\overline K`. -/
instance mulSemiringActionGK : MulSemiringAction (GK p K) (CK p) :=
  { (inferInstance : DistribMulAction (GK p K) (CK p)) with
    smul_one := fun σ => by
      rw [show (1 : CK p) = ((1 : PadicAlgCl p) : CK p) from rfl,
        smul_coe σ (1 : PadicAlgCl p), smul_one σ]
    smul_mul := fun σ a b => by
      refine UniformSpace.Completion.induction_on₂ a b (isClosed_eq ?_ ?_) ?_
      · exact (continuous_const_smul σ).comp (continuous_fst.mul continuous_snd)
      · exact (continuous_fst.const_smul σ).mul (continuous_snd.const_smul σ)
      · intro x y
        rw [← UniformSpace.Completion.coe_mul, smul_coe σ (x * y),
          smul_coe σ x, smul_coe σ y, smul_mul' σ x y,
          UniformSpace.Completion.coe_mul] }

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
variable (p K)
end PadicField
end
end BrinonConrad_2_2_7

end PAdicHodge.Section02

end BrinonConrad_Thm_2_4_6

/-! #### Inlined from the NT-0118 development file `NT0118Descent.lean` -/


/-!
NT-0118 scratch: Galois descent for vector spaces with semilinear action, and
additive Hilbert 90.

* `independent_fixed_vectors` and `finite_galois_fixed_span` are adapted (with
  attribution) from the verified NT-0134 standalone solution
  `solutions/BrinonConrad_Prop_6_3_8.lean` (lines 198–314), which itself adapted
  `.workspace/tmp/nt0133/NT0133GradedIndependenceIntegration.lean`.
* descent for possibly-infinite Galois extensions with open stabilizers
  (Brinon–Conrad (2.4.3) generalized, used in Thm. 2.4.6).
* additive Hilbert 90, finite and continuous-discrete versions.

Everything here is proof-only NT0118 material; final destination is inlining into
`solutions/BrinonConrad_Thm_2_4_6.lean`.
-/

namespace NT0118Descent

open scoped TensorProduct

section Core

variable {K L M : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
  (act : (L ≃ₐ[K] L) → M →+ M)
  (hsemi : ∀ (τ : L ≃ₐ[K] L) (c : L) (x : M), act τ (c • x) = (τ c) • act τ x)

/-- The fixed submodule of a semilinear Galois action, over the base field. -/
def fixedSubmodule : Submodule K M where
  carrier := {x | ∀ τ, act τ x = x}
  zero_mem' := fun τ => map_zero (act τ)
  add_mem' := fun {x y} hx hy τ => by rw [map_add, hx τ, hy τ]
  smul_mem' := fun k x hx τ => by
    rw [← IsScalarTower.algebraMap_smul L k x, hsemi, AlgEquiv.commutes, hx τ,
      IsScalarTower.algebraMap_smul]

theorem mem_fixedSubmodule {x : M} :
    x ∈ fixedSubmodule act hsemi ↔ ∀ τ, act τ x = x :=
  Iff.rfl

/-- The canonical descent map `L ⊗[K] M^G → M`, `a ⊗ x ↦ a • x`. -/
noncomputable def descentMap : L ⊗[K] ↥(fixedSubmodule act hsemi) →ₗ[L] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun n => a • (n : M)
          map_add' := fun x y => by simp [smul_add]
          map_smul' := fun k x => by
            simp only [RingHom.id_apply]
            show a • (k • (x : M)) = k • (a • (x : M))
            rw [← IsScalarTower.algebraMap_smul L k (x : M),
              ← IsScalarTower.algebraMap_smul L k (a • (x : M)),
              ← mul_smul, mul_comm a, mul_smul] }
      map_add' := fun a b => by ext n; simp [add_smul]
      map_smul' := fun c a => by ext n; simp [mul_smul] }

@[simp]
theorem descentMap_tmul (a : L) (x : ↥(fixedSubmodule act hsemi)) :
    descentMap act hsemi (a ⊗ₜ[K] x) = a • (x : M) :=
  rfl

/-- A linear map out of a based module whose basis images are linearly independent
is injective. -/
theorem injective_of_basis_image_linearIndependent {ι R M₁ M₂ : Type*}
    [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (B : Module.Basis ι R M₁) (f : M₁ →ₗ[R] M₂)
    (h : LinearIndependent R (fun i => f (B i))) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have e1 : Finsupp.linearCombination R (fun i => f (B i)) (B.repr x) =
      f (Finsupp.linearCombination R B (B.repr x)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul f _ _).symm
  rw [Module.Basis.linearCombination_repr] at e1
  have h0 : Finsupp.linearCombination R (fun i => f (B i)) (B.repr x) = 0 := by
    rw [e1, hx]
  have hx0 : B.repr x = 0 := (linearIndependent_iff.mp h) _ h0
  exact B.repr.map_eq_zero_iff.mp hx0

include hsemi in
/-- Dedekind independence for fixed vectors, adapted from NT-0134's
`independent_fixed_vectors` (minimal-relation argument; the `Fintype`/`DecidableEq`
constraints were dropped since the proof is finset-based). -/
theorem independent_fixed_vectors {ι : Type*} (v : ι → M)
    (hv : LinearIndependent K v)
    (hfixedL : ∀ c : L, (∀ τ : L ≃ₐ[K] L, τ c = c) → ∃ k : K, algebraMap K L k = c)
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
    have hrelTrans (τ : L ≃ₐ[K] L) :
        (∑ k ∈ s, (τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : L ≃ₐ[K] L) : ∀ k ∈ s.erase i, τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (τ (d i) - d i) • v i = 0 := by
        rw [hdi, map_one, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : L ≃ₐ[K] L, τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using (map_one τ : τ 1 = 1)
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

/-- The descent map `L ⊗[K] M^G → M` is injective whenever the scalars fixed by the
action are exactly the base field. -/
theorem descentMap_injective
    (hfixedL : ∀ c : L, (∀ τ : L ≃ₐ[K] L, τ c = c) → ∃ k : K, algebraMap K L k = c) :
    Function.Injective (descentMap act hsemi) := by
  classical
  let b := Module.Free.chooseBasis K ↥(fixedSubmodule act hsemi)
  apply injective_of_basis_image_linearIndependent (b.baseChange L)
  have himg : (fun i => descentMap act hsemi ((b.baseChange L) i)) =
      fun i => ((b i) : M) := by
    funext i
    simp [Module.Basis.baseChange_apply]
  rw [himg]
  refine independent_fixed_vectors act hsemi _ ?_ hfixedL ?_
  · exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  · intro τ i
    exact (b i).2 τ

/-- The descent map is surjective when the fixed vectors span. -/
theorem descentMap_surjective_of_span
    (hspan : Submodule.span L {x : M | ∀ τ, act τ x = x} = ⊤) :
    Function.Surjective (descentMap act hsemi) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro m _
  have hm : m ∈ Submodule.span L {x : M | ∀ τ, act τ x = x} := hspan ▸ Submodule.mem_top
  have hsub : Submodule.span L {x : M | ∀ τ, act τ x = x} ≤
      LinearMap.range (descentMap act hsemi) := by
    apply Submodule.span_le.mpr
    rintro x hx
    exact ⟨1 ⊗ₜ[K] ⟨x, hx⟩, by simp⟩
  exact hsub hm

include hsemi in
/-- Finite Galois descent: fixed vectors span (adapted from NT-0134's
`finite_galois_fixed_span`, Dedekind independence + averaging argument). -/
theorem finite_galois_fixed_span [IsGalois K L] [Module.Finite K L]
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
      (fun τ : L ≃ₐ[K] L => (τ.toAlgHom : L →ₗ[K] L)) :=
    (linearIndependent_toLinearMap K L L).comp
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

/-- Finite Galois descent, packaged: `L ⊗[K] M^G ≅ M`. -/
theorem finite_galois_descent_bijective [IsGalois K L] [Module.Finite K L]
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    Function.Bijective (descentMap act hsemi) := by
  have hfixedL : ∀ c : L, (∀ τ : L ≃ₐ[K] L, τ c = c) →
      ∃ k : K, algebraMap K L k = c := fun c hc =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr hc
  exact ⟨descentMap_injective act hsemi hfixedL,
    descentMap_surjective_of_span act hsemi
      (finite_galois_fixed_span act hsemi hone hmul)⟩

end Core


section InfiniteDescent

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
  (act : (L ≃ₐ[K] L) → M →+ M)
  (hsemi : ∀ (τ : L ≃ₐ[K] L) (c : L) (x : M), act τ (c • x) = (τ c) • act τ x)
  (hone : ∀ x, act 1 x = x)
  (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x))

/-- Stabilizer of a vector under the semilinear action, as a subgroup. -/
def stab (x : M) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | act σ x = x}
  one_mem' := hone x
  mul_mem' {σ τ} hσ hτ := by
    show act (σ * τ) x = x
    rw [hmul, hτ, hσ]
  inv_mem' {σ} hσ := by
    show act σ⁻¹ x = x
    have h := hmul σ⁻¹ σ x
    rw [inv_mul_cancel, hone, hσ] at h
    exact h.symm

include hsemi hone hmul in
/-- Infinite discrete Galois descent (Brinon–Conrad (2.4.3) generalized): for a
possibly-infinite Galois extension `L/K`, a finite-dimensional `L`-module with a
semilinear `Gal(L/K)`-action whose stabilizers are open is spanned by its fixed
vectors. -/
theorem infinite_discrete_descent_span [Module.Finite L M]
    (hstab : ∀ x : M, IsOpen (stab act hone hmul x : Set (L ≃ₐ[K] L))) :
    Submodule.span L {x : M | ∀ τ, act τ x = x} = ⊤ := by
  classical
  let b := Module.finBasis L M
  set U : Subgroup (L ≃ₐ[K] L) := ⨅ i, stab act hone hmul (b i) with hU
  have hUopen : IsOpen (U : Set (L ≃ₐ[K] L)) := by
    rw [hU, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => hstab (b i)
  obtain ⟨N, hNU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      (G := L ≃ₐ[K] L) ⟨Subgroup.isClosed_of_isOpen _ hUopen, hUopen⟩ (U.one_mem)
  set Ns : Subgroup (L ≃ₐ[K] L) := N.toSubgroup with hNs
  have hNopen : IsOpen (Ns : Set (L ≃ₐ[K] L)) := N.isOpen
  have hNnormal : Ns.Normal := N.isNormal'
  have hNclosed : IsClosed (Ns : Set (L ≃ₐ[K] L)) := Subgroup.isClosed_of_isOpen _ hNopen
  have hNU' : Ns ≤ U := fun g hg => hNU hg
  let Nc : ClosedSubgroup (L ≃ₐ[K] L) := ⟨Ns, hNclosed⟩
  have hfix : (IntermediateField.fixedField Ns).fixingSubgroup = Ns :=
    InfiniteGalois.fixingSubgroup_fixedField Nc
  set k' := IntermediateField.fixedField Ns with hk'
  haveI : IsGalois K k' := by
    rw [← InfiniteGalois.normal_iff_isGalois k', hfix]
    exact hNnormal
  haveI : FiniteDimensional K k' := by
    rw [← InfiniteGalois.isOpen_iff_finite k', hfix]
    exact hNopen
  -- the N-fixed submodule, over k'
  let fixN : Submodule k' M := {
    carrier := {x | ∀ σ ∈ Ns, act σ x = x}
    zero_mem' := fun σ _ => map_zero (act σ)
    add_mem' := fun {x y} hx hy σ hσ => by rw [map_add, hx σ hσ, hy σ hσ]
    smul_mem' := fun c x hx σ hσ => by
      rw [show c • x = ((c : L)) • x from rfl, hsemi, hx σ hσ,
        (IntermediateField.mem_fixedField_iff Ns (c : L)).mp c.2 σ hσ] }
  -- the tower instance `IsScalarTower K k' M` is not automatic; provide it manually
  -- (then `Submodule.module'` and `Submodule.isScalarTower` equip `fixN`)
  haveI : IsScalarTower K k' M := ⟨fun k c x => by
    show ((k • c : k') : L) • x = k • ((c : L) • x)
    rw [IntermediateField.coe_smul]
    exact smul_assoc k (c : L) x⟩
  -- lifts of automorphisms of k' to L
  let lift : (k' ≃ₐ[K] k') → (L ≃ₐ[K] L) := fun ρ =>
    Classical.choose (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := k') (E := L) ρ)
  have hlift : ∀ ρ : (k' ≃ₐ[K] k'), AlgEquiv.restrictNormalHom k' (lift ρ) = ρ :=
    fun ρ => Classical.choose_spec
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := k') (E := L) ρ)
  have hindep : ∀ σ τ : (L ≃ₐ[K] L),
      AlgEquiv.restrictNormalHom k' σ = AlgEquiv.restrictNormalHom k' τ →
      ∀ x : M, (∀ ν ∈ Ns, act ν x = x) → act σ x = act τ x := by
    intro σ τ hστ x hx
    have hmem : τ⁻¹ * σ ∈ Ns := by
      have h1 : τ⁻¹ * σ ∈ (AlgEquiv.restrictNormalHom k').ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hστ, inv_mul_cancel]
      rwa [IntermediateField.restrictNormalHom_ker, hfix] at h1
    calc act σ x = act (τ * (τ⁻¹ * σ)) x := by rw [mul_inv_cancel_left]
      _ = act τ (act (τ⁻¹ * σ) x) := hmul τ (τ⁻¹ * σ) x
      _ = act τ x := by rw [hx _ hmem]
  have hconj : ∀ σ : (L ≃ₐ[K] L), ∀ x : M, (∀ ν ∈ Ns, act ν x = x) →
      ∀ ν ∈ Ns, act ν (act σ x) = act σ x := by
    intro σ x hx ν hν
    have hmem : σ⁻¹ * ν * σ ∈ Ns := by
      have hc := hNnormal.conj_mem ν hν σ⁻¹
      simpa using hc
    calc act ν (act σ x) = act (ν * σ) x := (hmul ν σ x).symm
      _ = act (σ * (σ⁻¹ * ν * σ)) x := by congr 1; group
      _ = act σ (act (σ⁻¹ * ν * σ) x) := hmul σ _ x
      _ = act σ x := by rw [hx _ hmem]
  -- the descended action of Gal(k'/K) on fixN
  let actQ : (k' ≃ₐ[K] k') → (fixN →+ fixN) := fun ρ =>
    { toFun := fun x => ⟨act (lift ρ) x.1, hconj _ _ x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hsemiQ : ∀ (ρ : k' ≃ₐ[K] k') (c : k') (x : fixN),
      actQ ρ (c • x) = (ρ c) • actQ ρ x := by
    intro ρ c x
    apply Subtype.ext
    show act (lift ρ) ((c : L) • x.1) = (((ρ c : k') : L)) • act (lift ρ) x.1
    rw [hsemi]
    congr 1
    have h1 : AlgEquiv.restrictNormalHom k' (lift ρ) c = ρ c :=
      congrArg (fun e : k' ≃ₐ[K] k' => e c) (hlift ρ)
    have h2 := AlgEquiv.restrictNormalHom_apply k' (lift ρ) c
    rw [h1] at h2
    exact h2.symm
  have honeQ : ∀ x : fixN, actQ (1 : k' ≃ₐ[K] k') x = x := by
    intro x
    apply Subtype.ext
    show act (lift (1 : k' ≃ₐ[K] k')) x.1 = x.1
    have h : AlgEquiv.restrictNormalHom k' (lift (1 : k' ≃ₐ[K] k')) =
        AlgEquiv.restrictNormalHom k' (1 : L ≃ₐ[K] L) := by
      rw [hlift, map_one]
    rw [hindep _ _ h x.1 x.2, hone]
  have hmulQ : ∀ ρ₁ ρ₂ : (k' ≃ₐ[K] k'), ∀ x : fixN,
      actQ (ρ₁ * ρ₂) x = actQ ρ₁ (actQ ρ₂ x) := by
    intro ρ₁ ρ₂ x
    apply Subtype.ext
    show act (lift (ρ₁ * ρ₂)) x.1 = act (lift ρ₁) (act (lift ρ₂) x.1)
    have h : AlgEquiv.restrictNormalHom k' (lift (ρ₁ * ρ₂)) =
        AlgEquiv.restrictNormalHom k' (lift ρ₁ * lift ρ₂) := by
      rw [hlift, map_mul, hlift, hlift]
    rw [hindep _ _ h x.1 x.2, hmul]
  -- finite Galois descent (M1) for the quotient action
  have hspanQ : Submodule.span k' {x : fixN | ∀ ρ, actQ ρ x = x} = ⊤ :=
    finite_galois_fixed_span actQ hsemiQ honeQ hmulQ
  have hfixed_iff : ∀ x : fixN, (∀ ρ : k' ≃ₐ[K] k', actQ ρ x = x) ↔
      (∀ σ : L ≃ₐ[K] L, act σ x.1 = x.1) := by
    intro x
    constructor
    · intro h σ
      have h3 : act (lift (AlgEquiv.restrictNormalHom k' σ)) x.1 = x.1 :=
        congrArg Subtype.val (h (AlgEquiv.restrictNormalHom k' σ))
      have h4 : act (lift (AlgEquiv.restrictNormalHom k' σ)) x.1 = act σ x.1 :=
        hindep _ _ (hlift _) x.1 x.2
      rw [h3] at h4
      exact h4.symm
    · intro h ρ
      apply Subtype.ext
      show act (lift ρ) x.1 = x.1
      exact h (lift ρ)
  -- final assembly
  apply eq_top_iff.mpr
  intro m _
  have hb_fix : ∀ i, b i ∈ fixN := by
    intro i σ hσ
    have hσU : σ ∈ U := hNU' hσ
    rw [hU, Subgroup.mem_iInf] at hσU
    exact hσU i
  have htop : Submodule.span L (fixN : Set M) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hy : y ∈ Submodule.span L (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    exact Submodule.span_mono (Set.range_subset_iff.mpr hb_fix) hy
  have hmem : ∀ x : fixN, (x : M) ∈ Submodule.span L {y : M | ∀ σ, act σ y = y} := by
    intro x
    have hx : x ∈ (⊤ : Submodule k' fixN) := Submodule.mem_top
    rw [← hspanQ] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span ((hfixed_iff y).mp hy)
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      exact Submodule.smul_mem _ (c : L) hy
  have hle : Submodule.span L (fixN : Set M) ≤
      Submodule.span L {y : M | ∀ σ, act σ y = y} :=
    Submodule.span_le.mpr fun x hx => hmem ⟨x, hx⟩
  exact hle (htop ▸ Submodule.mem_top)

include hsemi hone hmul in
/-- Infinite discrete descent, packaged: `L ⊗[K] M^G ≅ M`. -/
theorem infinite_discrete_descent_bijective [Module.Finite L M]
    (hstab : ∀ x : M, IsOpen (stab act hone hmul x : Set (L ≃ₐ[K] L))) :
    Function.Bijective (descentMap act hsemi) :=
  ⟨descentMap_injective act hsemi (fun c hc =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr hc),
    descentMap_surjective_of_span act hsemi
      (infinite_discrete_descent_span act hsemi hone hmul hstab)⟩

include hsemi in
/-- A module for which the descent map is bijective has a basis of fixed vectors. -/
noncomputable def fixedBasisOfDescentBijective
    (h : Function.Bijective (descentMap act hsemi)) :
    Module.Basis (Module.Free.ChooseBasisIndex K ↥(fixedSubmodule act hsemi)) L M :=
  ((Module.Free.chooseBasis K ↥(fixedSubmodule act hsemi)).baseChange L).map
    (LinearEquiv.ofBijective (descentMap act hsemi) h)

include hsemi in
/-- The basis vectors of `fixedBasisOfDescentBijective` are fixed by the action. -/
theorem fixedBasisOfDescentBijective_isFixed
    (h : Function.Bijective (descentMap act hsemi)) (σ : L ≃ₐ[K] L)
    (i : Module.Free.ChooseBasisIndex K ↥(fixedSubmodule act hsemi)) :
    act σ (fixedBasisOfDescentBijective act hsemi h i) =
      fixedBasisOfDescentBijective act hsemi h i := by
  unfold fixedBasisOfDescentBijective
  rw [Module.Basis.map_apply]
  show act σ (descentMap act hsemi _) = descentMap act hsemi _
  rw [Module.Basis.baseChange_apply, descentMap_tmul, one_smul]
  exact (Module.Free.chooseBasis K ↥(fixedSubmodule act hsemi) i).2 σ

end InfiniteDescent

section Hilbert90

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Additive Hilbert 90 for a finite Galois extension. -/
theorem additive_hilbert90_finite [IsGalois K L] [FiniteDimensional K L]
    (f : (L ≃ₐ[K] L) → L)
    (hcoc : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = f σ + σ (f τ)) :
    ∃ b : L, ∀ σ, f σ = σ b - b := by
  classical
  obtain ⟨θ, hθ⟩ := Algebra.trace_surjective (K := K) (L := L) 1
  have hsum : (∑ τ : L ≃ₐ[K] L, τ θ) = 1 := by
    rw [← trace_eq_sum_automorphisms, hθ, map_one]
  refine ⟨-(∑ τ : L ≃ₐ[K] L, f τ * τ θ), fun σ => ?_⟩
  have hσsum : σ (-(∑ τ : L ≃ₐ[K] L, f τ * τ θ)) =
      -(∑ τ : L ≃ₐ[K] L, (f (σ * τ) - f σ) * ((σ * τ) θ)) := by
    rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, eq_sub_of_add_eq' (hcoc σ τ).symm, ← AlgEquiv.mul_apply]
  have hre : (∑ τ : L ≃ₐ[K] L, (f (σ * τ) - f σ) * ((σ * τ) θ)) =
      ∑ τ : L ≃ₐ[K] L, (f τ - f σ) * (τ θ) :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl
  have hsplit : (∑ τ : L ≃ₐ[K] L, (f τ - f σ) * (τ θ)) =
      (∑ τ : L ≃ₐ[K] L, f τ * τ θ) - f σ := by
    have hsub : (∑ τ : L ≃ₐ[K] L, (f τ - f σ) * (τ θ)) =
        (∑ τ : L ≃ₐ[K] L, f τ * τ θ) - (∑ τ : L ≃ₐ[K] L, f σ * τ θ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [sub_mul]
    rw [hsub, ← Finset.mul_sum, hsum, mul_one]
  rw [hσsum, hre, hsplit]
  ring

/-- Additive Hilbert 90 for a possibly-infinite Galois extension, for a cocycle that
factors through an open normal subgroup whose elements fix all cocycle values. -/
theorem additive_hilbert90_of_factors [IsGalois K L]
    (f : (L ≃ₐ[K] L) → L)
    (hcoc : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = f σ + σ (f τ))
    (N : Subgroup (L ≃ₐ[K] L)) (hNnormal : N.Normal)
    (hNopen : IsOpen (N : Set (L ≃ₐ[K] L)))
    (hcoset : ∀ σ ∈ N, ∀ τ, f (σ * τ) = f τ)
    (hfix : ∀ σ ∈ N, ∀ τ, σ (f τ) = f τ) :
    ∃ b : L, ∀ σ, f σ = σ b - b := by
  classical
  have hf1 : f 1 = 0 := by
    have h := hcoc 1 1
    rw [mul_one, AlgEquiv.one_apply] at h
    exact add_left_cancel (a := f 1) (by rw [add_zero]; exact h.symm)
  have hfN : ∀ σ ∈ N, f σ = 0 := by
    intro σ hσ
    have h := hcoset σ hσ 1
    rwa [mul_one, hf1] at h
  have hNclosed : IsClosed (N : Set (L ≃ₐ[K] L)) := Subgroup.isClosed_of_isOpen _ hNopen
  let Nc : ClosedSubgroup (L ≃ₐ[K] L) := ⟨N, hNclosed⟩
  have hfixN : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField Nc
  set k' := IntermediateField.fixedField N with hk'
  haveI : IsGalois K k' := by
    rw [← InfiniteGalois.normal_iff_isGalois k', hfixN]
    exact hNnormal
  haveI : FiniteDimensional K k' := by
    rw [← InfiniteGalois.isOpen_iff_finite k', hfixN]
    exact hNopen
  have hfk' : ∀ τ, f τ ∈ k' := fun τ =>
    (IntermediateField.mem_fixedField_iff N (f τ)).mpr fun σ hσ => hfix σ hσ τ
  let lift : (k' ≃ₐ[K] k') → (L ≃ₐ[K] L) := fun ρ =>
    Classical.choose (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := k') (E := L) ρ)
  have hlift : ∀ ρ : (k' ≃ₐ[K] k'), AlgEquiv.restrictNormalHom k' (lift ρ) = ρ :=
    fun ρ => Classical.choose_spec
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := k') (E := L) ρ)
  have hindep : ∀ σ τ : (L ≃ₐ[K] L),
      AlgEquiv.restrictNormalHom k' σ = AlgEquiv.restrictNormalHom k' τ →
      f σ = f τ := by
    intro σ τ hστ
    have hmem : τ⁻¹ * σ ∈ N := by
      have h1 : τ⁻¹ * σ ∈ (AlgEquiv.restrictNormalHom k').ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hστ, inv_mul_cancel]
      rwa [IntermediateField.restrictNormalHom_ker, hfixN] at h1
    calc f σ = f (τ * (τ⁻¹ * σ)) := by rw [mul_inv_cancel_left]
      _ = f τ + τ (f (τ⁻¹ * σ)) := hcoc τ _
      _ = f τ := by rw [hfN _ hmem, map_zero, add_zero]
  let f' : (k' ≃ₐ[K] k') → k' := fun ρ => ⟨f (lift ρ), hfk' _⟩
  have hf' : ∀ σ : (L ≃ₐ[K] L),
      f' (AlgEquiv.restrictNormalHom k' σ) = ⟨f σ, hfk' σ⟩ :=
    fun σ => Subtype.ext (hindep _ _ (hlift _))
  have hcoc' : ∀ ρ₁ ρ₂ : k' ≃ₐ[K] k', f' (ρ₁ * ρ₂) = f' ρ₁ + ρ₁ (f' ρ₂) := by
    intro ρ₁ ρ₂
    apply Subtype.ext
    have h3 : f (lift (ρ₁ * ρ₂)) = f (lift ρ₁ * lift ρ₂) := by
      apply hindep
      rw [hlift, map_mul, hlift, hlift]
    have hval : ((f' ρ₁ + ρ₁ (f' ρ₂) : k') : L) =
        f (lift ρ₁) + (lift ρ₁) (f (lift ρ₂)) := by
      have hr : ((ρ₁ (f' ρ₂) : k') : L) = (lift ρ₁) (f (lift ρ₂)) := by
        have h1 : AlgEquiv.restrictNormalHom k' (lift ρ₁) (f' ρ₂) = ρ₁ (f' ρ₂) :=
          congrArg (fun e : k' ≃ₐ[K] k' => e (f' ρ₂)) (hlift ρ₁)
        have h2 := AlgEquiv.restrictNormalHom_apply k' (lift ρ₁) (f' ρ₂)
        rw [h1] at h2
        exact h2
      show ((f' ρ₁ : k') : L) + ((ρ₁ (f' ρ₂) : k') : L) = _
      rw [hr]
    rw [hval]
    show f (lift (ρ₁ * ρ₂)) = f (lift ρ₁) + (lift ρ₁) (f (lift ρ₂))
    rw [h3, hcoc]
  obtain ⟨β, hβ⟩ := additive_hilbert90_finite f' hcoc'
  refine ⟨(β : L), fun σ => ?_⟩
  have h := hβ (AlgEquiv.restrictNormalHom k' σ)
  have hr : (((AlgEquiv.restrictNormalHom k' σ) β : k') : L) = σ (β : L) :=
    AlgEquiv.restrictNormalHom_apply k' σ β
  calc f σ = ((f' (AlgEquiv.restrictNormalHom k' σ) : k') : L) := by rw [hf']
    _ = (((AlgEquiv.restrictNormalHom k' σ) β - β : k') : L) := by rw [h]
    _ = σ (β : L) - (β : L) := by
        rw [show (((AlgEquiv.restrictNormalHom k' σ) β - β : k') : L) =
          (((AlgEquiv.restrictNormalHom k' σ) β : k') : L) - (β : L) from rfl, hr]

end Hilbert90

section DiscreteFactor

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A map from a compact space with open point-preimages has finite range. -/
theorem finite_range_of_isOpen_preimage (f : G → M) (hf : ∀ m : M, IsOpen (f ⁻¹' {m})) :
    ∃ t : Finset M, ∀ σ, f σ ∈ t := by
  have hcover : (Set.univ : Set G) ⊆ ⋃ m : M, f ⁻¹' {m} := fun x _ =>
    Set.mem_iUnion.2 ⟨f x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun m : M => f ⁻¹' {m}) hf hcover
  refine ⟨t, fun σ => ?_⟩
  have hσ := ht (Set.mem_univ σ)
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at hσ
  obtain ⟨m, hm, hσm⟩ := hσ
  rwa [hσm]

/-- Each point-preimage of a map with open point-preimages is closed. -/
theorem isClosed_preimage_singleton_of_isOpen (f : G → M)
    (hf : ∀ m : M, IsOpen (f ⁻¹' {m})) (m : M) : IsClosed (f ⁻¹' {m}) := by
  rw [← isOpen_compl_iff]
  have hcompl : (f ⁻¹' {m})ᶜ = ⋃ m' ∈ {m' : M | m' ≠ m}, f ⁻¹' {m'} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h
      exact ⟨f x, h, rfl⟩
    · rintro ⟨m', hm', rfl⟩
      exact hm'
  rw [hcompl]
  exact isOpen_biUnion fun m' _ => hf m'

/-- For a clopen point-fiber of `f` in a compact group, there is an open subgroup
whose left translates stabilize the fiber pointwise. -/
theorem exists_openSubgroup_fiber_stable (f : G → M) (hf : ∀ m : M, IsOpen (f ⁻¹' {m}))
    (m : M) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ x ∈ f ⁻¹' {m}, ∀ h ∈ H, h * x ∈ f ⁻¹' {m} := by
  classical
  by_cases hm : (f ⁻¹' {m}).Nonempty
  · have hkey : ∀ x : G, x ∈ f ⁻¹' {m} →
        ∃ J : Subgroup G, IsOpen (J : Set G) ∧ ∀ h ∈ J, h * x ∈ f ⁻¹' {m} := by
      intro x hx
      have hVopen : IsOpen {g : G | g * x ∈ f ⁻¹' {m}} :=
        (hf m).preimage (continuous_mul_right x)
      have hVclosed : IsClosed {g : G | g * x ∈ f ⁻¹' {m}} :=
        (isClosed_preimage_singleton_of_isOpen f hf m).preimage (continuous_mul_right x)
      have h1 : (1 : G) ∈ {g : G | g * x ∈ f ⁻¹' {m}} := by simpa using hx
      obtain ⟨J, hJ⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one
        ⟨hVclosed, hVopen⟩ h1
      exact ⟨J.toSubgroup, J.isOpen, hJ⟩
    choose J hJopen hJstab using hkey
    have hcomp : IsCompact (f ⁻¹' {m}) :=
      (isClosed_preimage_singleton_of_isOpen f hf m).isCompact
    have hcover : f ⁻¹' {m} ⊆
        ⋃ x : f ⁻¹' {m}, (Homeomorph.mulRight (x : G)) '' (J x x.2 : Set G) := by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩,
        (Set.mem_image _ _ _).mpr ⟨1, (J y hy).one_mem, one_mul y⟩⟩
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
      (fun x : f ⁻¹' {m} => (Homeomorph.mulRight (x : G)) '' (J x x.2 : Set G))
      (fun x => (Homeomorph.mulRight (x : G)).isOpen_image.mpr (hJopen x.1 x.2)) hcover
    refine ⟨⨅ x : {x // x ∈ s}, J x.1.1 x.1.2, ?_, ?_⟩
    · rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun x => hJopen _ _
    · intro y hy h hh
      have hy' := hs hy
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy'
      obtain ⟨⟨x, hx⟩, hxs, g, hg, hgy⟩ := hy'
      have hmem : h ∈ J x hx := Subgroup.mem_iInf.1 hh ⟨⟨x, hx⟩, hxs⟩
      have h2 : (h * g) * x ∈ f ⁻¹' {m} :=
        hJstab x hx _ ((J x hx).mul_mem hmem hg)
      have hgy' : g * x = y := hgy
      rw [← hgy', ← mul_assoc]
      exact h2
  · exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun x hx _ _ => absurd hx (by
      simp only [Set.not_nonempty_iff_eq_empty] at hm
      rw [hm]
      exact Set.notMem_empty x)⟩

end DiscreteFactor

section Hilbert90Module

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
  (act : (L ≃ₐ[K] L) → M →+ M)
  (hsemi : ∀ (τ : L ≃ₐ[K] L) (c : L) (x : M), act τ (c • x) = (τ c) • act τ x)
  (hone : ∀ x, act 1 x = x)
  (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x))

include hsemi hone hmul in
/-- A discrete cocycle into a semilinear module with open stabilizers factors through
an open normal subgroup that also fixes all cocycle values. -/
theorem exists_openNormalSubgroup_cocycle_factor
    (hstab : ∀ x : M, IsOpen (stab act hone hmul x : Set (L ≃ₐ[K] L)))
    (f : (L ≃ₐ[K] L) → M)
    (hf : ∀ m : M, IsOpen (f ⁻¹' {m})) :
    ∃ N : Subgroup (L ≃ₐ[K] L), N.Normal ∧ IsOpen (N : Set (L ≃ₐ[K] L)) ∧
      (∀ σ ∈ N, ∀ τ, f (σ * τ) = f τ) ∧ (∀ σ ∈ N, ∀ τ, act σ (f τ) = f τ) := by
  classical
  obtain ⟨t, ht⟩ := finite_range_of_isOpen_preimage f hf
  have hper : ∀ m : M, ∃ H : Subgroup (L ≃ₐ[K] L), IsOpen (H : Set (L ≃ₐ[K] L)) ∧
      ∀ x ∈ f ⁻¹' {m}, ∀ h ∈ H, h * x ∈ f ⁻¹' {m} :=
    fun m => exists_openSubgroup_fiber_stable f hf m
  choose H hHopen hHstab using hper
  set H₀ : Subgroup (L ≃ₐ[K] L) := ⨅ m : {m // m ∈ t}, H m.1 with hH₀
  have hH₀open : IsOpen (H₀ : Set (L ≃ₐ[K] L)) := by
    rw [hH₀, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun m => hHopen m.1
  set W : Subgroup (L ≃ₐ[K] L) := ⨅ m : {m // m ∈ t}, stab act hone hmul m.1 with hW
  have hWopen : IsOpen (W : Set (L ≃ₐ[K] L)) := by
    rw [hW, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun m => hstab m.1
  set J := H₀ ⊓ W with hJ
  have hJopen : IsOpen (J : Set (L ≃ₐ[K] L)) := hH₀open.inter hWopen
  obtain ⟨N, hNJ⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (G := L ≃ₐ[K] L) ⟨Subgroup.isClosed_of_isOpen _ hJopen, hJopen⟩ (J.one_mem)
  have hNle : N.toSubgroup ≤ J := fun g hg => hNJ hg
  refine ⟨N.toSubgroup, N.isNormal', N.isOpen, fun σ hσ τ => ?_, fun σ hσ τ => ?_⟩
  · have hσH : σ ∈ H₀ := SetLike.le_def.mp (le_trans hNle inf_le_left) hσ
    have hσm : σ ∈ H (f τ) := (Subgroup.mem_iInf.1 hσH) ⟨f τ, ht τ⟩
    exact hHstab (f τ) τ rfl σ hσm
  · have hσW : σ ∈ W := SetLike.le_def.mp (le_trans hNle inf_le_right) hσ
    exact (Subgroup.mem_iInf.1 hσW) ⟨f τ, ht τ⟩

include hsemi hone hmul in
/-- Additive Hilbert 90 for discrete semilinear modules over a profinite Galois
group: every continuous cocycle is a coboundary. This is the form of
`H¹_cont(Gal(L/K), M) = 0` used in Brinon–Conrad Thm. 2.4.6. -/
theorem additive_hilbert90_module [Module.Finite L M]
    (hstab : ∀ x : M, IsOpen (stab act hone hmul x : Set (L ≃ₐ[K] L)))
    (f : (L ≃ₐ[K] L) → M)
    (hcoc : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = f σ + act σ (f τ))
    (hf : ∀ m : M, IsOpen (f ⁻¹' {m})) :
    ∃ m : M, ∀ σ, f σ = act σ m - m := by
  classical
  obtain ⟨N, hNnormal, hNopen, hcoset, hfixN⟩ :=
    exists_openNormalSubgroup_cocycle_factor act hsemi hone hmul hstab f hf
  have hbij := infinite_discrete_descent_bijective act hsemi hone hmul hstab
  let B := fixedBasisOfDescentBijective act hsemi hbij
  have hB : ∀ σ i, act σ (B i) = B i := fun σ i =>
    fixedBasisOfDescentBijective_isFixed act hsemi hbij σ i
  obtain ⟨t, ht⟩ := finite_range_of_isOpen_preimage f hf
  -- coordinates are equivariant along the fixed basis
  have hrepr : ∀ (σ : L ≃ₐ[K] L) (x : M) i,
      B.repr (act σ x) i = σ (B.repr x i) := by
    intro σ x i
    suffices h : ∀ c : _ →₀ L,
        B.repr (act σ (Finsupp.linearCombination L B c)) i = σ (c i) by
      have h2 := h (B.repr x)
      rw [← Module.Basis.repr_symm_apply, LinearEquiv.symm_apply_apply] at h2
      exact h2
    intro c
    induction c using Finsupp.induction with
    | zero => simp
    | single_add a b g ha hb hg =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, hg, Finsupp.add_apply, map_add]
      congr 1
      rw [Finsupp.linearCombination_single, hsemi, hB σ a, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single', mul_one, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases h : a = i
      · subst h; simp
      · simp [h]
  -- each coordinate is a scalar cocycle with the same factorization
  have hcomp : ∀ i, ∃ b : L, ∀ σ, B.repr (f σ) i = σ b - b := by
    intro i
    refine additive_hilbert90_of_factors (fun σ => B.repr (f σ) i) ?_ N hNnormal hNopen ?_ ?_
    · intro σ τ
      show B.repr (f (σ * τ)) i = B.repr (f σ) i + σ (B.repr (f τ) i)
      rw [hcoc σ τ, map_add, Finsupp.add_apply, hrepr]
    · intro σ hσ τ
      show B.repr (f (σ * τ)) i = B.repr (f τ) i
      rw [hcoset σ hσ τ]
    · intro σ hσ τ
      show σ (B.repr (f τ) i) = B.repr (f τ) i
      rw [← hrepr σ (f τ) i, hfixN σ hσ τ]
  choose b₀ hb₀ using hcomp
  let I₀ : Finset _ := t.biUnion fun m => (B.repr m).support
  have hm₀ : ∀ σ i, i ∉ I₀ → B.repr (f σ) i = 0 := by
    intro σ i hi
    have h1 : f σ ∈ t := ht σ
    have h2 : i ∉ (B.repr (f σ)).support :=
      fun h => hi (Finset.mem_biUnion.2 ⟨f σ, h1, h⟩)
    exact Finsupp.notMem_support_iff.1 h2
  refine ⟨∑ i ∈ I₀, b₀ i • B i, fun σ => ?_⟩
  have hsum : B.repr (∑ j ∈ I₀, b₀ j • B j) = ∑ j ∈ I₀, Finsupp.single j (b₀ j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single', mul_one]
  have hsumi : ∀ i, B.repr (∑ j ∈ I₀, b₀ j • B j) i = if i ∈ I₀ then b₀ i else 0 := by
    intro i
    rw [hsum, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    exact Finset.sum_ite_eq' I₀ i (fun j => b₀ j)
  have hcob : ∀ i,
      B.repr (act σ (∑ j ∈ I₀, b₀ j • B j) - ∑ j ∈ I₀, b₀ j • B j) i =
      B.repr (f σ) i := by
    intro i
    rw [map_sub, Finsupp.sub_apply, hrepr, hsumi]
    by_cases hi : i ∈ I₀
    · rw [if_pos hi, hb₀ i σ]
    · rw [if_neg hi, map_zero, sub_self]
      exact (hm₀ σ i hi).symm
  exact B.repr.injective (Finsupp.ext fun i => (hcob i).symm)

end Hilbert90Module

end NT0118Descent

section AxiomCheck

open NT0118Descent

#print axioms NT0118Descent.finite_galois_descent_bijective
#print axioms NT0118Descent.infinite_discrete_descent_span
#print axioms NT0118Descent.infinite_discrete_descent_bijective
#print axioms NT0118Descent.fixedBasisOfDescentBijective_isFixed
#print axioms NT0118Descent.additive_hilbert90_finite
#print axioms NT0118Descent.additive_hilbert90_of_factors
#print axioms NT0118Descent.exists_openNormalSubgroup_cocycle_factor
#print axioms NT0118Descent.additive_hilbert90_module

end AxiomCheck

/-! #### Inlined from the NT-0118 development file `NT0118Development.lean` -/

/- @problem
id:          NT-0113
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.2.1.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Prop_2_1_2.lean
status:      in-review
targets:     prop_2_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/122
upstream:
reviewed_by:
defects:
-/
/- Algebraic/completed closure construction inlined from this project’s
Common/PAdicHodge/GeneralCompletedClosure.lean for this proof. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
open UniformSpace Filter Topology
open scoped NNReal
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The actual algebraic closure with its spectral norm. -/
def Algebraic := AlgebraicClosure K
instance algebraicField : Field (Algebraic K) := inferInstanceAs (Field (AlgebraicClosure K))
instance algebraicAlgebra : Algebra K (Algebraic K) :=
  inferInstanceAs (Algebra K (AlgebraicClosure K))
instance algebraicIsAlgebraic : Algebra.IsAlgebraic K (Algebraic K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))
instance algebraicIsAlgClosed : IsAlgClosed (Algebraic K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))
instance algebraicNormedField : NontriviallyNormedField (Algebraic K) :=
  spectralNorm.nontriviallyNormedField K (Algebraic K)
instance algebraicNormedAlgebra : NormedAlgebra K (Algebraic K) :=
  spectralNorm.normedAlgebra K (Algebraic K)
instance algebraicUltrametric : IsUltrametricDist (Algebraic K) :=
  IsUltrametricDist.of_normedAlgebra K

/-- Completion of the actual normed algebraic closure of K. -/
abbrev Completed := Completion (Algebraic K)
instance completedUltrametric : IsUltrametricDist (Completed K) :=
  IsUltrametricDist.of_normedAlgebra K
instance completedValued : Valued (Completed K) ℝ≥0 := NormedField.toValued
instance completedNontriviallyNormedField : NontriviallyNormedField (Completed K) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K (Completed K) x, by simpa only [norm_algebraMap'] using hx⟩
instance algebraicCharZero [CharZero K] : CharZero (Algebraic K) :=
  (RingHom.charZero_iff (algebraMap K (Algebraic K)).injective).mp inferInstance
instance completedCharZero [CharZero K] : CharZero (Completed K) :=
  (RingHom.charZero_iff (algebraMap K (Completed K)).injective).mp inferInstance
instance completedIsAlgClosed [CharZero K] : IsAlgClosed (Completed K) :=
  IsAlgClosed.of_denseRange (K := Algebraic K) Completion.denseRange_coe

/-- Actual K-automorphisms are isometric for the uniquely extended norm. -/
theorem galois_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) : Isometry σ := by
  apply AddMonoidHomClass.isometry_of_norm σ
  intro x
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Canonical extension to the completed algebraic closure. -/
def completedGaloisAut (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Completed K ≃+* Completed K :=
  Completion.mapRingEquiv σ.toRingEquiv (galois_isometry K σ).continuous
    (galois_isometry K σ.symm).continuous

@[simp]
theorem completedGaloisAut_coe (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : Algebraic K) :
    completedGaloisAut K σ (x : Completed K) = (σ x : Completed K) :=
  Completion.mapRingHom_coe (galois_isometry K σ).continuous x

theorem completedGaloisAut_isometry (σ : Algebraic K ≃ₐ[K] Algebraic K) :
    Isometry (completedGaloisAut K σ) := (galois_isometry K σ).completion_map

/-- The action preserves the actual norm valuation on the completed closure. -/
theorem completedGaloisAut_valuation (σ : Algebraic K ≃ₐ[K] Algebraic K)
    (x : Completed K) : Valued.v (completedGaloisAut K σ x) = Valued.v x := by
  change ‖completedGaloisAut K σ x‖₊ = ‖x‖₊
  apply NNReal.coe_injective
  exact (completedGaloisAut_isometry K σ).norm_map_of_map_zero
    (map_zero (completedGaloisAut K σ)) x

/-- The extension fixes the original base field. -/
@[simp]
theorem completedGaloisAut_algebraMap (σ : Algebraic K ≃ₐ[K] Algebraic K) (x : K) :
    completedGaloisAut K σ (algebraMap K (Completed K) x) = algebraMap K (Completed K) x := by
  rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
  change completedGaloisAut K σ ((algebraMap K (Algebraic K) x : Algebraic K) : Completed K) = _
  rw [completedGaloisAut_coe, σ.commutes]
  rfl


end
end LeanNTBench.PAdicHodge.GeneralBase


namespace LeanNTBench.PAdicHodge
noncomputable section

/-! The coefficient estimate below is inlined from the earlier
`NT0133AxRootCoefficient` proof by the NT-0133 contributors. -/

theorem norm_finset_sum_le {C α : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C] [DecidableEq α]
    (s : Finset α) (f : α → C) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem norm_esymm_roots_le {C ι : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fintype ι] [DecidableEq ι]
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (n : ℕ) :
    ‖∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, z i‖ ≤ r ^ n := by
  apply norm_finset_sum_le (Finset.univ.powersetCard n)
    (fun s => ∏ i ∈ s, z i) (pow_nonneg hr n)
  intro s hs
  have hcard : s.card = n := (Finset.mem_powersetCard.mp hs).2
  calc
    ‖∏ i ∈ s, z i‖ = ∏ i ∈ s, ‖z i‖ := norm_prod _ _
    _ ≤ ∏ _i ∈ s, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hz i)
    _ = r ^ n := by rw [Finset.prod_const, hcard]

theorem norm_split_polynomial_coeff_le {C ι : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fintype ι] [DecidableEq ι]
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ‖((Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod).coeff k‖ ≤
      r ^ (Fintype.card ι - k) := by
  let s : Multiset C := Finset.univ.val.map z
  have hs : s.card = Fintype.card ι := by simp [s]
  have hcoeff := Multiset.prod_X_sub_C_coeff s (hs ▸ hk)
  have hmap : (s.map fun t => Polynomial.X - Polynomial.C t).prod =
      (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (z i)).prod := by
    simp only [s, Multiset.map_map]
    rfl
  rw [← hmap, hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hs, Finset.esymm_map_val]
  exact norm_esymm_roots_le z r hr hz (Fintype.card ι - k)

variable {C ι : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [IsAlgClosed C] [Fintype ι] [DecidableEq ι]

theorem norm_multiset_product (s : Multiset C) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih, norm_mul]

theorem exists_small_factor_of_norm_prod_le
    (s : Multiset C) (hs : s ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (hprod : ‖s.prod‖ ≤ r ^ s.card) :
    ∃ x ∈ s, ‖x‖ ≤ r := by
  by_contra h
  have hlarge : ∀ x ∈ s, r < ‖x‖ := by
    intro x hx
    exact lt_of_not_ge (by intro hle; exact h ⟨x, hx, hle⟩)
  have hnorm := norm_multiset_product s
  by_cases hr0 : r = 0
  · have hpos : 0 < (s.map norm).prod := by
      apply Multiset.prod_pos
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hr0 ▸ hlarge x hx
    rw [hnorm, hr0, zero_pow (Nat.ne_of_gt (Multiset.card_pos.mpr hs))] at hprod
    exact (not_le_of_gt hpos) hprod
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hstrict : (s.map fun _ => r).prod < (s.map norm).prod :=
      Multiset.prod_map_lt_prod_map hs (fun _ => r) norm
        (fun _ _ => hrpos) hlarge
    have hpow : (s.map fun _ => r).prod = r ^ s.card := by simp
    exact (not_le_of_gt (hpow ▸ (hnorm ▸ hstrict))) hprod

theorem exists_root_norm_le_of_top_coeff_unit
    (g : Polynomial C) (n : ℕ) (hn : 0 < n)
    (hdeg : g.natDegree = n) (htop : ‖g.leadingCoeff‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hconst : ‖g.coeff 0‖ ≤ r ^ n) :
    ∃ x : C, g.IsRoot x ∧ ‖x‖ ≤ r := by
  have hcard : g.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hroots : g.roots ≠ 0 := by
    intro hz
    have : g.roots.card = 0 := by rw [hz]; rfl
    omega
  have hprod : ‖g.roots.prod‖ ≤ r ^ g.roots.card := by
    have heq := (IsAlgClosed.splits g).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, htop, one_mul] at hconst
    simpa only [hcard] using hconst
  obtain ⟨x, hx, hsmall⟩ :=
    exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
  exact ⟨x, (Polynomial.mem_roots (by
    intro hg
    have : g.natDegree = 0 := by simp [hg]
    omega)).mp hx, hsmall⟩

theorem exists_root_norm_le_of_coeff_bound
    (g : Polynomial C) (n : ℕ) (hn : 0 < n)
    (hdeg : g.natDegree = n) (htop : 0 < ‖g.leadingCoeff‖)
    (r : ℝ) (hr : 0 ≤ r)
    (hconst : ‖g.coeff 0‖ ≤ ‖g.leadingCoeff‖ * r ^ n) :
    ∃ x : C, g.IsRoot x ∧ ‖x‖ ≤ r := by
  have hcard : g.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hroots : g.roots ≠ 0 := by
    intro hz
    have : g.roots.card = 0 := by rw [hz]; rfl
    omega
  have hprod : ‖g.roots.prod‖ ≤ r ^ g.roots.card := by
    have heq := (IsAlgClosed.splits g).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] at hconst
    have h := (mul_le_mul_iff_of_pos_left htop).mp hconst
    simpa only [hcard] using h
  obtain ⟨x, hx, hsmall⟩ :=
    exists_small_factor_of_norm_prod_le g.roots hroots r hr hprod
  exact ⟨x, (Polynomial.mem_roots (by
    intro hg
    have : g.natDegree = 0 := by simp [hg]
    omega)).mp hx, hsmall⟩

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge

/-- Hasse differentiation commutes with translation. -/
theorem hasseDeriv_taylor {C : Type*} [CommRing C]
    (a : C) (f : Polynomial C) (q : ℕ) :
    Polynomial.hasseDeriv q (Polynomial.taylor a f) =
      Polynomial.taylor a (Polynomial.hasseDeriv q f) := by
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff,
    Polynomial.taylor_coeff]
  have hcomp := Polynomial.hasseDeriv_comp (R := C) n q
  have happly := congrArg (fun T : Polynomial C →ₗ[C] Polynomial C =>
    (T f).eval a) hcomp
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    Polynomial.eval_smul] at happly
  rw [happly, Nat.add_comm]
  simp only [nsmul_eq_mul]
  rw [Nat.choose_symm_add]

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge

/-- The binomial coefficient used in Ax's Lemma 2 has p-adic unit norm:
the integer below is prime to p by Lucas's congruence. -/
theorem prime_not_dvd_choose_power_factor {p e d₁ : ℕ} (hp : p.Prime)
    (hd₁ : ¬ p ∣ d₁) :
    ¬ p ∣ (p ^ e * d₁).choose (p ^ e) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmod : (p ^ e * d₁).choose (p ^ e) ≡ d₁ [MOD p] := by
    simpa only [mul_one, Nat.choose_one_right] using
      (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e)
        (a := d₁) (b := 1))
  intro hd
  exact hd₁ (Nat.modEq_zero_iff_dvd.mp
    (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem norm_natCast_eq_one_of_prime_not_dvd
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p m : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hnot : ¬ p ∣ m) : ‖(m : C)‖ = 1 := by
  have hle : ‖(m : C)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one C m
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnot
  have hbezInt : (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m = 1 := by
    rw [← Nat.gcd_eq_gcd_ab p m, hcop.gcd_eq_one]
    rfl
  have hbez : ((p.gcdA m : ℤ) : C) * (p : C) +
      ((p.gcdB m : ℤ) : C) * (m : C) = 1 := by
    have hcast := congrArg (fun z : ℤ => (z : C)) hbezInt
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      mul_comm] using hcast
  by_contra hne
  have hlt : ‖(m : C)‖ < 1 := lt_of_le_of_ne hle hne
  have ha : ‖((p.gcdA m : ℤ) : C) * (p : C)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one C _)) hpnorm
  have hb : ‖((p.gcdB m : ℤ) : C) * (m : C)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one C _)) hlt
  have hone : ‖((p.gcdA m : ℤ) : C) * (p : C) +
      ((p.gcdB m : ℤ) : C) * (m : C)‖ < 1 :=
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  rw [hbez, norm_one] at hone
  exact (lt_irrefl 1) hone

theorem norm_choose_power_factor_eq_one
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p e d₁ : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd₁ : ¬ p ∣ d₁) :
    ‖(((p ^ e * d₁).choose (p ^ e) : ℕ) : C)‖ = 1 :=
  norm_natCast_eq_one_of_prime_not_dvd hp hpnorm
    (prime_not_dvd_choose_power_factor hp hd₁)

theorem pow_succ_sub_one_eq (p k : ℕ) (hp : 0 < p) :
    p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
  have hq : 0 < p ^ k := pow_pos hp _
  have hpq : p ≤ p * p ^ k := by
    calc
      p = p * 1 := by simp
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p hq
  rw [pow_succ, Nat.mul_comm, Nat.mul_sub_left_distrib]
  omega

theorem choose_pow_sub_one_modEq_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1) - 1).choose (p ^ k - 1) ≡ 1 [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simpa using (Nat.ModEq.refl (n := p) 1)
  | succ k ih =>
      have hlarge := pow_succ_sub_one_eq p (k + 1) hp.pos
      have hsmall := pow_succ_sub_one_eq p k hp.pos
      rw [show k + 1 + 1 = (k + 1) + 1 by rfl, hsmall, hlarge]
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := p * (p ^ (k + 1) - 1) + (p - 1))
        (k := p * (p ^ k - 1) + (p - 1))
      have hpl : p - 1 < p := Nat.sub_lt hp.pos (by omega)
      have hred :
          (p * (p ^ (k + 1) - 1) + (p - 1)).choose
            (p * (p ^ k - 1) + (p - 1)) ≡
          (p ^ (k + 1) - 1).choose (p ^ k - 1) [MOD p] := by
        simpa [Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div hp.pos,
          Nat.mod_eq_of_lt hpl, Nat.div_eq_of_lt hpl,
          Nat.choose_self] using hmod
      exact hred.trans ih

theorem choose_pow_succ_pow_eq_prime_mul {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).choose (p ^ k) =
      p * (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
  have hq : 0 < p ^ k := pow_pos hp.pos _
  have hD : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have h := Nat.add_one_mul_choose_eq (p ^ (k + 1) - 1) (p ^ k - 1)
  rw [Nat.sub_add_cancel hD, Nat.sub_add_cancel hq] at h
  apply Nat.mul_left_cancel hq
  calc
    p ^ k * (p ^ (k + 1)).choose (p ^ k) =
        (p ^ (k + 1)).choose (p ^ k) * p ^ k := by ring
    _ = (p ^ k * p) * (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
      simpa only [pow_succ] using h.symm
    _ = p ^ k * (p * (p ^ (k + 1) - 1).choose (p ^ k - 1)) := by ring

theorem norm_choose_pow_succ_pow_eq_norm_prime
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    {p : ℕ} (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1) (k : ℕ) :
    ‖(((p ^ (k + 1)).choose (p ^ k) : ℕ) : C)‖ = ‖(p : C)‖ := by
  have hnot : ¬ p ∣ (p ^ (k + 1) - 1).choose (p ^ k - 1) := by
    intro hd
    have hmod := choose_pow_sub_one_modEq_one hp k
    have hzero := Nat.modEq_zero_iff_dvd.mpr hd
    have hone : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
    exact hp.not_dvd_one hone
  rw [choose_pow_succ_pow_eq_prime_mul hp k, Nat.cast_mul, norm_mul,
    norm_natCast_eq_one_of_prime_not_dvd hp hpnorm hnot, mul_one]

theorem exists_radius_for_scaled_power
    (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) :
    ∃ R : ℝ, 0 ≤ R ∧ u * R ^ n = r ^ n := by
  let t : ℝ := u ^ ((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htn : t ^ n = u := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    rw [inv_mul_cancel₀ hnreal, Real.rpow_one]
  refine ⟨r / t, div_nonneg hr ht.le, ?_⟩
  rw [div_pow, ← htn]
  field_simp

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section

variable {C ι : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [IsAlgClosed C] [CharZero C] [Fintype ι] [DecidableEq ι]

theorem hasseDeriv_split_top_coeff (z : ι → C) (q : ℕ)
    (hq : q ≤ Fintype.card ι) :
    (Polynomial.hasseDeriv q
      (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))).coeff
        (Fintype.card ι - q) = ((Fintype.card ι).choose q : C) := by
  rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hq]
  have hm := Polynomial.monic_prod_X_sub_C z Finset.univ
  have hd := Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hd' : (∏ i : ι, (Polynomial.X - Polynomial.C (z i))).natDegree =
      Fintype.card ι := by simpa using hd
  rw [← hd', Polynomial.coeff_natDegree, hm.leadingCoeff, mul_one]

theorem norm_hasseDeriv_split_constant_le
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ‖(Polynomial.hasseDeriv q
      (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))).coeff 0‖ ≤
      r ^ (Fintype.card ι - q) := by
  simpa only [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul] using norm_split_polynomial_coeff_le z r hr hz q hq

/-- Ax's derivative-root disk lemma, centered at zero. The arithmetic
condition on the binomial coefficient is isolated from the norm argument. -/
theorem exists_hasseDeriv_root_norm_le
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ)
    (hq : q < Fintype.card ι)
    (hchoose : ‖((Fintype.card ι).choose q : C)‖ = 1) :
    ∃ x : C,
      (Polynomial.hasseDeriv q
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ r := by
  let g : Polynomial C := Polynomial.hasseDeriv q
    (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))
  have hdeg0 : (∏ i : ι, ((Polynomial.X : Polynomial C) -
      Polynomial.C (z i))).natDegree = Fintype.card ι := by
    exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hdeg : g.natDegree = Fintype.card ι - q := by
    exact (Polynomial.natDegree_hasseDeriv _ _).trans (congrArg (· - q) hdeg0)
  have htop : ‖g.leadingCoeff‖ = 1 := by
    rw [← Polynomial.coeff_natDegree, hdeg]
    exact (congrArg norm (hasseDeriv_split_top_coeff z q hq.le)).trans hchoose
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    norm_hasseDeriv_split_constant_le z r hr hz q hq.le
  exact exists_root_norm_le_of_top_coeff_unit g _ (Nat.sub_pos_of_lt hq)
    hdeg htop r hr hconst

/-- The quantitative form used for Ax's p-power case. -/
theorem exists_hasseDeriv_root_norm_le_scaled
    (z : ι → C) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ r) (q : ℕ) (hq : q < Fintype.card ι)
    (hchoose : 0 < ‖((Fintype.card ι).choose q : C)‖)
    (hscale : r ^ (Fintype.card ι - q) ≤
      ‖((Fintype.card ι).choose q : C)‖ * R ^ (Fintype.card ι - q)) :
    ∃ x : C,
      (Polynomial.hasseDeriv q
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ R := by
  let g : Polynomial C := Polynomial.hasseDeriv q
    (∏ i : ι, (Polynomial.X - Polynomial.C (z i)))
  have hdeg0 : (∏ i : ι, ((Polynomial.X : Polynomial C) -
      Polynomial.C (z i))).natDegree = Fintype.card ι :=
    Polynomial.natDegree_finset_prod_X_sub_C_eq_card Finset.univ z
  have hdeg : g.natDegree = Fintype.card ι - q :=
    (Polynomial.natDegree_hasseDeriv _ _).trans (congrArg (· - q) hdeg0)
  have htop : ‖g.leadingCoeff‖ = ‖((Fintype.card ι).choose q : C)‖ := by
    rw [← Polynomial.coeff_natDegree, hdeg,
      hasseDeriv_split_top_coeff z q hq.le]
  have hconst : ‖g.coeff 0‖ ≤ r ^ (Fintype.card ι - q) :=
    norm_hasseDeriv_split_constant_le z r hr hz q hq.le
  exact exists_root_norm_le_of_coeff_bound g _ (Nat.sub_pos_of_lt hq)
    hdeg (htop ▸ hchoose) R hR (hconst.trans (htop.symm ▸ hscale))

theorem exists_hasseDeriv_root_norm_le_prime_power
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (p e d₁ : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ e * d₁) (hd₁ : 1 < d₁)
    (hcop : ¬ p ∣ d₁) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ e)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ r := by
  have hq : p ^ e < Fintype.card ι := by
    rw [hd]
    calc
      p ^ e = p ^ e * 1 := by simp
      _ < p ^ e * d₁ := Nat.mul_lt_mul_of_pos_left hd₁ (pow_pos hp.pos _)
  exact exists_hasseDeriv_root_norm_le z r hr hz (p ^ e) hq
    (hd ▸ norm_choose_power_factor_eq_one hp hpnorm hcop)

theorem exists_hasseDeriv_root_in_disk_prime_power
    (z : ι → C) (a : C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i - a‖ ≤ r) (p e d₁ : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ e * d₁) (hd₁ : 1 < d₁)
    (hcop : ¬ p ∣ d₁) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ e)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x - a‖ ≤ r := by
  obtain ⟨y, hyroot, hybound⟩ :=
    exists_hasseDeriv_root_norm_le_prime_power (fun i => z i - a)
      r hr hz p e d₁ hp hpnorm hd hd₁ hcop
  let f : Polynomial C := ∏ i : ι, (Polynomial.X - Polynomial.C (z i))
  have hcenter : Polynomial.taylor a f =
      ∏ i : ι, (Polynomial.X - Polynomial.C (z i - a)) := by
    change (Polynomial.taylorAlgHom a) f = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Polynomial.taylor a (Polynomial.X - Polynomial.C (z i)) =
      Polynomial.X - Polynomial.C (z i - a)
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    ring
  refine ⟨y + a, ?_, by simpa only [add_sub_cancel_right] using hybound⟩
  have hcomm := hasseDeriv_taylor a f (p ^ e)
  rw [hcenter] at hcomm
  have hzero : (Polynomial.taylor a
      (Polynomial.hasseDeriv (p ^ e) f)).eval y = 0 := by
    rw [← hcomm]
    exact hyroot
  rw [Polynomial.taylor_eval] at hzero
  exact hzero

theorem exists_hasseDeriv_root_norm_le_p_power_scaled
    (z : ι → C) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1))
    (hscale : r ^ (p ^ (k + 1) - p ^ k) ≤
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k)) :
    ∃ x : C,
      (Polynomial.hasseDeriv (p ^ k)
        (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
      ‖x‖ ≤ R := by
  have hq : p ^ k < Fintype.card ι := by
    rw [hd, pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hchoose : 0 < ‖((Fintype.card ι).choose (p ^ k) : C)‖ := by
    rw [hd, norm_choose_pow_succ_pow_eq_norm_prime hp hpnorm k]
    exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact exists_hasseDeriv_root_norm_le_scaled z r R hr hR hz (p ^ k)
    hq hchoose (by simpa only [hd,
      norm_choose_pow_succ_pow_eq_norm_prime hp hpnorm k] using hscale)

/-- Ax's p-power derivative-root reduction, with the enlarged radius
characterized exactly by a power identity. -/
theorem exists_hasseDeriv_root_p_power
    (z : ι → C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ x : C,
        (Polynomial.hasseDeriv (p ^ k)
          (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
        ‖x‖ ≤ R := by
  have hq : p ^ k < p ^ (k + 1) := by
    rw [pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hu : 0 < ‖(p : C)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨R, hR, hscale⟩ :=
    exists_radius_for_scaled_power ‖(p : C)‖ r hu hr
      (p ^ (k + 1) - p ^ k) (Nat.sub_pos_of_lt hq)
  exact ⟨R, hR, hscale,
    exists_hasseDeriv_root_norm_le_p_power_scaled z r R hr hR hz p k hp hpnorm
      hd hscale.ge⟩

theorem exists_hasseDeriv_root_in_disk_p_power
    (z : ι → C) (a : C) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i - a‖ ≤ r) (p k : ℕ)
    (hp : p.Prime) (hpnorm : ‖(p : C)‖ < 1)
    (hd : Fintype.card ι = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : C)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ x : C,
        (Polynomial.hasseDeriv (p ^ k)
          (∏ i : ι, ((Polynomial.X : Polynomial C) - Polynomial.C (z i)))).IsRoot x ∧
        ‖x - a‖ ≤ R := by
  obtain ⟨R, hR, hscale, y, hyroot, hybound⟩ :=
    exists_hasseDeriv_root_p_power (fun i => z i - a) r hr hz p k hp hpnorm hd
  let f : Polynomial C := ∏ i : ι, (Polynomial.X - Polynomial.C (z i))
  have hcenter : Polynomial.taylor a f =
      ∏ i : ι, (Polynomial.X - Polynomial.C (z i - a)) := by
    change (Polynomial.taylorAlgHom a) f = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Polynomial.taylor a (Polynomial.X - Polynomial.C (z i)) =
      Polynomial.X - Polynomial.C (z i - a)
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    ring
  refine ⟨R, hR, hscale, y + a, ?_, by simpa only [add_sub_cancel_right] using hybound⟩
  have hcomm := hasseDeriv_taylor a f (p ^ k)
  rw [hcenter] at hcomm
  have hzero : (Polynomial.taylor a
      (Polynomial.hasseDeriv (p ^ k) f)).eval y = 0 := by
    rw [← hcomm]
    exact hyroot
  rw [Polynomial.taylor_eval] at hzero
  exact hzero

end
end LeanNTBench.PAdicHodge

#print axioms LeanNTBench.PAdicHodge.exists_hasseDeriv_root_in_disk_prime_power
#print axioms LeanNTBench.PAdicHodge.exists_hasseDeriv_root_in_disk_p_power

namespace LeanNTBench.PAdicHodge

/-- The source derivative remains defined over the base field. -/
theorem map_hasseDeriv {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : Polynomial R) (q : ℕ) :
    (Polynomial.hasseDeriv q f).map φ = Polynomial.hasseDeriv q (f.map φ) := by
  ext n
  simp only [Polynomial.coeff_map, Polynomial.hasseDeriv_coeff, map_mul,
    map_natCast]

/-- A root of a nonzero Hasse derivative has smaller minimal-polynomial degree. -/
theorem minpoly_natDegree_le_of_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hq : q < f.natDegree)
    (hroot : Polynomial.aeval β (Polynomial.hasseDeriv q f) = 0) :
    (minpoly K β).natDegree ≤ f.natDegree - q := by
  have hdeg : (Polynomial.hasseDeriv q f).natDegree = f.natDegree - q :=
    Polynomial.natDegree_hasseDeriv f q
  have hnz : Polynomial.hasseDeriv q f ≠ 0 := by
    intro hz
    have : (Polynomial.hasseDeriv q f).natDegree = 0 := by simp [hz]
    omega
  have hle : (minpoly K β).natDegree ≤ (Polynomial.hasseDeriv q f).natDegree :=
    Polynomial.natDegree_le_of_degree_le
      ((minpoly.degree_le_of_ne_zero K β hnz hroot).trans
        (Polynomial.degree_le_natDegree (p := Polynomial.hasseDeriv q f)))
  simpa only [hdeg] using hle

theorem minpoly_natDegree_le_of_mapped_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hq : q < f.natDegree)
    (hroot : (Polynomial.hasseDeriv q (f.map (algebraMap K L))).IsRoot β) :
    (minpoly K β).natDegree ≤ f.natDegree - q := by
  apply minpoly_natDegree_le_of_hasseDeriv_root f q β hq
  rw [← Polynomial.eval_map_algebraMap, map_hasseDeriv]
  exact hroot

theorem minpoly_natDegree_lt_of_mapped_hasseDeriv_root
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : Polynomial K) (q : ℕ) (β : L)
    (hqpos : 0 < q) (hq : q < f.natDegree)
    (hroot : (Polynomial.hasseDeriv q (f.map (algebraMap K L))).IsRoot β) :
    (minpoly K β).natDegree < f.natDegree := by
  exact lt_of_le_of_lt
    (minpoly_natDegree_le_of_mapped_hasseDeriv_root f q β hq hroot)
    (Nat.sub_lt (lt_trans hqpos hq) hqpos)

theorem mapped_polynomial_root_galois_stable
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : Polynomial K) (β : L) (σ : L ≃ₐ[K] L)
    (hroot : (f.map (algebraMap K L)).IsRoot β) :
    (f.map (algebraMap K L)).IsRoot (σ β) := by
  have hzero : Polynomial.aeval β f = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact hroot
  have hcomp : (algebraMap K L).comp (RingHom.id K) =
      σ.toRingHom.comp (algebraMap K L) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    exact (σ.commutes x).symm
  have hmap := Polynomial.map_aeval_eq_aeval_map
    (φ := RingHom.id K) (ψ := σ.toRingHom) hcomp f β
  simp only [Polynomial.map_id] at hmap
  rw [hzero, map_zero] at hmap
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  exact hmap.symm

/-- A closed ultrametric disk containing the orbit of its center also
contains the orbit of every point in that disk. -/
theorem orbit_radius_le_of_center_radius
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (σ : C ≃+ C) (hσ : Isometry σ) (α β : C) (r : ℝ)
    (hα : dist α (σ α) ≤ r) (hβ : dist α β ≤ r) :
    dist β (σ β) ≤ r := by
  calc
    dist β (σ β) ≤ max (dist β α) (dist α (σ β)) :=
      dist_triangle_max β α (σ β)
    _ ≤ max (dist β α) (max (dist α (σ α)) (dist (σ α) (σ β))) := by
      exact max_le_max le_rfl (dist_triangle_max α (σ α) (σ β))
    _ ≤ r := by
      rw [hσ.dist_eq]
      exact max_le (dist_comm α β ▸ hβ) (max_le hα hβ)

end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge.GeneralBase

theorem algebraic_orbit_radius_le_of_center_radius
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]
    (σ : Algebraic K ≃ₐ[K] Algebraic K) (α β : Algebraic K) (r : ℝ)
    (hα : dist α (σ α) ≤ r) (hβ : dist α β ≤ r) :
    dist β (σ β) ≤ r :=
  orbit_radius_le_of_center_radius σ.toAddEquiv
    (galois_isometry K σ) α β r hα hβ

theorem minpoly_conjugate_product_and_disk
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ (_ : Fintype (ConjRootClass.mk K a).carrier),
      (minpoly K a).map (algebraMap K (Algebraic K)) =
        ∏ i : (ConjRootClass.mk K a).carrier,
          (Polynomial.X - Polynomial.C (i : Algebraic K)) ∧
      (∀ i : (ConjRootClass.mk K a).carrier, dist a (i : Algebraic K) ≤ r) := by
  letI : Normal K (Algebraic K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let c : ConjRootClass K (Algebraic K) := ConjRootClass.mk K a
  have hcfinite : c.carrier.Finite := by
    rw [← c.rootSet_minpoly_eq_carrier]
    exact Polynomial.rootSet_finite _ _
  letI : Fintype c.carrier := hcfinite.fintype
  classical
  refine ⟨inferInstance, ?_, ?_⟩
  · have hprod :
        (∏ i : c.carrier,
          (Polynomial.X - Polynomial.C (i : Algebraic K))) =
        ∏ i ∈ c.carrier.toFinset,
          (Polynomial.X - Polynomial.C (i : Algebraic K)) :=
      Finset.prod_set_coe c.carrier
        (f := fun i : Algebraic K => Polynomial.X - Polynomial.C i)
    rw [hprod]
    simpa only [c, ConjRootClass.minpoly_mk] using
      ConjRootClass.minpoly.map_eq_prod c
  · intro ⟨b, hb⟩
    have hconj : IsConjRoot K a b := by
      change ConjRootClass.mk K b = c at hb
      exact (ConjRootClass.mk_eq_mk).mp hb.symm
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
    have hs : σ.symm a = b := by
      apply σ.injective
      simpa only [AlgEquiv.apply_symm_apply] using hσ.symm
    simpa only [hs] using ha σ.symm

theorem minpoly_conjugate_card
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) [Fintype (ConjRootClass.mk K a).carrier] :
    Fintype.card (ConjRootClass.mk K a).carrier = (minpoly K a).natDegree := by
  letI : Normal K (Algebraic K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let c : ConjRootClass K (Algebraic K) := ConjRootClass.mk K a
  change Fintype.card c.carrier = (minpoly K a).natDegree
  have hcard := Polynomial.card_rootSet_eq_natDegree
    c.separable_minpoly c.splits_minpoly
  simpa only [← c.rootSet_minpoly_eq_carrier] using hcard

theorem exists_lower_degree_in_disk_nonpower
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r)
    (p e d₁ : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (hd : (minpoly K a).natDegree = p ^ e * d₁)
    (hd₁ : 1 < d₁) (hcop : ¬ p ∣ d₁) :
    ∃ b : Algebraic K, dist a b ≤ r ∧
      (minpoly K b).natDegree < (minpoly K a).natDegree ∧
      ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist b (σ b) ≤ r := by
  classical
  obtain ⟨hfin, hprod, hz⟩ := minpoly_conjugate_product_and_disk K a r ha
  letI : Fintype (ConjRootClass.mk K a).carrier := hfin
  let z : (ConjRootClass.mk K a).carrier → Algebraic K := Subtype.val
  have hcard : Fintype.card (ConjRootClass.mk K a).carrier = p ^ e * d₁ := by
    rw [minpoly_conjugate_card K a, hd]
  have hz' : ∀ i, ‖z i - a‖ ≤ r := by
    intro i
    simpa only [dist_eq_norm, norm_sub_rev] using hz i
  obtain ⟨b, hbroot, hbnear⟩ :=
    exists_hasseDeriv_root_in_disk_prime_power z a r hr hz'
      p e d₁ hp hpnorm hcard hd₁ hcop
  have hq : p ^ e < (minpoly K a).natDegree := by
    rw [hd]
    calc
      p ^ e = p ^ e * 1 := by simp
      _ < p ^ e * d₁ := Nat.mul_lt_mul_of_pos_left hd₁ (pow_pos hp.pos _)
  have hbroot' :
      (Polynomial.hasseDeriv (p ^ e)
        ((minpoly K a).map (algebraMap K (Algebraic K)))).IsRoot b := by
    rw [hprod]
    exact hbroot
  refine ⟨b, ?_,
    minpoly_natDegree_lt_of_mapped_hasseDeriv_root
      (minpoly K a) (p ^ e) b (pow_pos hp.pos _) hq hbroot', ?_⟩
  · simpa only [dist_eq_norm, norm_sub_rev] using hbnear
  · intro σ
    exact algebraic_orbit_radius_le_of_center_radius K σ a b r
      (ha σ) (by simpa only [dist_eq_norm, norm_sub_rev] using hbnear)

theorem exists_lower_degree_in_disk_power
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r)
    (p k : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (hd : (minpoly K a).natDegree = p ^ (k + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) ∧
      ∃ b : Algebraic K, dist a b ≤ R ∧
        (minpoly K b).natDegree < (minpoly K a).natDegree ∧
        ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist b (σ b) ≤ R := by
  classical
  obtain ⟨hfin, hprod, hz⟩ := minpoly_conjugate_product_and_disk K a r ha
  letI : Fintype (ConjRootClass.mk K a).carrier := hfin
  let z : (ConjRootClass.mk K a).carrier → Algebraic K := Subtype.val
  have hcard : Fintype.card (ConjRootClass.mk K a).carrier = p ^ (k + 1) := by
    rw [minpoly_conjugate_card K a, hd]
  have hz' : ∀ i, ‖z i - a‖ ≤ r := by
    intro i
    simpa only [dist_eq_norm, norm_sub_rev] using hz i
  obtain ⟨R, hR, hscale, b, hbroot, hbnear⟩ :=
    exists_hasseDeriv_root_in_disk_p_power z a r hr hz' p k hp hpnorm hcard
  have hq : p ^ k < (minpoly K a).natDegree := by
    rw [hd, pow_succ]
    calc
      p ^ k = p ^ k * 1 := by simp
      _ < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have hbroot' :
      (Polynomial.hasseDeriv (p ^ k)
        ((minpoly K a).map (algebraMap K (Algebraic K)))).IsRoot b := by
    rw [hprod]
    exact hbroot
  have hrR : r ≤ R := by
    apply le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt (by simpa only [hd] using hq)) hR
    rw [← hscale]
    exact mul_le_of_le_one_left (pow_nonneg hR _ ) hpnorm.le
  refine ⟨R, hR, hscale, b,
    ?_, minpoly_natDegree_lt_of_mapped_hasseDeriv_root
      (minpoly K a) (p ^ k) b (pow_pos hp.pos _) hq hbroot', ?_⟩
  · simpa only [dist_eq_norm, norm_sub_rev] using hbnear
  · intro σ
    exact algebraic_orbit_radius_le_of_center_radius K σ a b R
      ((ha σ).trans hrR)
      (by simpa only [dist_eq_norm, norm_sub_rev] using hbnear)

/-- The degree induction in Ax's approximation estimate, with the numerical
loss encoded by a monotone weight. -/
theorem ax_approximation_of_weight
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 1 ≤ w 0)
    (hscale : ∀ (k : ℕ) (r R : ℝ), 0 ≤ r → 0 ≤ R →
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) → R * w k ≤ r * w (k + 1))
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤
      r * w (Nat.log p (minpoly K a).natDegree) := by
  have hw1 (j : ℕ) : 1 ≤ w j := hw0.trans (hw (Nat.zero_le j))
  have hwpos (j : ℕ) : 0 ≤ w j := (by norm_num : (0 : ℝ) ≤ 1).trans (hw1 j)
  have main : ∀ n : ℕ, ∀ a : Algebraic K,
      (minpoly K a).natDegree = n → ∀ r : ℝ, 0 ≤ r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ r * w (Nat.log p n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn r hr ha
      have hnpos : 0 < n := hn ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a)
      by_cases hn1 : n = 1
      · obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).mp (hn.trans hn1)
        exact ⟨c, by rw [hc, dist_self]; exact mul_nonneg hr (hwpos _)⟩
      obtain ⟨e, d, hcop, hnd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hnpos.ne' p hp.ne_one
      have hdpos : 0 < d := by
        by_contra hh
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos hh
        simp [hd0] at hnd
        omega
      by_cases hd1 : d = 1
      · have hepos : 0 < e := by
          by_contra hh
          have he0 : e = 0 := Nat.eq_zero_of_not_pos hh
          simp [he0, hd1] at hnd
          exact hn1 hnd
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
        have hdeg : (minpoly K a).natDegree = p ^ (k + 1) := by
          simpa [hd1] using hn.trans hnd
        obtain ⟨R, hR, hRs, b, hab, hbn, hb⟩ :=
          exists_lower_degree_in_disk_power K a r hr ha p k hp hpnorm hdeg
        have hbn' : (minpoly K b).natDegree < n := by simpa [hn] using hbn
        obtain ⟨c, hc⟩ := ih _ hbn' b rfl R hR hb
        have hlog : Nat.log p (minpoly K b).natDegree ≤ k := by
          have hmpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) b)
          have hh : (minpoly K b).natDegree < p ^ (k + 1) := by simpa [hdeg] using hbn
          have := Nat.log_lt_of_lt_pow hmpos.ne' hh
          omega
        have hbound : dist b (algebraMap K (Algebraic K) c) ≤ R * w k :=
          hc.trans (mul_le_mul_of_nonneg_left (hw hlog) hR)
        refine ⟨c, ?_⟩
        calc
          dist a (algebraMap K (Algebraic K) c) ≤ max (dist a b)
              (dist b (algebraMap K (Algebraic K) c)) := dist_triangle_max _ _ _
          _ ≤ R * w k := max_le (hab.trans (le_mul_of_one_le_right hR (hw1 k))) hbound
          _ ≤ r * w (k + 1) := hscale k r R hr hR hRs
          _ = r * w (Nat.log p n) := by rw [← hn, hdeg, Nat.log_pow hp.one_lt]
      · have hdgt : 1 < d := by omega
        obtain ⟨b, hab, hbn, hb⟩ := exists_lower_degree_in_disk_nonpower
          K a r hr ha p e d hp hpnorm (hn.trans hnd) hdgt hcop
        have hbn' : (minpoly K b).natDegree < n := by simpa [hn] using hbn
        obtain ⟨c, hc⟩ := ih _ hbn' b rfl r hr hb
        have hlog : Nat.log p (minpoly K b).natDegree ≤ Nat.log p n :=
          Nat.log_mono_right hbn'.le
        refine ⟨c, ?_⟩
        exact (dist_triangle_max _ _ _).trans (max_le
          (hab.trans (le_mul_of_one_le_right hr (hw1 _)))
          (hc.trans (mul_le_mul_of_nonneg_left (hw hlog) hr)))
  exact main _ a rfl r hr ha

theorem ax_uniform_approximation_of_bounded_weight
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 1 ≤ w 0)
    (hscale : ∀ (k : ℕ) (r R : ℝ), 0 ≤ r → 0 ≤ R →
      ‖(p : Algebraic K)‖ * R ^ (p ^ (k + 1) - p ^ k) =
        r ^ (p ^ (k + 1) - p ^ k) → R * w k ≤ r * w (k + 1))
    (C : ℝ) (hbound : ∀ k, w k ≤ C)
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ C * r := by
  obtain ⟨c, hc⟩ := ax_approximation_of_weight K p hp hpnorm w hw hw0 hscale a r hr ha
  refine ⟨c, hc.trans ?_⟩
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hbound _) hr

theorem real_radius_scale
    (t r R : ℝ) (ht : 0 < t) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (d : ℕ) (hd : 0 < d) (h : t * R ^ d = r ^ d) :
    R = r * t⁻¹ ^ ((d : ℝ)⁻¹) := by
  have htd : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have htid : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  apply (pow_left_inj₀ hR
    (mul_nonneg hr (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)) hd.ne').mp
  rw [mul_pow, Real.rpow_inv_natCast_pow (inv_nonneg.mpr ht.le) hd.ne']
  calc
    R ^ d = t⁻¹ * (t * R ^ d) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ = r ^ d * t⁻¹ := by rw [h, mul_comm]

noncomputable def axExponent (k : ℕ) : ℝ := 2 - 2 / (2 : ℝ) ^ k

theorem axExponent_zero : axExponent 0 = 0 := by
  norm_num [axExponent]

theorem axExponent_succ (k : ℕ) :
    axExponent (k + 1) = axExponent k + ((2 : ℝ) ^ k)⁻¹ := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold axExponent
  rw [pow_succ]
  field_simp
  ring

theorem axExponent_nonneg (k : ℕ) : 0 ≤ axExponent k := by
  induction k with
  | zero => simp [axExponent_zero]
  | succ k ih =>
      rw [show k + 1 = Nat.succ k from rfl, axExponent_succ]
      positivity

theorem axExponent_le_two (k : ℕ) : axExponent k ≤ 2 := by
  unfold axExponent
  exact sub_le_self _ (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))

theorem axExponent_mono : Monotone axExponent := by
  apply monotone_nat_of_le_succ
  intro k
  rw [axExponent_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by norm_num) _))

noncomputable def axWeight (t : ℝ) (k : ℕ) : ℝ :=
  t⁻¹ ^ axExponent k

theorem axWeight_mono (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    Monotone (axWeight t) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1)
    (axExponent_mono hij)

theorem axWeight_zero (t : ℝ) : axWeight t 0 = 1 := by
  simp [axWeight, axExponent_zero]

theorem axWeight_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    axWeight t k ≤ t⁻¹ ^ (2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) (axExponent_le_two k)

theorem ax_step_degree (p k : ℕ) (hp : p.Prime) :
    2 ^ k ≤ p ^ (k + 1) - p ^ k := by
  have htwo : 2 ^ k ≤ p ^ k := by gcongr; exact hp.two_le
  have htwop : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp.two_le
  have hpower : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
  omega

theorem axWeight_scale (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (p k : ℕ) (hp : p.Prime) (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : t * R ^ (p ^ (k + 1) - p ^ k) =
      r ^ (p ^ (k + 1) - p ^ k)) :
    R * axWeight t k ≤ r * axWeight t (k + 1) := by
  let d := p ^ (k + 1) - p ^ k
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (by omega : 0 < (2:ℕ)) _) (ax_step_degree p k hp)
  have hq : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdreal : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast ax_step_degree p k hp
  have hinv : (d : ℝ)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ hq hdreal
  have hb : t⁻¹ ^ ((d : ℝ)⁻¹) ≤ t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ht).mpr ht1) hinv
  have hformula : R = r * t⁻¹ ^ ((d : ℝ)⁻¹) :=
    real_radius_scale t r R ht hr hR d hd h
  have hwpos : 0 ≤ axWeight t k :=
    Real.rpow_nonneg (inv_nonneg.mpr ht.le) _
  have hwstep : axWeight t (k + 1) =
      axWeight t k * t⁻¹ ^ (((2 : ℝ) ^ k)⁻¹) := by
    unfold axWeight
    rw [axExponent_succ, Real.rpow_add (inv_pos.mpr ht)]
  rw [hformula, hwstep]
  nlinarith [mul_nonneg hr (mul_nonneg hwpos (sub_nonneg.mpr hb))]

/-- Ax's uniform approximation estimate for the actual algebraic closure. -/
theorem ax_uniform_approximation
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (a : Algebraic K) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) :
    ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤
      (‖(p : Algebraic K)‖⁻¹ ^ (2 : ℝ)) * r := by
  let t := ‖(p : Algebraic K)‖
  have ht : 0 < t := by
    change 0 < ‖(p : Algebraic K)‖
    exact norm_pos_iff.mpr (by exact_mod_cast hp.ne_zero)
  have ht1 : t ≤ 1 := hpnorm.le
  exact ax_uniform_approximation_of_bounded_weight K p hp hpnorm
    (axWeight t) (axWeight_mono t ht ht1)
    (by rw [axWeight_zero])
    (fun k r R hr hR h => axWeight_scale t ht ht1 p k hp r R hr hR h)
    (t⁻¹ ^ (2 : ℝ)) (axWeight_bound t ht ht1) a r hr ha

theorem completed_fixed_of_uniform_approximation_local
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]
    (C : ℝ) (hC : 0 ≤ C)
    (hAx : ∀ (a : Algebraic K) (r : ℝ), 0 < r →
      (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ r) →
      ∃ c : K, dist a (algebraMap K (Algebraic K) c) ≤ C*r)
    (x : Completed K)
    (hx : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) :
    ∃ c : K, algebraMap K (Completed K) c=x := by
  have hc : IsClosed (Set.range (algebraMap K (Completed K))) :=
    (algebraMap_isometry K (Completed K)).isClosedEmbedding.isClosed_range
  apply hc.closure_eq ▸ (show x ∈ closure (Set.range (algebraMap K (Completed K))) from ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε/(2*C+1)
  have hden : 0 < 2*C+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have heq : δ*(2*C+1)=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ σ : Algebraic K ≃ₐ[K] Algebraic K, dist a (σ a) ≤ 2*δ := by
    intro σ
    have he : dist (x : Completed K) ((σ a : Algebraic K) : Completed K) =
        dist x (a : Completed K) := by
      have hh := (completedGaloisAut_isometry K σ).dist_eq x (a : Completed K)
      simpa only [hx σ, completedGaloisAut_coe] using hh
    have ht := dist_triangle (a : Completed K) x ((σ a : Algebraic K) : Completed K)
    rw [UniformSpace.Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completed K) x] at ht
    linarith
  obtain ⟨c,hc⟩ := hAx a (2*δ) (by positivity) hdisp
  refine ⟨algebraMap K (Completed K) c, ⟨c,rfl⟩, ?_⟩
  have hc' : dist (a : Completed K) (algebraMap K (Completed K) c) ≤ C*(2*δ) := by
    rw [IsScalarTower.algebraMap_apply K (Algebraic K) (Completed K)]
    change dist (a : Completed K) (((algebraMap K (Algebraic K)) c : Algebraic K) : Completed K) ≤ _
    simpa only [UniformSpace.Completion.dist_eq] using hc
  have ht := dist_triangle x (a : Completed K) (algebraMap K (Completed K) c)
  nlinarith

/-- The base field is precisely the fixed locus in the completed algebraic closure. -/
theorem completed_fixed_iff_base_via_ax
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Algebraic K)‖ < 1)
    (x : Completed K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) ↔
      ∃ c : K, algebraMap K (Completed K) c=x := by
  let C : ℝ := ‖(p : Algebraic K)‖⁻¹ ^ (2 : ℝ)
  constructor
  · intro hx
    apply completed_fixed_of_uniform_approximation_local K C
    · dsimp [C]
      exact Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
    · intro a r hr ha
      exact ax_uniform_approximation K p hp hpnorm a r hr.le ha
    · exact hx
  · rintro ⟨c,rfl⟩ σ
    exact completedGaloisAut_algebraMap K σ c

/-- The completed fixed-field result with the hypotheses of NT-0133. -/
theorem completed_fixed_iff_base_via_ax_fact
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    (x : Completed K) :
    (∀ σ : Algebraic K ≃ₐ[K] Algebraic K, completedGaloisAut K σ x=x) ↔
      ∃ c : K, algebraMap K (Completed K) c=x := by
  apply completed_fixed_iff_base_via_ax K p (Fact.out : p.Prime)
  have hnorm : ‖(p : Algebraic K)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K (Algebraic K)) p,
      norm_algebraMap']
  rw [hnorm]
  exact (Fact.out : ‖(p : K)‖ < 1)

end LeanNTBench.PAdicHodge.GeneralBase


namespace NT0113Scratch

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [IsGalois K Ω]

theorem open_fixedField_finite
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (hclosed : IsClosed (H : Set (Ω ≃ₐ[K] Ω)))
    (hopen : IsOpen (H : Set (Ω ≃ₐ[K] Ω))) :
    Module.Finite K (IntermediateField.fixedField H) := by
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  have hopen' : IsOpen ((IntermediateField.fixedField H).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) := by simpa only [hfix] using hopen
  exact (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp hopen'

end NT0113Scratch

namespace NT0113FieldMap

variable {K Ω C : Type*} [Field K] [Field Ω] [Field C]
  [Algebra K Ω] [Algebra K C]

theorem mapped_finite (L : IntermediateField K Ω) (f : Ω →ₐ[K] C)
    [Module.Finite K L] : Module.Finite K (L.map f) :=
  LinearEquiv.finiteDimensional (IntermediateField.equivMap L f).toLinearEquiv

end NT0113FieldMap

namespace NT0113MappedFixed

variable {K Ω C : Type*} [Field K] [Field Ω] [Field C]
  [Algebra K Ω] [Algebra Ω C] [Algebra K C] [IsScalarTower K Ω C]
  [IsGalois K Ω]
  [MulSemiringAction (Ω ≃ₐ[K] Ω) C]

theorem open_mapped_fixed_finite
    (H : Subgroup (Ω ≃ₐ[K] Ω))
    (hclosed : IsClosed (H : Set (Ω ≃ₐ[K] Ω)))
    (hopen : IsOpen (H : Set (Ω ≃ₐ[K] Ω)))
    (hcompat : ∀ (g : Ω ≃ₐ[K] Ω) (a : Ω),
      g • (algebraMap Ω C a) = algebraMap Ω C (g a)) :
    ∃ Lsub : IntermediateField K C,
      (Lsub : Set C) = {x | x ∈ Set.range (algebraMap Ω C) ∧
        ∀ g ∈ H, g • x = x} ∧ Module.Finite K Lsub := by
  let f : Ω →ₐ[K] C := IsScalarTower.toAlgHom K Ω C
  let Lsub : IntermediateField K C := (IntermediateField.fixedField H).map f
  haveI : Module.Finite K (IntermediateField.fixedField H) :=
    NT0113Scratch.open_fixedField_finite H hclosed hopen
  haveI : Module.Finite K Lsub := NT0113FieldMap.mapped_finite _ f
  refine ⟨Lsub, ?_, inferInstance⟩
  ext x
  simp only [Lsub, IntermediateField.coe_map, Set.mem_image,
    Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    intro g hg
    change g • (algebraMap Ω C a) = algebraMap Ω C a
    rw [hcompat]
    exact congrArg (algebraMap Ω C)
      ((IntermediateField.mem_fixedField_iff (H := H) a).mp ha g hg)
  · rintro ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_, rfl⟩
    apply (IntermediateField.mem_fixedField_iff (H := H) a).mpr
    intro g hg
    apply (algebraMap Ω C).injective
    rw [← hcompat]
    exact ha g hg

end NT0113MappedFixed

namespace NT0113FiniteClosed

variable {K C : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedField C] [NormedAlgebra K C]

theorem finite_intermediateField_closed (L : IntermediateField K C)
    [Module.Finite K L] : IsClosed (L : Set C) := by
  have hclosed := Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  exact hclosed

end NT0113FiniteClosed

namespace NT0113Topological

variable {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X]

def fixedSet (H : Subgroup G) : Set X :=
  {x | ∀ g ∈ H, g • x = x}

theorem fixedSet_closed (H : Subgroup G) : IsClosed (fixedSet H : Set X) := by
  have hset : fixedSet H = ⋂ g : H, {x : X | (g : G) • x = x} := by
    ext x
    simp [fixedSet]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul (g : G)) continuous_id

theorem closure_fixed_intersection (H : Subgroup G) (A : Set X) :
    closure (A ∩ fixedSet H) ∩ A = A ∩ fixedSet H := by
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hx.2, ?_⟩
    have hsub : closure (A ∩ fixedSet H) ⊆ fixedSet H :=
      closure_minimal (Set.inter_subset_right) (fixedSet_closed H)
    exact hsub hx.1
  · intro x hx
    exact ⟨subset_closure hx, hx.1⟩

theorem closure_fixed_subset (H : Subgroup G) (A : Set X) :
    closure (A ∩ fixedSet H) ⊆ fixedSet H :=
  closure_minimal Set.inter_subset_right (fixedSet_closed H)

end NT0113Topological

namespace NT0113RelativeApproximation

open UniformSpace

variable {Ω G : Type*} [NormedField Ω] [Group G] [MulAction G Ω]
  [UniformContinuousConstSMul G Ω]

theorem completed_fixed_subset_closure
    (H : Subgroup G) (C : ℝ) (hC : 0 ≤ C)
    (hisom : ∀ g : G,
      Isometry (fun x : Completion Ω => g • x))
    (happrox : ∀ (a : Ω) (r : ℝ), 0 < r →
      (∀ g ∈ H, dist a (g • a) ≤ r) →
      ∃ b : Ω, (∀ g ∈ H, g • b = b) ∧ dist a b ≤ C * r)
    (x : Completion Ω) (hx : ∀ g ∈ H, g • x = x) :
    x ∈ closure ((fun a : Ω => (a : Completion Ω)) ''
      {a : Ω | ∀ g ∈ H, g • a = a}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (2 * C + 1)
  have hden : 0 < 2 * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨a, ha⟩ := Completion.denseRange_coe.exists_dist_lt x hδ
  have hdisp : ∀ g ∈ H, dist a (g • a) ≤ 2 * δ := by
    intro g hg
    have he : dist x ((g • a : Ω) : Completion Ω) =
        dist x (a : Completion Ω) := by
      have hh := (hisom g).dist_eq x (a : Completion Ω)
      simpa only [hx g hg, ← Completion.coe_smul] using hh
    have ht := dist_triangle (a : Completion Ω) x ((g • a : Ω) : Completion Ω)
    rw [Completion.dist_eq] at ht
    rw [he, dist_comm (a : Completion Ω) x] at ht
    linarith
  obtain ⟨b, hb, hnear⟩ := happrox a (2 * δ) (by positivity) hdisp
  refine ⟨(b : Completion Ω), ⟨b, hb, rfl⟩, ?_⟩
  have hnear' : dist (a : Completion Ω) (b : Completion Ω) ≤ C * (2 * δ) := by
    simpa only [Completion.dist_eq] using hnear
  have ht := dist_triangle x (a : Completion Ω) (b : Completion Ω)
  dsimp [δ] at *
  nlinarith [div_mul_cancel₀ ε (ne_of_gt hden)]

end NT0113RelativeApproximation

namespace NT0113CompletedFixedField

variable {K Ω C : Type*} [Field K] [Field Ω] [NontriviallyNormedField C]
  [CompleteSpace C] [Algebra K Ω] [Algebra Ω C] [Algebra K C]
  [IsScalarTower K Ω C]

noncomputable def closedField (L : IntermediateField K Ω) : Subfield C :=
  ((L.map (IsScalarTower.toAlgHom K Ω C)).toSubfield).topologicalClosure

theorem closedField_isClosed (L : IntermediateField K Ω) :
    IsClosed (closedField (C := C) L : Set C) :=
  Subfield.isClosed_topologicalClosure _

noncomputable instance closedField_complete (L : IntermediateField K Ω) :
    CompleteSpace (closedField (C := C) L) :=
  (closedField_isClosed L).completeSpace_coe

theorem algebraic_fixed_mem_closedField (L : IntermediateField K Ω)
    (a : L) : algebraMap Ω C a ∈ closedField (C := C) L := by
  apply Subfield.le_topologicalClosure
  change algebraMap Ω C a ∈ L.map (IsScalarTower.toAlgHom K Ω C)
  exact (IntermediateField.map_mem_map (S := L)
    (IsScalarTower.toAlgHom K Ω C)).mpr a.2

end NT0113CompletedFixedField

namespace NT0113BaseChange

variable {K Ω C : Type*} [Field K] [Field Ω] [NontriviallyNormedField C]
  [CompleteSpace C] [Algebra K Ω] [Algebra Ω C] [Algebra K C]
  [IsScalarTower K Ω C] [Algebra.IsAlgebraic K Ω]
  [IsAlgClosed Ω]

private noncomputable abbrev F (L : IntermediateField K Ω) :=
  NT0113CompletedFixedField.closedField (C := C) L

/- The completed fixed field F lives inside C, while Ω need not contain F.
For the relative Ax argument one must form the algebraic closure of F
*inside C* and identify its absolute Galois group with H. -/

end NT0113BaseChange

namespace NT0113FiniteLayer

variable {K Ω : Type*} [Field K] [NormedField Ω] [Algebra K Ω]
  [IsGalois K Ω]

/-- For one algebraic element, adjoining the fixing subgroup of a finite normal
layer to `H` produces an open supergroup with exactly the same orbit on that
element.  This is the finite-layer reduction used in the relative Ax argument. -/
theorem exists_open_supergroup_same_orbit
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (a : Ω) :
    ∃ U : Subgroup (Ω ≃ₐ[K] Ω),
      H ≤ U ∧ IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧
      ∀ u ∈ U, ∃ h ∈ H, u • a = h • a := by
  let A : IntermediateField K Ω := IntermediateField.adjoin K ({a} : Set Ω)
  let E : IntermediateField K Ω := IntermediateField.normalClosure K A Ω
  let N : Subgroup (Ω ≃ₐ[K] Ω) := E.fixingSubgroup
  let U : Subgroup (Ω ≃ₐ[K] Ω) := H ⊔ N
  have hAfin : FiniteDimensional K A :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  letI : FiniteDimensional K A := hAfin
  have hEfin : FiniteDimensional K E :=
    normalClosure.is_finiteDimensional K A Ω
  letI : FiniteDimensional K E := hEfin
  haveI : Normal K E := normalClosure.normal K A Ω
  haveI : N.Normal := by
    dsimp only [N]
    infer_instance
  refine ⟨U, le_sup_left, ?_, ?_⟩
  · exact Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen
  · intro u hu
    obtain ⟨h, hh, n, hn, hnu⟩ :=
      (Subgroup.mem_sup_of_normal_right (s := H) (t := N)).mp hu
    refine ⟨h, hh, ?_⟩
    rw [← hnu]
    change h (n a) = h a
    congr 1
    apply (mem_fixingSubgroup_iff (Ω ≃ₐ[K] Ω)).mp hn
    exact IntermediateField.le_normalClosure A
      (IntermediateField.subset_adjoin K ({a} : Set Ω) (Set.mem_singleton a))

/-- A uniform approximation theorem for open subgroups automatically extends
to arbitrary subgroups.  The proof uses a finite normal layer adapted to the
single algebraic element being approximated. -/
theorem relative_uniform_approximation_of_open
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (C : ℝ)
    (hopenApprox : ∀ (U : Subgroup (Ω ≃ₐ[K] Ω)),
      IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → ∀ (a : Ω) (r : ℝ),
      (∀ u ∈ U, dist a (u • a) ≤ r) →
      ∃ b : Ω, (∀ u ∈ U, u • b = b) ∧ dist a b ≤ C * r) :
    ∀ (a : Ω) (r : ℝ),
      (∀ h ∈ H, dist a (h • a) ≤ r) →
      ∃ b : Ω, (∀ h ∈ H, h • b = b) ∧ dist a b ≤ C * r := by
  intro a r ha
  obtain ⟨U, hHU, hUopen, horbit⟩ := exists_open_supergroup_same_orbit H a
  obtain ⟨b, hbU, hdist⟩ := hopenApprox U hUopen a r (by
    intro u hu
    obtain ⟨h, hh, heq⟩ := horbit u hu
    rw [heq]
    exact ha h hh)
  exact ⟨b, fun h hh => hbU h (hHU hh), hdist⟩

end NT0113FiniteLayer

namespace NT0113AxTransport

open LeanNTBench.PAdicHodge.GeneralBase

variable (F Ω : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
  [CompleteSpace F] [CharZero F]
  [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω]
  [IsAlgClosed Ω]

noncomputable def algebraicEquiv : Algebraic F ≃ₐ[F] Ω :=
  letI : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  letI : IsAlgClosure F (Algebraic F) := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equiv F (Algebraic F) Ω

theorem algebraicEquiv_isometry : Isometry (algebraicEquiv F Ω) := by
  apply AddMonoidHomClass.isometry_of_norm (algebraicEquiv F Ω)
  intro x
  rw [NormedAlgebra.norm_eq_spectralNorm F (algebraicEquiv F Ω x),
    NormedAlgebra.norm_eq_spectralNorm F x]
  simp only [spectralNorm, minpoly.algEquiv_eq]

theorem ax_uniform_approximation
    (p : ℕ) (hp : p.Prime) (hpnorm : ‖(p : Ω)‖ < 1)
    (a : Ω) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ σ : Ω ≃ₐ[F] Ω, dist a (σ a) ≤ r) :
    ∃ c : F, dist a (algebraMap F Ω c) ≤
      (‖(p : Ω)‖⁻¹ ^ (2 : ℝ)) * r := by
  let e := algebraicEquiv F Ω
  have he : Isometry e := algebraicEquiv_isometry F Ω
  have hpnorm' : ‖(p : Algebraic F)‖ < 1 := by
    simpa only [← map_natCast e p, he.norm_map_of_map_zero (map_zero e)] using hpnorm
  have ha' : ∀ σ : Algebraic F ≃ₐ[F] Algebraic F,
      dist (e.symm a) (σ (e.symm a)) ≤ r := by
    intro σ
    have h := ha (e.symm.trans (σ.trans e))
    have h' : dist (e (e.symm a)) (e (σ (e.symm a))) ≤ r := by
      simpa only [AlgEquiv.trans_apply, e.apply_symm_apply] using h
    simpa only [he.dist_eq] using h'
  obtain ⟨c, hc⟩ :=
    LeanNTBench.PAdicHodge.GeneralBase.ax_uniform_approximation
      F p hp hpnorm' (e.symm a) r hr ha'
  refine ⟨c, ?_⟩
  have hnorm : ‖(p : Algebraic F)‖ = ‖(p : Ω)‖ := by
    simpa only [map_natCast e p] using (he.norm_map_of_map_zero (map_zero e) (p : Algebraic F)).symm
  have hc' : dist (e (e.symm a)) (e ((algebraMap F (Algebraic F)) c)) ≤
      (‖(p : Algebraic F)‖⁻¹ ^ (2 : ℝ)) * r := by
    simpa only [he.dist_eq] using hc
  simpa only [e.apply_symm_apply, e.commutes, hnorm] using hc'

end NT0113AxTransport
namespace NT0113AxTransport

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

theorem open_subgroup_ax_approximation
    (U : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    (hU : IsOpen (U : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)))
    (a : PadicAlgCl p) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ u ∈ U, dist a (u • a) ≤ r) :
    ∃ b : PadicAlgCl p, (∀ u ∈ U, u • b = b) ∧
      dist a b ≤ (‖(p : PadicAlgCl p)‖⁻¹ ^ (2 : ℝ)) * r := by
  let F := IntermediateField.fixedField U
  have hclosed : IsClosed (U : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) :=
    OpenSubgroup.isClosed ⟨U, hU⟩
  have hfix : F.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, hclosed⟩
  haveI : Module.Finite K F := NT0113Scratch.open_fixedField_finite U hclosed hU
  haveI : NormedAlgebra ℚ_[p] K := inferInstance
  haveI : IsUniformAddGroup K := IsUniformAddGroup.comap K.val
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let hCK : CompleteSpace K := inferInstance
  haveI : IsScalarTower ℚ_[p] K (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact rfl
  haveI : NormedAlgebra K (PadicAlgCl p) :=
    { (inferInstance : Algebra K (PadicAlgCl p)) with
      norm_smul_le := by
        intro x y
        change ‖(x : PadicAlgCl p) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        refine ⟨algebraMap K F x, ?_⟩
        simpa using hx }
  haveI : NormedAlgebra K F :=
    { (inferInstance : Algebra K F) with
      norm_smul_le := by
        intro x y
        change ‖(algebraMap K F x) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  haveI : ContinuousMul F := continuousMul_induced (SubsemiringClass.subtype F)
  haveI : IsUniformAddGroup F := IsUniformAddGroup.comap F.val
  haveI : ContinuousSMul K F := continuousSMul_of_algebraMap K F (by
    change Continuous (fun x : K => (⟨(x : PadicAlgCl p), F.algebraMap_mem x⟩ : F))
    exact (continuous_subtype_val : Continuous (fun x : K => (x : PadicAlgCl p))).subtype_mk _)
  let hCS : ContinuousSMul K F := inferInstance
  haveI : CompleteSpace F := by
    exact @FiniteDimensional.complete K F _ hCK _ _ _ _ _ hCS _
  letI : NormedAlgebra F (PadicAlgCl p) :=
    { (inferInstance : Algebra F (PadicAlgCl p)) with
      norm_smul_le := by
        intro x y
        change ‖(x : PadicAlgCl p) * y‖ ≤ ‖x‖ * ‖y‖
        rw [norm_mul]
        rfl }
  haveI : IsScalarTower K F (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact rfl
  haveI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let hUK : IsUltrametricDist K := inferInstance
  haveI : IsUltrametricDist F := @IsUltrametricDist.of_normedAlgebra K F _ _ _ hUK
  let hUF : IsUltrametricDist F := inferInstance
  let hTower : IsScalarTower K F (PadicAlgCl p) := inferInstance
  let hNF : NontriviallyNormedField F := inferInstance
  let hCF : CompleteSpace F := inferInstance
  let hAF : Algebra.IsAlgebraic F (PadicAlgCl p) := inferInstance
  let hNO : NormedAlgebra F (PadicAlgCl p) := inferInstance
  have hpnorm : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,
      norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ :=
    @NT0113AxTransport.ax_uniform_approximation F (PadicAlgCl p)
      hNF hUF hCF inferInstance inferInstance hNO hAF inferInstance
      p (Fact.out : p.Prime) hpnorm a r hr (by
        intro σ
        let τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := σ.restrictScalars K
        have hτ : τ ∈ U := by
          rw [← hfix]
          apply (mem_fixingSubgroup_iff (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)).mpr
          intro x hx
          simpa only [τ, AlgEquiv.smul_def] using σ.commutes ⟨x, hx⟩
        simpa only [τ, AlgEquiv.smul_def] using ha τ hτ)
  refine ⟨algebraMap F (PadicAlgCl p) c, ?_, hc⟩
  intro u hu
  exact ((mem_fixingSubgroup_iff (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)).mp
    (show u ∈ F.fixingSubgroup by simpa only [hfix] using hu))
      (algebraMap F (PadicAlgCl p) c) c.2

end NT0113AxTransport

namespace BrinonConrad_Prop_2_1_2


namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

section BrinonConrad_2_2_7
noncomputable section
open scoped NNReal
namespace PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- `PadicAlgCl p` is algebraic over the intermediate field `K`. -/
instance isAlgebraic_algClosure_over_K : Algebra.IsAlgebraic K (PadicAlgCl p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)

/-- `C_K = \widehat{\overline K}`, the `p`-adic complex field of `K` (defeq `ℂ_[p]`).
The `K`-algebra structure, scalar towers, norm, completeness, and algebraic closedness
all come from Mathlib's `ℂ_[p]` (`Mathlib/NumberTheory/Padics/Complex.lean`). -/
abbrev CK := ℂ_[p]

omit [FiniteDimensional ℚ_[p] K] in
/-- `G_K = Gal(\overline K / K)`, the absolute Galois group of `K`. -/
abbrev GK := PadicAlgCl p ≃ₐ[K] PadicAlgCl p

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
/-- Each `σ : G_K` is an isometry of `\overline K` (it preserves the spectral norm). -/
theorem isometry_smul (σ : GK p K) : Isometry (fun x : PadicAlgCl p => σ • x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm, AlgEquiv.smul_def]
  rw [← map_sub, ← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) (x - y)).symm

variable (p K)

instance uniformContinuousConstSMulGK : UniformContinuousConstSMul (GK p K) (PadicAlgCl p) :=
  ⟨fun σ => (isometry_smul σ).uniformContinuous⟩

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
theorem smul_coe (σ : GK p K) (x : PadicAlgCl p) :
    σ • (x : CK p) = ((σ • x : PadicAlgCl p) : CK p) :=
  (UniformSpace.Completion.coe_smul σ x).symm

variable (p K)

/-- The Galois action of `G_K` on `C_K`, extending the action on `\overline K`. -/
instance mulSemiringActionGK : MulSemiringAction (GK p K) (CK p) :=
  { (inferInstance : DistribMulAction (GK p K) (CK p)) with
    smul_one := fun σ => by
      rw [show (1 : CK p) = ((1 : PadicAlgCl p) : CK p) from rfl,
        smul_coe σ (1 : PadicAlgCl p), smul_one σ]
    smul_mul := fun σ a b => by
      refine UniformSpace.Completion.induction_on₂ a b (isClosed_eq ?_ ?_) ?_
      · exact (continuous_const_smul σ).comp (continuous_fst.mul continuous_snd)
      · exact (continuous_fst.const_smul σ).mul (continuous_snd.const_smul σ)
      · intro x y
        rw [← UniformSpace.Completion.coe_mul, smul_coe σ (x * y),
          smul_coe σ x, smul_coe σ y, smul_mul' σ x y,
          UniformSpace.Completion.coe_mul] }

variable {p K}

omit [FiniteDimensional ℚ_[p] K] in
variable (p K)
end PadicField
end
end BrinonConrad_2_2_7
section BrinonConrad_2_1_2
open PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [prop:2.1.2] Let `H` be a closed subgroup of `G_K`. Then `C_K^H` is the completion
`\widehat L` of `L = \overline K^H` for the valuation `v`. In particular, if `H` is open
then `C_K^H` is the finite extension `L = \overline K^H` of `K`, and `\widehat L ∩ \overline K = L`.

Constructed pinning (see module docstring): `K` a finite intermediate field of
`PadicAlgCl p = \overline{ℚ_p}`; `CK p = C_K = \widehat{\overline K}` (defeq `ℂ_[p]`);
`G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` carries the Krull topology and acts
isometrically on `CK p` via the constructed `mulSemiringActionGK`; `\overline K` is the
image of `PadicAlgCl p` in `CK p`; `H` a Krull-closed subgroup.
Conclusion: the fixed set `C_K^H` equals the topological closure of `L = Kbar^H`, with
`closure L ∩ Kbar = L`; and if `H` is moreover open then no completion is needed
(`C_K^H = L`) and `L` is the carrier of a finite extension of `K` inside `CK p`. -/
theorem prop_2_1_2
    (H : Subgroup (GK p K))
    (hH : IsClosed (H : Set (GK p K))) :
    let CKH : Set (CK p) := { x | ∀ g ∈ H, g • x = x }
    let L : Set (CK p) := { x | x ∈ Set.range ((↑) : PadicAlgCl p → CK p) ∧ ∀ g ∈ H, g • x = x }
    -- `C_K^H = \widehat L` and `\widehat L ∩ \overline K = L`:
    (CKH = closure L ∧ closure L ∩ Set.range ((↑) : PadicAlgCl p → CK p) = L) ∧
    -- if `H` is open then `C_K^H` is the finite extension `\overline K^H` of `K`:
    (IsOpen (H : Set (GK p K)) →
      CKH = L ∧
      ∃ Lsub : IntermediateField K (CK p), (Lsub : Set (CK p)) = L ∧ Module.Finite K Lsub) := by
  let C : ℝ := ‖(p : PadicAlgCl p)‖⁻¹ ^ (2 : ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
  have hApprox : ∀ (a : PadicAlgCl p) (r : ℝ),
      (∀ g ∈ H, dist a (g • a) ≤ r) →
      ∃ b : PadicAlgCl p, (∀ g ∈ H, g • b = b) ∧ dist a b ≤ C * r := by
    apply NT0113FiniteLayer.relative_uniform_approximation_of_open H C
    intro U hU a r ha
    have hr : 0 ≤ r := by
      have h := ha 1 U.one_mem
      simpa using h
    exact NT0113AxTransport.open_subgroup_ax_approximation p K U hU a r hr ha
  have hIsom : ∀ g : GK p K, Isometry (fun x : CK p => g • x) := by
    intro g
    refine Isometry.of_dist_eq fun x y => ?_
    refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq ?_ ?_) ?_
    · exact (continuous_const_smul g |>.comp continuous_fst).dist
        (continuous_const_smul g |>.comp continuous_snd)
    · exact continuous_fst.dist continuous_snd
    · intro a b
      simpa only [smul_coe, UniformSpace.Completion.dist_eq] using
        (isometry_smul (p := p) (K := K) g).dist_eq a b
  let CKH : Set (CK p) := {x | ∀ g ∈ H, g • x = x}
  let L : Set (CK p) :=
    {x | x ∈ Set.range ((↑) : PadicAlgCl p → CK p) ∧ ∀ g ∈ H, g • x = x}
  have hLform : ((fun a : PadicAlgCl p => (a : CK p)) ''
      {a : PadicAlgCl p | ∀ g ∈ H, g • a = a}) = L := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, fun g hg => by
        simpa only [smul_coe] using congrArg (fun z : PadicAlgCl p => (z : CK p)) (ha g hg)⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      refine ⟨a, ?_, rfl⟩
      intro g hg
      apply UniformSpace.Completion.coe_injective
      simpa only [smul_coe] using ha g hg
  have hMain : CKH = closure L := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' := NT0113RelativeApproximation.completed_fixed_subset_closure
        H C hC hIsom (fun a r _ ha => hApprox a r ha) x hx
      rw [hLform] at hx'
      exact hx'
    · have hclosed : IsClosed CKH := by
        have heq : CKH = ⋂ g : H, {x : CK p | (g : GK p K) • x = x} := by
          ext x
          simp [CKH]
        rw [heq]
        exact isClosed_iInter fun g => isClosed_eq
          (continuous_const_smul (g : GK p K)) continuous_id
      apply closure_minimal
      · intro x hx
        exact hx.2
      · exact hclosed
  change (CKH = closure L ∧ closure L ∩ Set.range ((↑) : PadicAlgCl p → CK p) = L) ∧
    (IsOpen (H : Set (GK p K)) → CKH = L ∧
      ∃ Lsub : IntermediateField K (CK p), (Lsub : Set (CK p)) = L ∧ Module.Finite K Lsub)
  constructor
  · refine ⟨hMain, ?_⟩
    rw [← hMain]
    ext x
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, hrange⟩
      exact ⟨hrange, hx⟩
    · rintro ⟨hrange, hx⟩
      exact ⟨hx, hrange⟩
  · intro hOpen
    obtain ⟨Lsub, hLsub, hFinite⟩ :=
      NT0113MappedFixed.open_mapped_fixed_finite (C := CK p) H hH hOpen (by
        intro g a
        change g • (a : CK p) = ((g a : PadicAlgCl p) : CK p)
        exact smul_coe g a)
    haveI : Module.Finite K Lsub := hFinite
    letI : NormedAlgebra ℚ_[p] K := inferInstance
    letI : IsUniformAddGroup K := IsUniformAddGroup.comap K.val
    letI : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
    let hCK : CompleteSpace K := inferInstance
    letI : ContinuousSMul K (CK p) := continuousSMul_of_algebraMap K (CK p) (by
      change Continuous (fun x : K => ((x : PadicAlgCl p) : CK p))
      exact (UniformSpace.Completion.continuous_coe (PadicAlgCl p) :
        Continuous ((↑) : PadicAlgCl p → CK p)).comp
          (continuous_subtype_val : Continuous (fun x : K => (x : PadicAlgCl p))))
    let hCS : ContinuousSMul K (CK p) := inferInstance
    have hLsub' : (Lsub : Set (CK p)) = L := by
      simpa only [L] using hLsub
    have hLclosed : IsClosed L := by
      rw [← hLsub']
      exact @Submodule.closed_of_finiteDimensional K (CK p) _ hCK _ _ _ _ hCS _
        Lsub.toSubalgebra.toSubmodule _
    refine ⟨?_, Lsub, hLsub', hFinite⟩
    rw [hMain, hLclosed.closure_eq]

end BrinonConrad_2_1_2

end PAdicHodge.Section02

end BrinonConrad_Prop_2_1_2

#print axioms BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.prop_2_1_2

namespace NT0118Development

open scoped Pointwise
open scoped TensorProduct
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]

private abbrev A := LeanNTBench.PAdicHodge.padicClosureIntegers p
private abbrev G := PadicAlgCl p ≃ₐ[K] PadicAlgCl p

/- Adapted from NT0110CyclotomicFixedField.character_eq_periodCyclotomicCharacter
   in solutions/BrinonConrad_Thm_2_4_11.lean. -/
theorem pinned_character_eq_actual
    (χ : G p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : G p K) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
          g • ζ = ζ ^ k) :
    χ = LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) :=
        ZMod.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
  | succ n =>
      let ζ := LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot p (n + 1)
      let a := ((χ g : ℤ_[p]).toZModPow (n + 1)).val
      let b := (PadicInt.toZModPow (n + 1)
        (LeanNTBench.PAdicHodge.Fontaine.periodCyclotomicCharacter p K g : ℤ_[p])).val
      have haCong : ((χ g : ℤ_[p]) - (a : ℤ_[p])) ∈
          Ideal.span {((p : ℤ_[p]) ^ (n + 1))} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr (by
          change (χ g : ℤ_[p]).toZModPow (n + 1) =
            ((a : ℤ_[p]).toZModPow (n + 1))
          apply ZMod.val_injective
          rw [map_natCast]
          change ((χ g : ℤ_[p]).toZModPow (n + 1)).val =
            ((a : ZMod (p ^ (n + 1)))).val
          rw [ZMod.val_cast_of_lt]
          exact ZMod.val_lt _)
      have ha : g • ζ = ζ ^ a :=
        hχ_cyclo (n + 1) ζ
          (LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot_primitive p (n + 1))
          g a haCong
      have hb : g • ζ = ζ ^ b :=
        LeanNTBench.PAdicHodge.Fontaine.galois_cyclotomicRoot p K g (n + 1)
      have hab : a = b :=
        (LeanNTBench.PAdicHodge.Fontaine.cyclotomicRoot_primitive p (n + 1)).pow_inj
          (ZMod.val_lt _) (ZMod.val_lt _) (ha.symm.trans hb)
      apply ZMod.val_injective
      exact hab

#print axioms NT0118Development.pinned_character_eq_actual

theorem decomposition_top : (A p).decompositionSubgroup K = ⊤ := by
  apply eq_top_iff.mpr
  intro σ _
  change σ • A p = A p
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change Valued.v (σ⁻¹ x) ≤ 1 ↔ Valued.v x ≤ 1
  have hv : Valued.v (σ⁻¹ x) = Valued.v x := by
    change ‖σ⁻¹ x‖₊ = ‖x‖₊
    apply NNReal.coe_injective
    exact (spectralNorm_eq_of_equiv (σ⁻¹.restrictScalars ℚ_[p]) x).symm
  rw [hv]

theorem inertia_normal :
    (LeanNTBench.PAdicHodge.padicInertia p K).Normal := by
  let D := (A p).decompositionSubgroup K
  have hsurj : Function.Surjective D.subtype := by
    intro g
    refine ⟨⟨g, ?_⟩, rfl⟩
    change g ∈ (A p).decompositionSubgroup K
    rw [decomposition_top p K]
    trivial
  have hnormal : ((A p).inertiaSubgroup K).Normal := by
    change (MonoidHom.ker
      (MulSemiringAction.toRingAut ((A p).decompositionSubgroup K)
        (IsLocalRing.ResidueField (A p)))).Normal
    infer_instance
  exact hnormal.map D.subtype hsurj

#print axioms NT0118Development.inertia_normal

theorem normal_fixed_stable
    {Γ V : Type*} [Group Γ]
    (H : Subgroup Γ) [H.Normal]
    (act : Γ → V → V)
    (hmul : ∀ g h w, act (g * h) w = act g (act h w))
    (w : V) (hw : ∀ h ∈ H, act h w = w)
    (g h : Γ) (hh : h ∈ H) :
    act h (act g w) = act g w := by
  have hi : g⁻¹ * h * g ∈ H := by
    simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem h hh g⁻¹
  have hg : h * g = g * (g⁻¹ * h * g) := by group
  calc
    act h (act g w) = act (h * g) w := (hmul h g w).symm
    _ = act (g * (g⁻¹ * h * g)) w := by rw [hg]
    _ = act g (act (g⁻¹ * h * g) w) := hmul g _ w
    _ = act g w := by rw [hw _ hi]

#print axioms NT0118Development.normal_fixed_stable

theorem open_apply_mem (x : PadicAlgCl p) (S : Set (PadicAlgCl p)) :
    IsOpen {σ : G p K | σ x ∈ S} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun τ => σ * τ) '' (MulAction.stabilizer (G p K) x : Set (G p K)), ?_,
    (Homeomorph.mulLeft σ).isOpen_image.2 (stabilizer_isOpen_of_isIntegral x),
    ⟨1, one_mem _, mul_one σ⟩⟩
  rintro _ ⟨g, hg, rfl⟩
  have hgx : g x = x := hg
  simpa [AlgEquiv.mul_apply, hgx] using hσ

theorem closed_apply_mem (x : PadicAlgCl p) (S : Set (PadicAlgCl p)) :
    IsClosed {σ : G p K | σ x ∈ S} := by
  rw [← isOpen_compl_iff]
  exact open_apply_mem p K x Sᶜ

theorem decomposition_closed :
    IsClosed ((A p).decompositionSubgroup K : Set (G p K)) := by
  have heq : ((A p).decompositionSubgroup K : Set (G p K)) =
      ⋂ x : PadicAlgCl p, {σ : G p K | σ x ∈ A p ↔ x ∈ A p} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    change σ • A p = A p ↔ _
    constructor
    · intro h x
      have hx := congrArg (fun B : ValuationSubring (PadicAlgCl p) => σ x ∈ B) h
      change (σ x ∈ σ • A p) = (σ x ∈ A p) at hx
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hx
      simpa using hx.symm
    · intro h
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      simpa using (h (σ⁻¹ x)).symm
  rw [heq]
  apply isClosed_iInter
  intro x
  by_cases hx : x ∈ A p
  · simpa [hx] using closed_apply_mem p K x (A p : Set (PadicAlgCl p))
  · simpa [hx] using closed_apply_mem p K x (A p : Set (PadicAlgCl p))ᶜ

theorem inertia_closed :
    IsClosed (LeanNTBench.PAdicHodge.padicInertia p K : Set (G p K)) := by
  let D := (A p).decompositionSubgroup K
  have hI : (LeanNTBench.PAdicHodge.padicInertia p K : Set (G p K)) =
      (D : Set (G p K)) ∩
        ⋂ x : A p, {σ : G p K |
          σ (x : PadicAlgCl p) ∈
            {y : PadicAlgCl p | ∃ hy : y ∈ A p,
              IsLocalRing.residue (A p) ⟨y, hy⟩ = IsLocalRing.residue (A p) x}} := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases h with ⟨δ, hδ, rfl⟩
      refine ⟨δ.property, ?_⟩
      intro x
      have hx : ((δ : G p K) (x : PadicAlgCl p)) ∈ A p := by
        have h := ValuationSubring.smul_mem_pointwise_smul
          (δ : G p K) (x : PadicAlgCl p) (A p) x.property
        simpa only [show (δ : G p K) • A p = A p from δ.property] using h
      have : δ ∈ (A p).inertiaSubgroup K := hδ
      have hm := (MonoidHom.mem_ker).mp this
      have he := DFunLike.congr_fun hm (IsLocalRing.residue (A p) x)
      refine ⟨hx, ?_⟩
      simpa [AlgEquiv.smul_def] using he
    · rintro ⟨hD, hfix⟩
      let δ : D := ⟨σ, hD⟩
      refine ⟨δ, ?_, rfl⟩
      change δ ∈ (A p).inertiaSubgroup K
      apply (MonoidHom.mem_ker).mpr
      apply RingEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      have hx := hfix x
      simpa [AlgEquiv.smul_def] using hx.2
  rw [hI]
  apply (decomposition_closed p K).inter
  apply isClosed_iInter
  intro x
  exact closed_apply_mem p K (x : PadicAlgCl p) _

theorem fixedField_image_eq :
    {x : PadicAlgCl p | ∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      g • (x : BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.CK p) =
        (x : BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.CK p)} =
    (LeanNTBench.PAdicHodge.padicMaxUnramified p K : Set (PadicAlgCl p)) := by
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  change (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
    g • (x : ℂ_[p]) = (x : ℂ_[p])) ↔ _
  change (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
    g • (x : ℂ_[p]) = (x : ℂ_[p])) ↔
    x ∈ IntermediateField.fixedField (LeanNTBench.PAdicHodge.padicInertia p K)
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    intro g hg
    apply UniformSpace.Completion.coe_injective
    simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
      AlgEquiv.smul_def] using h g hg
  · intro h g hg
    have hh := h g hg
    simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
      AlgEquiv.smul_def] using congrArg (fun a : PadicAlgCl p => (a : ℂ_[p])) hh

theorem completedUnramified_eq_fixed_scalars :
    (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) =
      {c : ℂ_[p] | ∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K, g • c = c} := by
  let H := LeanNTBench.PAdicHodge.padicInertia p K
  have hH : IsClosed (H : Set (G p K)) := inertia_closed p K
  obtain ⟨hmain, _⟩ :=
    BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.prop_2_1_2 p K H hH
  let L : Set ℂ_[p] :=
    {x | x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ∧ ∀ g ∈ H, g • x = x}
  have hL : L = (LeanNTBench.PAdicHodge.padicMaxUnramifiedImage p K : Set ℂ_[p]) := by
    ext c
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      have ha' : a ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K := by
        have hs : a ∈ {x : PadicAlgCl p | ∀ g ∈ H, g • (x : ℂ_[p]) = (x : ℂ_[p])} := ha
        rw [fixedField_image_eq p K] at hs
        exact hs
      change (a : ℂ_[p]) ∈
        (LeanNTBench.PAdicHodge.padicMaxUnramified p K).map
          (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])
      exact (IntermediateField.map_mem_map (S :=
        LeanNTBench.PAdicHodge.padicMaxUnramified p K)
        (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])).mpr ha'
    · intro hc
      obtain ⟨a, ha, rfl⟩ := hc
      refine ⟨⟨a, rfl⟩, ?_⟩
      have ha' : a ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K := ha
      have hs : a ∈ {x : PadicAlgCl p | ∀ g ∈ H, g • (x : ℂ_[p]) = (x : ℂ_[p])} := by
        rw [fixedField_image_eq p K]
        exact ha'
      simpa only [IsScalarTower.toAlgHom_apply] using hs
  change _ = {c | ∀ g ∈ H, g • c = c}
  have hclose :
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) =
        closure (LeanNTBench.PAdicHodge.padicMaxUnramifiedImage p K : Set ℂ_[p]) := rfl
  rw [hclose, ← hL]
  exact hmain.1.symm

#print axioms NT0118Development.completedUnramified_eq_fixed_scalars

theorem inertia_fixed_scalars_stable
    (c : ℂ_[p])
    (hc : ∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K, h • c = c)
    (g h : G p K)
    (hh : h ∈ LeanNTBench.PAdicHodge.padicInertia p K) :
    h • (g • c) = g • c := by
  letI : (LeanNTBench.PAdicHodge.padicInertia p K).Normal := inertia_normal p K
  have hi : g⁻¹ * h * g ∈ LeanNTBench.PAdicHodge.padicInertia p K := by
    simpa only [inv_inv] using
      (inferInstance : (LeanNTBench.PAdicHodge.padicInertia p K).Normal).conj_mem h hh g⁻¹
  have hg : h * g = g * (g⁻¹ * h * g) := by group
  calc
    h • (g • c) = (h * g) • c := (mul_smul h g c).symm
    _ = (g * (g⁻¹ * h * g)) • c := by rw [hg]
    _ = g • c := by rw [mul_smul, hc _ hi]

theorem completedUnramified_stable
    (g : G p K) (c : ℂ_[p])
    (hc : c ∈ (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p])) :
    g • c ∈ (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) := by
  rw [completedUnramified_eq_fixed_scalars p K] at hc ⊢
  intro h hh
  exact inertia_fixed_scalars_stable p K c hc g h hh

private instance completedUnramified_invariantSubfield :
    IsInvariantSubfield (G p K)
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K).toSubfield where
  smul_mem g x hx := completedUnramified_stable p K g x hx

private instance completedUnramified_action :
    MulSemiringAction (G p K)
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K) where
  smul g x := ⟨g • (x : ℂ_[p]), completedUnramified_stable p K g x x.property⟩
  one_smul x := Subtype.ext (one_smul (G p K) (x : ℂ_[p]))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : ℂ_[p]))
  smul_add g x y := Subtype.ext (smul_add g (x : ℂ_[p]) (y : ℂ_[p]))
  smul_zero g := Subtype.ext (smul_zero g : g • (0 : ℂ_[p]) = 0)
  smul_one g := Subtype.ext (smul_one g : g • (1 : ℂ_[p]) = 1)
  smul_mul g x y := Subtype.ext (smul_mul' g (x : ℂ_[p]) (y : ℂ_[p]))

theorem completedUnramified_action_coe
    (g : G p K)
    (x : LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K) :
    ((g • x : LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K) : ℂ_[p]) =
      g • (x : ℂ_[p]) := rfl

#print axioms NT0118Development.completedUnramified_stable
#print axioms NT0118Development.completedUnramified_action_coe

noncomputable def transportedScalarAction
    {E : Type*} [Field E] [Algebra E ℂ_[p]]
    (hinj : Function.Injective (algebraMap E ℂ_[p]))
    (hstable : ∀ (g : G p K) (a : E),
      ∃ b : E, algebraMap E ℂ_[p] b = g • algebraMap E ℂ_[p] a)
    (g : G p K) (a : E) : E := Classical.choose (hstable g a)

theorem transportedScalarAction_spec
    {E : Type*} [Field E] [Algebra E ℂ_[p]]
    (hinj : Function.Injective (algebraMap E ℂ_[p]))
    (hstable : ∀ (g : G p K) (a : E),
      ∃ b : E, algebraMap E ℂ_[p] b = g • algebraMap E ℂ_[p] a)
    (g : G p K) (a : E) :
    algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g a) =
      g • algebraMap E ℂ_[p] a := Classical.choose_spec (hstable g a)

noncomputable def transportedScalarAction_instance
    {E : Type*} [Field E] [Algebra E ℂ_[p]]
    (hinj : Function.Injective (algebraMap E ℂ_[p]))
    (hstable : ∀ (g : G p K) (a : E),
      ∃ b : E, algebraMap E ℂ_[p] b = g • algebraMap E ℂ_[p] a) :
    MulSemiringAction (G p K) E where
  smul := transportedScalarAction p K hinj hstable
  one_smul a := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable 1 a) =
      algebraMap E ℂ_[p] a
    rw [transportedScalarAction_spec, one_smul]
  mul_smul g h a := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable (g * h) a) =
      algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g
        (transportedScalarAction p K hinj hstable h a))
    rw [transportedScalarAction_spec, transportedScalarAction_spec,
      transportedScalarAction_spec, mul_smul]
  smul_zero g := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g 0) =
      algebraMap E ℂ_[p] 0
    simp [transportedScalarAction_spec]
  smul_add g a b := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g (a + b)) =
      algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g a +
        transportedScalarAction p K hinj hstable g b)
    rw [transportedScalarAction_spec, map_add, smul_add,
      map_add, transportedScalarAction_spec, transportedScalarAction_spec]
  smul_one g := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g 1) =
      algebraMap E ℂ_[p] 1
    simp [transportedScalarAction_spec]
  smul_mul g a b := by
    apply hinj
    change algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g (a * b)) =
      algebraMap E ℂ_[p] (transportedScalarAction p K hinj hstable g a *
        transportedScalarAction p K hinj hstable g b)
    rw [transportedScalarAction_spec, map_mul, smul_mul',
      map_mul, transportedScalarAction_spec, transportedScalarAction_spec]

theorem completedUnramified_supplied_stable
    (E : Type*) [Field E] [Algebra K E] [Algebra E ℂ_[p]]
    [IsScalarTower K E ℂ_[p]]
    (hE : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K E)
    (g : G p K) (a : E) :
    ∃ b : E, algebraMap E ℂ_[p] b = g • algebraMap E ℂ_[p] a := by
  have ha : algebraMap E ℂ_[p] a ∈
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) := by
    rw [← hE]
    exact Set.mem_range_self a
  have hg := completedUnramified_stable p K g _ ha
  rw [← hE] at hg
  exact hg

theorem transportedScalarAction_inertia
    (E : Type*) [Field E] [Algebra K E] [Algebra E ℂ_[p]]
    [IsScalarTower K E ℂ_[p]]
    (hE : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K E)
    (hinj : Function.Injective (algebraMap E ℂ_[p]))
    (g : G p K) (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K)
    (a : E) :
    transportedScalarAction p K hinj
      (completedUnramified_supplied_stable p K E hE) g a = a := by
  apply hinj
  rw [transportedScalarAction_spec]
  have ha : algebraMap E ℂ_[p] a ∈
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) := by
    rw [← hE]
    exact Set.mem_range_self a
  rw [completedUnramified_eq_fixed_scalars p K] at ha
  exact ha g hg

#print axioms NT0118Development.completedUnramified_supplied_stable
#print axioms NT0118Development.transportedScalarAction_inertia

theorem inertia_fixes_carrier
    (F : Type*) [Field F] [Algebra K F] [Algebra F ℂ_[p]]
    [IsScalarTower K F ℂ_[p]]
    (hF : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K F)
    (g : G p K) (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K)
    (a : F) : g • algebraMap F ℂ_[p] a = algebraMap F ℂ_[p] a := by
  have ha : algebraMap F ℂ_[p] a ∈
      (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) := by
    rw [← hF]
    exact Set.mem_range_self a
  rw [completedUnramified_eq_fixed_scalars p K] at ha
  exact ha g hg

#print axioms NT0118Development.inertia_fixes_carrier

theorem finite_stabilizer_fixed_scalars
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L]
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ x : ℂ_[p], x ∈ L → g • x = x) :
    (L : Set ℂ_[p]) = {c : ℂ_[p] | ∀ g ∈ H, g • c = c} := by
  have hHfix : ∀ g : G p K, g ∈ H ↔
      ∀ a : PadicAlgCl p, (a : ℂ_[p]) ∈ L → g a = a := by
    intro g
    rw [hH]
    constructor
    · intro h a ha
      apply UniformSpace.Completion.coe_injective
      simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
        AlgEquiv.smul_def] using h (a : ℂ_[p]) ha
    · intro h c hc
      obtain ⟨a, rfl⟩ := hL hc
      simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
        AlgEquiv.smul_def] using congrArg (fun a : PadicAlgCl p => (a : ℂ_[p])) (h a hc)
  let M : IntermediateField K (PadicAlgCl p) :=
    L.comap (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])
  have hH_eq : H = M.fixingSubgroup := by
    ext g
    rw [hHfix, IntermediateField.mem_fixingSubgroup_iff]
    rfl
  have hclosed : IsClosed (H : Set (G p K)) := by
    rw [hH_eq]
    exact InfiniteGalois.fixingSubgroup_isClosed M
  have hMfinite : Module.Finite K M := by
    apply FiniteDimensional.of_injective
      ((IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p]).toLinearMap.restrict
        (p := M.toSubalgebra.toSubmodule)
        (q := L.toSubalgebra.toSubmodule) ?_)
    · intro x y h
      apply Subtype.ext
      exact (FaithfulSMul.algebraMap_injective (PadicAlgCl p) ℂ_[p])
        (congrArg Subtype.val h)
    · intro x hx
      exact hx
  obtain ⟨hmain, hopen⟩ :=
    BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.prop_2_1_2 p K H hclosed
  letI : Module.Finite K M := hMfinite
  have hopenH : IsOpen (H : Set (G p K)) := by
    rw [hH_eq]
    exact M.fixingSubgroup_isOpen
  have hfixed : {c : ℂ_[p] | ∀ g ∈ H, g • c = c} =
      {c : ℂ_[p] | c ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ∧
        ∀ g ∈ H, g • c = c} := (hopen hopenH).1
  rw [hfixed]
  ext c
  constructor
  · intro hc
    exact ⟨hL hc, fun g hg => (hH g).mp hg c hc⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    have hfix : ∀ g : G p K, g ∈ H → g a = a := by
      intro g hg
      apply UniformSpace.Completion.coe_injective
      simpa only [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe,
        AlgEquiv.smul_def] using ha g hg
    have hM : a ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      rw [IntermediateField.mem_fixedField_iff]
      simpa only [← hH_eq] using hfix
    exact hM

#print axioms NT0118Development.finite_stabilizer_fixed_scalars

/- Adapted from `solutions/BrinonConrad_Prop_6_3_8.lean`, whose
   minimal-relation argument proves linear independence after scalar extension. -/
theorem independent_fixed_vectors
    {F E M ι T : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup M] [Module E M] [Module F M]
    [Fintype ι] [DecidableEq ι]
    (v : ι → M) (hv : LinearIndependent F v)
    (hscalar : ∀ (a : F) (x : M), a • x = (algebraMap F E a) • x)
    (actE : T → E → E) (honeE : ∀ τ, actE τ 1 = 1)
    (act : T → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (actE τ c) • act τ x)
    (hfixedE : ∀ c : E, (∀ τ, actE τ c = c) →
      ∃ k : F, algebraMap F E k = c)
    (hfix : ∀ τ i, act τ (v i) = v i) : LinearIndependent E v := by
  classical
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  suffices hmain : ∀ (s : Finset ι) (c : ι → E),
      (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 from hmain s c hrel i hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel j hj
    by_cases hzero : ∀ k ∈ s, c k = 0
    · exact hzero j hj
    push Not at hzero
    obtain ⟨i, hi, hci⟩ := hzero
    let d : ι → E := fun k => c k * (c i)⁻¹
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
        (∑ k ∈ s, (actE τ (d k)) • v k) = 0 := by
      have h := congrArg (act τ) hdrel
      rw [map_zero, map_sum] at h
      simpa only [hsemi, hfix] using h
    have hdiff (τ : T) : ∀ k ∈ s.erase i, actE τ (d k) = d k := by
      have hsub : (∑ k ∈ s, (actE τ (d k) - d k) • v k) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hrelTrans τ, hdrel, sub_self]
      have hzeroi : (actE τ (d i) - d i) • v i = 0 := by
        rw [hdi, honeE, sub_self, zero_smul]
      have herase : (∑ k ∈ s.erase i, (actE τ (d k) - d k) • v k) = 0 := by
        have hs := Finset.sum_erase_add s (fun k => (actE τ (d k) - d k) • v k) hi
        simpa only [hzeroi, add_zero] using hs.trans hsub
      intro k hk
      exact sub_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k => actE τ (d k) - d k) herase k hk)
    have hfixed (k : ι) (hk : k ∈ s) : ∀ τ : T, actE τ (d k) = d k := by
      intro τ
      by_cases hki : k = i
      · subst k
        simpa [hdi] using honeE τ
      · exact hdiff τ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
    choose q hq using fun k : {k : ι // k ∈ s} =>
      hfixedE (d k) (hfixed k k.property)
    let q' : ι → F := fun k => if hk : k ∈ s then q ⟨k, hk⟩ else 0
    have hq' (k : ι) (hk : k ∈ s) : algebraMap F E (q' k) = d k := by
      simpa [q', hk] using hq ⟨k, hk⟩
    have hqrel : (∑ k ∈ s, q' k • v k) = 0 := by
      calc
        _ = ∑ k ∈ s, (algebraMap F E (q' k)) • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hscalar (q' k) (v k)
        _ = ∑ k ∈ s, d k • v k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hq' k hk]
        _ = 0 := hdrel
    have hqi : q' i = 0 := (linearIndependent_iff'.mp hv) s q' hqrel i hi
    have hdizero : d i = 0 := by rw [← hq' i hi, hqi, map_zero]
    exact False.elim ((one_ne_zero (α := E)) (hdi ▸ hdizero))

#print axioms NT0118Development.independent_fixed_vectors

theorem fullGalois_fixed_scalars :
    ((⊥ : IntermediateField K ℂ_[p]) : Set ℂ_[p]) =
      {c : ℂ_[p] | ∀ g : G p K, g • c = c} := by
  have hle : ((⊥ : IntermediateField K ℂ_[p]) : Set ℂ_[p]) ⊆
      Set.range ((↑) : PadicAlgCl p → ℂ_[p]) := by
    intro c hc
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hc
    refine ⟨algebraMap K (PadicAlgCl p) k, ?_⟩
    exact (IsScalarTower.algebraMap_apply K (PadicAlgCl p) ℂ_[p] k).symm
  have hfix : ∀ g : G p K, g ∈ (⊤ : Subgroup (G p K)) ↔
      ∀ x : ℂ_[p], x ∈ (⊥ : IntermediateField K ℂ_[p]) → g • x = x := by
    intro g
    simp only [Subgroup.mem_top, true_iff]
    intro x hx
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p) ℂ_[p] k]
    change g • ((algebraMap K (PadicAlgCl p) k : PadicAlgCl p) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) k : PadicAlgCl p) : ℂ_[p])
    rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
    exact congrArg (fun a : PadicAlgCl p => (a : ℂ_[p])) (g.commutes k)
  have h := finite_stabilizer_fixed_scalars p K (⊥ : IntermediateField K ℂ_[p])
    hle (⊤ : Subgroup (G p K)) hfix
  simpa only [Subgroup.mem_top, forall_const] using h

#print axioms NT0118Development.fullGalois_fixed_scalars

theorem independent_fullGalois_fixed_vectors
    {W ι : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W] [Fintype ι] [DecidableEq ι]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (v : ι → W) (hv : LinearIndependent K v)
    (hfix : ∀ g i, ρ g (v i) = v i) : LinearIndependent ℂ_[p] v := by
  apply independent_fixed_vectors v hv
    (fun a x => (IsScalarTower.algebraMap_smul ℂ_[p] a x).symm)
    (fun g c => g • c) (fun g => smul_one g) ρ hsemi
  · intro c hc
    have hm : c ∈ (⊥ : IntermediateField K ℂ_[p]) := by
      change c ∈ ((⊥ : IntermediateField K ℂ_[p]) : Set ℂ_[p])
      rw [fullGalois_fixed_scalars p K]
      exact hc
    exact IntermediateField.mem_bot.mp hm
  · exact hfix

#print axioms NT0118Development.independent_fullGalois_fixed_vectors

theorem independent_fullGalois_eigenvectors
    {W ι : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W] [Fintype ι] [DecidableEq ι]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (eig : G p K → ℂ_[p]) (heig : ∀ g, eig g ≠ 0)
    (v : ι → W) (hv : LinearIndependent K v)
    (heigen : ∀ g i, ρ g (v i) = eig g • v i) : LinearIndependent ℂ_[p] v := by
  let ρ' : G p K → W →+ W := fun g =>
    { toFun := fun w => (eig g)⁻¹ • ρ g w
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add, smul_add] }
  apply independent_fullGalois_fixed_vectors p K ρ'
  · intro g c w
    change (eig g)⁻¹ • ρ g (c • w) =
      (g • c) • ((eig g)⁻¹ • ρ g w)
    rw [hsemi, smul_comm]
  · exact hv
  · intro g i
    change (eig g)⁻¹ • ρ g (v i) = v i
    simp [heigen, smul_smul, heig g]

#print axioms NT0118Development.independent_fullGalois_eigenvectors

noncomputable def cyclotomicScalar : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem cyclotomicScalar_zpow_ne_zero
    (u : ℤ_[p]ˣ) (q : ℤ) :
    (cyclotomicScalar p (u : ℤ_[p])) ^ q ≠ 0 := by
  have hu : IsUnit (cyclotomicScalar p (u : ℤ_[p])) :=
    (Units.isUnit u).map (cyclotomicScalar p)
  exact zpow_ne_zero q hu.ne_zero

theorem independent_cyclotomic_eigenvectors
    {W ι : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W] [Fintype ι] [DecidableEq ι]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (v : ι → W) (hv : LinearIndependent K v)
    (heigen : ∀ g i,
      ρ g (v i) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • v i) :
    LinearIndependent ℂ_[p] v := by
  exact independent_fullGalois_eigenvectors p K ρ hsemi
    (fun g => (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q))
    (fun g => cyclotomicScalar_zpow_ne_zero p (χ g) (-q)) v hv heigen

#print axioms NT0118Development.independent_cyclotomic_eigenvectors

theorem injective_of_basis_image_linearIndependent
    {F E D W ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup D] [Module F D] [AddCommGroup W] [Module E W]
    (b : Module.Basis ι F D)
    (f : E ⊗[F] D →ₗ[E] W)
    (hli : LinearIndependent E (fun i => f ((b.baseChange E) i))) :
    Function.Injective f := by
  intro x y hxy
  have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  let b' := b.baseChange E
  have hr : Finsupp.linearCombination E (fun i => f (b' i)) (b'.repr (x - y)) = 0 := by
    change (Finsupp.linearCombination E (f ∘ b')) (b'.repr (x - y)) = 0
    rw [Finsupp.linearCombination_linear_comp]
    simpa only [LinearMap.comp_apply, b'.linearCombination_repr] using hz
  have hli' : LinearIndependent E (fun i => f (b' i)) := by
    simpa only [b', Module.Basis.baseChange_apply] using hli
  have hc : b'.repr (x - y) = 0 := hli'.finsuppLinearCombination_injective (by simpa using hr)
  exact sub_eq_zero.mp (b'.repr.injective (by simpa using hc))

#print axioms NT0118Development.injective_of_basis_image_linearIndependent

/- Adapted from `solutions/BrinonConrad_Prop_6_3_8.lean`: averaging and
   Dedekind independence span a finite Galois semilinear module by invariants. -/
theorem finite_galois_fixed_span
    {F E M : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E]
    [AddCommGroup M] [Module E M]
    (act : (E ≃ₐ[F] E) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x)) :
    Submodule.span E {x : M | ∀ τ, act τ x = x} = ⊤ := by
  classical
  let U : Submodule E M := Submodule.span E {x : M | ∀ τ, act τ x = x}
  have hT (c : E) (x : M) :
      (∑ τ : E ≃ₐ[F] E, (τ c) • act τ x) ∈ U := by
    apply Submodule.subset_span
    intro σ
    rw [map_sum]
    simp_rw [hsemi, ← hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ)
      (fun τ : E ≃ₐ[F] E => (σ (τ c)) • act (σ * τ) x)
      (fun τ : E ≃ₐ[F] E => (τ c) • act τ x)
      (fun τ => rfl)
  apply (Submodule.dualAnnihilator_eq_bot_iff (W := U)).mp
  apply eq_bot_iff.mpr
  intro φ hφ
  have hLI : LinearIndependent E
      (fun τ : E ≃ₐ[F] E => (τ.toAlgHom : E →ₗ[F] E)) := by
    exact (linearIndependent_toLinearMap F E E).comp
      (fun τ : E ≃ₐ[F] E => τ.toAlgHom) AlgEquiv.coe_algHom_injective
  have hzero (x : M) (τ : E ≃ₐ[F] E) : φ (act τ x) = 0 := by
    have hrel : (∑ σ : E ≃ₐ[F] E,
        (φ (act σ x)) • (σ.toAlgHom : E →ₗ[F] E)) = 0 := by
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

#print axioms NT0118Development.finite_galois_fixed_span

theorem finite_galois_descent_surjective
    {F E M D : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E]
    [AddCommGroup M] [Module E M] [Module F M] [IsScalarTower F E M]
    [AddCommGroup D] [Module F D]
    (act : (E ≃ₐ[F] E) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x))
    (emb : D →ₗ[F] M)
    (hfixed : ∀ d τ, act τ (emb d) = emb d)
    (hfull : ∀ x : M, (∀ τ, act τ x = x) → x ∈ Set.range emb)
    (f : E ⊗[F] D →ₗ[E] M)
    (hf : ∀ c d, f (c ⊗ₜ[F] d) = c • emb d) :
    Function.Surjective f := by
  classical
  have hspan : Submodule.span E {x : M | ∀ τ, act τ x = x} ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨d, rfl⟩ := hfull x hx
    refine ⟨(1 : E) ⊗ₜ[F] d, ?_⟩
    simpa only [hf, one_smul]
  rw [finite_galois_fixed_span act hsemi hone hmul] at hspan
  intro x
  exact hspan (Submodule.mem_top)

#print axioms NT0118Development.finite_galois_descent_surjective

theorem finite_galois_descent_bijective
    {F E M D : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E]
    [AddCommGroup M] [Module E M] [Module F M] [IsScalarTower F E M]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (act : (E ≃ₐ[F] E) → M →+ M)
    (hsemi : ∀ τ c x, act τ (c • x) = (τ c) • act τ x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ τ σ x, act (τ * σ) x = act τ (act σ x))
    (emb : D →ₗ[F] M)
    (hemb : Function.Injective emb)
    (hfixed : ∀ d τ, act τ (emb d) = emb d)
    (hfull : ∀ x : M, (∀ τ, act τ x = x) → x ∈ Set.range emb)
    (f : E ⊗[F] D →ₗ[E] M)
    (hf : ∀ c d, f (c ⊗ₜ[F] d) = c • emb d) :
    Function.Bijective f := by
  classical
  refine ⟨?_, finite_galois_descent_surjective act hsemi hone hmul emb hfixed hfull f hf⟩
  let b := Module.Free.chooseBasis F D
  apply injective_of_basis_image_linearIndependent b f
  have hli : LinearIndependent F (fun i => emb (b i)) :=
    b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have hliE : LinearIndependent E (fun i => emb (b i)) :=
    independent_fixed_vectors (fun i => emb (b i)) hli
      (fun a x => (IsScalarTower.algebraMap_smul E a x).symm)
      (fun τ c => τ c) (fun τ => map_one τ) act hsemi
      (fun c hc => (IsGalois.mem_range_algebraMap_iff_fixed c).mpr hc)
      (fun τ i => hfixed (b i) τ)
  simpa only [Module.Basis.baseChange_apply, hf, one_smul] using hliE

#print axioms NT0118Development.finite_galois_descent_bijective

/- Descent through a group whose action on the finite field extension is
   surjective.  The hypothesis `hsame` expresses that the kernel already
   fixes the module under consideration. -/
theorem finite_galois_descent_of_surjective_restriction
    {F E M D Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E] [Group Γ]
    [AddCommGroup M] [Module E M] [Module F M] [IsScalarTower F E M]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (res : Γ →* (E ≃ₐ[F] E)) (hres : Function.Surjective res)
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hsame : ∀ g h, res g = res h → ∀ x, act g x = act h x)
    (emb : D →ₗ[F] M) (hemb : Function.Injective emb)
    (hfixed : ∀ d g, act g (emb d) = emb d)
    (hfull : ∀ x : M, (∀ g, act g x = x) → x ∈ Set.range emb)
    (f : E ⊗[F] D →ₗ[E] M)
    (hf : ∀ c d, f (c ⊗ₜ[F] d) = c • emb d) :
    Function.Bijective f := by
  classical
  let lift : (E ≃ₐ[F] E) → Γ := fun τ => Classical.choose (hres τ)
  have hlift (τ : E ≃ₐ[F] E) : res (lift τ) = τ :=
    Classical.choose_spec (hres τ)
  let act' : (E ≃ₐ[F] E) → M →+ M := fun τ => act (lift τ)
  have hsemi' : ∀ τ c x, act' τ (c • x) = (τ c) • act' τ x := by
    intro τ c x
    simpa only [act', hlift] using hsemi (lift τ) c x
  have hone' : ∀ x, act' 1 x = x := by
    intro x
    exact (hsame (lift 1) 1 (by simpa only [hlift, map_one]) x).trans (hone x)
  have hmul' : ∀ τ σ x, act' (τ * σ) x = act' τ (act' σ x) := by
    intro τ σ x
    change act (lift (τ * σ)) x = act (lift τ) (act (lift σ) x)
    rw [← hmul]
    exact hsame (lift (τ * σ)) (lift τ * lift σ) (by simp [hlift]) x
  apply finite_galois_descent_bijective act' hsemi' hone' hmul' emb hemb
  · intro d τ
    exact hfixed d (lift τ)
  · intro x hx
    apply hfull x
    intro g
    have heq : res (lift (res g)) = res g := hlift (res g)
    exact (hsame g (lift (res g)) heq.symm x).trans (hx (res g))
  · exact hf

#print axioms NT0118Development.finite_galois_descent_of_surjective_restriction

theorem finite_normal_layer_for_completed_field
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L] :
    ∃ E : IntermediateField K (PadicAlgCl p),
      ∃ (_ : Module.Finite K E) (hE : IsGalois K E),
      letI := hE
      (∀ c ∈ L, ∃ a : E, ((a : PadicAlgCl p) : ℂ_[p]) = c) ∧
      Function.Surjective (AlgEquiv.restrictNormalHom E :
        G p K →* (E ≃ₐ[K] E)) := by
  let M : IntermediateField K (PadicAlgCl p) :=
    L.comap (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])
  have hMfinite : Module.Finite K M := by
    apply FiniteDimensional.of_injective
      ((IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p]).toLinearMap.restrict
        (p := M.toSubalgebra.toSubmodule)
        (q := L.toSubalgebra.toSubmodule) ?_)
    · intro x y h
      apply Subtype.ext
      exact (FaithfulSMul.algebraMap_injective (PadicAlgCl p) ℂ_[p])
        (congrArg Subtype.val h)
    · intro x hx
      exact hx
  letI : Module.Finite K M := hMfinite
  let E := IntermediateField.normalClosure K M (PadicAlgCl p)
  letI : Module.Finite K E := normalClosure.is_finiteDimensional K M (PadicAlgCl p)
  letI : IsGalois K E := IsGalois.normalClosure K M (PadicAlgCl p)
  refine ⟨E, inferInstance, inferInstance, ?_,
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := PadicAlgCl p)⟩
  intro c hc
  obtain ⟨a, rfl⟩ := hL hc
  have ha : a ∈ M := hc
  refine ⟨⟨a, IntermediateField.le_normalClosure M ha⟩, rfl⟩

#print axioms NT0118Development.finite_normal_layer_for_completed_field

theorem galois_fixes_cyclotomicScalar (g : G p K) (u : ℤ_[p]) :
    g • cyclotomicScalar p u = cyclotomicScalar p u := by
  change g • algebraMap ℚ_[p] ℂ_[p] (u : ℚ_[p]) =
    algebraMap ℚ_[p] ℂ_[p] (u : ℚ_[p])
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  change g • ((algebraMap ℚ_[p] (PadicAlgCl p) (u : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) =
    ((algebraMap ℚ_[p] (PadicAlgCl p) (u : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])
  rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
  change ((g (algebraMap ℚ_[p] (PadicAlgCl p) (u : ℚ_[p])) : PadicAlgCl p) : ℂ_[p]) =
    ((algebraMap ℚ_[p] (PadicAlgCl p) (u : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])
  exact congrArg (fun x : PadicAlgCl p => (x : ℂ_[p]))
    ((g.restrictScalars ℚ_[p]).commutes (u : ℚ_[p]))

#print axioms NT0118Development.galois_fixes_cyclotomicScalar

noncomputable def cyclotomicTwist
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ) :
    G p K → W →+ W := fun g =>
  { toFun := fun w => (cyclotomicScalar p (χ g : ℤ_[p])) ^ q • ρ g w
    map_zero' := by simp
    map_add' := by intro x y; simp [map_add, smul_add] }

theorem cyclotomicTwist_mul
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (g h : G p K) (w : W) :
    cyclotomicTwist p K ρ χ q (g * h) w =
      cyclotomicTwist p K ρ χ q g (cyclotomicTwist p K ρ χ q h w) := by
  change (cyclotomicScalar p (χ (g * h) : ℤ_[p])) ^ q • ρ (g * h) w =
    (cyclotomicScalar p (χ g : ℤ_[p])) ^ q •
      ρ g ((cyclotomicScalar p (χ h : ℤ_[p])) ^ q • ρ h w)
  rw [hsemi, smul_zpow₀', galois_fixes_cyclotomicScalar p K]
  rw [hmul, AddMonoidHom.comp_apply, smul_smul]
  congr 1
  rw [map_mul, Units.val_mul, map_mul, mul_zpow]

#print axioms NT0118Development.cyclotomicTwist_mul

theorem cyclotomicTwist_one
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hone : ρ 1 = AddMonoidHom.id W) (w : W) :
    cyclotomicTwist p K ρ χ q 1 w = w := by
  simp [cyclotomicTwist, hone]

theorem cyclotomicTwist_semilinear
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (g : G p K) (c : ℂ_[p]) (w : W) :
    cyclotomicTwist p K ρ χ q g (c • w) =
      (g • c) • cyclotomicTwist p K ρ χ q g w := by
  change (cyclotomicScalar p (χ g : ℤ_[p])) ^ q • ρ g (c • w) =
    (g • c) • ((cyclotomicScalar p (χ g : ℤ_[p])) ^ q • ρ g w)
  rw [hsemi, smul_comm]

theorem cyclotomicTwist_fixed_iff_eigen
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (g : G p K) (w : W) :
    cyclotomicTwist p K ρ χ q g w = w ↔
      ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w := by
  let a : ℂ_[p] := cyclotomicScalar p (χ g : ℤ_[p])
  have ha : a ≠ 0 := by
    simpa only [a, zpow_one] using cyclotomicScalar_zpow_ne_zero p (χ g) 1
  constructor
  · intro h
    have h' := congrArg (fun x : W => a ^ (-q) • x) h
    change a ^ (-q) • (a ^ q • ρ g w) = a ^ (-q) • w at h'
    simpa [smul_smul, zpow_neg, ha, zpow_ne_zero q ha, a] using h'
  · intro h
    change a ^ q • ρ g w = w
    rw [h, smul_smul]
    simp [zpow_neg, zpow_ne_zero q ha, a]

theorem inertia_twist_stable
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (w : W)
    (heigen : ∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w)
    (g h : G p K) (hh : h ∈ LeanNTBench.PAdicHodge.padicInertia p K) :
    cyclotomicTwist p K ρ χ q h (cyclotomicTwist p K ρ χ q g w) =
      cyclotomicTwist p K ρ χ q g w := by
  letI : (LeanNTBench.PAdicHodge.padicInertia p K).Normal := inertia_normal p K
  exact normal_fixed_stable (V := W)
    (LeanNTBench.PAdicHodge.padicInertia p K)
    (fun a x => cyclotomicTwist p K ρ χ q a x)
    (fun a b x => cyclotomicTwist_mul p K ρ χ q hsemi hmul a b x)
    w (fun a ha => (cyclotomicTwist_fixed_iff_eigen p K ρ χ q a w).mpr
      (heigen a ha)) g h hh

#print axioms NT0118Development.inertia_twist_stable

theorem inertia_eigenspace_twist_image
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D → W)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (g : G p K) (d : D) :
    ∃ e : D, emb e = cyclotomicTwist p K ρ χ q g (emb d) := by
  apply hfull
  intro h hh
  exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q h _).mp
    (inertia_twist_stable p K ρ χ q hsemi hmul (emb d)
      (fun a ha => heigen d a ha) g h hh)

#print axioms NT0118Development.inertia_eigenspace_twist_image

noncomputable def lift_additive_action
    {Γ D W : Type*} [AddCommGroup D] [AddCommGroup W]
    (act : Γ → W →+ W)
    (emb : D →+ W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d))
    (g : Γ) : D →+ D where
  toFun d := Classical.choose (himage g d)
  map_zero' := by
    apply hemb
    change emb (Classical.choose (himage g 0)) = emb 0
    rw [Classical.choose_spec (himage g 0)]
    simp
  map_add' x y := by
    apply hemb
    change emb (Classical.choose (himage g (x + y))) =
      emb (Classical.choose (himage g x) + Classical.choose (himage g y))
    calc
      emb (Classical.choose (himage g (x + y))) = act g (emb (x + y)) :=
        Classical.choose_spec (himage g (x + y))
      _ = act g (emb x) + act g (emb y) := by simp
      _ = emb (Classical.choose (himage g x)) +
          emb (Classical.choose (himage g y)) := by
            rw [Classical.choose_spec (himage g x), Classical.choose_spec (himage g y)]
      _ = emb (Classical.choose (himage g x) + Classical.choose (himage g y)) :=
        (map_add emb _ _).symm

theorem lift_additive_action_embed
    {Γ D W : Type*} [AddCommGroup D] [AddCommGroup W]
    (act : Γ → W →+ W)
    (emb : D →+ W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d))
    (g : Γ) (d : D) :
    emb (lift_additive_action act emb hemb himage g d) = act g (emb d) :=
  Classical.choose_spec (himage g d)

theorem lift_additive_action_one
    {Γ D W : Type*} [Group Γ] [AddCommGroup D] [AddCommGroup W]
    (act : Γ → W →+ W)
    (hone : ∀ w, act 1 w = w)
    (emb : D →+ W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d)) :
    lift_additive_action act emb hemb himage 1 = AddMonoidHom.id D := by
  apply AddMonoidHom.ext
  intro d
  apply hemb
  change emb (lift_additive_action act emb hemb himage 1 d) = emb d
  rw [lift_additive_action_embed, hone]

theorem lift_additive_action_mul
    {Γ D W : Type*} [Group Γ] [AddCommGroup D] [AddCommGroup W]
    (act : Γ → W →+ W)
    (hmul : ∀ g h w, act (g * h) w = act g (act h w))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d))
    (g h : Γ) :
    lift_additive_action act emb hemb himage (g * h) =
      (lift_additive_action act emb hemb himage g).comp
        (lift_additive_action act emb hemb himage h) := by
  apply AddMonoidHom.ext
  intro d
  apply hemb
  simp only [AddMonoidHom.comp_apply, lift_additive_action_embed, hmul]

theorem lift_additive_action_semilinear
    {Γ E C D W : Type*} [Field E] [Field C] [Algebra E C]
    [AddCommGroup D] [Module E D] [AddCommGroup W]
    [Module C W] [Module E W] [IsScalarTower E C W]
    (act : Γ → W →+ W)
    (actE : Γ → E → E)
    (actC : Γ → C → C)
    (hcompat : ∀ g a, algebraMap E C (actE g a) = actC g (algebraMap E C a))
    (hsemi : ∀ g c w, act g (c • w) = actC g c • act g w)
    (emb : D →ₗ[E] W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d))
    (g : Γ) (a : E) (d : D) :
    lift_additive_action act emb.toAddMonoidHom hemb himage g (a • d) =
      actE g a • lift_additive_action act emb.toAddMonoidHom hemb himage g d := by
  apply hemb
  calc
    emb (lift_additive_action act emb.toAddMonoidHom hemb himage g (a • d)) =
        act g (emb (a • d)) := lift_additive_action_embed act emb.toAddMonoidHom hemb himage g _
    _ = actC g (algebraMap E C a) • act g (emb d) := by
      rw [map_smul]
      rw [← IsScalarTower.algebraMap_smul C a (emb d)]
      exact hsemi g _ _
    _ = emb (actE g a • lift_additive_action act emb.toAddMonoidHom hemb himage g d) := by
      rw [map_smul, ← hcompat,
        ← IsScalarTower.algebraMap_smul C (actE g a)
          (emb (lift_additive_action act emb.toAddMonoidHom hemb himage g d))]
      exact congrArg (fun w : W => (algebraMap E C (actE g a)) • w)
        (lift_additive_action_embed act emb.toAddMonoidHom hemb himage g d).symm

theorem lift_additive_action_fixed_iff
    {Γ D W : Type*} [AddCommGroup D] [AddCommGroup W]
    (act : Γ → W →+ W)
    (emb : D →+ W) (hemb : Function.Injective emb)
    (himage : ∀ g d, ∃ e, emb e = act g (emb d))
    (g : Γ) (d : D) :
    lift_additive_action act emb hemb himage g d = d ↔ act g (emb d) = emb d := by
  rw [← lift_additive_action_embed act emb hemb himage g d]
  exact (hemb.eq_iff).symm

#print axioms NT0118Development.lift_additive_action_mul
#print axioms NT0118Development.lift_additive_action_semilinear
#print axioms NT0118Development.lift_additive_action_fixed_iff

noncomputable def inertia_eigenspace_twistAction
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb) :
    G p K → D →+ D :=
  lift_additive_action (cyclotomicTwist p K ρ χ q) emb hemb
    (fun g d => inertia_eigenspace_twist_image p K ρ χ q hsemi hmul
      emb heigen hfull g d)

theorem inertia_eigenspace_twistAction_emb
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (g : G p K) (d : D) :
    emb (inertia_eigenspace_twistAction p K ρ χ q hsemi hmul emb hemb heigen hfull g d) =
      cyclotomicTwist p K ρ χ q g (emb d) := by
  exact lift_additive_action_embed (cyclotomicTwist p K ρ χ q) emb hemb
    (fun a x => inertia_eigenspace_twist_image p K ρ χ q hsemi hmul
      emb heigen hfull a x) g d

#print axioms NT0118Development.inertia_eigenspace_twistAction_emb

theorem inertia_eigenspace_twistAction_semilinear
    {E W D : Type*} [Field E] [Algebra E ℂ_[p]]
    [AddCommGroup W] [Module ℂ_[p] W] [Module E W]
    [IsScalarTower E ℂ_[p] W] [AddCommGroup D] [Module E D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (actE : G p K → E → E)
    (hcompat : ∀ g a,
      algebraMap E ℂ_[p] (actE g a) = g • algebraMap E ℂ_[p] a)
    (emb : D →ₗ[E] W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (g : G p K) (a : E) (d : D) :
    inertia_eigenspace_twistAction p K ρ χ q hsemi hmul
      emb.toAddMonoidHom hemb heigen hfull g (a • d) =
      actE g a • inertia_eigenspace_twistAction p K ρ χ q hsemi hmul
        emb.toAddMonoidHom hemb heigen hfull g d := by
  exact lift_additive_action_semilinear
    (cyclotomicTwist p K ρ χ q) actE (fun g c => g • c)
    hcompat (cyclotomicTwist_semilinear p K ρ χ q hsemi)
    emb hemb
    (fun x y => inertia_eigenspace_twist_image p K ρ χ q hsemi hmul
      emb heigen hfull x y) g a d

#print axioms NT0118Development.inertia_eigenspace_twistAction_semilinear

theorem inertia_eigenspace_twistAction_fixed_iff
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (g : G p K) (d : D) :
    inertia_eigenspace_twistAction p K ρ χ q hsemi hmul
      emb hemb heigen hfull g d = d ↔
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d := by
  unfold inertia_eigenspace_twistAction
  rw [lift_additive_action_fixed_iff
    (cyclotomicTwist p K ρ χ q) emb hemb
    (fun x y => inertia_eigenspace_twist_image p K ρ χ q hsemi hmul
      emb heigen hfull x y) g d]
  exact cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (emb d)

#print axioms NT0118Development.inertia_eigenspace_twistAction_fixed_iff

theorem inertia_eigenspace_twistAction_fixed_range
    {W D P : Type*} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (embK : P → W)
    (heigenK : ∀ x g,
      ρ g (embK x) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embK x)
    (hfullK : ∀ w : W,
      (∀ g, ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range embK)
    (d : D) :
    (∀ g, inertia_eigenspace_twistAction p K ρ χ q hsemi hmul
      emb hemb heigen hfull g d = d) ↔ emb d ∈ Set.range embK := by
  constructor
  · intro hf
    apply hfullK
    intro g
    exact (inertia_eigenspace_twistAction_fixed_iff p K ρ χ q hsemi hmul
      emb hemb heigen hfull g d).mp (hf g)
  · rintro ⟨x, hx⟩ g
    apply (inertia_eigenspace_twistAction_fixed_iff p K ρ χ q hsemi hmul
      emb hemb heigen hfull g d).mpr
    rw [← hx]
    exact heigenK x g

#print axioms NT0118Development.inertia_eigenspace_twistAction_fixed_range

theorem inertia_eigenspace_twistAction_inertia
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup D]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (heigen : ∀ d h, h ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρ h (emb d) = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ h ∈ LeanNTBench.PAdicHodge.padicInertia p K,
        ρ h w = (cyclotomicScalar p (χ h : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (g : G p K) (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K)
    (d : D) :
    inertia_eigenspace_twistAction p K ρ χ q hsemi hmul
      emb hemb heigen hfull g d = d := by
  exact (inertia_eigenspace_twistAction_fixed_iff p K ρ χ q hsemi hmul
    emb hemb heigen hfull g d).mpr (heigen d g hg)

#print axioms NT0118Development.inertia_eigenspace_twistAction_inertia

def inducedActionInstance
    {Γ D : Type*} [Group Γ] [AddCommGroup D]
    (act : Γ → D →+ D)
    (hone : act 1 = AddMonoidHom.id D)
    (hmul : ∀ g h, act (g * h) = (act g).comp (act h)) :
    DistribMulAction Γ D where
  smul g d := act g d
  one_smul d := by
    change act 1 d = d
    rw [hone]
    rfl
  mul_smul g h d := by
    change act (g * h) d = act g (act h d)
    rw [hmul]
    rfl
  smul_zero g := (act g).map_zero
  smul_add g x y := (act g).map_add x y

noncomputable def inducedQuotientAction
    {Γ D : Type*} [Group Γ] [AddCommGroup D]
    (act : Γ → D →+ D)
    (hone : act 1 = AddMonoidHom.id D)
    (hmul : ∀ g h, act (g * h) = (act g).comp (act h))
    (H : Subgroup Γ) [H.Normal]
    (htriv : ∀ g ∈ H, act g = AddMonoidHom.id D) :
    Γ ⧸ H →* AddAut D := by
  letI : DistribMulAction Γ D := inducedActionInstance act hone hmul
  let f : Γ →* AddAut D := DistribMulAction.toAddAut Γ D
  apply QuotientGroup.lift H f
  intro g hg
  apply AddEquiv.ext
  intro d
  change act g d = d
  rw [htriv g hg]
  rfl

theorem inducedQuotientAction_mk
    {Γ D : Type*} [Group Γ] [AddCommGroup D]
    (act : Γ → D →+ D)
    (hone : act 1 = AddMonoidHom.id D)
    (hmul : ∀ g h, act (g * h) = (act g).comp (act h))
    (H : Subgroup Γ) [H.Normal]
    (htriv : ∀ g ∈ H, act g = AddMonoidHom.id D)
    (g : Γ) (d : D) :
    inducedQuotientAction act hone hmul H htriv
      (QuotientGroup.mk g) d = act g d := by
  simp [inducedQuotientAction]
  rfl

#print axioms NT0118Development.inducedQuotientAction_mk

set_option maxHeartbeats 10000000 in
theorem finite_stabilizer_eigenvectors_independent
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L]
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ x : ℂ_[p], x ∈ L → g • x = x)
    {W ι : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    [Fintype ι] [DecidableEq ι]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (v : ι → W)
    (hv : letI : Module L W := Module.compHom W (algebraMap L ℂ_[p]);
      LinearIndependent L v)
    (heigen : ∀ g ∈ H, ∀ i,
      ρ g (v i) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • v i) :
    LinearIndependent ℂ_[p] v := by
  letI : Module L W := Module.compHom W (algebraMap L ℂ_[p])
  let act : H → W →+ W := fun g => cyclotomicTwist p K ρ χ q g
  let actE : H → ℂ_[p] → ℂ_[p] := fun g c => (g : G p K) • c
  have hfixed : ∀ g i, act g (v i) = v i := by
    intro g i
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (v i)).mpr
      (heigen g g.property i)
  have hfixedE : ∀ c : ℂ_[p], (∀ g : H, actE g c = c) →
      ∃ a : L, algebraMap L ℂ_[p] a = c := by
    intro c hc
    have hm : c ∈ L := by
      have hc' : c ∈ {c : ℂ_[p] | ∀ g ∈ H, g • c = c} := by
        intro g hg
        exact hc ⟨g, hg⟩
      rw [← finite_stabilizer_fixed_scalars p K L hL H hH] at hc'
      exact hc'
    exact ⟨⟨c, hm⟩, rfl⟩
  have hs : (∀ τ c x, act τ (c • x) = (actE τ c) • act τ x) := by
    intro g c w
    exact cyclotomicTwist_semilinear p K ρ χ q hsemi g c w
  exact independent_fixed_vectors (F := L) (E := ℂ_[p]) (M := W) v hv
    (fun _ _ => rfl)
    actE (fun g => smul_one (g : G p K)) act hs hfixedE hfixed

#print axioms NT0118Development.finite_stabilizer_eigenvectors_independent

theorem pinned_baseChange_injective
    {F E C D P W ι : Type*}
    [Field F] [Field E] [Field C] [Algebra F E] [Algebra E C]
    [AddCommGroup D] [Module F D]
    [AddCommGroup P] [Module E P]
    [AddCommGroup W] [Module C W]
    (b : Module.Basis ι F D)
    (emb : D → W) (embp : P →+ W)
    (f : E ⊗[F] D →ₗ[E] P)
    (hf : ∀ a d, embp (f (a ⊗ₜ[F] d)) = (algebraMap E C a) • emb d)
    (hli : LinearIndependent C (fun i => emb (b i))) :
    Function.Injective f := by
  classical
  apply injective_of_basis_image_linearIndependent b f
  apply linearIndependent_iff'.2
  intro s c hrel i hi
  have hrel' : (∑ j ∈ s, (algebraMap E C (c j)) • emb (b j)) = 0 := by
    have h := congrArg embp hrel
    rw [map_sum, map_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Module.Basis.baseChange_apply]
    rw [← map_smul f, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hf]
  have hz := (linearIndependent_iff'.mp hli) s
    (fun j => algebraMap E C (c j)) hrel' i hi
  exact (FaithfulSMul.algebraMap_injective E C) (by simpa using hz)

#print axioms NT0118Development.pinned_baseChange_injective

theorem independent_fullGalois_eigenvectors_all
    {W ι : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (eig : G p K → ℂ_[p]) (heig : ∀ g, eig g ≠ 0)
    (v : ι → W) (hv : LinearIndependent K v)
    (heigen : ∀ g i, ρ g (v i) = eig g • v i) :
    LinearIndependent ℂ_[p] v := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  apply independent_fullGalois_eigenvectors p K ρ hsemi eig heig
    (v ∘ (Subtype.val : s → ι))
    (hv.comp _ Subtype.val_injective)
  intro g i
  exact heigen g i

theorem finite_eigenspace_baseChange_injective
    {W D P : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W]
    [AddCommGroup D] [Module K D]
    (L : IntermediateField K ℂ_[p])
    [AddCommGroup P] [Module L P]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (eig : G p K → ℂ_[p]) (heig : ∀ g, eig g ≠ 0)
    (emb : D →ₗ[K] W)
    (hemb : Function.Injective emb)
    (heigen : ∀ d g, ρ g (emb d) = eig g • emb d)
    (embp : P →+ W)
    (f : L ⊗[K] D →ₗ[L] P)
    (hf : ∀ a d, embp (f (a ⊗ₜ[K] d)) = (a : ℂ_[p]) • emb d) :
    Function.Injective f := by
  classical
  let b := Module.Free.chooseBasis K D
  have hliK : LinearIndependent K (fun i => emb (b i)) :=
    b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have hliCp : LinearIndependent ℂ_[p] (fun i => emb (b i)) :=
    independent_fullGalois_eigenvectors_all p K ρ hsemi eig heig
      (fun i => emb (b i)) hliK (fun g i => heigen (b i) g)
  exact pinned_baseChange_injective b emb embp f hf hliCp

#print axioms NT0118Development.finite_eigenspace_baseChange_injective

theorem finite_fullGalois_eigenspace
    {W D : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module.Finite ℂ_[p] W]
    [Module K W] [IsScalarTower K ℂ_[p] W]
    [AddCommGroup D] [Module K D]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (eig : G p K → ℂ_[p]) (heig : ∀ g, eig g ≠ 0)
    (emb : D →ₗ[K] W)
    (hemb : Function.Injective emb)
    (heigen : ∀ d g, ρ g (emb d) = eig g • emb d) :
    Module.Finite K D := by
  classical
  let b := Module.Free.chooseBasis K D
  have hliK : LinearIndependent K (fun i => emb (b i)) :=
    b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have hliCp : LinearIndependent ℂ_[p] (fun i => emb (b i)) :=
    independent_fullGalois_eigenvectors_all p K ρ hsemi eig heig
      (fun i => emb (b i)) hliK (fun g i => heigen (b i) g)
  letI : Finite (Module.Free.ChooseBasisIndex K D) := hliCp.finite
  exact Module.Finite.of_basis b

#print axioms NT0118Development.finite_fullGalois_eigenspace

def kernelFixedSubmodule
    {F E M Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x) :
    Submodule E M where
  carrier := {x | ∀ g, res g = 1 → act g x = x}
  zero_mem' := by intro g hg; exact map_zero (act g)
  add_mem' := by
    intro x y hx hy g hg
    change act g (x + y) = x + y
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro c x hx g hg
    change act g (c • x) = c • x
    rw [hsemi, hg, AlgEquiv.one_apply, hx g hg]

theorem kernelFixedSubmodule_action_mem
    {F E M Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (g : Γ) (x : kernelFixedSubmodule res act hsemi) :
    act g x ∈ kernelFixedSubmodule res act hsemi := by
  intro k hk
  have hk' : res (g⁻¹ * k * g) = 1 := by
    simp [hk]
  have hx : act (g⁻¹ * k * g) x = x := x.property _ hk'
  calc
    act k (act g x) = act (k * g) x := (hmul k g x).symm
    _ = act (g * (g⁻¹ * k * g)) x := by congr 1; group
    _ = act g (act (g⁻¹ * k * g) x) := hmul g _ x
    _ = act g x := by rw [hx]

theorem kernelFixedSubmodule_action_eq_of_restriction
    {F E M Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (g h : Γ) (hgh : res g = res h)
    (x : kernelFixedSubmodule res act hsemi) :
    act g x = act h x := by
  have hker : res (h⁻¹ * g) = 1 := by
    simp [hgh]
  have hx : act (h⁻¹ * g) x = x := x.property _ hker
  calc
    act g x = act (h * (h⁻¹ * g)) x := by congr 1; group
    _ = act h (act (h⁻¹ * g) x) := hmul h _ x
    _ = act h x := by rw [hx]

#print axioms NT0118Development.kernelFixedSubmodule_action_mem
#print axioms NT0118Development.kernelFixedSubmodule_action_eq_of_restriction

private instance kernelFixedSubmodule.moduleBase
    {F E M Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x) :
    Module F (kernelFixedSubmodule res act hsemi) :=
  Module.compHom (kernelFixedSubmodule res act hsemi) (algebraMap F E)

private instance kernelFixedSubmodule.scalarTower
    {F E M Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x) :
    IsScalarTower F E (kernelFixedSubmodule res act hsemi) :=
  IsScalarTower.of_compHom F E (kernelFixedSubmodule res act hsemi)

theorem finite_galois_kernel_descent_bijective
    {F E M D Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E] [Group Γ]
    [AddCommGroup M] [Module E M]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (res : Γ →* (E ≃ₐ[F] E)) (hres : Function.Surjective res)
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (emb : D →ₗ[F] kernelFixedSubmodule res act hsemi)
    (hemb : Function.Injective emb)
    (hfixed : ∀ d g, act g (emb d : M) = emb d)
    (hfull : ∀ x : kernelFixedSubmodule res act hsemi,
      (∀ g, act g (x : M) = x) → x ∈ Set.range emb)
    (f : E ⊗[F] D →ₗ[E] kernelFixedSubmodule res act hsemi)
    (hf : ∀ c d, f (c ⊗ₜ[F] d) = c • emb d) :
    Function.Bijective f := by
  let Mfix := kernelFixedSubmodule res act hsemi
  let actFix : Γ → Mfix →+ Mfix := fun g =>
    { toFun := fun x => ⟨act g x,
        kernelFixedSubmodule_action_mem res act hsemi hmul g x⟩
      map_zero' := by apply Subtype.ext; exact map_zero (act g)
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (act g) (x : M) y }
  have hsemiFix : ∀ g c x, actFix g (c • x) = ((res g) c) • actFix g x := by
    intro g c x
    apply Subtype.ext
    exact hsemi g c x
  have honeFix : ∀ x, actFix 1 x = x := by
    intro x
    apply Subtype.ext
    exact hone x
  have hmulFix : ∀ g h x, actFix (g * h) x = actFix g (actFix h x) := by
    intro g h x
    apply Subtype.ext
    exact hmul g h x
  have hsameFix : ∀ g h, res g = res h → ∀ x, actFix g x = actFix h x := by
    intro g h heq x
    apply Subtype.ext
    exact kernelFixedSubmodule_action_eq_of_restriction res act hsemi hmul g h heq x
  apply finite_galois_descent_of_surjective_restriction res hres actFix
    hsemiFix honeFix hmulFix hsameFix emb hemb
  · intro d g
    apply Subtype.ext
    exact hfixed d g
  · intro x hx
    apply hfull x
    intro g
    exact congrArg Subtype.val (hx g)
  · exact hf

#print axioms NT0118Development.finite_galois_kernel_descent_bijective

theorem semilinear_fixed_basis_coefficient
    {F E M Γ ι : Type*} [Field F] [Field E] [Algebra F E]
    [Group Γ] [AddCommGroup M] [Module E M] [Fintype ι]
    (res : Γ →* (E ≃ₐ[F] E))
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (b : Module.Basis ι E M)
    (hfixBasis : ∀ g i, act g (b i) = b i)
    (g : Γ) (x : M) (hx : act g x = x) (i : ι) :
    (res g) (b.repr x i) = b.repr x i := by
  classical
  have hsum : (∑ j : ι, ((res g) (b.repr x j)) • b j) = x := by
    calc
      _ = act g (∑ j : ι, (b.repr x j) • b j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hsemi, hfixBasis]
      _ = act g x := by rw [b.sum_repr]
      _ = x := hx
  have hcoord := congrArg (fun y : M => b.repr y i) hsum
  simpa only [b.repr_sum_self] using hcoord

#print axioms NT0118Development.semilinear_fixed_basis_coefficient

theorem finite_galois_fixed_coefficient_mem
    {F E Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E] [Group Γ]
    (L : IntermediateField F E)
    (res : Γ →* (E ≃ₐ[F] E)) (hres : Function.Surjective res)
    (H : Subgroup Γ)
    (hH : ∀ g, g ∈ H ↔ res g ∈ L.fixingSubgroup)
    (c : E) (hc : ∀ g ∈ H, (res g) c = c) : c ∈ L := by
  have hfixed : c ∈ IntermediateField.fixedField L.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨g, hg⟩ := hres τ
    subst τ
    exact hc g ((hH g).mpr hτ)
  rwa [IsGalois.fixedField_fixingSubgroup] at hfixed

#print axioms NT0118Development.finite_galois_fixed_coefficient_mem

theorem intermediate_basis_reconstruction
    {F E M ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup M] [Module E M] [Fintype ι]
    (L : IntermediateField F E) (b : Module.Basis ι E M)
    (x : M) (hx : ∀ i, b.repr x i ∈ L) :
    ∃ c : ι → L, x = ∑ i, (c i : E) • b i := by
  classical
  let c : ι → L := fun i => ⟨b.repr x i, hx i⟩
  refine ⟨c, ?_⟩
  simpa only [c] using (b.sum_repr x).symm

#print axioms NT0118Development.intermediate_basis_reconstruction

theorem finite_intermediate_pinned_surjective
    {F E M D P Γ : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [IsGalois F E] [Group Γ]
    [AddCommGroup M] [Module E M]
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    (L : IntermediateField F E)
    [AddCommGroup P] [Module L P]
    (res : Γ →* (E ≃ₐ[F] E)) (hres : Function.Surjective res)
    (H : Subgroup Γ) (hH : ∀ g, g ∈ H ↔ res g ∈ L.fixingSubgroup)
    (act : Γ → M →+ M)
    (hsemi : ∀ g c x, act g (c • x) = ((res g) c) • act g x)
    (emb : D → M) (hfixed : ∀ d g, act g (emb d) = emb d)
    (fE : E ⊗[F] D →ₗ[E] M) (hbij : Function.Bijective fE)
    (hfE : ∀ a d, fE (a ⊗ₜ[F] d) = a • emb d)
    (embp : P →+ M) (hembp : Function.Injective embp)
    (hpfix : ∀ y g, g ∈ H → act g (embp y) = embp y)
    (fL : L ⊗[F] D →ₗ[L] P)
    (hfL : ∀ a d, embp (fL (a ⊗ₜ[F] d)) = (a : E) • emb d) :
    Function.Surjective fL := by
  classical
  let b := Module.Free.chooseBasis F D
  let bE : Module.Basis _ E M :=
    (b.baseChange E).map (LinearEquiv.ofBijective fE hbij)
  have hbE (i) : bE i = emb (b i) := by
    simp only [bE, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      Module.Basis.baseChange_apply, hfE, one_smul]
  have hfixedBasis : ∀ g i, act g (bE i) = bE i := by
    intro g i
    rw [hbE]
    exact hfixed (b i) g
  intro y
  have hcoeff (i) : bE.repr (embp y) i ∈ L := by
    apply finite_galois_fixed_coefficient_mem L res hres H hH
    intro g hg
    exact semilinear_fixed_basis_coefficient res act hsemi bE hfixedBasis
      g (embp y) (hpfix y g hg) i
  obtain ⟨c, hc⟩ := intermediate_basis_reconstruction L bE (embp y) hcoeff
  refine ⟨∑ i, c i ⊗ₜ[F] b i, ?_⟩
  apply hembp
  calc
    embp (fL (∑ i, c i ⊗ₜ[F] b i)) =
        ∑ i, (c i : E) • emb (b i) := by
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl (fun i _ => hfL (c i) (b i))
    _ = embp y := by simpa only [hbE] using hc.symm

#print axioms NT0118Development.finite_intermediate_pinned_surjective

theorem twist_normalClosure_semilinear
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (g : G p K) (a : E) (w : W) :
    cyclotomicTwist p K ρ χ q g
        (((a : PadicAlgCl p) : ℂ_[p]) • w) =
      (((AlgEquiv.restrictNormalHom E g a : PadicAlgCl p) : ℂ_[p])) •
        cyclotomicTwist p K ρ χ q g w := by
  rw [cyclotomicTwist_semilinear p K ρ χ q hsemi]
  congr 1
  rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
  exact congrArg (fun x : PadicAlgCl p => (x : ℂ_[p]))
    (AlgEquiv.restrictNormalHom_apply E g a).symm

#print axioms NT0118Development.twist_normalClosure_semilinear

theorem stabilizer_eq_normalClosure_preimage
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    (hE : ∀ c ∈ L, ∃ a : E, ((a : PadicAlgCl p) : ℂ_[p]) = c)
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ c : ℂ_[p], c ∈ L → g • c = c) :
    let M := L.comap (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])
    ∀ hME : M ≤ E, ∀ g : G p K,
      g ∈ H ↔ AlgEquiv.restrictNormalHom E g ∈ (M.restrict hME).fixingSubgroup := by
  intro M hME g
  rw [hH, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg a haR
    have ha : ((a : E) : PadicAlgCl p) ∈ M :=
      (IntermediateField.mem_restrict hME a).mp haR
    have hca : ((a : PadicAlgCl p) : ℂ_[p]) ∈ L := ha
    apply Subtype.ext
    apply UniformSpace.Completion.coe_injective
    calc
      (((AlgEquiv.restrictNormalHom E g) a : E) : ℂ_[p]) =
          g • ((a : PadicAlgCl p) : ℂ_[p]) := by
            rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
            exact congrArg (fun x : PadicAlgCl p => (x : ℂ_[p]))
              (AlgEquiv.restrictNormalHom_apply E g a)
      _ = ((a : PadicAlgCl p) : ℂ_[p]) := hg _ hca
  · intro hg c hc
    obtain ⟨a, ha⟩ := hE c hc
    have haM : ((a : E) : PadicAlgCl p) ∈ M := by
      change ((a : PadicAlgCl p) : ℂ_[p]) ∈ L
      rw [ha]
      exact hc
    have haR : a ∈ M.restrict hME :=
      (IntermediateField.mem_restrict hME a).mpr haM
    have hfix := hg a haR
    rw [← ha, BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
    exact congrArg (fun x : PadicAlgCl p => (x : ℂ_[p]))
      ((AlgEquiv.restrictNormalHom_apply E g a).symm.trans
        (congrArg Subtype.val hfix))

#print axioms NT0118Development.stabilizer_eq_normalClosure_preimage

def normalClosureModule
    (E : IntermediateField K (PadicAlgCl p))
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W] : Module E W :=
  Module.compHom W (algebraMap E ℂ_[p])

theorem normalClosureModule_smul
    (E : IntermediateField K (PadicAlgCl p))
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (a : E) (w : W) :
    letI : Module E W := normalClosureModule p K E
    a • w = (((a : PadicAlgCl p) : ℂ_[p])) • w := by
  rfl

theorem normalClosureModule_twist_semilinear
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (g : G p K) (a : E) (w : W) :
    letI : Module E W := normalClosureModule p K E
    cyclotomicTwist p K ρ χ q g (a • w) =
      (AlgEquiv.restrictNormalHom E g a) • cyclotomicTwist p K ρ χ q g w := by
  exact twist_normalClosure_semilinear p K E ρ χ q hsemi g a w

#print axioms NT0118Development.normalClosureModule_twist_semilinear

theorem pinned_base_scalar_compatibility
    (L : IntermediateField K ℂ_[p])
    {D P W : Type*}
    [AddCommGroup D] [Module K D]
    [AddCommGroup P] [Module L P]
    [AddCommGroup W] [Module ℂ_[p] W]
    (emb : D → W) (embp : P →+ W)
    (f : L ⊗[K] D →ₗ[L] P)
    (hf : ∀ a d, embp (f (a ⊗ₜ[K] d)) = (a : ℂ_[p]) • emb d)
    (k : K) (d : D) :
    emb (k • d) = (algebraMap K ℂ_[p] k) • emb d := by
  calc
    emb (k • d) = embp (f ((1 : L) ⊗ₜ[K] (k • d))) := by
      calc
        emb (k • d) = (1 : ℂ_[p]) • emb (k • d) := (one_smul ℂ_[p] _).symm
        _ = ((1 : L) : ℂ_[p]) • emb (k • d) := rfl
        _ = embp (f ((1 : L) ⊗ₜ[K] (k • d))) := (hf _ _).symm
    _ = embp (f ((algebraMap K L k) ⊗ₜ[K] d)) := by
      rw [← TensorProduct.smul_tmul]
      simp only [Algebra.smul_def, mul_one, one_smul]
    _ = (algebraMap K ℂ_[p] k) • emb d := by
      rw [hf]
      change (algebraMap L ℂ_[p] (algebraMap K L k)) • emb d = _
      rw [IsScalarTower.algebraMap_apply K L ℂ_[p] k]

#print axioms NT0118Development.pinned_base_scalar_compatibility

def normalClosureTensorMap
    (E : IntermediateField K (PadicAlgCl p))
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d) :
    letI : Module E W := normalClosureModule p K E
    E ⊗[K] D →ₗ[E] W := by
  letI : Module E W := normalClosureModule p K E
  letI : Module K W := Module.restrictScalars K E W
  letI : IsScalarTower K E W := IsScalarTower.restrictScalars K E W
  let embK : D →ₗ[K] W :=
    { toFun := emb
      map_add' := emb.map_add
      map_smul' := by
        intro k d
        exact hscalar k d }
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • embK
      map_add' := by intro a b; ext d; simp [add_smul]
      map_smul' := by intro a b; ext d; simp only [LinearMap.smul_apply, smul_assoc, RingHom.id_apply] }

theorem normalClosureTensorMap_tmul
    (E : IntermediateField K (PadicAlgCl p))
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (a : E) (d : D) :
    letI : Module E W := normalClosureModule p K E
    normalClosureTensorMap p K E emb hscalar (a ⊗ₜ[K] d) =
      (((a : PadicAlgCl p) : ℂ_[p])) • emb d := by
  rfl

theorem normalClosureTensorMap_kernel_fixed
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (t : E ⊗[K] D) :
    letI : Module E W := normalClosureModule p K E
    normalClosureTensorMap p K E emb hscalar t ∈
      kernelFixedSubmodule (AlgEquiv.restrictNormalHom E)
        (cyclotomicTwist p K ρ χ q)
        (normalClosureModule_twist_semilinear p K E ρ χ q hsemi) := by
  letI : Module E W := normalClosureModule p K E
  letI : Module K W := Module.restrictScalars K E W
  letI : IsScalarTower K E W := IsScalarTower.restrictScalars K E W
  induction t using TensorProduct.induction_on with
  | zero =>
    intro g hg
    exact map_zero _
  | tmul a d =>
    intro g hg
    rw [normalClosureTensorMap_tmul]
    have hfixa : (AlgEquiv.restrictNormalHom E g) a = a := by
      simpa using congrArg (fun f : E ≃ₐ[K] E => f a) hg
    rw [cyclotomicTwist_semilinear p K ρ χ q hsemi]
    have hga : g • (((a : PadicAlgCl p) : ℂ_[p])) =
        (((a : PadicAlgCl p) : ℂ_[p])) := by
      rw [BrinonConrad_Prop_2_1_2.PAdicHodge.Section02.PadicField.smul_coe]
      exact congrArg (fun x : PadicAlgCl p => (x : ℂ_[p]))
        ((AlgEquiv.restrictNormalHom_apply E g a).symm.trans
          (congrArg Subtype.val hfixa))
    rw [hga]
    exact congrArg (fun x : W => a • x)
      ((cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (emb d)).mpr (heigen d g))
  | add x y hx hy =>
    intro g hg
    rw [map_add, map_add, hx g hg, hy g hg]

#print axioms NT0118Development.normalClosureTensorMap_kernel_fixed

def normalClosureTensorToKernel
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d) :
    letI : Module E W := normalClosureModule p K E
    E ⊗[K] D →ₗ[E]
      kernelFixedSubmodule (AlgEquiv.restrictNormalHom E)
        (cyclotomicTwist p K ρ χ q)
        (normalClosureModule_twist_semilinear p K E ρ χ q hsemi) := by
  letI : Module E W := normalClosureModule p K E
  exact (normalClosureTensorMap p K E emb hscalar).codRestrict _
    (normalClosureTensorMap_kernel_fixed p K E ρ χ q hsemi emb hscalar heigen)

theorem normalClosureTensorToKernel_tmul
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (a : E) (d : D) :
    letI : Module E W := normalClosureModule p K E
    ((normalClosureTensorToKernel p K E ρ χ q hsemi emb hscalar heigen
      (a ⊗ₜ[K] d)) : W) = (((a : PadicAlgCl p) : ℂ_[p])) • emb d := by
  rfl

#print axioms NT0118Development.normalClosureTensorToKernel_tmul

def normalClosureEmbedToKernel
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d) :
    letI : Module E W := normalClosureModule p K E
    D →ₗ[K]
      kernelFixedSubmodule (AlgEquiv.restrictNormalHom E)
        (cyclotomicTwist p K ρ χ q)
        (normalClosureModule_twist_semilinear p K E ρ χ q hsemi) := by
  letI : Module E W := normalClosureModule p K E
  refine { toFun := fun d => ⟨emb d, ?_⟩
           map_add' := by intro x y; apply Subtype.ext; exact emb.map_add x y
           map_smul' := by intro k d; apply Subtype.ext; exact hscalar k d }
  intro g hg
  exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (emb d)).mpr (heigen d g)

theorem normalClosureEmbedToKernel_coe
    (E : IntermediateField K (PadicAlgCl p)) [Normal K E]
    {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →+ W)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (d : D) :
    letI : Module E W := normalClosureModule p K E
    ((normalClosureEmbedToKernel p K E ρ χ q hsemi emb hscalar heigen d) : W) = emb d := by
  rfl

#print axioms NT0118Development.normalClosureEmbedToKernel_coe

theorem actual_normalClosure_descent_bijective
    (E : IntermediateField K (PadicAlgCl p))
    [Module.Finite K E] [IsGalois K E]
    {D W : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hone : ρ 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ g, ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb) :
    letI : Module E W := normalClosureModule p K E
    Function.Bijective
      (normalClosureTensorToKernel p K E ρ χ q hsemi emb hscalar heigen) := by
  letI : Module E W := normalClosureModule p K E
  let res : G p K →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  let act : G p K → W →+ W := cyclotomicTwist p K ρ χ q
  let hs := normalClosureModule_twist_semilinear p K E ρ χ q hsemi
  let emb' := normalClosureEmbedToKernel p K E ρ χ q hsemi emb hscalar heigen
  let f := normalClosureTensorToKernel p K E ρ χ q hsemi emb hscalar heigen
  apply finite_galois_kernel_descent_bijective res
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := PadicAlgCl p))
    act hs
    (fun x => cyclotomicTwist_one p K ρ χ q hone x)
    (fun g h x => cyclotomicTwist_mul p K ρ χ q hsemi hmul g h x)
    emb' (fun x y h => hemb (congrArg Subtype.val h))
  · intro d g
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (emb d)).mpr (heigen d g)
  · intro x hx
    obtain ⟨d, hd⟩ := hfull x (fun g =>
      (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g x).mp (by
        change (act g x : W) = x
        exact hx g))
    refine ⟨d, ?_⟩
    apply Subtype.ext
    exact hd
  · intro a d
    apply Subtype.ext
    exact normalClosureTensorToKernel_tmul p K E ρ χ q hsemi emb hscalar heigen a d

#print axioms NT0118Development.actual_normalClosure_descent_bijective

theorem normalClosure_contains_completed_preimage
    (L : IntermediateField K ℂ_[p])
    (E : IntermediateField K (PadicAlgCl p))
    (hE : ∀ c ∈ L, ∃ a : E, ((a : PadicAlgCl p) : ℂ_[p]) = c) :
    L.comap (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p]) ≤ E := by
  intro a ha
  have hc : (a : ℂ_[p]) ∈ L := ha
  obtain ⟨b, hb⟩ := hE (a : ℂ_[p]) hc
  have hab : a = (b : PadicAlgCl p) :=
    (UniformSpace.Completion.coe_injective (α := PadicAlgCl p)) hb.symm
  rw [hab]
  exact b.property

#print axioms NT0118Development.normalClosure_contains_completed_preimage

theorem finite_completed_baseChange_surjective
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L]
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ c : ℂ_[p], c ∈ L → g • c = c)
    {D P W : Type*}
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup P] [Module L P]
    [AddCommGroup W] [Module ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hone : ρ 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →+ W) (hemb : Function.Injective emb)
    (hscalar : ∀ k d, emb (k • d) = (algebraMap K ℂ_[p] k) • emb d)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ g, ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (embp : P →+ W) (hembp : Function.Injective embp)
    (heigenp : ∀ d g, g ∈ H →
      ρ g (embp d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embp d)
    (φ : L ⊗[K] D →ₗ[L] P)
    (hφ : ∀ a d, embp (φ (a ⊗ₜ[K] d)) = (a : ℂ_[p]) • emb d) :
    Function.Surjective φ := by
  classical
  obtain ⟨E, hEfin, hEgal, hlift, hres⟩ :=
    finite_normal_layer_for_completed_field p K L hL
  letI : Module.Finite K E := hEfin
  letI : IsGalois K E := hEgal
  let M0 := L.comap (IsScalarTower.toAlgHom K (PadicAlgCl p) ℂ_[p])
  have hME : M0 ≤ E := normalClosure_contains_completed_preimage p K L E hlift
  let L0 := M0.restrict hME
  letI : Module E W := normalClosureModule p K E
  let res : G p K →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  let act : G p K → W →+ W := cyclotomicTwist p K ρ χ q
  let hs := normalClosureModule_twist_semilinear p K E ρ χ q hsemi
  let M := kernelFixedSubmodule res act hs
  let fE := normalClosureTensorToKernel p K E ρ χ q hsemi emb hscalar heigen
  have hbij : Function.Bijective fE :=
    actual_normalClosure_descent_bijective p K E ρ χ q hsemi hone hmul
      emb hemb hscalar heigen hfull
  let b := Module.Free.chooseBasis K D
  let bE : Module.Basis _ E M :=
    (b.baseChange E).map (LinearEquiv.ofBijective fE hbij)
  have hbE (i) : (bE i : W) = emb (b i) := by
    simp only [bE, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      Module.Basis.baseChange_apply]
    change ((normalClosureTensorToKernel p K E ρ χ q hsemi emb hscalar heigen
      (1 ⊗ₜ[K] b i) : M) : W) = emb (b i)
    have hOne : ((((1 : E) : PadicAlgCl p) : ℂ_[p])) = 1 := rfl
    rw [normalClosureTensorToKernel_tmul, hOne, one_smul]
  have hstabilizer (g) : g ∈ H ↔ res g ∈ L0.fixingSubgroup :=
    stabilizer_eq_normalClosure_preimage p K L hL E hlift H hH hME g
  have hfixedBasis : ∀ g i, act g (bE i : W) = bE i := by
    intro g i
    rw [hbE]
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (emb (b i))).mpr
      (heigen (b i) g)
  intro y
  have hyM : embp y ∈ M := by
    intro g hg
    have hgH : g ∈ H := (hstabilizer g).mpr (by simp [res, hg])
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (embp y)).mpr
      (heigenp y g hgH)
  let ym : M := ⟨embp y, hyM⟩
  let actM : G p K → M →+ M := fun g =>
    { toFun := fun x => ⟨act g x,
        kernelFixedSubmodule_action_mem res act hs
          (fun g h x => cyclotomicTwist_mul p K ρ χ q hsemi hmul g h x)
          g x⟩
      map_zero' := by apply Subtype.ext; exact map_zero (act g)
      map_add' := by
        intro x z
        apply Subtype.ext
        exact map_add (act g) (x : W) z }
  have hsemiM : ∀ g c x, actM g (c • x) = ((res g) c) • actM g x := by
    intro g c x
    apply Subtype.ext
    exact hs g c x
  have hfixBasisM : ∀ g i, actM g (bE i) = bE i := by
    intro g i
    apply Subtype.ext
    exact hfixedBasis g i
  have hfixym : ∀ g, g ∈ H → actM g ym = ym := by
    intro g hg
    apply Subtype.ext
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (embp y)).mpr
      (heigenp y g hg)
  have hcoeff (i) : bE.repr ym i ∈ L0 := by
    apply finite_galois_fixed_coefficient_mem L0 res hres H hstabilizer
    intro g hg
    exact semilinear_fixed_basis_coefficient res actM hsemiM bE hfixBasisM
      g ym (hfixym g hg) i
  obtain ⟨c, hc⟩ := intermediate_basis_reconstruction L0 bE ym hcoeff
  let a : Module.Free.ChooseBasisIndex K D → L := fun i =>
    ⟨(((c i : E) : PadicAlgCl p) : ℂ_[p]), by
      have hm : (((c i : E) : PadicAlgCl p)) ∈ M0 :=
        (IntermediateField.mem_restrict hME (c i : E)).mp (c i).property
      exact hm⟩
  refine ⟨∑ i, a i ⊗ₜ[K] b i, ?_⟩
  apply hembp
  calc
    embp (φ (∑ i, a i ⊗ₜ[K] b i)) =
        ∑ i, ((((c i : E) : PadicAlgCl p) : ℂ_[p])) • emb (b i) := by
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl (fun i _ => hφ (a i) (b i))
    _ = embp y := by
      have hc' := congrArg Subtype.val hc
      simpa only [ym, Submodule.coe_sum, Submodule.coe_smul, hbE,
        normalClosureModule] using hc'.symm

#print axioms NT0118Development.finite_completed_baseChange_surjective

theorem finite_completed_baseChange_bijective
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L]
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ c : ℂ_[p], c ∈ L → g • c = c)
    {D P W : Type*}
    [AddCommGroup D] [Module K D]
    [AddCommGroup P] [Module L P]
    [AddCommGroup W] [Module ℂ_[p] W] [Module.Finite ℂ_[p] W]
    [Module K W] [IsScalarTower K ℂ_[p] W]
    [Module L W]
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (hone : ρ 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (emb : D →ₗ[K] W) (hemb : Function.Injective emb)
    (heigen : ∀ d g,
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d)
    (hfull : ∀ w : W,
      (∀ g, ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range emb)
    (embp : P →ₗ[L] W) (hembp : Function.Injective embp)
    (heigenp : ∀ d g, g ∈ H →
      ρ g (embp d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embp d)
    (φ : L ⊗[K] D →ₗ[L] P)
    (hφ : ∀ a d, embp (φ (a ⊗ₜ[K] d)) = (a : ℂ_[p]) • emb d) :
    Function.Bijective φ := by
  have hnonzero (g : G p K) :
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) ≠ 0 :=
    cyclotomicScalar_zpow_ne_zero p (χ g) (-q)
  have hfinite : Module.Finite K D :=
    finite_fullGalois_eigenspace p K ρ hsemi
      (fun g => (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q))
      hnonzero emb hemb heigen
  letI : Module.Finite K D := hfinite
  have hscalar : ∀ k d,
      emb (k • d) = (algebraMap K ℂ_[p] k) • emb d :=
    pinned_base_scalar_compatibility p K L emb embp.toAddMonoidHom φ hφ
  constructor
  · exact finite_eigenspace_baseChange_injective p K L ρ hsemi
      (fun g => (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q))
      hnonzero emb hemb heigen embp.toAddMonoidHom φ hφ
  · exact finite_completed_baseChange_surjective p K L hL H hH
      ρ χ q hsemi hone hmul emb.toAddMonoidHom hemb hscalar
      heigen hfull embp.toAddMonoidHom hembp heigenp φ hφ

#print axioms NT0118Development.finite_completed_baseChange_bijective

theorem graded_baseChange_bijective_iff
    {F A C W : Type*} [Field F] [Field A] [Field C]
    [Algebra F A] [Algebra A C] [Algebra F C] [IsScalarTower F A C]
    [AddCommGroup W] [Module C W]
    (D P : ℤ → Type*)
    [∀ q, AddCommGroup (D q)] [∀ q, Module F (D q)]
    [∀ q, AddCommGroup (P q)] [∀ q, Module A (P q)]
    (emb : ∀ q, D q → W) (embp : ∀ q, P q → W)
    (φ : ∀ q, A ⊗[F] D q →ₗ[A] P q)
    (hφbij : ∀ q, Function.Bijective (φ q))
    (hφ : ∀ q a d, embp q (φ q (a ⊗ₜ[F] d)) =
      (algebraMap A C a) • emb q d)
    (ξF : (DirectSum ℤ fun q => C ⊗[F] D q) →ₗ[C] W)
    (hξF : ∀ q c d,
      ξF (DirectSum.lof C ℤ (fun q => C ⊗[F] D q) q (c ⊗ₜ[F] d)) =
        c • emb q d)
    (ξA : (DirectSum ℤ fun q => C ⊗[A] P q) →ₗ[C] W)
    (hξA : ∀ q c d,
      ξA (DirectSum.lof C ℤ (fun q => C ⊗[A] P q) q (c ⊗ₜ[A] d)) =
        c • embp q d) :
    Function.Bijective ξF ↔ Function.Bijective ξA := by
  classical
  let eφ (q : ℤ) : A ⊗[F] D q ≃ₗ[A] P q :=
    LinearEquiv.ofBijective (φ q) (hφbij q)
  let eT (q : ℤ) : C ⊗[F] D q ≃ₗ[C] C ⊗[A] P q :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange F A C C (D q)).symm ≪≫ₗ
      (eφ q).baseChange A C
  let eSum : (DirectSum ℤ fun q => C ⊗[F] D q) ≃ₗ[C]
      (DirectSum ℤ fun q => C ⊗[A] P q) :=
    DirectSum.congrLinearEquiv eT
  have heT (q : ℤ) (c : C) (d : D q) :
      eT q (c ⊗ₜ[F] d) = c ⊗ₜ[A] φ q (1 ⊗ₜ[F] d) := by
    simp only [eT, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearEquiv.baseChange_tmul, eφ, LinearEquiv.ofBijective_apply]
  have heSum (q : ℤ) (x : C ⊗[F] D q) :
      eSum (DirectSum.lof C ℤ (fun q => C ⊗[F] D q) q x) =
        DirectSum.lof C ℤ (fun q => C ⊗[A] P q) q (eT q x) := by
    simp [eSum, DirectSum.coe_congrLinearEquiv]
  have hcomm : ξA.comp eSum.toLinearMap = ξF := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      change ξA (eSum (DirectSum.lof C ℤ (fun q => C ⊗[F] D q) q
        (c ⊗ₜ[F] d))) = ξF (DirectSum.lof C ℤ (fun q => C ⊗[F] D q) q
        (c ⊗ₜ[F] d))
      rw [heSum, heT, hξA, hφ, hξF]
      simp only [map_one, one_smul]
    | add x y hx hy =>
      simpa only [LinearMap.comp_apply, map_add] using congrArg₂ (· + ·) hx hy
  have hcomm' (x) : ξF x = ξA (eSum x) :=
    (congrArg (fun f : _ →ₗ[C] W => f x) hcomm).symm
  constructor
  · intro h
    constructor
    · intro x y hxy
      have hx : ξF (eSum.symm x) = ξA x := by rw [hcomm', eSum.apply_symm_apply]
      have hy : ξF (eSum.symm y) = ξA y := by rw [hcomm', eSum.apply_symm_apply]
      have hz : eSum.symm x = eSum.symm y := h.1 (by rw [hx, hy, hxy])
      exact eSum.symm.injective hz
    · intro w
      obtain ⟨x, hx⟩ := h.2 w
      exact ⟨eSum x, by rw [← hcomm', hx]⟩
  · intro h
    constructor
    · intro x y hxy
      apply eSum.injective
      apply h.1
      rw [← hcomm', ← hcomm']
      exact hxy
    · intro w
      obtain ⟨y, hy⟩ := h.2 w
      exact ⟨eSum.symm y, by rw [hcomm', eSum.apply_symm_apply, hy]⟩

#print axioms NT0118Development.graded_baseChange_bijective_iff

theorem arbitrary_extension_eigenspace_baseChange_injective
    {E W D P : Type*} [Field E]
    [Algebra K E] [Algebra E ℂ_[p]]
    [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W]
    [AddCommGroup D] [Module K D]
    [AddCommGroup P] [Module E P]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (eig : G p K → ℂ_[p]) (heig : ∀ g, eig g ≠ 0)
    (emb : D →ₗ[K] W) (hemb : Function.Injective emb)
    (heigen : ∀ d g, ρ g (emb d) = eig g • emb d)
    (embp : P →+ W)
    (f : E ⊗[K] D →ₗ[E] P)
    (hf : ∀ a d, embp (f (a ⊗ₜ[K] d)) =
      (algebraMap E ℂ_[p] a) • emb d) :
    Function.Injective f := by
  classical
  let b := Module.Free.chooseBasis K D
  have hliK : LinearIndependent K (fun i => emb (b i)) :=
    b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have hliCp : LinearIndependent ℂ_[p] (fun i => emb (b i)) :=
    independent_fullGalois_eigenvectors_all p K ρ hsemi eig heig
      (fun i => emb (b i)) hliK (fun g i => heigen (b i) g)
  exact pinned_baseChange_injective b emb embp f hf hliCp

#print axioms NT0118Development.arbitrary_extension_eigenspace_baseChange_injective

theorem actual_finite_comparisons
    (χ : G p K →* ℤ_[p]ˣ)
    (L : IntermediateField K ℂ_[p])
    (hL : (L : Set ℂ_[p]) ⊆ Set.range ((↑) : PadicAlgCl p → ℂ_[p]))
    [Module.Finite K L]
    (H : Subgroup (G p K))
    (hH : ∀ g : G p K, g ∈ H ↔ ∀ c : ℂ_[p], c ∈ L → g • c = c)
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module.Finite ℂ_[p] W]
    [Module K W] [IsScalarTower K ℂ_[p] W]
    [Module L W] [IsScalarTower L ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (hone : ρ 1 = AddMonoidHom.id W)
    (hmul : ∀ g h, ρ (g * h) = (ρ g).comp (ρ h))
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (emb : ∀ q, D q →ₗ[K] W)
    (hemb : ∀ q, Function.Injective (emb q))
    (heigen : ∀ q (d : D q) g,
      ρ g (emb q d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb q d)
    (hfull : ∀ q (w : W),
      (∀ g, ρ g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
        w ∈ Set.range (emb q))
    (P : ℤ → Type*) [∀ q, AddCommGroup (P q)] [∀ q, Module L (P q)]
    (embp : ∀ q, P q →ₗ[L] W)
    (hembp : ∀ q, Function.Injective (embp q))
    (heigenp : ∀ q (d : P q) g, g ∈ H →
      ρ g (embp q d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embp q d)
    (φ : ∀ q, L ⊗[K] D q →ₗ[L] P q)
    (hφ : ∀ q a d, embp q (φ q (a ⊗ₜ[K] d)) = (a : ℂ_[p]) • emb q d)
    (ξ : (DirectSum ℤ fun q => ℂ_[p] ⊗[K] D q) →ₗ[ℂ_[p]] W)
    (hξ : ∀ q c d,
      ξ (DirectSum.lof ℂ_[p] ℤ (fun q => ℂ_[p] ⊗[K] D q) q
        (c ⊗ₜ[K] d)) = c • emb q d)
    (ξp : (DirectSum ℤ fun q => ℂ_[p] ⊗[L] P q) →ₗ[ℂ_[p]] W)
    (hξp : ∀ q c d,
      ξp (DirectSum.lof ℂ_[p] ℤ (fun q => ℂ_[p] ⊗[L] P q) q
        (c ⊗ₜ[L] d)) = c • embp q d) :
    (∀ q, Function.Bijective (φ q)) ∧
      (Function.Bijective ξ ↔ Function.Bijective ξp) := by
  have hφbij (q : ℤ) : Function.Bijective (φ q) :=
    finite_completed_baseChange_bijective p K L hL H hH
      ρ χ q hsemi hone hmul (emb q) (hemb q) (heigen q)
      (hfull q) (embp q) (hembp q) (heigenp q) (φ q) (hφ q)
  refine ⟨hφbij, ?_⟩
  exact graded_baseChange_bijective_iff D P
    (fun q => emb q) (fun q => embp q) φ hφbij hφ ξ hξ ξp hξp

#print axioms NT0118Development.actual_finite_comparisons

theorem actual_unramified_comparisons_of_surjective
    (χ : G p K →* ℤ_[p]ˣ)
    (E : Type*) [Field E] [Algebra K E] [Algebra E ℂ_[p]]
    [IsScalarTower K E ℂ_[p]]
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module K W]
    [IsScalarTower K ℂ_[p] W] [Module E W]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (emb : ∀ q, D q →ₗ[K] W)
    (hemb : ∀ q, Function.Injective (emb q))
    (heigen : ∀ q (d : D q) g,
      ρ g (emb q d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb q d)
    (P : ℤ → Type*) [∀ q, AddCommGroup (P q)] [∀ q, Module E (P q)]
    (embp : ∀ q, P q →ₗ[E] W)
    (φ : ∀ q, E ⊗[K] D q →ₗ[E] P q)
    (hφ : ∀ q a d,
      embp q (φ q (a ⊗ₜ[K] d)) = (algebraMap E ℂ_[p] a) • emb q d)
    (hsurj : ∀ q, Function.Surjective (φ q))
    (ξ : (DirectSum ℤ fun q => ℂ_[p] ⊗[K] D q) →ₗ[ℂ_[p]] W)
    (hξ : ∀ q c d,
      ξ (DirectSum.lof ℂ_[p] ℤ (fun q => ℂ_[p] ⊗[K] D q) q
        (c ⊗ₜ[K] d)) = c • emb q d)
    (ξp : (DirectSum ℤ fun q => ℂ_[p] ⊗[E] P q) →ₗ[ℂ_[p]] W)
    (hξp : ∀ q c d,
      ξp (DirectSum.lof ℂ_[p] ℤ (fun q => ℂ_[p] ⊗[E] P q) q
        (c ⊗ₜ[E] d)) = c • embp q d) :
    (∀ q, Function.Bijective (φ q)) ∧
      (Function.Bijective ξ ↔ Function.Bijective ξp) := by
  have hnonzero (q : ℤ) (g : G p K) :
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) ≠ 0 :=
    cyclotomicScalar_zpow_ne_zero p (χ g) (-q)
  have hbij (q : ℤ) : Function.Bijective (φ q) := by
    constructor
    · exact arbitrary_extension_eigenspace_baseChange_injective p K ρ hsemi
        (fun g => (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q))
        (hnonzero q) (emb q) (hemb q) (heigen q)
        (embp q).toAddMonoidHom (φ q) (hφ q)
    · exact hsurj q
  refine ⟨hbij, ?_⟩
  exact graded_baseChange_bijective_iff D P
    (fun q => emb q) (fun q => embp q) φ hbij hφ ξ hξ ξp hξp

#print axioms NT0118Development.actual_unramified_comparisons_of_surjective

theorem actual_completed_unramified_injective
    (χ : G p K →* ℤ_[p]ˣ)
    (E : Type*) [Field E] [Algebra K E] [Algebra E ℂ_[p]]
    [IsScalarTower K E ℂ_[p]]
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    [Module K W] [IsScalarTower K ℂ_[p] W] [Module E W]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module K (D q)]
    (emb : ∀ q, D q →ₗ[K] W)
    (hemb : ∀ q, Function.Injective (emb q))
    (heigen : ∀ q (d : D q) g,
      ρ g (emb q d) =
        (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb q d)
    (P : ℤ → Type*) [∀ q, AddCommGroup (P q)] [∀ q, Module E (P q)]
    (embp : ∀ q, P q →ₗ[E] W)
    (φ : ∀ q, E ⊗[K] D q →ₗ[E] P q)
    (hφ : ∀ q a d,
      embp q (φ q (a ⊗ₜ[K] d)) =
        (algebraMap E ℂ_[p] a) • emb q d) :
    ∀ q, Function.Injective (φ q) := by
  intro q
  exact arbitrary_extension_eigenspace_baseChange_injective p K ρ hsemi
    (fun g => (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q))
    (fun g => cyclotomicScalar_zpow_ne_zero p (χ g) (-q))
    (emb q) (hemb q) (heigen q) (embp q).toAddMonoidHom
    (φ q) (hφ q)

#print axioms NT0118Development.actual_completed_unramified_injective

theorem independent_inertia_eigenvectors
    {E W ι : Type*} [Field E] [Algebra E ℂ_[p]]
    [AddCommGroup W] [Module ℂ_[p] W] [Module E W]
    [IsScalarTower E ℂ_[p] W] [Fintype ι] [DecidableEq ι]
    (H : Subgroup (G p K))
    (hfixed : ∀ c : ℂ_[p], (∀ g ∈ H, g • c = c) →
      ∃ a : E, algebraMap E ℂ_[p] a = c)
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (v : ι → W) (hv : LinearIndependent E v)
    (heigen : ∀ g ∈ H, ∀ i,
      ρ g (v i) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • v i) :
    LinearIndependent ℂ_[p] v := by
  let act : H → W →+ W := fun g => cyclotomicTwist p K ρ χ q g
  let actE : H → ℂ_[p] → ℂ_[p] := fun g c => (g : G p K) • c
  have hfix : ∀ g i, act g (v i) = v i := by
    intro g i
    exact (cyclotomicTwist_fixed_iff_eigen p K ρ χ q g (v i)).mpr
      (heigen g g.property i)
  have hs : ∀ g c w, act g (c • w) = (actE g c) • act g w := by
    intro g c w
    exact cyclotomicTwist_semilinear p K ρ χ q hsemi g c w
  apply independent_fixed_vectors v hv
    (fun a w => (IsScalarTower.algebraMap_smul ℂ_[p] a w).symm)
    actE (fun g => smul_one (g : G p K)) act hs
  · intro c hc
    exact hfixed c (fun g hg => hc ⟨g, hg⟩)
  · exact hfix

#print axioms NT0118Development.independent_inertia_eigenvectors

theorem independent_inertia_eigenvectors_all
    {E W ι : Type*} [Field E] [Algebra E ℂ_[p]]
    [AddCommGroup W] [Module ℂ_[p] W] [Module E W]
    [IsScalarTower E ℂ_[p] W]
    (H : Subgroup (G p K))
    (hfixed : ∀ c : ℂ_[p], (∀ g ∈ H, g • c = c) →
      ∃ a : E, algebraMap E ℂ_[p] a = c)
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (v : ι → W) (hv : LinearIndependent E v)
    (heigen : ∀ g ∈ H, ∀ i,
      ρ g (v i) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • v i) :
    LinearIndependent ℂ_[p] v := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  apply independent_inertia_eigenvectors p K H hfixed ρ χ q hsemi
    (v ∘ (Subtype.val : s → ι))
    (hv.comp _ Subtype.val_injective)
  intro g hg i
  exact heigen g hg i

#print axioms NT0118Development.independent_inertia_eigenvectors_all

theorem finite_inertia_eigenspace
    {E W D : Type*} [Field E] [Algebra E ℂ_[p]]
    [AddCommGroup W] [Module ℂ_[p] W] [Module.Finite ℂ_[p] W]
    [Module E W] [IsScalarTower E ℂ_[p] W]
    [AddCommGroup D] [Module E D]
    (H : Subgroup (G p K))
    (hfixed : ∀ c : ℂ_[p], (∀ g ∈ H, g • c = c) →
      ∃ a : E, algebraMap E ℂ_[p] a = c)
    (ρ : G p K → W →+ W)
    (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (emb : D →ₗ[E] W) (hemb : Function.Injective emb)
    (heigen : ∀ d g, g ∈ H →
      ρ g (emb d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb d) :
    Module.Finite E D := by
  classical
  let b := Module.Free.chooseBasis E D
  have hliE : LinearIndependent E (fun i => emb (b i)) :=
    b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hemb)
  have hliCp : LinearIndependent ℂ_[p] (fun i => emb (b i)) :=
    independent_inertia_eigenvectors_all p K H hfixed ρ χ q hsemi
      (fun i => emb (b i)) hliE (fun g hg i => heigen (b i) g hg)
  letI : Finite (Module.Free.ChooseBasisIndex E D) := hliCp.finite
  exact Module.Finite.of_basis b

#print axioms NT0118Development.finite_inertia_eigenspace

theorem actual_completed_unramified_eigenspace_finite
    (χ : G p K →* ℤ_[p]ˣ)
    (E : Type*) [Field E] [Algebra K E] [Algebra E ℂ_[p]]
    [IsScalarTower K E ℂ_[p]]
    (hE : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K E)
    (H : Subgroup (G p K))
    (hH : H = LeanNTBench.PAdicHodge.padicInertia p K)
    {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
    [Module.Finite ℂ_[p] W] [Module E W] [IsScalarTower E ℂ_[p] W]
    (ρ : G p K → W →+ W)
    (hsemi : ∀ (g : G p K) (c : ℂ_[p]) (w : W),
      ρ g (c • w) = (g • c) • ρ g w)
    (D : ℤ → Type*) [∀ q, AddCommGroup (D q)] [∀ q, Module E (D q)]
    (emb : ∀ q, D q →ₗ[E] W)
    (hemb : ∀ q, Function.Injective (emb q))
    (heigen : ∀ q (d : D q) g, g ∈ H →
      ρ g (emb q d) =
        (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • emb q d) :
    ∀ q, Module.Finite E (D q) := by
  have hfixed (c : ℂ_[p]) (hc : ∀ g ∈ H, g • c = c) :
      ∃ a : E, algebraMap E ℂ_[p] a = c := by
    have hm : c ∈ (LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K : Set ℂ_[p]) := by
      rw [completedUnramified_eq_fixed_scalars p K]
      simpa only [← hH] using hc
    rw [← hE] at hm
    exact hm
  intro q
  exact finite_inertia_eigenspace p K H hfixed ρ χ q hsemi
    (emb q) (hemb q) (heigen q)

#print axioms NT0118Development.actual_completed_unramified_eigenspace_finite

theorem cyclotomicTwist_continuous_of_scalar_continuous
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W]
    (ρ : G p K → W →+ W) (χ : G p K →* ℤ_[p]ˣ) (q : ℤ)
    (hρ : Continuous (fun gw : G p K × W => ρ gw.1 gw.2))
    (hscalar : Continuous (fun g : G p K =>
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ q)) :
    Continuous (fun gw : G p K × W =>
      cyclotomicTwist p K ρ χ q gw.1 gw.2) := by
  change Continuous (fun gw : G p K × W =>
    (cyclotomicScalar p (χ gw.1 : ℤ_[p])) ^ q • ρ gw.1 gw.2)
  exact (hscalar.comp continuous_fst).smul hρ

#print axioms NT0118Development.cyclotomicTwist_continuous_of_scalar_continuous

theorem cyclotomicScalar_continuous :
    Continuous (cyclotomicScalar p : ℤ_[p] → ℂ_[p]) := by
  have hiso : Isometry (cyclotomicScalar p : ℤ_[p] → ℂ_[p]) := by
    apply AddMonoidHomClass.isometry_of_norm (cyclotomicScalar p)
    intro x
    change ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ = ‖x‖
    exact (PadicComplex.norm_extends' p (x : ℚ_[p])).trans PadicInt.norm_def.symm
  exact hiso.continuous

#print axioms NT0118Development.cyclotomicScalar_continuous

end
end NT0118Development

/-! #### Inlined from the NT-0118 development file `NT0118Valuation.lean` -/


/-!
NT-0118 scratch, Stage A: the valuation bridge (B1/B2) for
Brinon–Conrad Theorem 2.4.6.

Status 2026-10-20 (this session): complete through B2.
* BasicAPI: `vΩ` computations (`vΩ_equiv`, `vΩ_p`, `mem_OΩ_iff`, `resΩ_ne_zero_iff`,
  `isUnit_OΩ_iff`, `isUnit_Oint_iff`, `residue_Oint_eq_zero_iff`).
* ResidueAlgClosed: `vΩ_le_one_of_monic_root`, `kΩ_isAlgClosed`.
* ConjBound: `vΩ_sum_le_one`, `vΩ_prod_le_one`, `vΩ_esymm_le_one`, `vΩ_root_le_one`,
  `vΩ_minpoly_coeff_le_one`, `isAlgebraic_Ω`, `normal_Ω`, `isGalois_Ω`.
* RootLift: factorization `OΩ_eq_prod_roots`, `resΩ_map_eq_prod`, root-lift
  surjectivity `exists_root_residue` and injectivity `root_eq_of_residue_eq`
  (separable reduction), `map_prod_X_sub_C`, `mem_prod_roots`.
* IntermediateFields: `Oint`, `kOf`, `OintToOΩ`, `kOfToKΩ`, `algebraMap_kOf_kΩ`.
* PrimeResidue: `zpToOintBot` surjective, `zmodToKBot` surjective,
  `Finite (kOf p ⊥)`, `PerfectField (kOf p ⊥)`.
* Algebraicity: `minpoly_bot_lift`, `OintIncl`, tower instances,
  `isAlgebraic_kOf_bot`, `isAlgebraic_kΩ_bot`, `isAlgebraic_kOf_kΩ`,
  `perfectField_kOf`, `isGalois_kΩ` (so `kΩ` is the algebraic closure of the
  residue field `kOf p K`, Galois over it).
* ResidueMaxUnramified (B1f): `exists_maxUnramified_residue` —
  residue field of `K^un` is all of `kΩ`.
* ResidueAction (B2): `residueAction`, `residueAction_continuous`,
  `exists_residueAction_eq`, `residueAction_surjective` (compactness),
  `padicInertia_eq_ker_residueRingAutHom`, `ker_residueAction`.
* ResidueActionAlg: `residueActionEquiv` (G_K/I_K ≃* Gal(kΩ/k)),
  `residueActionHomeo` (homeomorphism), `isOpen_residueStabilizer`.


Concrete objects: `Ω = PadicAlgCl p` with the spectral-norm valuation
`v : Valuation Ω ℝ≥0`, its integer ring `OΩ = padicClosureIntegers p`, and the
residue field `kΩ = IsLocalRing.ResidueField ↥OΩ`.

Targets of this file:
* A1/A2: the `e·f ≤ n` independence lemmas for finite extensions of intermediate
  fields of `Ω`.
* A3: reduction on `N`-th roots of unity (`p ∤ N`) is bijective.
* A4: the residue field of the inertia fixed field `K^un` is all of `kΩ`
  (`k_{K^un} = kΩ`), and every element of `kΩ` is a prime-to-`p` root of unity.
* A5: canonical unramified extensions from roots of unity, with full Galois
  group identified with the residue Galois group.
* A6: the residue action `G_K → Gal(kΩ/k)` is surjective (compactness).
* A7: finite subextensions of `K^un` are unramified: `I(F/K) = 1`,
  `[F:K] = [k_F : k]`, and `v(F^×) = v(K^×)`.

All proof-only NT0118 material; final destination is inlining into
`solutions/BrinonConrad_Thm_2_4_6.lean`.
-/

namespace NT0118Valuation

open scoped NNReal
open Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- The algebraic closure of `ℚ_[p]` (Mathlib's `PadicAlgCl`). -/
abbrev Ω : Type := PadicAlgCl p

/-- The residue field of the valuation integers of `Ω`. -/
abbrev kΩ : Type := IsLocalRing.ResidueField ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)

/-- The valuation integers as a type. -/
abbrev OΩ : Type := ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)

/-- The reduction map on integers. -/
noncomputable abbrev resΩ : OΩ p →+* kΩ p :=
  IsLocalRing.residue _

section BasicAPI

variable {p}

/-- The valuation on `Ω` is the norm. -/
theorem vΩ_eq_nnnorm (x : Ω p) : Valued.v x = ‖x‖₊ := rfl

theorem vΩ_algebraMap (x : ℚ_[p]) : Valued.v (algebraMap ℚ_[p] (Ω p) x) = ‖x‖₊ :=
  nnnorm_algebraMap' _ _

/-- `K`-algebra automorphisms of `Ω` preserve the valuation. -/
theorem vΩ_equiv (K : IntermediateField ℚ_[p] (Ω p)) (σ : Ω p ≃ₐ[K] Ω p) (x : Ω p) :
    Valued.v (σ x) = Valued.v x := by
  apply NNReal.coe_injective
  show ‖σ x‖ = ‖x‖
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm

theorem vΩ_p : Valued.v (p : Ω p) = (p : ℝ≥0)⁻¹ := by
  rw [show (p : Ω p) = algebraMap ℚ_[p] (Ω p) (p : ℚ_[p]) by simp, vΩ_algebraMap]
  apply NNReal.coe_injective
  push_cast
  exact Padic.norm_p

theorem vΩ_natCast (n : ℕ) : Valued.v (n : Ω p) ≤ 1 := by
  rw [show (n : Ω p) = algebraMap ℚ_[p] (Ω p) (n : ℚ_[p]) by simp, vΩ_algebraMap]
  rw [← NNReal.coe_le_coe]
  push_cast
  have h := Padic.norm_int_le_one (p := p) (n : ℤ)
  rw [Int.cast_natCast] at h
  exact h

theorem vΩ_natCast_eq_one_of_not_dvd (n : ℕ) (h : ¬ p ∣ n) :
    Valued.v (n : Ω p) = 1 := by
  rw [show (n : Ω p) = algebraMap ℚ_[p] (Ω p) (n : ℚ_[p]) by simp, vΩ_algebraMap]
  apply NNReal.coe_injective
  push_cast
  rw [Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr h

theorem vΩ_eq_one_of_pow_eq_one {x : Ω p} {N : ℕ} (hN : 0 < N) (h : x ^ N = 1) :
    Valued.v x = 1 := by
  have h1 : Valued.v x ^ N = 1 := by
    rw [← map_pow, h, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg (zero_le _) hN.ne').mp h1

/-- Membership in the valuation integers. -/
theorem mem_OΩ_iff (x : Ω p) :
    x ∈ LeanNTBench.PAdicHodge.padicClosureIntegers p ↔ Valued.v x ≤ 1 :=
  Iff.rfl

theorem mem_maximalIdeal_OΩ_iff (x : ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)) :
    x ∈ IsLocalRing.maximalIdeal ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p) ↔
      Valued.v (x : Ω p) < 1 :=
  Valuation.mem_maximalIdeal_iff (K := Ω p) (v := Valued.v)

theorem resΩ_ne_zero_iff (x : ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)) :
    resΩ p x ≠ 0 ↔ Valued.v (x : Ω p) = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  constructor
  · rintro ⟨u, rfl⟩
    have hab : ((u : OΩ p) : Ω p) * (((u⁻¹ : (OΩ p)ˣ) : OΩ p) : Ω p) = 1 := by
      exact_mod_cast Units.mul_inv u
    have hv : Valued.v ((u : OΩ p) : Ω p) *
        Valued.v (((u⁻¹ : (OΩ p)ˣ) : OΩ p) : Ω p) = 1 := by
      rw [← map_mul, hab, Valuation.map_one]
    have hle : Valued.v ((u : OΩ p) : Ω p) ≤ 1 := (u : OΩ p).2
    have hle' : Valued.v (((u⁻¹ : (OΩ p)ˣ) : OΩ p) : Ω p) ≤ 1 :=
      (((u⁻¹ : (OΩ p)ˣ) : OΩ p)).2
    have hge : (1 : ℝ≥0) ≤ Valued.v ((u : OΩ p) : Ω p) := by
      calc (1 : ℝ≥0) = Valued.v ((u : OΩ p) : Ω p) *
              Valued.v (((u⁻¹ : (OΩ p)ˣ) : OΩ p) : Ω p) := hv.symm
        _ ≤ Valued.v ((u : OΩ p) : Ω p) * 1 := by gcongr
        _ = Valued.v ((u : OΩ p) : Ω p) := mul_one _
    exact le_antisymm hle hge
  · intro h
    have hx0 : (x : Ω p) ≠ 0 := by
      intro hx0; rw [hx0] at h; simp at h
    rw [isUnit_iff_exists]
    refine ⟨⟨((x : Ω p))⁻¹, ?_⟩, ?_⟩
    · show Valued.v ((x : Ω p))⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · constructor <;> apply Subtype.ext
      · exact mul_inv_cancel₀ hx0
      · exact inv_mul_cancel₀ hx0

end BasicAPI

section ResidueAlgClosed

open Polynomial

variable {p}

/-- Roots in `Ω` of a monic polynomial with integral coefficients are integral. -/
theorem vΩ_le_one_of_monic_root {f : (OΩ p)[X]} (hf : f.Monic) {x : Ω p}
    (hx : Polynomial.aeval x f = 0) : Valued.v x ≤ 1 := by
  have hi : IsIntegral (OΩ p) x := ⟨f, hf, hx⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff
    (R := ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)) (K := Ω p)).mp hi
  rw [← hy]
  exact y.2

/-- The residue field of the valuation integers of the algebraic closure of `ℚ_[p]`
is algebraically closed. -/
instance kΩ_isAlgClosed : IsAlgClosed (kΩ p) := by
  apply IsAlgClosed.of_exists_root
  intro q hqmon hqi
  have hlift : q ∈ Polynomial.lifts (resΩ p) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (q.coeff n)
    exact ⟨y, hy⟩
  obtain ⟨f, hmap, hdeg, hfmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hqmon
  have hdegf : (f.map (algebraMap (OΩ p) (Ω p))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective (OΩ p) (Ω p))]
    rw [hdeg]
    exact (Polynomial.degree_pos_of_irreducible hqi).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdegf
  rw [Polynomial.IsRoot.def] at hx
  have hi : IsIntegral (OΩ p) x := ⟨f, hfmon, by
    rw [← Polynomial.eval_map]; exact hx⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff
    (R := ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)) (K := Ω p)).mp hi
  refine ⟨resΩ p y, ?_⟩
  have h0 : f.eval₂ (RingHom.id (OΩ p)) y = 0 := by
    apply IsFractionRing.injective (R := OΩ p) (K := Ω p)
    rw [Polynomial.hom_eval₂ f (RingHom.id (OΩ p)) (algebraMap (OΩ p) (Ω p)) y,
      RingHom.comp_id, map_zero, hy, ← Polynomial.eval_map]
    exact hx
  have key := Polynomial.hom_eval₂ f (RingHom.id (OΩ p)) (resΩ p) y
  rw [RingHom.comp_id, h0, map_zero] at key
  rw [← hmap, Polynomial.eval_map]
  exact key.symm

end ResidueAlgClosed

section ConjBound

open Polynomial

variable {p}

/-- `Ω` is algebraic over any intermediate field of `Ω / ℚ_[p]`. -/
instance isAlgebraic_Ω (K : IntermediateField ℚ_[p] (Ω p)) : Algebra.IsAlgebraic ↥K (Ω p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := ↥K) (A := Ω p)

/-- `Ω` is normal over any intermediate field. -/
instance normal_Ω (K : IntermediateField ℚ_[p] (Ω p)) : Normal ↥K (Ω p) where
  toIsAlgebraic := inferInstance
  splits' x := IsAlgClosed.splits_codomain (minpoly ↥K x)

/-- `Ω` is Galois over any intermediate field. -/
instance isGalois_Ω (K : IntermediateField ℚ_[p] (Ω p)) : IsGalois ↥K (Ω p) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, inferInstance⟩

theorem vΩ_sum_le_one {s : Multiset (Ω p)} (hs : ∀ x ∈ s, Valued.v x ≤ 1) :
    Valued.v s.sum ≤ 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.sum_cons]
      refine le_trans (map_add_le_max _ _ _) (max_le (hs a (Multiset.mem_cons_self a s)) ?_)
      exact ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)

theorem vΩ_prod_le_one {s : Multiset (Ω p)} (hs : ∀ x ∈ s, Valued.v x ≤ 1) :
    Valued.v s.prod ≤ 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.prod_cons, map_mul]
      exact mul_le_one₀ (hs a (Multiset.mem_cons_self a s)) (zero_le _)
        (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem vΩ_esymm_le_one {s : Multiset (Ω p)} (hs : ∀ x ∈ s, Valued.v x ≤ 1) (n : ℕ) :
    Valued.v (Multiset.esymm s n) ≤ 1 := by
  unfold Multiset.esymm
  apply vΩ_sum_le_one
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  apply vΩ_prod_le_one
  intro z hz
  exact hs z (Multiset.subset_of_le (Multiset.mem_powersetCard.mp ht).1 hz)

/-- Roots of the minimal polynomial of an integral element are integral. -/
theorem vΩ_root_le_one (K : IntermediateField ℚ_[p] (Ω p)) {y : Ω p} (hy : Valued.v y ≤ 1)
    {z : Ω p} (hz : Polynomial.aeval z (minpoly ↥K y) = 0) : Valued.v z ≤ 1 := by
  have hyi : IsAlgebraic ↥K y := Algebra.IsAlgebraic.isAlgebraic y
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (L := Ω p) hyi hz
  rw [← hσ, vΩ_equiv K σ y]
  exact hy

/-- The coefficients of the minimal polynomial of an integral element are integral. -/
theorem vΩ_minpoly_coeff_le_one (K : IntermediateField ℚ_[p] (Ω p)) {y : Ω p}
    (hy : Valued.v y ≤ 1) (n : ℕ) :
    Valued.v (algebraMap ↥K (Ω p) ((minpoly ↥K y).coeff n)) ≤ 1 := by
  classical
  set P := minpoly ↥K y
  have hyi : IsIntegral ↥K y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set fΩ : (Ω p)[X] := P.map (algebraMap ↥K (Ω p)) with hfΩ
  have hfmon : fΩ.Monic := (minpoly.monic hyi).map _
  have hfsplits : fΩ.Splits := IsAlgClosed.splits fΩ
  have hcard : fΩ.roots.card = fΩ.natDegree := hfsplits.natDegree_eq_card_roots.symm
  have hroots : ∀ z ∈ fΩ.roots, Valued.v z ≤ 1 := by
    intro z hz
    rw [Polynomial.mem_roots (hfmon.ne_zero)] at hz
    apply vΩ_root_le_one K hy
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hz
  rw [← Polynomial.coeff_map]
  by_cases hn : n ≤ fΩ.natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_card hcard hn, hfmon.leadingCoeff, one_mul]
    rcases neg_one_pow_eq_or (R := Ω p) (n := fΩ.natDegree - n) with h | h <;> rw [h]
    · rw [one_mul]; exact vΩ_esymm_le_one hroots _
    · rw [neg_one_mul, Valuation.map_neg]; exact vΩ_esymm_le_one hroots _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn), map_zero]
    exact zero_le _

end ConjBound

section RootLift

open Polynomial

variable {p}

/-- Mapping a product of linear factors along a ring hom. -/
theorem map_prod_X_sub_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Multiset R) :
    ((s.map fun a => X - C a).prod).map φ = (s.map fun a => X - C (φ a)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, ih]
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- A monic polynomial over `OΩ` factors over `OΩ` according to its roots in `Ω`
(which are all integral). -/
theorem OΩ_eq_prod_roots {f : (OΩ p)[X]} (hf : f.Monic) :
    ∃ s : Multiset (OΩ p),
      s.card = f.natDegree ∧
      (∀ a ∈ s, (f.map (algebraMap (OΩ p) (Ω p))).eval (a : Ω p) = 0) ∧
      f = (s.map fun a => X - C a).prod := by
  classical
  set fΩ : (Ω p)[X] := f.map (algebraMap (OΩ p) (Ω p)) with hfΩ
  have hfΩmon : fΩ.Monic := hf.map _
  have hfΩsplit : fΩ.Splits := IsAlgClosed.splits fΩ
  have key : ∀ z : Ω p, z ∈ fΩ.roots → ∃ a : OΩ p, (a : Ω p) = z := by
    intro z hz
    have hz0 : fΩ.eval z = 0 := (Polynomial.mem_roots hfΩmon.ne_zero).mp hz
    have hi : IsIntegral (OΩ p) z := ⟨f, hf, by
      show Polynomial.aeval z f = 0
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hz0⟩
    exact (IsIntegrallyClosed.isIntegral_iff
      (R := ↥(LeanNTBench.PAdicHodge.padicClosureIntegers p)) (K := Ω p)).mp hi
  have key2 : ∀ z : Ω p, ∃ a : OΩ p, z ∈ fΩ.roots → (a : Ω p) = z := by
    intro z
    by_cases hz : z ∈ fΩ.roots
    · obtain ⟨a, ha⟩ := key z hz
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose lft hlft using key2
  refine ⟨fΩ.roots.map lft, ?_, ?_, ?_⟩
  · rw [Multiset.card_map, ← hfΩsplit.natDegree_eq_card_roots]
    exact hf.natDegree_map _
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    show (f.map (algebraMap (OΩ p) (Ω p))).eval ((lft z : OΩ p) : Ω p) = 0
    rw [hlft z hz]
    exact (Polynomial.mem_roots hfΩmon.ne_zero).mp hz
  · apply Polynomial.map_injective (algebraMap (OΩ p) (Ω p))
      (IsFractionRing.injective (OΩ p) (Ω p))
    rw [map_prod_X_sub_C, Multiset.map_map]
    calc f.map (algebraMap (OΩ p) (Ω p))
        = (fΩ.roots.map fun z => X - C z).prod :=
          hfΩsplit.eq_prod_roots_of_monic hfΩmon
      _ = (fΩ.roots.map fun z =>
              X - C (algebraMap (OΩ p) (Ω p) (lft z))).prod := by
          refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz => ?_)
          rw [show (algebraMap (OΩ p) (Ω p)) (lft z) = z from hlft z hz]

/-- The reduction of a monic integral polynomial splits over `kΩ` according to the
residues of a system of roots. -/
theorem resΩ_map_eq_prod {f : (OΩ p)[X]} (hf : f.Monic) :
    ∃ s : Multiset (OΩ p), s.card = f.natDegree ∧
      (∀ a ∈ s, (f.map (algebraMap (OΩ p) (Ω p))).eval (a : Ω p) = 0) ∧
      f.map (resΩ p) = (s.map fun a => X - C (resΩ p a)).prod := by
  obtain ⟨s, hcard, hroots, hfactor⟩ := OΩ_eq_prod_roots hf
  refine ⟨s, hcard, hroots, ?_⟩
  rw [hfactor, map_prod_X_sub_C]

/-- Every root in `OΩ` of a factored monic polynomial lies in the root multiset. -/
theorem mem_prod_roots {f : (OΩ p)[X]} {s : Multiset (OΩ p)}
    (hfactor : f = (s.map fun a => X - C a).prod) {c : OΩ p}
    (hc : (f.map (algebraMap (OΩ p) (Ω p))).eval (c : Ω p) = 0) : c ∈ s := by
  have h1 : (f.map (algebraMap (OΩ p) (Ω p))) =
      (s.map fun a => X - C (algebraMap (OΩ p) (Ω p) a)).prod := by
    rw [hfactor, map_prod_X_sub_C]
  rw [h1, Polynomial.eval_multiset_prod, Multiset.map_map] at hc
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hc
  rw [Multiset.prod_eq_zero_iff] at hc
  obtain ⟨a, ha, ht0⟩ := Multiset.mem_map.mp hc
  rw [sub_eq_zero] at ht0
  have hca : c = a := Subtype.ext ht0
  rw [hca]; exact ha

/-- Surjectivity of the residue map on roots of a monic polynomial. -/
theorem exists_root_residue {f : (OΩ p)[X]} (hf : f.Monic) {yb : kΩ p}
    (hyb : (f.map (resΩ p)).eval yb = 0) :
    ∃ a : OΩ p, (f.map (algebraMap (OΩ p) (Ω p))).eval (a : Ω p) = 0 ∧ resΩ p a = yb := by
  obtain ⟨s, hcard, hroots, hfactor⟩ := resΩ_map_eq_prod hf
  have h0 : ((s.map fun a => X - C (resΩ p a)).prod).eval yb = 0 := by
    rw [← hfactor]; exact hyb
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h0
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h0
  rw [Multiset.prod_eq_zero_iff] at h0
  obtain ⟨a, ha, ht0⟩ := Multiset.mem_map.mp h0
  rw [sub_eq_zero] at ht0
  exact ⟨a, hroots a ha, ht0.symm⟩

/-- Injectivity of the residue map on roots when the reduction is separable. -/
theorem root_eq_of_residue_eq {f : (OΩ p)[X]} (hf : f.Monic)
    (hsep : (f.map (resΩ p)).Separable) {a b : OΩ p}
    (ha : (f.map (algebraMap (OΩ p) (Ω p))).eval (a : Ω p) = 0)
    (hb : (f.map (algebraMap (OΩ p) (Ω p))).eval (b : Ω p) = 0)
    (hres : resΩ p a = resΩ p b) : a = b := by
  obtain ⟨s, hcard, hroots, hfactor⟩ := OΩ_eq_prod_roots hf
  have ha_mem := mem_prod_roots hfactor ha
  have hb_mem := mem_prod_roots hfactor hb
  have hfac : f.map (resΩ p) = ((s.map fun a => resΩ p a).map fun a => X - C a).prod := by
    rw [Multiset.map_map, hfactor, map_prod_X_sub_C]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
    rfl
  have hsep' : ((s.map fun a => resΩ p a).map fun a => X - C a).prod.Separable :=
    hfac ▸ hsep
  have hnodup : (s.map fun a => resΩ p a).Nodup :=
    Polynomial.nodup_of_separable_prod hsep'
  exact Multiset.inj_on_of_nodup_map hnodup a ha_mem b hb_mem hres

end RootLift

section IntermediateFields

open Polynomial

/-- The valuation integers of an intermediate field of `Ω / ℚ_[p]`. -/
noncomputable abbrev Oint (E : IntermediateField ℚ_[p] (Ω p)) : ValuationSubring ↥E :=
  (LeanNTBench.PAdicHodge.padicClosureIntegers p).comap (algebraMap ↥E (Ω p))

/-- The residue field of an intermediate field. -/
noncomputable abbrev kOf (E : IntermediateField ℚ_[p] (Ω p)) : Type :=
  IsLocalRing.ResidueField ↥(Oint p E)

/-- Inclusion of the integers of `E` into the integers of `Ω`. -/
noncomputable def OintToOΩ (E : IntermediateField ℚ_[p] (Ω p)) : ↥(Oint p E) →+* OΩ p :=
  RingHom.codRestrict ((algebraMap ↥E (Ω p)).comp (Oint p E).subtype)
    (LeanNTBench.PAdicHodge.padicClosureIntegers p).toSubring fun x => x.2

@[simp]
theorem OintToOΩ_apply (E : IntermediateField ℚ_[p] (Ω p)) (x : ↥(Oint p E)) :
    ((OintToOΩ p E x : OΩ p) : Ω p) = ((x : ↥E) : Ω p) := rfl

/-- The integers-inclusion in `algebraMap` form. -/
theorem OintToOΩ_algebraMap (E : IntermediateField ℚ_[p] (Ω p)) (x : ↥(Oint p E)) :
    algebraMap (OΩ p) (Ω p) (OintToOΩ p E x) = algebraMap ↥E (Ω p) (x : ↥E) := rfl

variable {p}

theorem isUnit_OΩ_iff (x : OΩ p) : IsUnit x ↔ Valued.v (x : Ω p) = 1 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit x).symm.trans (resΩ_ne_zero_iff x)

/-- Units of the integers of `E` are the elements of valuation `1`. -/
theorem isUnit_Oint_iff (E : IntermediateField ℚ_[p] (Ω p)) (a : ↥(Oint p E)) :
    IsUnit a ↔ Valued.v ((a : ↥E) : Ω p) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hle1 : Valued.v (((u : ↥(Oint p E)) : ↥E) : Ω p) ≤ 1 := (u : ↥(Oint p E)).2
    have hle2 : Valued.v ((((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E)) : ↥E) : Ω p) ≤ 1 :=
      (((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E))).2
    have hmul : Valued.v (((u : ↥(Oint p E)) : ↥E) : Ω p) *
        Valued.v ((((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E)) : ↥E) : Ω p) = 1 := by
      rw [← map_mul]
      have h1 : (((u : ↥(Oint p E)) : ↥E) : Ω p) *
          ((((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E)) : ↥E) : Ω p) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [h1, Valuation.map_one]
    rcases eq_or_lt_of_le hle1 with h | h
    · exact h
    · exfalso
      have hlt : Valued.v (((u : ↥(Oint p E)) : ↥E) : Ω p) *
          Valued.v ((((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E)) : ↥E) : Ω p) < 1 := by
        calc Valued.v (((u : ↥(Oint p E)) : ↥E) : Ω p) *
              Valued.v ((((u⁻¹ : (↥(Oint p E))ˣ) : ↥(Oint p E)) : ↥E) : Ω p)
            ≤ Valued.v (((u : ↥(Oint p E)) : ↥E) : Ω p) * 1 :=
              mul_le_mul_of_nonneg_left hle2 (zero_le _)
          _ < 1 := by rw [mul_one]; exact h
      rw [hmul] at hlt
      exact lt_irrefl _ hlt
  · intro h
    have hne : (a : ↥E) ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    rw [isUnit_iff_exists]
    refine ⟨⟨(a : ↥E)⁻¹, ?_⟩, ?_⟩
    · show Valued.v (algebraMap ↥E (Ω p) (↑a)⁻¹) ≤ 1
      have he : algebraMap ↥E (Ω p) (↑a)⁻¹ = (((a : ↥E) : Ω p))⁻¹ := rfl
      rw [he, map_inv₀, h, inv_one]
    · constructor <;> apply Subtype.ext
      · exact mul_inv_cancel₀ hne
      · exact inv_mul_cancel₀ hne

/-- The residue of an integer of `E` vanishes iff its valuation is `< 1`. -/
theorem residue_Oint_eq_zero_iff (E : IntermediateField ℚ_[p] (Ω p)) (x : ↥(Oint p E)) :
    IsLocalRing.residue _ x = 0 ↔ Valued.v ((x : ↥E) : Ω p) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have h1 : Valued.v ((x : ↥E) : Ω p) = 1 := le_antisymm x.2 hlt
    have hu : IsUnit x := (isUnit_Oint_iff E x).mpr h1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
    exact h hu
  · intro h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [isUnit_Oint_iff] at hu
    rw [hu] at h
    exact lt_irrefl _ h

/-- The residue map of `E`'s integers is nonzero exactly at the units. -/
theorem residue_Oint_ne_zero_iff (E : IntermediateField ℚ_[p] (Ω p)) (x : ↥(Oint p E)) :
    IsLocalRing.residue _ x ≠ 0 ↔ Valued.v ((x : ↥E) : Ω p) = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  exact isUnit_Oint_iff E x

instance (E : IntermediateField ℚ_[p] (Ω p)) : IsLocalHom (OintToOΩ p E) where
  map_nonunit a ha := by
    have hv : Valued.v ((a : ↥E) : Ω p) = 1 := by
      have h := (isUnit_OΩ_iff ((OintToOΩ (p := p) E) a)).mp ha
      rwa [OintToOΩ_apply] at h
    exact (isUnit_Oint_iff E a).mpr hv

/-- The residue field map induced by the inclusion of integers. -/
noncomputable def kOfToKΩ (E : IntermediateField ℚ_[p] (Ω p)) : kOf p E →+* kΩ p :=
  IsLocalRing.ResidueField.map (OintToOΩ p E)

@[simp]
theorem kOfToKΩ_residue (E : IntermediateField ℚ_[p] (Ω p)) (x : ↥(Oint p E)) :
    kOfToKΩ (p := p) E (IsLocalRing.residue _ x) = resΩ p (OintToOΩ p E x) :=
  IsLocalRing.ResidueField.map_residue _ _

/-- The residue field map is injective. -/
theorem kOfToKΩ_injective (E : IntermediateField ℚ_[p] (Ω p)) :
    Function.Injective (kOfToKΩ (p := p) E) :=
  RingHom.injective _

end IntermediateFields

section PrimeResidue

open Polynomial

/-- The canonical map `ℤ_[p] →+* ↥(Oint p ⊥)`. -/
noncomputable def zpToOintBot (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) :=
  RingHom.codRestrict ((algebraMap ℚ_[p] ↥(⊥ : IntermediateField ℚ_[p] (Ω p))).comp
      PadicInt.Coe.ringHom) (Oint p _).toSubring fun x => by
    have h : Valued.v (algebraMap ℚ_[p] (Ω p) (x : ℚ_[p])) ≤ 1 := by
      rw [vΩ_algebraMap]
      exact NNReal.coe_le_coe.mp x.2
    exact h

theorem zpToOintBot_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (((zpToOintBot p x : ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)))) :
        ↥(⊥ : IntermediateField ℚ_[p] (Ω p))) : Ω p) = algebraMap ℚ_[p] (Ω p) (x : ℚ_[p]) := rfl

/-- `zpToOintBot` is surjective: the integers of the prime field are the image of
`ℤ_[p]`. -/
theorem zpToOintBot_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (zpToOintBot p) := by
  intro y
  obtain ⟨x, hx⟩ := Set.mem_range.mp
    (IntermediateField.mem_bot.mp (y : ↥(⊥ : IntermediateField ℚ_[p] (Ω p))).2)
  have hxv : Valued.v (algebraMap ℚ_[p] (Ω p) x) ≤ 1 := by
    rw [hx]
    exact y.2
  refine ⟨⟨x, by
    have hxn : ‖x‖₊ ≤ 1 := by rw [← vΩ_algebraMap]; exact hxv
    exact NNReal.coe_le_coe.mpr hxn⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (zpToOintBot_apply p ⟨x, by
    have hxn : ‖x‖₊ ≤ 1 := by rw [← vΩ_algebraMap]; exact hxv
    exact NNReal.coe_le_coe.mpr hxn⟩).trans hx

/-- The reduction `ℤ_[p] →+* kOf p ⊥`. -/
noncomputable def resZpToKBot (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* kOf p (⊥ : IntermediateField ℚ_[p] (Ω p)) :=
  (IsLocalRing.residue _).comp (zpToOintBot p)

theorem resZpToKBot_p (p : ℕ) [Fact p.Prime] :
    resZpToKBot p (p : ℤ_[p]) = 0 := by
  show IsLocalRing.residue _ (zpToOintBot p (p : ℤ_[p])) = 0
  rw [residue_Oint_eq_zero_iff, zpToOintBot_apply, PadicInt.coe_natCast,
    map_natCast, vΩ_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)

theorem resZpToKBot_ker (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) : resZpToKBot p a = 0 := by
  rw [PadicInt.maximalIdeal_eq_span_p] at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul, resZpToKBot_p, zero_mul]

/-- The canonical map `ZMod p →+* kOf p ⊥`, which is surjective. -/
noncomputable def zmodToKBot (p : ℕ) [Fact p.Prime] :
    ZMod p →+* kOf p (⊥ : IntermediateField ℚ_[p] (Ω p)) :=
  (Ideal.Quotient.lift (IsLocalRing.maximalIdeal ℤ_[p]) (resZpToKBot p)
    (resZpToKBot_ker p)).comp (PadicInt.residueField.symm.toRingHom)

theorem zmodToKBot_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (zmodToKBot p) :=
  (Ideal.Quotient.lift_surjective_of_surjective (IsLocalRing.maximalIdeal ℤ_[p])
    (resZpToKBot_ker p)
    (IsLocalRing.residue_surjective.comp (zpToOintBot_surjective p))).comp
      (PadicInt.residueField (p := p)).symm.surjective

instance (p : ℕ) [Fact p.Prime] :
    Finite (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) :=
  Finite.of_surjective _ (zmodToKBot_surjective p)

instance (p : ℕ) [Fact p.Prime] :
    PerfectField (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) :=
  PerfectField.ofFinite

end PrimeResidue

section Algebraicity

open Polynomial

variable {p}

/-- The minimal polynomial over the prime subfield of an integral element lifts to a
monic polynomial over the integers of `⊥`. -/
theorem minpoly_bot_lift {x : Ω p} (hx : Valued.v x ≤ 1) :
    ∃ P' : (↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))))[X],
      P'.Monic ∧ P'.map (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype =
        minpoly ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) x := by
  classical
  set P := minpoly ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) x with hP
  have hcoeff : ∀ n, P.coeff n ∈ Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)) := fun n =>
    vΩ_minpoly_coeff_le_one _ hx n
  have hlifts : P ∈ Polynomial.lifts
      (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨P.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨P', hmap, -, hmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts
    (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact ⟨P', hmonic, hmap⟩

/-- The inclusion of the integers along an inclusion of intermediate fields. -/
noncomputable def OintIncl {E₀ E : IntermediateField ℚ_[p] (Ω p)} (h : E₀ ≤ E) :
    ↥(Oint p E₀) →+* ↥(Oint p E) :=
  RingHom.codRestrict
    ((IntermediateField.inclusion h).toRingHom.comp (Oint p E₀).subtype)
    (Oint p E).toSubring fun x => by
    show algebraMap ↥E (Ω p) ((IntermediateField.inclusion h) ↑x) ∈
      LeanNTBench.PAdicHodge.padicClosureIntegers p
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_inclusion]
    exact x.2

@[simp]
theorem OintIncl_apply {E₀ E : IntermediateField ℚ_[p] (Ω p)} (h : E₀ ≤ E)
    (x : ↥(Oint p E₀)) :
    ((OintIncl (p := p) h x : ↥(Oint p E)) : Ω p) = ((x : ↥E₀) : Ω p) := by
  show algebraMap ↥E (Ω p) ((IntermediateField.inclusion h) ↑x) = ((x : ↥E₀) : Ω p)
  rw [IntermediateField.algebraMap_apply, IntermediateField.coe_inclusion]

@[simp]
theorem OintIncl_apply_coe {E₀ E : IntermediateField ℚ_[p] (Ω p)} (h : E₀ ≤ E)
    (x : ↥(Oint p E₀)) :
    ((OintIncl (p := p) h x : ↥(Oint p E)) : ↥E) = IntermediateField.inclusion h ↑x := rfl

/-- The composite inclusion is the inclusion. -/
theorem OintToOΩ_comp_OintIncl {E₀ E : IntermediateField ℚ_[p] (Ω p)} (h : E₀ ≤ E) :
    (OintToOΩ p E).comp (OintIncl (p := p) h) = OintToOΩ p E₀ :=
  RingHom.ext fun x => Subtype.ext (by
    simp only [RingHom.comp_apply, OintToOΩ_apply]
    show algebraMap ↥E (Ω p) ((IntermediateField.inclusion h) ↑x) = ((x : ↥E₀) : Ω p)
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_inclusion])

/-- Algebra structure on the integers of `E` over the integers of `⊥`. -/
noncomputable instance algebraOintBot (E : IntermediateField ℚ_[p] (Ω p)) :
    Algebra ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) ↥(Oint p E) :=
  (OintIncl (p := p) bot_le).toAlgebra

/-- Algebra structure on `OΩ` over the integers of `E`. -/
noncomputable instance algebraOintOΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    Algebra ↥(Oint p E) (OΩ p) :=
  (OintToOΩ p E).toAlgebra

instance isLocalHom_algebraMap_Oint_bot (E : IntermediateField ℚ_[p] (Ω p)) :
    IsLocalHom (algebraMap ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) ↥(Oint p E)) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact ⟨fun a ha => by
    have h1 : IsUnit ((OintToOΩ p E) (OintIncl (p := p) bot_le a)) := ha.map _
    rw [← RingHom.comp_apply, OintToOΩ_comp_OintIncl] at h1
    have h2 := (isUnit_OΩ_iff ((OintToOΩ p (⊥ : IntermediateField ℚ_[p] (Ω p))) a)).mp h1
    rw [OintToOΩ_apply] at h2
    exact (isUnit_Oint_iff _ a).mpr h2⟩

instance isLocalHom_algebraMap_Oint_OΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    IsLocalHom (algebraMap ↥(Oint p E) (OΩ p)) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact ⟨fun a ha => by
    have hv : Valued.v ((a : ↥E) : Ω p) = 1 := by
      have h1 := (isUnit_OΩ_iff ((OintToOΩ p E) a)).mp ha
      rwa [OintToOΩ_apply] at h1
    exact (isUnit_Oint_iff E a).mpr hv⟩

/-- The scalar tower for the integers. -/
instance isScalarTower_Oint (E : IntermediateField ℚ_[p] (Ω p)) :
    IsScalarTower ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) ↥(Oint p E) (OΩ p) :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    simp only [RingHom.algebraMap_toAlgebra, OintToOΩ_apply]
    show ((x : ↥(⊥ : IntermediateField ℚ_[p] (Ω p))) : Ω p) =
      algebraMap ↥E (Ω p) ((IntermediateField.inclusion bot_le) ↑x)
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_inclusion])

/-- Every element of `kOf p E` is algebraic over the prime residue field `kOf p ⊥`. -/
theorem isAlgebraic_kOf (E : IntermediateField ℚ_[p] (Ω p)) (yb : kOf p E) :
    IsAlgebraic (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) yb := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective yb
  obtain ⟨P', hmonic, hmap⟩ := minpoly_bot_lift (x := ((y : ↥E) : Ω p)) y.2
  set ι := algebraMap ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) ↥(Oint p E) with hι
  refine ⟨P'.map (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)))),
    (hmonic.map _).ne_zero, ?_⟩
  -- reduce to an evaluation over the integers of `E`
  have hcompat : (algebraMap (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kOf p E)).comp
        (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)))) =
      (IsLocalRing.residue ↥(Oint p E)).comp ι :=
    RingHom.ext fun x => IsLocalRing.ResidueField.algebraMap_residue _
  have h0 : (P'.map ι).eval y = 0 := by
    -- inject into Ω
    have hinj : Function.Injective ((algebraMap ↥E (Ω p)).comp (Oint p E).subtype) := by
      have h1 : Function.Injective (algebraMap ↥E (Ω p)) := RingHom.injective _
      have h2 : Function.Injective (Oint p E).subtype := fun a b hab => Subtype.ext hab
      exact h1.comp h2
    apply hinj
    have htow : ((algebraMap ↥E (Ω p)).comp (Oint p E).subtype).comp ι =
        (algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)).comp
          (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype := by
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, hι, RingHom.algebraMap_toAlgebra,
        ValuationSubring.coe_subtype, OintIncl_apply_coe, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, IntermediateField.algebraMap_apply,
        IntermediateField.coe_inclusion]
    have hval : (((algebraMap ↥E (Ω p)).comp (Oint p E).subtype) y : Ω p) = ((y : ↥E) : Ω p) :=
      rfl
    calc ((algebraMap ↥E (Ω p)).comp (Oint p E).subtype) ((P'.map ι).eval y)
        = (P'.map ι).eval₂ ((algebraMap ↥E (Ω p)).comp (Oint p E).subtype)
            (((algebraMap ↥E (Ω p)).comp (Oint p E).subtype) y) :=
          Polynomial.hom_eval₂ (P'.map ι) (RingHom.id _) _ y
      _ = P'.eval₂ (((algebraMap ↥E (Ω p)).comp (Oint p E).subtype).comp ι)
            (((algebraMap ↥E (Ω p)).comp (Oint p E).subtype) y) := by
          rw [Polynomial.eval₂_map]
      _ = P'.eval₂ ((algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)).comp (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype)
            ((y : ↥E) : Ω p) := by
          rw [htow, hval]
      _ = (P'.map (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype).eval₂
            (algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)) ((y : ↥E) : Ω p) := by
          rw [Polynomial.eval₂_map]
      _ = 0 := by
          rw [hmap, ← Polynomial.aeval_def]
          exact minpoly.aeval _ _
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  have h1 : ((P'.map (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))))).map
        (algebraMap (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kOf p E))) =
      (P'.map ι).map (IsLocalRing.residue ↥(Oint p E)) := by
    rw [Polynomial.map_map, Polynomial.map_map, hcompat]
  rw [h1, Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ (P'.map ι) (RingHom.id ↥(Oint p E))
    (IsLocalRing.residue ↥(Oint p E)) y
  rw [RingHom.comp_id, Polynomial.eval₂_id, h0, map_zero] at h2
  exact h2.symm

instance isAlgebraic_kOf_bot (E : IntermediateField ℚ_[p] (Ω p)) :
    Algebra.IsAlgebraic (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kOf p E) :=
  Algebra.isAlgebraic_def.mpr fun yb => isAlgebraic_kOf E yb

/-- Every element of `kΩ` is algebraic over the prime residue field. -/
theorem isAlgebraic_kΩ (z : kΩ p) :
    IsAlgebraic (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) z := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨P', hmonic, hmap⟩ := minpoly_bot_lift (x := ((y : OΩ p) : Ω p)) y.2
  set ι := algebraMap ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))) (OΩ p) with hι
  refine ⟨P'.map (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)))),
    (hmonic.map _).ne_zero, ?_⟩
  have hcompat : (algebraMap (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kΩ p)).comp
        (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p)))) =
      (resΩ p).comp ι :=
    RingHom.ext fun x => IsLocalRing.ResidueField.algebraMap_residue _
  have h0 : (P'.map ι).eval y = 0 := by
    have hinj : Function.Injective
        (LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype :=
      Subtype.val_injective
    apply hinj
    have htow : ((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype).comp ι =
        (algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)).comp
          (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype := by
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, hι, RingHom.algebraMap_toAlgebra]
      show ((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype)
          ((OintToOΩ p _) x) = _
      rw [ValuationSubring.coe_subtype]
      show (((OintToOΩ p _) x : OΩ p) : Ω p) = _
      rw [OintToOΩ_apply]
      rfl
    calc ((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype) ((P'.map ι).eval y)
        = (P'.map ι).eval₂ ((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype)
            (((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype) y) :=
          Polynomial.hom_eval₂ (P'.map ι) (RingHom.id _) _ y
      _ = P'.eval₂ (((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype).comp ι)
            (((LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype) y) := by
          rw [Polynomial.eval₂_map]
      _ = P'.eval₂ ((algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)).comp (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype)
            ((y : OΩ p) : Ω p) := by
          rw [htow]
          rfl
      _ = (P'.map (Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))).subtype).eval₂
            (algebraMap ↥(⊥ : IntermediateField ℚ_[p] (Ω p)) (Ω p)) ((y : OΩ p) : Ω p) := by
          rw [Polynomial.eval₂_map]
      _ = 0 := by
          rw [hmap, ← Polynomial.aeval_def]
          exact minpoly.aeval _ _
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  have h1 : ((P'.map (IsLocalRing.residue ↥(Oint p (⊥ : IntermediateField ℚ_[p] (Ω p))))).map
        (algebraMap (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kΩ p))) =
      (P'.map ι).map (resΩ p) := by
    rw [Polynomial.map_map, Polynomial.map_map, hcompat]
  rw [h1, Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ (P'.map ι) (RingHom.id (OΩ p)) (resΩ p) y
  rw [RingHom.comp_id, Polynomial.eval₂_id, h0, map_zero] at h2
  exact h2.symm

instance isAlgebraic_kΩ_bot : Algebra.IsAlgebraic (kOf p (⊥ : IntermediateField ℚ_[p] (Ω p))) (kΩ p) :=
  Algebra.isAlgebraic_def.mpr fun z => isAlgebraic_kΩ z

/-- `kOf p E` is perfect. -/
theorem perfectField_kOf (E : IntermediateField ℚ_[p] (Ω p)) :
    PerfectField (kOf p E) :=
  Algebra.IsAlgebraic.perfectField (K := kOf p (⊥ : IntermediateField ℚ_[p] (Ω p)))
    (L := kOf p E)

instance isAlgebraic_kOf_kΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    Algebra.IsAlgebraic (kOf p E) (kΩ p) :=
  Algebra.IsAlgebraic.tower_top (K := kOf p (⊥ : IntermediateField ℚ_[p] (Ω p)))
    (L := kOf p E) (A := kΩ p)

instance isGalois_kΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    IsGalois (kOf p E) (kΩ p) := by
  haveI : PerfectField (kOf p E) := perfectField_kOf E
  rw [isGalois_iff]
  refine ⟨?_, ⟨fun x => IsAlgClosed.splits _⟩⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end Algebraicity









section ResidueMaxUnramified

open Polynomial

variable {p}

/-- The residue map of `E`'s integers followed by inclusion into `kΩ` equals the
algebra map on residue fields composed with the residue. -/
theorem resΩ_comp_OintToOΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    (resΩ p).comp (OintToOΩ p E) =
      (algebraMap (kOf p E) (kΩ p)).comp (IsLocalRing.residue ↥(Oint p E)) := by
  apply RingHom.ext
  intro x
  show resΩ p (OintToOΩ p E x) = algebraMap (kOf p E) (kΩ p) (IsLocalRing.residue _ x)
  rw [IsLocalRing.ResidueField.algebraMap_residue]
  rfl

/-- The algebra map on residue fields equals the induced map. -/
theorem algebraMap_kOf_kΩ (E : IntermediateField ℚ_[p] (Ω p)) :
    algebraMap (kOf p E) (kΩ p) = kOfToKΩ (p := p) E := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  rw [kOfToKΩ_residue]
  rw [IsLocalRing.ResidueField.algebraMap_residue]
  rfl

/-- **B1f**: every element of `kΩ` is the residue of an integral element of the
maximal unramified extension `K^un` (the inertia fixed field). -/
theorem exists_maxUnramified_residue (K : IntermediateField ℚ_[p] (Ω p)) (yb : kΩ p) :
    ∃ x : Ω p, x ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K ∧
      ∃ hx : Valued.v x ≤ 1, resΩ p ⟨x, hx⟩ = yb := by
  classical
  -- the minimal polynomial of `yb` over the residue field of `K`, lifted
  set k := kOf p K with hk
  haveI : PerfectField k := perfectField_kOf K
  set fb := minpoly k yb with hfb
  have hfbint : IsIntegral k yb := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hfbsep : fb.Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hfbint)
  have hlifts : fb ∈ Polynomial.lifts (IsLocalRing.residue ↥(Oint p K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective (fb.coeff n)
  obtain ⟨f, hfmap, -, hfmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts
    (minpoly.monic hfbint)
  -- push to `OΩ`
  set fO : (OΩ p)[X] := f.map (OintToOΩ p K) with hfO
  have hfOmonic : fO.Monic := hfmonic.map _
  have hφ : (algebraMap (OΩ p) (Ω p)).comp (OintToOΩ p K) =
      (algebraMap ↥K (Ω p)).comp (Oint p K).subtype :=
    RingHom.ext fun x => rfl
  -- the reduction of `fO` is `fb` mapped into `kΩ`
  have hfOres : fO.map (resΩ p) = fb.map (algebraMap (kOf p K) (kΩ p)) := by
    rw [hfO, Polynomial.map_map, resΩ_comp_OintToOΩ, ← hfmap, Polynomial.map_map]
  have hfOsep : (fO.map (resΩ p)).Separable := hfOres ▸ hfbsep.map
  -- `yb` is a root of the reduction
  have hybroot : (fO.map (resΩ p)).eval yb = 0 := by
    rw [hfOres, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval _ _
  -- take a root `α` above `yb`
  obtain ⟨α, hαroot, hαres⟩ := exists_root_residue hfOmonic hybroot
  refine ⟨(α : Ω p), ?_, α.2, hαres⟩
  rw [LeanNTBench.PAdicHodge.padicMaxUnramified, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  -- unpack `σ ∈ padicInertia`: it comes from an element `τ` of the inertia subgroup
  rw [LeanNTBench.PAdicHodge.padicInertia] at hσ
  obtain ⟨τ, hτker, hτσ⟩ := Subgroup.mem_map.mp hσ
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hτker
  have hσv : Valued.v (σ (α : Ω p)) ≤ 1 := by
    rw [vΩ_equiv K σ]; exact α.2
  -- key identity: σ is the restriction of the residue-field action of `τ`
  have hσres : resΩ p ⟨σ (α : Ω p), hσv⟩ = resΩ p α := by
    have hact : ∀ z : kΩ p, τ • z = z := fun z => by
      have h1 : (MulSemiringAction.toRingAut
          ↥((LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K)
          (kΩ p)) τ z = z := by
        rw [hτker]
        rfl
      exact h1
    have h2 : resΩ p (τ • α) = resΩ p α := by
      rw [IsLocalRing.ResidueField.residue_smul]
      exact hact _
    have h3 : (τ • α : OΩ p) = ⟨σ (α : Ω p), hσv⟩ := by
      apply Subtype.ext
      show (τ : Ω p ≃ₐ[↥K] Ω p) (α : Ω p) = σ (α : Ω p)
      exact DFunLike.congr_fun hτσ _
    rw [← h3]
    exact h2
  -- `σ α` is a root of `fO`
  have hσroot : (fO.map (algebraMap (OΩ p) (Ω p))).eval (σ (α : Ω p)) = 0 := by
    have hσφ : (σ.toRingHom).comp
        ((algebraMap ↥K (Ω p)).comp (Oint p K).subtype) =
        (algebraMap ↥K (Ω p)).comp (Oint p K).subtype :=
      RingHom.ext fun x => σ.commutes _
    have hfΩ : fO.map (algebraMap (OΩ p) (Ω p)) =
        f.map ((algebraMap ↥K (Ω p)).comp (Oint p K).subtype) := by
      rw [hfO, Polynomial.map_map, hφ]
    rw [hfΩ, Polynomial.eval_map]
    have key := Polynomial.hom_eval₂ f ((algebraMap ↥K (Ω p)).comp (Oint p K).subtype)
      σ.toRingHom (α : Ω p)
    rw [hσφ] at key
    rw [show σ (α : Ω p) = σ.toRingEquiv.toRingHom (α : Ω p) from rfl]
    rw [← key, ← Polynomial.eval_map, ← hfΩ, hαroot, map_zero]
  -- injectivity of the residue on roots gives `σ α = α`
  have hσαO : (⟨σ (α : Ω p), hσv⟩ : OΩ p) = α :=
    root_eq_of_residue_eq hfOmonic hfOsep hσroot hαroot hσres
  show σ (α : Ω p) = (α : Ω p)
  have := congrArg (fun x : OΩ p => (x : Ω p)) hσαO
  exact this

end ResidueMaxUnramified

section ResidueAction

open Polynomial
open scoped Pointwise

variable {p} (K : IntermediateField ℚ_[p] (Ω p))

/-- The Galois action on `Ω` preserves the integers: the induced sub-action on `OΩ`. -/
def subMulActionGalOΩ : SubMulAction (Ω p ≃ₐ[↥K] Ω p) (Ω p) where
  carrier := LeanNTBench.PAdicHodge.padicClosureIntegers p
  smul_mem' g m h := by
    show Valued.v (g • m) ≤ 1
    rw [AlgEquiv.smul_def, vΩ_equiv K g]
    exact h

/-- The Galois action of `G_K` on the integers `OΩ`. -/
noncomputable instance mulSemiringActionGalOΩ :
    MulSemiringAction (Ω p ≃ₐ[↥K] Ω p) (OΩ p) :=
  { SubMulAction.mulAction (subMulActionGalOΩ K) with
    smul_add := fun g k l => Subtype.ext <| smul_add (A := Ω p) g (k : Ω p) (l : Ω p)
    smul_zero := fun g => Subtype.ext <| smul_zero (M := Ω p ≃ₐ[↥K] Ω p) (A := Ω p) g
    smul_one := fun g => Subtype.ext <| smul_one (M := Ω p ≃ₐ[↥K] Ω p) (N := Ω p) g
    smul_mul := fun g k l => Subtype.ext <| smul_mul' (N := Ω p) g (k : Ω p) (l : Ω p) }

/-- The Galois action on an integer is computed pointwise. -/
@[simp]
theorem smul_OΩ_apply (σ : Ω p ≃ₐ[↥K] Ω p) (a : OΩ p) :
    ((σ • a : OΩ p) : Ω p) = σ (a : Ω p) := rfl

/-- The residue action of the absolute Galois group as ring automorphisms of `kΩ`. -/
noncomputable def residueRingAutHom : (Ω p ≃ₐ[↥K] Ω p) →* RingAut (kΩ p) :=
  MulSemiringAction.toRingAut _ _

theorem residueRingAutHom_residue (σ : Ω p ≃ₐ[↥K] Ω p) (a : OΩ p) :
    residueRingAutHom K σ (resΩ p a) = resΩ p (σ • a) := rfl

/-- The decomposition subgroup is the whole Galois group (automorphisms preserve the
valuation). -/
theorem decompositionSubgroup_eq_top :
    (LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rw [MulAction.mem_stabilizer_iff]
  apply SetLike.ext'
  show σ • ((LeanNTBench.PAdicHodge.padicClosureIntegers p : ValuationSubring (Ω p)) :
    Set (Ω p)) = _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show Valued.v (σ • y) ≤ 1
    rw [AlgEquiv.smul_def, vΩ_equiv K σ]
    exact hy
  · intro hx
    refine ⟨σ⁻¹ • x, ?_, by
      show σ • σ⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel, one_smul]⟩
    show Valued.v (σ⁻¹ • x) ≤ 1
    rw [AlgEquiv.smul_def, vΩ_equiv K σ⁻¹]
    exact hx

/-- The residue action evaluated on a residue. -/
theorem residueRingAutHom_residue' (σ : Ω p ≃ₐ[↥K] Ω p) (a : OΩ p) :
    residueRingAutHom K σ (resΩ p a) = resΩ p ⟨σ (a : Ω p), by
      show Valued.v (σ (a : Ω p)) ≤ 1
      rw [vΩ_equiv K σ]; exact a.2⟩ := rfl

/-- The inertia subgroup is exactly the kernel of the residue action. -/
theorem padicInertia_eq_ker_residueRingAutHom :
    LeanNTBench.PAdicHodge.padicInertia p K = MonoidHom.ker (residueRingAutHom K) := by
  ext σ
  constructor
  · intro hσ
    rw [LeanNTBench.PAdicHodge.padicInertia] at hσ
    obtain ⟨τ, hτ, hστ⟩ := Subgroup.mem_map.mp hσ
    rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hτ
    have hact : ∀ z : kΩ p, τ • z = z := fun z => DFunLike.congr_fun hτ z
    rw [MonoidHom.mem_ker]
    ext z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    show residueRingAutHom K σ (resΩ p a) = resΩ p a
    rw [residueRingAutHom_residue']
    have h2 : resΩ p ⟨σ (a : Ω p), by
          show Valued.v (σ (a : Ω p)) ≤ 1
          rw [vΩ_equiv K σ]; exact a.2⟩ = resΩ p (τ • a) := by
      apply congrArg (resΩ p)
      apply Subtype.ext
      show σ (a : Ω p) = (τ : Ω p ≃ₐ[↥K] Ω p) (a : Ω p)
      exact DFunLike.congr_fun hστ.symm _
    rw [h2]
    exact (IsLocalRing.ResidueField.residue_smul (G := ↥((LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K)) τ a).trans (hact _)
  · intro hσ
    rw [MonoidHom.mem_ker] at hσ
    rw [LeanNTBench.PAdicHodge.padicInertia]
    have hstab : σ ∈ (LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K := by
      rw [decompositionSubgroup_eq_top K]
      exact Subgroup.mem_top _
    refine Subgroup.mem_map.mpr ⟨⟨σ, hstab⟩, ?_, rfl⟩
    rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
    ext z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    show (MulSemiringAction.toRingAut ↥((LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K) (kΩ p)) ⟨σ, hstab⟩ (resΩ p a) = resΩ p a
    show resΩ p ((⟨σ, hstab⟩ : ↥((LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K)) • a) = resΩ p a
    have h2 : ((⟨σ, hstab⟩ : ↥((LeanNTBench.PAdicHodge.padicClosureIntegers p).decompositionSubgroup ↥K)) • a : OΩ p) = σ • a := Subtype.ext rfl
    rw [h2]
    have h4 : resΩ p (σ • a) = residueRingAutHom K σ (resΩ p a) := rfl
    rw [h4, hσ]
    rfl

end ResidueAction

section PrimitiveElementPair

/-- A finite separable extension generated by two elements is simple (adjoin form). -/
theorem exists_primitive_element_pair {F L : Type*} [Field F] [Field L] [Algebra F L]
    [PerfectField F] {y₁ y₂ : L}
    (h₁ : IsIntegral F y₁) (h₂ : IsIntegral F y₂) :
    ∃ z : L, IntermediateField.adjoin F {y₁, y₂} ≤ IntermediateField.adjoin F {z} := by
  classical
  set N : IntermediateField F L := IntermediateField.adjoin F {y₁, y₂} with hN
  haveI : FiniteDimensional F ↥N :=
    IntermediateField.finiteDimensional_adjoin (S := {y₁, y₂}) (K := F) (fun w hw => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact h₁
      · exact h₂)
  haveI : Module.Finite F ↥N := inferInstance
  haveI : Algebra.IsIntegral F ↥N := Algebra.IsIntegral.of_finite F ↥N
  haveI : Algebra.IsAlgebraic F ↥N := inferInstance
  haveI : Algebra.IsSeparable F ↥N := inferInstance
  obtain ⟨z', hz'⟩ := Field.exists_primitive_element F ↥N
  refine ⟨((z' : ↥N) : L), ?_⟩
  have h2 : (IntermediateField.adjoin F {z'}).map N.val =
      IntermediateField.adjoin F {((z' : ↥N) : L)} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← h2, hz']
  intro w hw
  exact (IntermediateField.mem_map (⊤ : IntermediateField F ↥N)).mpr ⟨⟨w, hw⟩, by simp, rfl⟩

end PrimitiveElementPair

section ResidueActionAlg

open Polynomial
open scoped Pointwise

variable {p} (K : IntermediateField ℚ_[p] (Ω p))
/-- The residue action as `kOf K`-algebra automorphisms of `kΩ`. -/
noncomputable def residueAction : (Ω p ≃ₐ[↥K] Ω p) →* (kΩ p ≃ₐ[kOf p K] kΩ p) where
  toFun σ := AlgEquiv.ofRingEquiv (f := residueRingAutHom K σ) (fun r => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    rw [show algebraMap ↥(Oint p K) (OΩ p) = OintToOΩ p K from
      RingHom.algebraMap_toAlgebra _]
    rw [residueRingAutHom_residue]
    apply congrArg (resΩ p)
    apply Subtype.ext
    rw [smul_OΩ_apply, OintToOΩ_apply]
    exact σ.commutes _)
  map_one' := by
    ext z
    show residueRingAutHom K 1 z = z
    rw [map_one]
    rfl
  map_mul' := fun σ τ => by
    ext z
    show residueRingAutHom K (σ * τ) z =
      (residueRingAutHom K σ * residueRingAutHom K τ) z
    rw [map_mul]

@[simp]
theorem residueAction_apply (σ : Ω p ≃ₐ[↥K] Ω p) (z : kΩ p) :
    residueAction K σ z = residueRingAutHom K σ z := rfl

/-- The residue action on a residue is the residue of the Galois action. -/
theorem residueAction_residue (σ : Ω p ≃ₐ[↥K] Ω p) (a : OΩ p) :
    residueAction K σ (resΩ p a) = resΩ p (σ • a) := rfl

/-- **B2, finite levels**: for any `k`-algebra automorphism `τbar` of `kΩ` and any
`y : kΩ`, there is `σ ∈ G_K` whose residue action sends `y` to `τbar y`. -/
theorem exists_residueAction_eq (K : IntermediateField ℚ_[p] (Ω p))
    (τbar : kΩ p ≃ₐ[kOf p K] kΩ p) (y : kΩ p) :
    ∃ σ : Ω p ≃ₐ[↥K] Ω p, residueAction K σ y = τbar y := by
  classical
  haveI : PerfectField (kOf p K) := perfectField_kOf K
  have hyint : IsIntegral (kOf p K) y := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  set fb := minpoly (kOf p K) y with hfb
  have hfbsep : fb.Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hyint)
  have hfblift : fb ∈ Polynomial.lifts (IsLocalRing.residue ↥(Oint p K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective (fb.coeff n)
  obtain ⟨f, hfmap, -, hfmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hfblift
    (minpoly.monic hyint)
  -- `f` is irreducible over `↥K`
  have hfirr : Irreducible (f.map (Oint p K).subtype) := by
    have h1 : Irreducible f := by
      apply hfmonic.irreducible_of_irreducible_map
        (φ := IsLocalRing.residue ↥(Oint p K))
      rw [hfmap]
      exact minpoly.irreducible hyint
    exact (hfmonic.irreducible_iff_irreducible_map_fraction_map (K := ↥K)).mp h1
  -- both `y` and `τbar y` are roots of `fb` in `kΩ`
  have hyroot : (fb.map (algebraMap (kOf p K) (kΩ p))).eval y = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval _ _
  have hτroot : (fb.map (algebraMap (kOf p K) (kΩ p))).eval (τbar y) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  -- hence of `fO.map resΩ`
  set fO : (OΩ p)[X] := f.map (OintToOΩ p K) with hfO
  have hfOmonic : fO.Monic := hfmonic.map _
  have hfOres : fO.map (resΩ p) = fb.map (algebraMap (kOf p K) (kΩ p)) := by
    rw [hfO, Polynomial.map_map, resΩ_comp_OintToOΩ, ← hfmap, Polynomial.map_map]
  obtain ⟨α, hαroot, hαres⟩ := exists_root_residue hfOmonic (hfOres ▸ hyroot)
  obtain ⟨β, hβroot, hβres⟩ := exists_root_residue hfOmonic (hfOres ▸ hτroot)
  -- α and β are roots of the irreducible `g = f.map subtype` over `↥K`, hence conjugate
  set g : (↥K)[X] := f.map (Oint p K).subtype with hg
  have hgmonic : g.Monic := hfmonic.map _
  have hgmap : g.map (algebraMap ↥K (Ω p)) = fO.map (algebraMap (OΩ p) (Ω p)) := by
    rw [hg, hfO, Polynomial.map_map, Polynomial.map_map]
    congr 1
  have hαroot' : (g.map (algebraMap ↥K (Ω p))).eval (α : Ω p) = 0 := by
    rw [hgmap]; exact hαroot
  have hβroot' : (g.map (algebraMap ↥K (Ω p))).eval (β : Ω p) = 0 := by
    rw [hgmap]; exact hβroot
  have hαeval : Polynomial.aeval (α : Ω p) g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hαroot'
  have hβeval : Polynomial.aeval (β : Ω p) g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hβroot'
  have hαalg : IsAlgebraic ↥K (α : Ω p) := ⟨g, hgmonic.ne_zero, hαeval⟩
  have hmin : minpoly ↥K (α : Ω p) = g :=
    (minpoly.eq_of_irreducible_of_monic hfirr hαeval hgmonic).symm
  obtain ⟨σ, hσα⟩ := minpoly.exists_algEquiv_of_root' (L := Ω p) hαalg (by
    rw [hmin]; exact hβeval)
  refine ⟨σ, ?_⟩
  -- residueAction σ y = residue of σ • α = residue of β = τbar y
  have hσβ : (σ • α : OΩ p) = β := Subtype.ext hσα
  calc residueAction K σ y = residueAction K σ (resΩ p α) := by rw [hαres]
    _ = resΩ p (σ • α) := residueAction_residue K σ α
    _ = resΩ p β := by rw [hσβ]
    _ = τbar y := hβres

/-- The stabilizer subgroup of a point of `kΩ` under the residue action. -/
noncomputable def residueStabilizer (y : kΩ p) : Subgroup (Ω p ≃ₐ[↥K] Ω p) where
  carrier := {σ | residueAction K σ y = y}
  one_mem' := by
    show residueAction K 1 y = y
    rw [map_one]
    rfl
  mul_mem' := fun {σ τ} (hσ : residueAction K σ y = y)
      (hτ : residueAction K τ y = y) => by
    show residueAction K (σ * τ) y = y
    rw [map_mul, AlgEquiv.mul_apply, hτ, hσ]
  inv_mem' := fun {σ} (hσ : residueAction K σ y = y) => by
    show residueAction K σ⁻¹ y = y
    rw [map_inv]
    rw [show ((residueAction K σ)⁻¹) = (residueAction K σ).symm from rfl]
    rw [AlgEquiv.symm_apply_eq]
    exact hσ.symm

/-- The point stabilizer of the residue action is an open subgroup. -/
theorem isOpen_residueStabilizer (y : kΩ p) :
    IsOpen (residueStabilizer K y : Set (Ω p ≃ₐ[↥K] Ω p)) := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  set x : Ω p := (a : Ω p) with hx
  set M : IntermediateField ↥K (Ω p) := IntermediateField.adjoin ↥K {x} with hM
  have hxalg : IsAlgebraic ↥K x := Algebra.IsAlgebraic.isAlgebraic _
  have hxmem : x ∈ M := IntermediateField.mem_adjoin_simple_self ↥K x
  haveI : FiniteDimensional ↥K ↥M :=
    IntermediateField.finiteDimensional_adjoin (S := {x}) (K := ↥K) fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hxalg.isIntegral
  apply Subgroup.isOpen_mono (H₁ := M.fixingSubgroup)
  · intro τ hτ
    show residueAction K τ (resΩ p a) = resΩ p a
    have hfix : τ x = x := (IntermediateField.mem_fixingSubgroup_iff M τ).mp hτ x hxmem
    have h2 : (τ • a : OΩ p) = a := Subtype.ext hfix
    rw [residueAction_residue, h2]
  · exact IntermediateField.fixingSubgroup_isOpen M

/-- The point stabilizer of the residue action is a closed subgroup. -/
theorem isClosed_residueStabilizer (y : kΩ p) :
    IsClosed (residueStabilizer K y : Set (Ω p ≃ₐ[↥K] Ω p)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_residueStabilizer K y)

/-- **B2, continuity**: the residue action is continuous for the Krull topologies. -/
theorem residueAction_continuous : Continuous (residueAction K) :=
  LeanNTBench.PAdicHodge.continuous_galoisHom_of_open_fixed_sets _
    (fun y => isOpen_residueStabilizer K y)

/-- The level set `{σ | ρ σ y = c}` is closed. -/
theorem isClosed_residueAction_preimage (y c : kΩ p) :
    IsClosed {σ : Ω p ≃ₐ[↥K] Ω p | residueAction K σ y = c} := by
  rcases Set.eq_empty_or_nonempty {σ : Ω p ≃ₐ[↥K] Ω p | residueAction K σ y = c} with h | h
  · rw [h]; exact isClosed_empty
  obtain ⟨σ₀, hσ₀⟩ := h
  -- T = σ₀ • stab
  have hT : {σ : Ω p ≃ₐ[↥K] Ω p | residueAction K σ y = c} =
      σ₀ • (residueStabilizer K y : Set (Ω p ≃ₐ[↥K] Ω p)) := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_smul_set]
    constructor
    · intro hσ
      refine ⟨σ₀⁻¹ * σ, ?_, ?_⟩
      · show residueAction K (σ₀⁻¹ * σ) y = y
        rw [map_mul, map_inv, AlgEquiv.mul_apply, hσ]
        show (residueAction K σ₀).symm c = y
        rw [hσ₀.symm]
        exact AlgEquiv.symm_apply_apply _ _
      · rw [smul_eq_mul]
        exact mul_inv_cancel_left σ₀ σ
    · rintro ⟨u, hu, rfl⟩
      rw [smul_eq_mul]
      show residueAction K (σ₀ * u) y = c
      rw [map_mul, AlgEquiv.mul_apply, hu]
      exact hσ₀
  rw [hT]
  exact IsClosed.leftCoset (isClosed_residueStabilizer K y) σ₀

/-- **B2, surjectivity**: the residue action `G_K → Gal(kΩ/k)` is surjective. -/
theorem residueAction_surjective : Function.Surjective (residueAction K) := by
  intro τbar
  classical
  haveI : IsGalois ↥K (Ω p) := isGalois_Ω K
  let T : kΩ p → Set (Ω p ≃ₐ[↥K] Ω p) := fun y => {σ | residueAction K σ y = τbar y}
  have hTne : ∀ y, (T y).Nonempty := fun y => exists_residueAction_eq K τbar y
  have hTcl : ∀ y, IsClosed (T y) := fun y => isClosed_residueAction_preimage K y (τbar y)
  have hTcpct : ∀ y, IsCompact (T y) := fun y => (hTcl y).isCompact
  have hTdir : Directed (· ⊇ ·) T := by
    intro y₁ y₂
    haveI : PerfectField (kOf p K) := perfectField_kOf K
    obtain ⟨z, hzsub⟩ := exists_primitive_element_pair (F := kOf p K) (L := kΩ p)
      ((Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
      ((Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
    -- if `ρ σ` and `τbar` agree on `z`, they agree on `adjoin k {z} ⊇ {y₁, y₂}`
    have agreeOn : ∀ σ : Ω p ≃ₐ[↥K] Ω p, residueAction K σ z = τbar z →
        ∀ w ∈ IntermediateField.adjoin (kOf p K) {z}, residueAction K σ w = τbar w := by
      intro σ hσ w hw
      set f := (residueAction K σ).toAlgHom with hf
      set g := τbar.toAlgHom with hg
      set E' := (AlgHom.equalizer f g).toIntermediateField (fun x hx => by
        show f x⁻¹ = g x⁻¹
        have hx' : f x = g x := hx
        rw [map_inv₀, map_inv₀, hx']) with hE'
      have hzE : z ∈ E' := hσ
      have hle : IntermediateField.adjoin (kOf p K) {z} ≤ E' :=
        IntermediateField.adjoin_le_iff.mpr (by
          intro w' hw'
          rw [Set.mem_singleton_iff] at hw'
          rw [hw']
          exact hzE)
      exact hle hw
    refine ⟨z, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · exact agreeOn σ hσ y₁ (hzsub (IntermediateField.subset_adjoin (kOf p K)
        (S := {y₁, y₂}) (by simp)))
    · exact agreeOn σ hσ y₂ (hzsub (IntermediateField.subset_adjoin (kOf p K)
        (S := {y₁, y₂}) (by simp)))
  obtain ⟨σ, hσ⟩ : (⋂ y : kΩ p, T y).Nonempty :=
    @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (Ω p ≃ₐ[↥K] Ω p) _ (kΩ p) ⟨0⟩ T hTdir hTne hTcpct hTcl
  refine ⟨σ, ?_⟩
  ext y
  exact Set.mem_iInter.mp hσ y


/-- The kernel of `residueAction` is the inertia subgroup. -/
theorem ker_residueAction :
    MonoidHom.ker (residueAction K) = LeanNTBench.PAdicHodge.padicInertia p K := by
  rw [padicInertia_eq_ker_residueRingAutHom K]
  ext σ
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    ext z
    show residueRingAutHom K σ z = z
    have h1 : residueRingAutHom K σ z = residueAction K σ z := rfl
    rw [h1]
    exact (DFunLike.ext_iff.mp h z).trans (show (1 : kΩ p ≃ₐ[kOf p K] kΩ p) z = z from rfl)
  · intro h
    ext z
    show residueAction K σ z = z
    have h1 : residueAction K σ z = residueRingAutHom K σ z := rfl
    rw [h1]
    exact (DFunLike.ext_iff.mp h z).trans (show (1 : RingAut (kΩ p)) z = z from rfl)

/-- The inertia subgroup is normal (it is a kernel). -/
instance normal_padicInertia : (LeanNTBench.PAdicHodge.padicInertia p K).Normal := by
  rw [← ker_residueAction K]
  exact MonoidHom.normal_ker _

/-- **B2, conclusion**: `Γ = G_K / I_K` is isomorphic to `Gal(kΩ / k)` as a group. -/
noncomputable def residueActionEquiv :
    ((Ω p ≃ₐ[↥K] Ω p) ⧸ (LeanNTBench.PAdicHodge.padicInertia p K)) ≃*
      (kΩ p ≃ₐ[kOf p K] kΩ p) :=
  QuotientGroup.liftEquiv _ (residueAction_surjective K) (ker_residueAction K).symm

/-- The quotient map version of the residue action is continuous. -/
theorem continuous_quotient_residueAction :
    Continuous (QuotientGroup.lift (LeanNTBench.PAdicHodge.padicInertia p K)
      (residueAction K) (ker_residueAction K).symm.le) := by
  haveI : IsGalois ↥K (Ω p) := isGalois_Ω K
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  show Continuous ⇑((QuotientGroup.lift (LeanNTBench.PAdicHodge.padicInertia p K)
      (residueAction K) (ker_residueAction K).symm.le).comp (QuotientGroup.mk' _))
  rw [QuotientGroup.lift_comp_mk']
  exact residueAction_continuous K

/-- The induced isomorphism is a homeomorphism. -/
noncomputable def residueActionHomeo :
    ((Ω p ≃ₐ[↥K] Ω p) ⧸ (LeanNTBench.PAdicHodge.padicInertia p K)) ≃ₜ
      (kΩ p ≃ₐ[kOf p K] kΩ p) := by
  haveI : IsGalois ↥K (Ω p) := isGalois_Ω K
  haveI : Algebra.IsIntegral (kOf p K) (kΩ p) :=
    Algebra.isIntegral_def.mpr fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : T2Space (kΩ p ≃ₐ[kOf p K] kΩ p) := krullTopology_t2
  exact Continuous.homeoOfEquivCompactToT2 (f := (residueActionEquiv K).toEquiv)
    (by
      show Continuous (QuotientGroup.lift (LeanNTBench.PAdicHodge.padicInertia p K)
        (residueAction K) (ker_residueAction K).symm.le)
      exact continuous_quotient_residueAction K)

end ResidueActionAlg

section FundamentalInequality

open Polynomial

variable {p}

/-- A nonarchimedean sum with a strict maximal term attains that valuation. -/
theorem vΩ_sum_eq_max {ι : Type*} [Fintype ι] (w : ι → Ω p) (j : ι)
    (hj : ∀ i, i ≠ j → Valued.v (w i) < Valued.v (w j)) :
    Valued.v (∑ i, w i) = Valued.v (w j) := by
  classical
  by_cases h : ∀ i, i ≠ j → w i = 0
  · rw [Finset.sum_eq_single j (fun i _ hi => h i hi) (fun h => absurd (Finset.mem_univ j) h)]
  · have hne : (Finset.univ.erase j).Nonempty := by
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_erase.mpr ⟨hi.1, Finset.mem_univ i⟩⟩
    have hrest : Valued.v (∑ i ∈ Finset.univ.erase j, w i) < Valued.v (w j) := by
      obtain ⟨i₀, hi₀mem, hi₀max⟩ := Finset.exists_max_image (Finset.univ.erase j)
        (fun i => Valued.v (w i)) hne
      have h1 : (Finset.univ.erase j).sup (fun i => Valued.v (w i)) = Valued.v (w i₀) := by
        apply le_antisymm
        · exact Finset.sup_le fun i hi => hi₀max i hi
        · exact Finset.le_sup (f := fun i => Valued.v (w i)) hi₀mem
      calc Valued.v (∑ i ∈ Finset.univ.erase j, w i)
          ≤ (Finset.univ.erase j).sup (fun i => Valued.v (w i)) :=
            Valuation.map_sum_le (v := Valued.v) fun i hi =>
              Finset.le_sup (f := fun i => Valued.v (w i)) hi
        _ = Valued.v (w i₀) := h1
        _ < Valued.v (w j) := hj i₀ (Finset.ne_of_mem_erase hi₀mem)
    rw [Finset.sum_eq_sum_diff_singleton_add (Finset.mem_univ j) w]
    rw [Finset.sdiff_singleton_eq_erase]
    exact Valuation.map_add_eq_of_lt_right _ hrest

/-- The residue of a combination with integral coefficients. -/
theorem resΩ_sum_int_mul (K : IntermediateField ℚ_[p] (Ω p)) {κ : Type*} [Fintype κ]
    (d : κ → ↥(Oint p K)) (y : κ → OΩ p) :
    resΩ p (∑ j, OintToOΩ p K (d j) * y j) =
      ∑ j, algebraMap (kOf p K) (kΩ p) (IsLocalRing.residue _ (d j)) * resΩ p (y j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← kOfToKΩ_residue, ← algebraMap_kOf_kΩ]

/-- **Normalization**: a nontrivial combination of residue-independent integral
elements has valuation equal to the maximal coefficient valuation. -/
theorem vΩ_sum_eq_max_coeff_of_residue_independent (K : IntermediateField ℚ_[p] (Ω p))
    {κ : Type*} [Fintype κ] (y : κ → OΩ p)
    (hy : LinearIndependent (kOf p K) (fun j => resΩ p (y j)))
    (c : κ → ↥K) (hc : ∃ j, c j ≠ 0) :
    ∃ j₀, c j₀ ≠ 0 ∧
      (∀ j, Valued.v (algebraMap ↥K (Ω p) (c j)) ≤ Valued.v (algebraMap ↥K (Ω p) (c j₀))) ∧
      Valued.v (∑ j, algebraMap ↥K (Ω p) (c j) * ((y j : OΩ p) : Ω p)) =
        Valued.v (algebraMap ↥K (Ω p) (c j₀)) := by
  classical
  obtain ⟨j₁, hj₁⟩ := hc
  obtain ⟨j₀, -, hj₀max⟩ := Finset.exists_max_image Finset.univ
    (fun j => Valued.v (algebraMap ↥K (Ω p) (c j))) ⟨j₁, Finset.mem_univ j₁⟩
  have hv0 : ∀ z : ↥K, z ≠ 0 → Valued.v (algebraMap ↥K (Ω p) z) ≠ 0 := by
    intro z hz h0
    rw [Valuation.zero_iff] at h0
    exact hz ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)
  have hj₀ : c j₀ ≠ 0 := by
    intro h0
    have h1 := hj₀max j₁ (Finset.mem_univ j₁)
    rw [h0, map_zero, Valuation.map_zero] at h1
    exact hv0 (c j₁) hj₁ (le_antisymm h1 (zero_le _))
  refine ⟨j₀, hj₀, fun j => hj₀max j (Finset.mem_univ j), ?_⟩
  set A : Ω p := algebraMap ↥K (Ω p) (c j₀) with hA
  have hA0 : A ≠ 0 := by
    intro h0
    have h1 : Valued.v A = 0 := by rw [h0]; exact Valuation.map_zero _
    rw [hA] at h1
    exact hv0 (c j₀) hj₀ h1
  -- normalized coefficients
  set d : κ → ↥K := fun j => c j * (c j₀)⁻¹ with hd
  have hd1 : d j₀ = 1 := mul_inv_cancel₀ hj₀
  have hdle : ∀ j, Valued.v (algebraMap ↥K (Ω p) (d j)) ≤ 1 := by
    intro j
    have h3 : algebraMap ↥K (Ω p) (d j) = algebraMap ↥K (Ω p) (c j) * A⁻¹ := by
      rw [hd]
      simp only [map_mul, map_inv₀]
      rw [← hA]
    rw [h3, map_mul, map_inv₀]
    calc Valued.v (algebraMap ↥K (Ω p) (c j)) * (Valued.v A)⁻¹
        ≤ Valued.v A * (Valued.v A)⁻¹ :=
          mul_le_mul_of_nonneg_right (hj₀max j (Finset.mem_univ j)) (zero_le _)
      _ = 1 := mul_inv_cancel₀ (by
        intro h0
        exact hv0 (c j₀) hj₀ (by rwa [hA] at h0))
  -- the normalized sum
  set W : OΩ p := ∑ j, OintToOΩ p K ⟨d j, hdle j⟩ * y j with hW
  have hWv : (W : Ω p) = ∑ j, algebraMap ↥K (Ω p) (d j) * ((y j : OΩ p) : Ω p) := by
    rw [hW]
    have e0 : ((∑ j, OintToOΩ p K ⟨d j, hdle j⟩ * y j : OΩ p) : Ω p) =
        algebraMap (OΩ p) (Ω p) (∑ j, OintToOΩ p K ⟨d j, hdle j⟩ * y j) := rfl
    rw [e0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, OintToOΩ_algebraMap]
    rfl
  -- its residue is nonzero
  have hresW : resΩ p W ≠ 0 := by
    rw [hW, resΩ_sum_int_mul]
    intro h0
    have hz : ∀ j, IsLocalRing.residue ↥(Oint p K) ⟨d j, hdle j⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hy
        (fun j => IsLocalRing.residue ↥(Oint p K) ⟨d j, hdle j⟩)
        (by
          simp only [Algebra.smul_def]
          exact h0)
    have h2 := hz j₀
    have h4 : (⟨d j₀, hdle j₀⟩ : ↥(Oint p K)) = 1 := Subtype.ext hd1
    rw [h4, map_one] at h2
    exact one_ne_zero h2
  -- hence `W` has valuation 1
  have hW1 : Valued.v (W : Ω p) = 1 := (resΩ_ne_zero_iff W).mp hresW
  -- conclude
  have hsum : (∑ j, algebraMap ↥K (Ω p) (c j) * ((y j : OΩ p) : Ω p)) = A * (W : Ω p) := by
    rw [hWv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : algebraMap ↥K (Ω p) (d j) = A⁻¹ * algebraMap ↥K (Ω p) (c j) := by
      rw [hd]
      simp only [map_mul, map_inv₀]
      rw [← hA]
      ring
    rw [h3]
    rw [show A * ((A⁻¹ * algebraMap ↥K (Ω p) (c j)) * ((y j : OΩ p) : Ω p)) =
        (A * A⁻¹) * (algebraMap ↥K (Ω p) (c j) * ((y j : OΩ p) : Ω p)) by ring]
    rw [mul_inv_cancel₀ hA0, one_mul]
  rw [hsum, map_mul, hW1, mul_one]

/-- **Fundamental inequality, residue side**: integral elements with `k`-linearly
independent residues are `K`-linearly independent. -/
theorem linearIndependent_of_residue_independent (K : IntermediateField ℚ_[p] (Ω p))
    {κ : Type*} [Fintype κ] (y : κ → OΩ p)
    (hy : LinearIndependent (kOf p K) (fun j => resΩ p (y j))) :
    LinearIndependent ↥K (fun j => ((y j : OΩ p) : Ω p)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push_neg at hne
  obtain ⟨j₀, hj₀, -, hval⟩ := vΩ_sum_eq_max_coeff_of_residue_independent K y hy c hne
  -- the sum is zero, so its valuation is zero, but the coefficient valuation is not
  have hc' : (∑ j, algebraMap ↥K (Ω p) (c j) * ((y j : OΩ p) : Ω p)) = 0 := by
    have h := hc
    simp only [Algebra.smul_def] at h
    exact h
  rw [hc', Valuation.map_zero] at hval
  have h0 : algebraMap ↥K (Ω p) (c j₀) = 0 :=
    (Valuation.zero_iff Valued.v).mp hval.symm
  exact hj₀ ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)


/-- **Fundamental inequality, value side**: elements with pairwise-distinct valuation
cosets modulo `v(K×)` are `K`-linearly independent. -/
theorem linearIndependent_of_distinct_value_cosets (K : IntermediateField ℚ_[p] (Ω p))
    {ι : Type*} [Fintype ι] (x : ι → Ω p) (hx0 : ∀ i, x i ≠ 0)
    (hpair : ∀ i j, i ≠ j → ∀ a : ↥K, Valued.v (x i) ≠
      Valued.v (algebraMap ↥K (Ω p) a) * Valued.v (x j)) :
    LinearIndependent ↥K x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push_neg at hne
  obtain ⟨i₁, hi₁⟩ := hne
  set S := Finset.univ.filter fun i => c i ≠ 0 with hS
  have hSn : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  have hsum : (∑ i ∈ S, algebraMap ↥K (Ω p) (c i) * x i) = 0 := by
    have h0 : (∑ i, algebraMap ↥K (Ω p) (c i) * x i) = 0 := by
      have h := hc
      simp only [Algebra.smul_def] at h
      exact h
    rw [← h0]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, map_zero, zero_mul]
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S
    (fun i => Valued.v (algebraMap ↥K (Ω p) (c i) * x i)) hSn
  have hcj : c j ≠ 0 := Finset.mem_filter.mp hjS |>.2
  have hlt : ∀ i ∈ S, i ≠ j → Valued.v (algebraMap ↥K (Ω p) (c i) * x i) <
      Valued.v (algebraMap ↥K (Ω p) (c j) * x j) := by
    intro i hi hij
    rcases lt_or_eq_of_le (hjmax i hi) with h | h
    · exact h
    · exfalso
      have hci : c i ≠ 0 := Finset.mem_filter.mp hi |>.2
      -- v(c i) · v(x i) = v(c j) · v(x j) contradicts the coset hypothesis
      have h1 : Valued.v (algebraMap ↥K (Ω p) (c i)) * Valued.v (x i) =
          Valued.v (algebraMap ↥K (Ω p) (c j)) * Valued.v (x j) := by
        rw [← map_mul, ← map_mul]; exact h
      have hci0 : Valued.v (algebraMap ↥K (Ω p) (c i)) ≠ 0 := by
        intro h0
        rw [Valuation.zero_iff] at h0
        exact hci ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)
      -- solve for v(x i): it lies in the wrong coset
      apply hpair i j hij (c j * (c i)⁻¹)
      have h2 : Valued.v (x i) =
          Valued.v (algebraMap ↥K (Ω p) (c j)) * (Valued.v (algebraMap ↥K (Ω p) (c i)))⁻¹ *
            Valued.v (x j) := by
        apply (mul_right_inj' hci0).mp
        rw [show Valued.v (algebraMap ↥K (Ω p) (c i)) *
            (Valued.v (algebraMap ↥K (Ω p) (c j)) * (Valued.v (algebraMap ↥K (Ω p) (c i)))⁻¹ *
              Valued.v (x j)) =
          (Valued.v (algebraMap ↥K (Ω p) (c i)) * (Valued.v (algebraMap ↥K (Ω p) (c i)))⁻¹) *
            (Valued.v (algebraMap ↥K (Ω p) (c j)) * Valued.v (x j)) by ac_rfl]
        rw [mul_inv_cancel₀ hci0, one_mul]
        exact h1
      have h3 : Valued.v (algebraMap ↥K (Ω p) (c j * (c i)⁻¹)) * Valued.v (x j) =
          Valued.v (algebraMap ↥K (Ω p) (c j)) * (Valued.v (algebraMap ↥K (Ω p) (c i)))⁻¹ *
            Valued.v (x j) := by
        simp only [map_mul, map_inv₀]
      rw [h3]
      exact h2
  have hval : Valued.v (∑ i ∈ S, algebraMap ↥K (Ω p) (c i) * x i) =
      Valued.v (algebraMap ↥K (Ω p) (c j) * x j) := by
    rw [← Finset.sum_coe_sort S (fun i => algebraMap ↥K (Ω p) (c i) * x i)]
    exact vΩ_sum_eq_max (fun i : ↥S => algebraMap ↥K (Ω p) (c i) * x i) ⟨j, hjS⟩
      (fun i hi => hlt i i.2 (fun h => hi (Subtype.ext h)))
  rw [hsum, Valuation.map_zero] at hval
  have hz : algebraMap ↥K (Ω p) (c j) * x j = 0 := (Valuation.zero_iff _).mp hval.symm
  exact (mul_eq_zero.mp hz).elim
    (fun h => hcj ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h)) (hx0 j)

/-- **Fundamental inequality (product form)**: value-coset representatives times
residue-independent elements stay linearly independent. -/
theorem fundamental_inequality (K : IntermediateField ℚ_[p] (Ω p))
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → Ω p) (hx0 : ∀ i, x i ≠ 0)
    (hpair : ∀ i j, i ≠ j → ∀ a : ↥K, Valued.v (x i) ≠
      Valued.v (algebraMap ↥K (Ω p) a) * Valued.v (x j))
    (y : κ → OΩ p) (hy : LinearIndependent (kOf p K) (fun j => resΩ p (y j))) :
    LinearIndependent ↥K (fun (ij : ι × κ) => x ij.1 * ((y ij.2 : OΩ p) : Ω p)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- group by the first index: z i := ∑ j, c (i,j) • y j
  set z : ι → Ω p := fun i => ∑ j, algebraMap ↥K (Ω p) (c (i, j)) * ((y j : OΩ p) : Ω p)
    with hz
  -- the total sum vanishes
  have htot : (∑ i, x i * z i) = 0 := by
    have h := hc
    simp only [Algebra.smul_def] at h
    rw [Fintype.sum_prod_type] at h
    have h2 : (∑ i, x i * z i) =
        ∑ i, ∑ j, algebraMap ↥K (Ω p) (c (i, j)) * (x i * ((y j : OΩ p) : Ω p)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2]
    exact h
  -- if `z i ≠ 0`, its valuation comes from `K×` (normalization)
  have hzval : ∀ i, z i ≠ 0 → ∃ a : ↥K, a ≠ 0 ∧
      Valued.v (z i) = Valued.v (algebraMap ↥K (Ω p) a) := by
    intro i hi
    have hcne : ∃ j, c (i, j) ≠ 0 := by
      by_contra h0
      push_neg at h0
      apply hi
      show (∑ j, algebraMap ↥K (Ω p) (c (i, j)) * ((y j : OΩ p) : Ω p)) = 0
      simp [h0]
    obtain ⟨j₁, hj₁, -, hval⟩ :=
      vΩ_sum_eq_max_coeff_of_residue_independent K y hy (fun j => c (i, j)) hcne
    exact ⟨c (i, j₁), hj₁, by exact hval⟩
  -- key: all `z i` vanish
  have hzall : ∀ i, z i = 0 := by
    by_contra h
    push_neg at h
    obtain ⟨i₀, hi₀⟩ := h
    set S := Finset.univ.filter fun i => z i ≠ 0 with hS
    have hSn : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    obtain ⟨j₀, hj₀S, hj₀max⟩ := Finset.exists_max_image S
      (fun i => Valued.v (x i * z i)) hSn
    have hj₀z : z j₀ ≠ 0 := Finset.mem_filter.mp hj₀S |>.2
    obtain ⟨a₀, ha₀, hval₀⟩ := hzval j₀ hj₀z
    have hv0 : ∀ z₀ : ↥K, z₀ ≠ 0 → Valued.v (algebraMap ↥K (Ω p) z₀) ≠ 0 := by
      intro z₀ hz₀ h0
      rw [Valuation.zero_iff] at h0
      exact hz₀ ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)
    have hxj : Valued.v (x j₀) ≠ 0 := by
      intro h0
      rw [Valuation.zero_iff] at h0
      exact hx0 j₀ h0
    have ha00 : Valued.v (algebraMap ↥K (Ω p) a₀) ≠ 0 := hv0 a₀ ha₀
    have hj₀nz : Valued.v (x j₀ * z j₀) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hxj (by
        rw [hval₀]
        exact ha00)
    -- all other terms are strictly smaller
    have hlt : ∀ i ∈ S, i ≠ j₀ → Valued.v (x i * z i) < Valued.v (x j₀ * z j₀) := by
      intro i hi hi0
      rcases lt_or_eq_of_le (hj₀max i hi) with h | h
      · exact h
      · exfalso
        have hiz : z i ≠ 0 := Finset.mem_filter.mp hi |>.2
        obtain ⟨ai, hai, hvali⟩ := hzval i hiz
        have hai0 : Valued.v (algebraMap ↥K (Ω p) ai) ≠ 0 := hv0 ai hai
        -- from the equality of the term valuations
        have h1 : Valued.v (x i) * Valued.v (algebraMap ↥K (Ω p) ai) =
            Valued.v (x j₀) * Valued.v (algebraMap ↥K (Ω p) a₀) := by
          have h' : Valued.v (x i * z i) = Valued.v (x j₀ * z j₀) := h
          rw [map_mul, map_mul, hvali, hval₀] at h'
          exact h'
        -- so `v(x i)` is in the coset of `v(x j₀)`, contradiction
        apply hpair i j₀ hi0 (a₀ * ai⁻¹)
        have h2 : Valued.v (x i) =
            Valued.v (x j₀) * Valued.v (algebraMap ↥K (Ω p) a₀) *
              (Valued.v (algebraMap ↥K (Ω p) ai))⁻¹ := by
          apply (mul_right_inj' hai0).mp
          rw [show Valued.v (algebraMap ↥K (Ω p) ai) *
              (Valued.v (x j₀) * Valued.v (algebraMap ↥K (Ω p) a₀) *
                (Valued.v (algebraMap ↥K (Ω p) ai))⁻¹) =
            (Valued.v (algebraMap ↥K (Ω p) ai) * (Valued.v (algebraMap ↥K (Ω p) ai))⁻¹) *
              (Valued.v (x j₀) * Valued.v (algebraMap ↥K (Ω p) a₀)) by ac_rfl]
          rw [mul_inv_cancel₀ hai0, one_mul]
          exact (mul_comm _ _).trans h1
        have h3 : Valued.v (algebraMap ↥K (Ω p) (a₀ * ai⁻¹)) * Valued.v (x j₀) =
            Valued.v (x j₀) * Valued.v (algebraMap ↥K (Ω p) a₀) *
              (Valued.v (algebraMap ↥K (Ω p) ai))⁻¹ := by
          simp only [map_mul, map_inv₀]
          ac_rfl
        rw [h3]
        exact h2
    -- the sum over the support has the maximal valuation
    have hval : Valued.v (∑ i ∈ S, x i * z i) = Valued.v (x j₀ * z j₀) := by
      rw [← Finset.sum_coe_sort S (fun i => x i * z i)]
      exact vΩ_sum_eq_max (fun i : ↥S => x i * z i) ⟨j₀, hj₀S⟩ (fun i hi => by
        have hi' : (i : ι) ≠ j₀ := fun h => hi (Subtype.ext h)
        exact hlt i i.2 hi')
    -- but the sum over the support is the total sum, which is zero
    have hsumS : (∑ i ∈ S, x i * z i) = 0 := by
      rw [← htot]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, mul_zero]
    rw [hsumS, Valuation.map_zero] at hval
    exact hj₀nz hval.symm
  -- conclude via the residue-side lemma
  intro ij
  have hLi : LinearIndependent ↥K (fun j => ((y j : OΩ p) : Ω p)) :=
    linearIndependent_of_residue_independent K y hy
  have hsum : (∑ j, algebraMap ↥K (Ω p) (c (ij.1, j)) * ((y j : OΩ p) : Ω p)) = 0 :=
    hzall ij.1
  exact (Fintype.linearIndependent_iff.mp hLi) (fun j => c (ij.1, j)) (by
    simp only [Algebra.smul_def]
    exact hsum) ij.2


/-- A module over a field with no linearly independent finset of size `n + 1` is
finite-dimensional with `finrank ≤ n`. -/
theorem module_finite_finrank_le_of_no_large_independent {K' V : Type*} [Field K']
    [AddCommGroup V] [Module K' V] (n : ℕ)
    (h : ∀ t : Finset V, t.card = n + 1 →
      ¬ LinearIndependent K' (fun i : ↥t => (i : V))) :
    Module.Finite K' V ∧ Module.finrank K' V ≤ n := by
  classical
  set b := Module.Free.chooseBasis K' V with hb
  set ι := Module.Free.ChooseBasisIndex K' V with hι
  have hinj : Function.Injective b := b.injective
  -- key: every finset of indices has at most `n` elements
  have key : ∀ t : Finset ι, t.card ≤ n := by
    intro t
    by_contra hc
    push_neg at hc
    obtain ⟨t', htt', ht'⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ t.card from hc)
    -- transport the independence to the image finset
    have himage : (t'.image b).card = n + 1 := by
      rw [Finset.card_image_of_injective t' hinj]
      exact ht'
    have hindep : LinearIndependent K' (fun i : ↥(t'.image b) => (i : V)) := by
      -- the bijection `↥t' ≃ ↥(t'.image b)`
      set φ : ↥t' → ↥(t'.image b) :=
        fun j => ⟨b j, Finset.mem_image.mpr ⟨j, j.2, rfl⟩⟩ with hφ
      have hφb : Function.Bijective φ := by
        constructor
        · intro j₁ j₂ h
          apply Subtype.ext
          apply hinj
          exact Subtype.ext_iff.mp h
        · intro x
          obtain ⟨j, hj, hx⟩ := Finset.mem_image.mp x.2
          exact ⟨⟨j, hj⟩, Subtype.ext hx⟩
      set e : ↥t' ≃ ↥(t'.image b) := Equiv.ofBijective φ hφb with he
      have h1 : LinearIndependent K' (fun j : ↥t' => b (j : ι)) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      have h2 : (fun i : ↥(t'.image b) => (i : V)) =
          (fun j : ↥t' => b (j : ι)) ∘ e.symm := by
        funext i
        show ((i : ↥(t'.image b)) : V) = b ((e.symm i) : ι)
        have h : b ((e.symm i : ↥t') : ι) = ((i : ↥(t'.image b)) : V) := by
          have h0 := congrArg (fun x : ↥(t'.image b) => (x : V)) (Equiv.apply_symm_apply e i)
          exact h0
        exact h.symm
      rw [h2]
      exact h1.comp _ e.symm.injective
    exact h (t'.image b) himage hindep
  -- conclude finiteness
  haveI : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ι (n + 1)
    have := key t
    rw [ht] at this
    exact Nat.not_succ_le_self n this
  have hfin : Module.Finite K' V := Module.Finite.of_basis b
  refine ⟨hfin, ?_⟩
  rw [Module.finrank_eq_card_chooseBasisIndex]
  rw [← Finset.card_univ]
  exact key Finset.univ

end FundamentalInequality







section UnramifiedDegree

open Polynomial

variable {p} (K : IntermediateField ℚ_[p] (Ω p))

/-- `K` sits inside the `ℚ_[p]`-flattening of any intermediate field of `Ω` over
`↥K`. -/
theorem le_flatten (E : IntermediateField ↥K (Ω p)) :
    K ≤ E.restrictScalars ℚ_[p] := by
  intro x hx
  show (x : Ω p) ∈ E
  have h1 : (algebraMap ↥K ↥E ⟨x, hx⟩ : Ω p) = x := by
    show algebraMap ↥E (Ω p) (algebraMap ↥K ↥E ⟨x, hx⟩) = x
    rw [← IsScalarTower.algebraMap_apply ↥K ↥E (Ω p) ⟨x, hx⟩]
    rw [IntermediateField.algebraMap_apply]
  rw [← h1]
  exact (algebraMap ↥K ↥E ⟨x, hx⟩).2

/-- The fact that `K` sits inside the flattening, as an instance. -/
instance factKleFlatten (E : IntermediateField ↥K (Ω p)) :
    Fact (K ≤ E.restrictScalars ℚ_[p]) := ⟨le_flatten K E⟩

/-- The algebra of `O_K` on `O_E`. -/
noncomputable instance algebraOintKE (E : IntermediateField ↥K (Ω p)) :
    Algebra ↥(Oint p K) ↥(Oint p (E.restrictScalars ℚ_[p])) :=
  (OintIncl (p := p) (Fact.out : K ≤ E.restrictScalars ℚ_[p])).toAlgebra

/-- The algebra map is local. -/
instance isLocalHom_algebraMap_OintKE (E : IntermediateField ↥K (Ω p)) :
    IsLocalHom (algebraMap ↥(Oint p K) ↥(Oint p (E.restrictScalars ℚ_[p]))) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact ⟨fun a ha => by
    have h1 : IsUnit ((OintToOΩ p _) (OintIncl (p := p) (Fact.out : K ≤ _) a)) :=
      ha.map _
    rw [← RingHom.comp_apply, OintToOΩ_comp_OintIncl] at h1
    have h2 := (isUnit_OΩ_iff ((OintToOΩ p K) a)).mp h1
    rw [OintToOΩ_apply] at h2
    exact (isUnit_Oint_iff _ a).mpr h2⟩

/-- The scalar tower for the integers along the flattening inclusion. -/
instance isScalarTower_Oint_flatten (E : IntermediateField ↥K (Ω p)) :
    IsScalarTower ↥(Oint p K) ↥(Oint p (E.restrictScalars ℚ_[p])) (OΩ p) :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [OintToOΩ_apply, OintToOΩ_apply]
    show algebraMap ↥(E.restrictScalars ℚ_[p]) (Ω p)
        ((IntermediateField.inclusion (Fact.out : K ≤ E.restrictScalars ℚ_[p])) ↑x) =
      (((x : ↥(Oint p K)) : ↥K) : Ω p)
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_inclusion])

/-- The residue-degree inequality: `k_E` is finite over `k` with
`finrank k k_E ≤ [E : K]`. Here `E` is an intermediate field of `Ω` over `↥K`. -/
theorem residue_finrank_le
    {E : IntermediateField ↥K (Ω p)} [FiniteDimensional ↥K ↥E] :
    Module.Finite (kOf p K) (kOf p (E.restrictScalars ℚ_[p])) ∧
      Module.finrank (kOf p K) (kOf p (E.restrictScalars ℚ_[p])) ≤
        Module.finrank ↥K ↥E := by
  classical
  set E' := E.restrictScalars ℚ_[p] with hE'
  set n := Module.finrank ↥K ↥E with hn
  apply module_finite_finrank_le_of_no_large_independent n
  intro t ht
  intro hindep
  -- lift the residues to integers of `E'`
  have hlift : ∀ x : ↥t, ∃ y : ↥(Oint p E'), IsLocalRing.residue _ y = (x : kOf p E') :=
    fun x => IsLocalRing.residue_surjective (x : kOf p E')
  choose y hy using hlift
  -- the lifts lie in `E`
  have hmem : ∀ x : ↥t, (((OintToOΩ p E' (y x)) : OΩ p) : Ω p) ∈ E := by
    intro x
    have h2 : (((OintToOΩ p E' (y x)) : OΩ p) : Ω p) =
        algebraMap ↥E' (Ω p) (((y x : ↥(Oint p E')) : ↥E')) := by
      rw [show (((OintToOΩ p E' (y x)) : OΩ p) : Ω p) =
          algebraMap (OΩ p) (Ω p) (OintToOΩ p E' (y x)) from rfl]
      exact OintToOΩ_algebraMap (p := p) (E := E') _
    rw [h2]
    have h3 : algebraMap ↥E' (Ω p) (((y x : ↥(Oint p E')) : ↥E')) ∈ E' := by
      show (((y x : ↥(Oint p E')) : ↥E') : Ω p) ∈ E'
      exact SetLike.coe_mem _
    exact h3
  -- the lifts are linearly independent over `K` in Ω
  have hli : LinearIndependent ↥K (fun x : ↥t =>
      (((OintToOΩ p E' (y x)) : OΩ p) : Ω p)) := by
    apply linearIndependent_of_residue_independent
    have h1 : (fun x : ↥t => resΩ p (OintToOΩ p E' (y x))) =
        (IsScalarTower.toAlgHom (kOf p K) (kOf p E') (kΩ p)).toLinearMap ∘
          (fun x : ↥t => (x : kOf p E')) := by
      funext x
      show resΩ p (OintToOΩ p E' (y x)) =
        algebraMap (kOf p E') (kΩ p) ↑x
      rw [algebraMap_kOf_kΩ, ← hy x, kOfToKΩ_residue]
    rw [h1]
    apply LinearIndependent.map' hindep
    rw [LinearMap.ker_eq_bot]
    exact (IsScalarTower.toAlgHom (kOf p K) (kOf p E') (kΩ p)).injective
  -- so they are `K`-independent as elements of `↥E`
  have hliE : LinearIndependent ↥K (fun x : ↥t =>
      (⟨(((OintToOΩ p E' (y x)) : OΩ p) : Ω p), hmem x⟩ : ↥E)) := by
    apply LinearIndependent.of_comp
      ((IsScalarTower.toAlgHom ↥K ↥E (Ω p)).toLinearMap)
    exact hli
  -- count
  have hcard : t.card ≤ n := by
    have h := LinearIndependent.fintype_card_le_finrank hliE
    rw [Fintype.card_coe] at h
    exact h
  rw [ht] at hcard
  exact Nat.not_succ_le_self n hcard

end UnramifiedDegree

/-- **Inertia triviality (G_K level)**: an automorphism of `Ω` over `K` whose residue
action fixes the residues of the integers of `E ⊆ K^un` fixes `E` pointwise. -/
theorem inertia_fixes_of_residue_fixed (K : IntermediateField ℚ_[p] (Ω p))
    {E : IntermediateField ↥K (Ω p)}
    (hEun : E ≤ LeanNTBench.PAdicHodge.padicMaxUnramified p K)
    (σ : Ω p ≃ₐ[↥K] Ω p)
    (hσ : ∀ y : ↥(Oint p (E.restrictScalars ℚ_[p])),
      residueAction K σ (resΩ p (OintToOΩ p (E.restrictScalars ℚ_[p]) y)) =
        resΩ p (OintToOΩ p (E.restrictScalars ℚ_[p]) y)) :
    ∀ x : Ω p, x ∈ E → σ x = x := by
  classical
  intro x hx
  set E' := E.restrictScalars ℚ_[p] with hE'
  -- local algebra `↥K` on `↥E'` and the tower
  letI : Algebra ↥K ↥E' :=
    (IntermediateField.inclusion (le_flatten K E)).toRingHom.toAlgebra
  haveI : IsScalarTower ↥K ↥E' (Ω p) := IsScalarTower.of_algebraMap_eq fun x => rfl
  -- ρ(σ) fixes the image of `k_{E'}`
  have hσfix : ∀ z : kOf p E', residueAction K σ (algebraMap (kOf p E') (kΩ p) z) =
      algebraMap (kOf p E') (kΩ p) z := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    rw [algebraMap_kOf_kΩ, kOfToKΩ_residue]
    exact hσ y
  -- so ρ(σ) is an automorphism over `k_{E'}`
  set τbar : kΩ p ≃ₐ[kOf p E'] kΩ p :=
    AlgEquiv.ofRingEquiv (f := (residueAction K σ).toRingEquiv) hσfix with hτbar
  -- lift via B2-surjectivity over `E'`
  obtain ⟨γ, hγ⟩ := residueAction_surjective (p := p) E' τbar
  -- view γ as an automorphism over `↥K` (it fixes ↥E' ⊇ ↥K)
  set γK : Ω p ≃ₐ[↥K] Ω p := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (fun x => by
    show γ (algebraMap ↥K (Ω p) x) = algebraMap ↥K (Ω p) x
    rw [IsScalarTower.algebraMap_apply ↥K ↥E' (Ω p) x]
    exact γ.commutes _) with hγK
  -- the residue actions of `γK` and `γ` coincide pointwise
  have hγKagree : ∀ z : kΩ p, residueAction K γK z = residueAction E' γ z := by
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    rw [residueAction_residue, residueAction_residue]
    apply congrArg (resΩ p)
    apply Subtype.ext
    show γK (a : Ω p) = γ (a : Ω p)
    rw [AlgEquiv.ofRingEquiv_apply, AlgEquiv.coe_ringEquiv']
  -- and that of `γ` equals `ρ σ`
  have hγeq : ∀ z : kΩ p, residueAction E' γ z = residueAction K σ z := by
    intro z
    rw [show residueAction E' γ z = τbar z from DFunLike.ext_iff.mp hγ z]
    rw [hτbar, AlgEquiv.ofRingEquiv_apply, AlgEquiv.coe_ringEquiv']
  -- so `σ * γK⁻¹` is in the kernel
  have hker : σ * γK⁻¹ ∈ LeanNTBench.PAdicHodge.padicInertia p K := by
    rw [← ker_residueAction K, MonoidHom.mem_ker]
    rw [map_mul, map_inv]
    rw [show residueAction K γK = residueAction K σ from by
      ext z
      rw [hγKagree z, hγeq z]]
    exact mul_inv_cancel _
  -- hence it fixes `K^un ∋ x`
  have hfix : (σ * γK⁻¹) x = x := by
    have hxun : x ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K := hEun hx
    rw [show LeanNTBench.PAdicHodge.padicMaxUnramified p K =
        IntermediateField.fixedField (LeanNTBench.PAdicHodge.padicInertia p K) from rfl]
      at hxun
    rw [IntermediateField.mem_fixedField_iff] at hxun
    exact hxun _ hker
  -- and γK fixes `x ∈ E`
  have hγfix : γK x = x := by
    have hxE : x ∈ E' := hx
    have h1 := γ.commutes ⟨x, hxE⟩
    have h2 : algebraMap ↥E' (Ω p) ⟨x, hxE⟩ = x := rfl
    rw [h2] at h1
    show γK x = x
    rw [AlgEquiv.ofRingEquiv_apply, AlgEquiv.coe_ringEquiv']
    exact h1
  -- conclude: σ x = x
  rw [AlgEquiv.mul_apply] at hfix
  have hγKinv : (γK⁻¹) x = x := by
    have h4 : γK⁻¹ (γK x) = x := AlgEquiv.symm_apply_apply γK x
    rwa [hγfix] at h4
  rw [hγKinv] at hfix
  exact hfix


end NT0118Valuation

section AxiomCheck

#print axioms NT0118Valuation.kΩ_isAlgClosed
#print axioms NT0118Valuation.vΩ_minpoly_coeff_le_one
#print axioms NT0118Valuation.exists_root_residue
#print axioms NT0118Valuation.root_eq_of_residue_eq
#print axioms NT0118Valuation.isAlgebraic_kΩ_bot
#print axioms NT0118Valuation.isGalois_kΩ
#print axioms NT0118Valuation.zmodToKBot_surjective
#print axioms NT0118Valuation.exists_maxUnramified_residue
#print axioms NT0118Valuation.residueAction_continuous
#print axioms NT0118Valuation.exists_residueAction_eq
#print axioms NT0118Valuation.residueAction_surjective
#print axioms NT0118Valuation.padicInertia_eq_ker_residueRingAutHom
#print axioms NT0118Valuation.ker_residueAction
#print axioms NT0118Valuation.residueActionEquiv
#print axioms NT0118Valuation.residueActionHomeo
#print axioms NT0118Valuation.exists_primitive_element_pair
#print axioms NT0118Valuation.isOpen_residueStabilizer

end AxiomCheck

/-! #### Inlined from the NT-0118 development file `NT0118ValueGroup.lean` -/


/-!
NT-0118 scratch, Stage B1g: the value group of `K^un` equals the value group
of `K` (and the latter is discrete).

Route:
* `vΩ_equiv_qp`: `ℚ_[p]`-algebra automorphisms of `Ω` preserve the valuation.
* `vΩ_eq_of_minpoly_aeval`: roots of the minimal polynomial of `x` (the
  conjugates of `x`) have the same valuation as `x` (extend the embedding
  `ℚ_p⟮x⟯ → Ω` to an automorphism of the normal extension `Ω / ℚ_p` via
  `AlgHom.liftNormal`).
* `vΩ_minpoly_coeff_zero`: `v(a₀) = v(x)^d` for the constant coefficient
  `a₀` of the minimal polynomial (degree `d`).
* `padic_nnnorm_eq_zpow`: nonzero `p`-adic norms are integer powers of `p`.
* `vΩ_pow_factorial_eq_zpow`: for `x ∈ K` nonzero, `v(x)^(n!) ∈ p^ℤ`
  (`n = [K : ℚ_p]`).
* `exists_uniformizer_valuation`: the value group of `K` has a maximal
  element `< 1` (uniformizer).
* `exists_value_eq_of_mem_maxUnramified`: values of elements of `K^un` lie
  in the value group of `K` (fundamental inequality + inertia triviality +
  separable-degree count).
-/

namespace NT0118Valuation

open scoped NNReal IntermediateField
open Polynomial

variable (p : ℕ) [Fact p.Prime]

section Conjugates

variable {p}

/-- `ℚ_[p]`-algebra automorphisms of `Ω` preserve the valuation. -/
theorem vΩ_equiv_qp (σ : (Ω p) ≃ₐ[ℚ_[p]] (Ω p)) (x : Ω p) :
    Valued.v (σ x) = Valued.v x := by
  apply NNReal.coe_injective
  show ‖σ x‖ = ‖x‖
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Roots of the minimal polynomial of `x` have the same valuation as `x`. -/
theorem vΩ_eq_of_minpoly_aeval {x r : Ω p}
    (h : Polynomial.aeval r (minpoly ℚ_[p] x) = 0) :
    Valued.v r = Valued.v x := by
  classical
  have hxint : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  -- the embedding of `ℚ_p⟮x⟯` into `Ω` determined by `x ↦ r`
  set e₁ : AdjoinRoot (minpoly ℚ_[p] x) ≃ₐ[ℚ_[p]] ↥(ℚ_[p]⟮x⟯) :=
    IntermediateField.adjoinRootEquivAdjoin ℚ_[p] hxint
  set fΩ : AdjoinRoot (minpoly ℚ_[p] x) →ₐ[ℚ_[p]] (Ω p) :=
    AdjoinRoot.liftAlgHom (minpoly ℚ_[p] x) (Algebra.ofId ℚ_[p] (Ω p)) r
      (by show eval₂ (algebraMap ℚ_[p] (Ω p)) r (minpoly ℚ_[p] x) = 0
          rw [← aeval_def]; exact h)
  set ϕΩ : ↥(ℚ_[p]⟮x⟯) →ₐ[ℚ_[p]] (Ω p) := fΩ.comp e₁.symm.toAlgHom with hϕΩ
  have hϕx : ϕΩ ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[p] x⟩ = r := by
    show fΩ (e₁.symm ⟨x, _⟩) = r
    rw [show e₁.symm ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[p] x⟩ =
        e₁.symm (IntermediateField.AdjoinSimple.gen ℚ_[p] x) from rfl]
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  -- extend to an automorphism of `Ω` (normality of `Ω / ℚ_p`)
  set τ : (Ω p) ≃ₐ[ℚ_[p]] (Ω p) :=
    AlgEquiv.ofBijective (ϕΩ.liftNormal (Ω p))
      (AlgHom.normal_bijective ℚ_[p] (Ω p) (Ω p) _) with hτ
  have hτx : τ x = r := by
    have h2 := AlgHom.liftNormal_commutes ϕΩ (Ω p)
      ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[p] x⟩
    rw [show algebraMap ↥(ℚ_[p]⟮x⟯) (Ω p)
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[p] x⟩ = x from rfl] at h2
    rw [hϕx] at h2
    rw [show algebraMap (Ω p) (Ω p) r = r from rfl] at h2
    rw [hτ]
    rw [AlgEquiv.ofBijective_apply]
    exact h2
  rw [← hτx]
  exact vΩ_equiv_qp τ x

end Conjugates

/-- The constant coefficient of the minimal polynomial has valuation `v(x)^d`. -/
theorem vΩ_minpoly_coeff_zero (x : Ω p) :
    Valued.v (algebraMap ℚ_[p] (Ω p) ((minpoly ℚ_[p] x).coeff 0)) =
      Valued.v x ^ (minpoly ℚ_[p] x).natDegree := by
  classical
  have hxint : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set f := minpoly ℚ_[p] x with hf
  set F : (Ω p)[X] := f.map (algebraMap ℚ_[p] (Ω p)) with hF
  have hmonic : F.Monic := (minpoly.monic hxint).map _
  have hsplit : F.Splits := IsAlgClosed.splits F
  have hcoeff : F.coeff 0 = algebraMap ℚ_[p] (Ω p) (f.coeff 0) := by
    rw [hF, Polynomial.coeff_map]
  -- constant coefficient = (up to sign) product of the roots
  have hprod : F.coeff 0 = (-1) ^ F.natDegree * F.roots.prod :=
    Splits.coeff_zero_eq_prod_roots_of_monic hsplit hmonic
  -- every root is a conjugate of `x`
  have hroot : ∀ r ∈ F.roots, Valued.v r = Valued.v x := by
    intro r hr
    apply vΩ_eq_of_minpoly_aeval
    rw [aeval_def, ← Polynomial.eval_map, ← hF]
    exact (Polynomial.mem_roots (hmonic.ne_zero)).mp hr
  have hcard : F.roots.card = F.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hdeg : F.natDegree = f.natDegree := by
    rw [hF]
    exact (minpoly.monic hxint).natDegree_map _
  -- assemble
  have hmap : F.roots.map (Valued.v) = Multiset.replicate F.roots.card (Valued.v x) := by
    refine Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, ?_⟩
    intro b hb
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb
    exact hroot r hr
  have hval : Valued.v F.roots.prod = Valued.v x ^ F.natDegree := by
    rw [map_multiset_prod, hmap, Multiset.prod_replicate, hcard]
  have hsign : Valued.v ((-1 : Ω p) ^ F.natDegree) = 1 := by
    rw [map_pow, Valuation.map_neg, Valuation.map_one, one_pow]
  rw [← hcoeff]
  have h2 : Valued.v F.roots.prod = Valued.v (F.coeff 0) := by
    rw [hprod, map_mul, hsign, one_mul]
  rw [h2] at hval
  rw [hval, hdeg]

/-- Nonzero `p`-adic norms are integer powers of `p` (as `ℝ≥0`). -/
theorem padic_nnnorm_eq_zpow (a : ℚ_[p]) (ha : a ≠ 0) :
    ∃ k : ℤ, ‖a‖₊ = (p : ℝ≥0) ^ k := by
  refine ⟨-a.valuation, ?_⟩
  apply NNReal.coe_injective
  simp only [coe_nnnorm, NNReal.coe_zpow, NNReal.coe_natCast]
  exact Padic.norm_eq_zpow_neg_valuation ha

theorem vΩ_pow_factorial_eq_zpow (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K] {x : ↥K} (hx : x ≠ 0) :
    ∃ k : ℤ, Valued.v ((x : ↥K) : Ω p) ^ (Module.finrank ℚ_[p] ↥K).factorial =
      (p : ℝ≥0) ^ k := by
  classical
  set N := (Module.finrank ℚ_[p] ↥K).factorial with hN
  set xΩ : Ω p := ((x : ↥K) : Ω p) with hxΩ
  have hxΩ0 : xΩ ≠ 0 := by
    intro h0
    apply hx
    apply Subtype.ext
    show ((x : ↥K) : Ω p) = 0
    exact h0
  have hxint : IsIntegral ℚ_[p] xΩ := (Algebra.IsAlgebraic.isAlgebraic xΩ).isIntegral
  set f := minpoly ℚ_[p] xΩ with hf
  set d := f.natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hxint
  -- the constant coefficient is nonzero
  have ha0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hXdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨g, hg⟩ := hXdvd
    have hgi : IsUnit g := by
      rcases (minpoly.irreducible hxint).isUnit_or_isUnit hg with hX | hg'
      · exact absurd hX Polynomial.not_isUnit_X
      · exact hg'
    obtain ⟨u, hu⟩ := hgi
    have hfx : f = Polynomial.X := by
      apply Polynomial.eq_of_monic_of_associated (minpoly.monic hxint) Polynomial.monic_X
      show Associated f X
      rw [hg]
      exact associated_mul_unit_left Polynomial.X g (hu ▸ u.isUnit)
    have h0' : Polynomial.aeval xΩ f = 0 := minpoly.aeval ℚ_[p] xΩ
    rw [hfx, Polynomial.aeval_X] at h0'
    exact hxΩ0 h0'
  -- `d` divides `N`
  have hKx : ℚ_[p]⟮xΩ⟯ ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr x.2
  have hdfin : d = Module.finrank ℚ_[p] ↥(ℚ_[p]⟮xΩ⟯) :=
    (IntermediateField.adjoin.finrank hxint).symm
  have hleK : Module.finrank ℚ_[p] ↥(ℚ_[p]⟮xΩ⟯) ≤ Module.finrank ℚ_[p] ↥K :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hKx).toLinearMap)
      (IntermediateField.inclusion hKx).injective
  have hdvd : d ∣ N := Nat.dvd_factorial hdpos (hdfin ▸ hleK)
  obtain ⟨m, hm⟩ := hdvd
  -- valuation of the constant coefficient is a power of `p`
  obtain ⟨k₀, hk₀⟩ := padic_nnnorm_eq_zpow p (f.coeff 0) ha0
  refine ⟨k₀ * m, ?_⟩
  have hv0 : Valued.v xΩ ^ d = (p : ℝ≥0) ^ k₀ := by
    rw [← vΩ_minpoly_coeff_zero p xΩ, ← hf]
    rw [vΩ_algebraMap, hk₀]
  rw [hm, pow_mul, hv0]
  rw [← zpow_natCast, ← zpow_mul]

/-- **Discreteness of the value group of a finite extension of `ℚ_p`**: there is a
uniformizer, i.e. a maximal value strictly below `1`. -/
theorem exists_uniformizer_valuation (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K] :
    ∃ π : ↥K, π ≠ 0 ∧ Valued.v (algebraMap ↥K (Ω p) π) < 1 ∧
      ∀ y : ↥K, y ≠ 0 → Valued.v (algebraMap ↥K (Ω p) y) < 1 →
        Valued.v (algebraMap ↥K (Ω p) y) ≤ Valued.v (algebraMap ↥K (Ω p) π) := by
  classical
  set N := (Module.finrank ℚ_[p] ↥K).factorial with hN
  have hNpos : 0 < N := Nat.factorial_pos _
  -- the exponent map
  set e : {y : ↥K // y ≠ 0} → ℤ := fun y => (vΩ_pow_factorial_eq_zpow p K y.2).choose
    with he
  have he_spec : ∀ y : {y : ↥K // y ≠ 0},
      Valued.v (algebraMap ↥K (Ω p) y) ^ N = (p : ℝ≥0) ^ e y :=
    fun y => (vΩ_pow_factorial_eq_zpow p K y.2).choose_spec
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  -- sub-unit elements have negative exponents
  have hlt : ∀ y : {y : ↥K // y ≠ 0},
      Valued.v (algebraMap ↥K (Ω p) y) < 1 ↔ e y < 0 := by
    intro y
    have h1 : Valued.v (algebraMap ↥K (Ω p) y) < 1 ↔
        Valued.v (algebraMap ↥K (Ω p) y) ^ N < 1 := by
      constructor
      · intro h
        exact pow_lt_one₀ (zero_le _) h hNpos.ne'
      · intro h
        by_contra h2
        push Not at h2
        exact absurd h (not_lt_of_ge (one_le_pow₀ h2))
    rw [h1, he_spec, show (1 : ℝ≥0) = (p : ℝ≥0) ^ (0 : ℤ) from (zpow_zero _).symm]
    exact zpow_lt_zpow_iff_right₀ hp1
  -- the set of exponents realized by sub-unit elements
  set T : Set ℤ := {k | ∃ y : {y : ↥K // y ≠ 0},
    Valued.v (algebraMap ↥K (Ω p) y) < 1 ∧ e y = k} with hT
  -- `p` itself realizes the exponent `-N`
  have hpne : (p : ↥K) ≠ 0 := by
    intro h0
    have h1 : ((p : ↥K) : Ω p) = 0 := by rw [h0]; rfl
    rw [show ((p : ↥K) : Ω p) = (p : Ω p) from by simp] at h1
    have h2 := congrArg Valued.v h1
    rw [vΩ_p, Valuation.map_zero] at h2
    exact (inv_ne_zero (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)) h2
  have hpT : -(N : ℤ) ∈ T := by
    refine ⟨⟨(p : ↥K), hpne⟩, ?_, ?_⟩
    · rw [show algebraMap ↥K (Ω p) ((p : ↥K)) = (p : Ω p) from by simp, vΩ_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
    · have hspec := he_spec ⟨(p : ↥K), hpne⟩
      rw [show algebraMap ↥K (Ω p) ((p : ↥K)) = (p : Ω p) from by simp, vΩ_p] at hspec
      have h2 : ((p : ℝ≥0)⁻¹) ^ N = (p : ℝ≥0) ^ (-(N : ℤ)) := by
        rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul, neg_one_mul]
      rw [h2] at hspec
      exact ((zpow_right_injective₀ (zero_lt_one.trans hp1) (ne_of_gt hp1)) hspec).symm
  -- every element of `T` is negative
  have hTneg : ∀ k ∈ T, k < 0 := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := hk
    exact (hlt y).mp hy
  -- `T` has a maximal element (via the natural-number mirror)
  obtain ⟨m, hmT, hmax⟩ : ∃ m ∈ T, ∀ k ∈ T, k ≤ m := by
    set V : Set ℕ := {n | -((n : ℤ) + 1) ∈ T} with hV
    have hVne : V.Nonempty := by
      refine ⟨N - 1, ?_⟩
      have h1 : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by
        rw [Nat.cast_sub hNpos]
        push_cast
        ring
      show -(((N - 1 : ℕ) : ℤ) + 1) ∈ T
      rw [h1]
      exact hpT
    set n₀ := Nat.find hVne with hn₀
    have hn₀T : -((n₀ : ℤ) + 1) ∈ T := Nat.find_spec hVne
    have hn₀min : ∀ n : ℕ, -((n : ℤ) + 1) ∈ T → n₀ ≤ n := fun n hn =>
      Nat.find_min' hVne hn
    refine ⟨-((n₀ : ℤ) + 1), hn₀T, ?_⟩
    intro k hk
    have hkneg : k < 0 := hTneg k hk
    -- write `k = -(j + 1)`
    set j := k.natAbs - 1 with hj
    have hjk : k = -((j : ℤ) + 1) := by
      have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hkneg.le
      have hk0 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (by
        rintro h0
        rw [Int.natAbs_eq_zero] at h0
        omega)
      rw [hj, Nat.cast_sub hk0]
      push_cast
      rw [abs_of_nonpos hkneg.le]
      omega
    have hjV : -((j : ℤ) + 1) ∈ T := hjk ▸ hk
    have hle : n₀ ≤ j := hn₀min j hjV
    rw [hjk]
    exact neg_le_neg (by exact_mod_cast Nat.add_le_add_right hle 1)
  -- the maximal element gives the uniformizer
  obtain ⟨π', hπ'lt, hπ'e⟩ := hmT
  refine ⟨π', π'.2, hπ'lt, ?_⟩
  intro y hy hylt
  have hye : e ⟨y, hy⟩ ∈ T := by
    exact ⟨(⟨y, hy⟩ : {y : ↥K // y ≠ 0}), hylt, rfl⟩
  have hle : e ⟨y, hy⟩ ≤ e π' := hπ'e ▸ hmax _ hye
  have h1 : Valued.v (algebraMap ↥K (Ω p) y) ^ N ≤
      Valued.v (algebraMap ↥K (Ω p) π') ^ N := by
    have e1 : Valued.v (algebraMap ↥K (Ω p) y) ^ N = (p : ℝ≥0) ^ e ⟨y, hy⟩ :=
      he_spec ⟨y, hy⟩
    have e2 : Valued.v (algebraMap ↥K (Ω p) (π' : ↥K)) ^ N = (p : ℝ≥0) ^ e π' :=
      he_spec π'
    rw [e1, e2]
    exact (zpow_le_zpow_iff_right₀ hp1).mpr hle
  exact (pow_le_pow_iff_left₀ (zero_le _) (zero_le _) hNpos.ne').mp h1

section ValueEquality

variable {p} (K : IntermediateField ℚ_[p] (Ω p))

/-- Every `K`-algebra embedding of an intermediate extension into `Ω` extends to a
`K`-algebra automorphism of `Ω` (normality of `Ω / K`). -/
noncomputable def algHomLiftGal {E : IntermediateField ↥K (Ω p)}
    (σ : ↥E →ₐ[↥K] Ω p) : (Ω p) ≃ₐ[↥K] (Ω p) :=
  AlgEquiv.ofBijective (σ.liftNormal (Ω p)) (AlgHom.normal_bijective _ _ _ _)

theorem algHomLiftGal_apply {E : IntermediateField ↥K (Ω p)} (σ : ↥E →ₐ[↥K] Ω p)
    (e : ↥E) : algHomLiftGal K σ ((e : ↥E) : Ω p) = σ e := by
  unfold algHomLiftGal
  rw [AlgEquiv.ofBijective_apply]
  have h := AlgHom.liftNormal_commutes σ (Ω p) e
  rw [show algebraMap ↥E (Ω p) e = ((e : ↥E) : Ω p) from rfl] at h
  rw [show algebraMap (Ω p) (Ω p) (σ e) = σ e from rfl] at h
  exact h

/-- The residue map induced by an embedding of an intermediate field into `Ω`. -/
noncomputable def algHomResidueMap {E : IntermediateField ↥K (Ω p)}
    (σ : ↥E →ₐ[↥K] Ω p) :
    kOf p (E.restrictScalars ℚ_[p]) →ₐ[kOf p K] kΩ p :=
  (residueAction K (algHomLiftGal K σ)).toAlgHom.comp
    (IsScalarTower.toAlgHom (kOf p K) (kOf p (E.restrictScalars ℚ_[p])) (kΩ p))

theorem algHomResidueMap_apply {E : IntermediateField ↥K (Ω p)}
    (σ : ↥E →ₐ[↥K] Ω p) (z : kOf p (E.restrictScalars ℚ_[p])) :
    algHomResidueMap K σ z =
      residueAction K (algHomLiftGal K σ)
        (algebraMap (kOf p (E.restrictScalars ℚ_[p])) (kΩ p) z) := by
  show (residueAction K (algHomLiftGal K σ)).toAlgHom
      (algebraMap (kOf p _) (kΩ p) z) = _
  rfl

/-- **Inertia triviality, embedding form**: embeddings `E ↪ Ω` over `K` of a
subextension of `K^un` are determined by their residue action. -/
theorem algHomResidueMap_injective {E : IntermediateField ↥K (Ω p)}
    (hEun : E ≤ LeanNTBench.PAdicHodge.padicMaxUnramified p K) :
    Function.Injective (algHomResidueMap K (E := E)) := by
  intro σ₁ σ₂ h
  set τ₁ := algHomLiftGal K σ₁ with hτ₁
  set τ₂ := algHomLiftGal K σ₂ with hτ₂
  have hρ : ∀ z : kOf p (E.restrictScalars ℚ_[p]),
      residueAction K τ₂ (algebraMap (kOf p (E.restrictScalars ℚ_[p])) (kΩ p) z) =
        residueAction K τ₁ (algebraMap (kOf p (E.restrictScalars ℚ_[p])) (kΩ p) z) := by
    intro z
    rw [← algHomResidueMap_apply K σ₂ z, ← algHomResidueMap_apply K σ₁ z, h]
  -- `τ₁⁻¹ * τ₂` acts trivially on the residues of the integers of `E`
  have hτres : ∀ y : ↥(Oint p (E.restrictScalars ℚ_[p])),
      residueAction K (τ₁⁻¹ * τ₂) (resΩ p (OintToOΩ p (E.restrictScalars ℚ_[p]) y)) =
        resΩ p (OintToOΩ p (E.restrictScalars ℚ_[p]) y) := by
    intro y
    rw [show resΩ p (OintToOΩ p (E.restrictScalars ℚ_[p]) y) =
        algebraMap (kOf p (E.restrictScalars ℚ_[p])) (kΩ p) (IsLocalRing.residue _ y) from by
      rw [algebraMap_kOf_kΩ, kOfToKΩ_residue]]
    rw [map_mul, map_inv, AlgEquiv.mul_apply]
    rw [hρ]
    show (residueAction K τ₁).symm
        (residueAction K τ₁ (algebraMap (kOf p _) (kΩ p) _)) = _
    exact AlgEquiv.symm_apply_apply _ _
  -- hence it fixes `E` pointwise
  have hfix : ∀ w : Ω p, w ∈ E → (τ₁⁻¹ * τ₂) w = w :=
    inertia_fixes_of_residue_fixed p K hEun (τ₁⁻¹ * τ₂) hτres
  -- conclude `σ₁ = σ₂`
  ext e
  have h2 := hfix ((e : ↥E) : Ω p) e.2
  rw [AlgEquiv.mul_apply] at h2
  have h3 : τ₂ ((e : ↥E) : Ω p) = τ₁ ((e : ↥E) : Ω p) := by
    have h4 : τ₁ (τ₁⁻¹ (τ₂ ((e : ↥E) : Ω p))) = τ₁ ((e : ↥E) : Ω p) := congrArg τ₁ h2
    rw [show τ₁ (τ₁⁻¹ (τ₂ ((e : ↥E) : Ω p))) = τ₂ ((e : ↥E) : Ω p) from
      AlgEquiv.apply_symm_apply _ _] at h4
    exact h4
  rw [← algHomLiftGal_apply K σ₁ e, ← algHomLiftGal_apply K σ₂ e]
  exact h3.symm

/-- **Values of `K^un` are values of `K`** (the "`e = 1`" conclusion): every nonzero
element of the maximal unramified extension has its valuation in the value group
of `K`. -/
theorem exists_value_eq_of_mem_maxUnramified (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K] {x : Ω p} (hx0 : x ≠ 0)
    (hx : x ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K) :
    ∃ a : ↥K, a ≠ 0 ∧ Valued.v x = Valued.v (algebraMap ↥K (Ω p) a) := by
  classical
  by_contra hcon
  push Not at hcon
  -- the finite extension generated by `x`
  set E : IntermediateField ↥K (Ω p) := IntermediateField.adjoin ↥K {x} with hE
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self ↥K x
  have hxint : IsIntegral ↥K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : FiniteDimensional ↥K ↥E := (IntermediateField.adjoin.powerBasis hxint).finite
  have hEun : E ≤ LeanNTBench.PAdicHodge.padicMaxUnramified p K := by
    rw [hE, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hx
  set E' := E.restrictScalars ℚ_[p] with hE'
  -- the residue degree is finite and bounded by the field degree
  obtain ⟨hfin, hfle⟩ := residue_finrank_le K (E := E)
  haveI := hfin
  -- separability for the embedding counts
  haveI : PerfectField (kOf p K) := perfectField_kOf K
  haveI : Algebra.IsAlgebraic (kOf p K) (kOf p E') := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (kOf p K) (kOf p E') :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- count embeddings on both sides
  have hcardE : Fintype.card (↥E →ₐ[↥K] Ω p) = Module.finrank ↥K ↥E :=
    AlgHom.card ↥K ↥E (Ω p)
  have hcardk : Fintype.card (kOf p E' →ₐ[kOf p K] kΩ p) =
      Module.finrank (kOf p K) (kOf p E') := AlgHom.card (kOf p K) (kOf p E') (kΩ p)
  have hnle : Module.finrank ↥K ↥E ≤ Module.finrank (kOf p K) (kOf p E') := by
    rw [← hcardE, ← hcardk]
    exact Fintype.card_le_of_injective _ (algHomResidueMap_injective K hEun)
  -- the residue basis
  set f := Module.finrank (kOf p K) (kOf p E') with hf
  set b := Module.finBasis (kOf p K) (kOf p E') with hb
  have hlift : ∀ j : Fin f, ∃ y : ↥(Oint p E'), IsLocalRing.residue _ y = b j :=
    fun j => IsLocalRing.residue_surjective (b j)
  choose y hy using hlift
  set Y : Fin f → OΩ p := fun j => OintToOΩ p E' (y j) with hY
  have hYli : LinearIndependent (kOf p K) (fun j => resΩ p (Y j)) := by
    have h1 : (fun j => resΩ p (Y j)) =
        (IsScalarTower.toAlgHom (kOf p K) (kOf p E') (kΩ p)).toLinearMap ∘ b := by
      funext j
      show resΩ p (OintToOΩ p E' (y j)) =
        algebraMap (kOf p E') (kΩ p) (b j)
      rw [algebraMap_kOf_kΩ, ← hy j, kOfToKΩ_residue]
    rw [h1]
    apply LinearIndependent.map' b.linearIndependent
    rw [LinearMap.ker_eq_bot]
    exact (IsScalarTower.toAlgHom (kOf p K) (kOf p E') (kΩ p)).injective
  -- the two value-coset representatives `1` and `x`
  set X : Fin 2 → Ω p := fun i => if i = 0 then 1 else x with hX
  have hX0 : ∀ i, X i ≠ 0 := by
    intro i
    by_cases hi : i = 0
    · simp [hX, hi]
    · simp [hX, hi, hx0]
  have hpair : ∀ i j : Fin 2, i ≠ j → ∀ a : ↥K, Valued.v (X i) ≠
      Valued.v (algebraMap ↥K (Ω p) a) * Valued.v (X j) := by
    intro i j hij a
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Valued.v (1 : Ω p) ≠ _
      rw [Valuation.map_one]
      show (1 : ℝ≥0) ≠ Valued.v (algebraMap ↥K (Ω p) a) * Valued.v x
      intro h1
      by_cases ha : a = 0
      · rw [ha, map_zero, Valuation.map_zero, zero_mul] at h1
        exact one_ne_zero h1
      · apply hcon a⁻¹ (inv_ne_zero ha)
        simp only [map_inv₀]
        have ha0 : Valued.v (algebraMap ↥K (Ω p) a) ≠ 0 := by
          intro h0
          rw [Valuation.zero_iff] at h0
          exact ha ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)
        have h2 : Valued.v x * Valued.v (algebraMap ↥K (Ω p) a) = 1 := by
          rw [mul_comm]
          exact h1.symm
        exact eq_inv_of_mul_eq_one_left h2
    · show Valued.v x ≠ Valued.v (algebraMap ↥K (Ω p) a) * Valued.v (1 : Ω p)
      rw [Valuation.map_one, mul_one]
      by_cases ha : a = 0
      · rw [ha, map_zero, Valuation.map_zero]
        intro h0
        exact hx0 ((Valuation.zero_iff Valued.v).mp h0)
      · exact hcon a ha
    · exact absurd rfl hij
  -- the fundamental inequality
  have hli := fundamental_inequality K X hX0 hpair Y hYli
  -- all the products lie in `E`
  have hmem : ∀ ij : Fin 2 × Fin f, X ij.1 * ((Y ij.2 : OΩ p) : Ω p) ∈ E := by
    intro ij
    apply mul_mem
    · by_cases hi : ij.1 = 0
      · rw [show X ij.1 = 1 from by simp [hX, hi]]
        exact one_mem _
      · rw [show X ij.1 = x from by simp [hX, hi]]
        exact hxE
    · show ((OintToOΩ p E' (y ij.2) : OΩ p) : Ω p) ∈ E
      rw [show ((OintToOΩ p E' (y ij.2) : OΩ p) : Ω p) =
          algebraMap ↥E' (Ω p) ((y ij.2 : ↥(Oint p E')) : ↥E') from
        OintToOΩ_algebraMap p E' _]
      show algebraMap ↥E' (Ω p) ((y ij.2 : ↥(Oint p E')) : ↥E') ∈ E
      have h2 : (((y ij.2 : ↥(Oint p E')) : ↥E') : Ω p) ∈ E' := SetLike.coe_mem _
      rw [show algebraMap ↥E' (Ω p) ((y ij.2 : ↥(Oint p E')) : ↥E') =
        (((y ij.2 : ↥(Oint p E')) : ↥E') : Ω p) from rfl]
      exact h2
  set z : Fin 2 × Fin f → ↥E := fun ij => ⟨X ij.1 * ((Y ij.2 : OΩ p) : Ω p), hmem ij⟩
    with hz
  have hliE : LinearIndependent ↥K z := by
    apply LinearIndependent.of_comp (IsScalarTower.toAlgHom ↥K ↥E (Ω p)).toLinearMap
    have hfun : (IsScalarTower.toAlgHom ↥K ↥E (Ω p)).toLinearMap ∘ z =
        fun ij => X ij.1 * ((Y ij.2 : OΩ p) : Ω p) := by
      funext ij
      show algebraMap ↥E (Ω p) (z ij) = X ij.1 * ((Y ij.2 : OΩ p) : Ω p)
      rfl
    rw [hfun]
    exact hli
  have hcard : Fintype.card (Fin 2 × Fin f) ≤ Module.finrank ↥K ↥E :=
    LinearIndependent.fintype_card_le_finrank hliE
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hfpos : 1 ≤ f := Module.finrank_pos
  omega

end ValueEquality

section UniformizerAPI

variable (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]

/-- A uniformizer of `K`: an element of maximal valuation strictly below `1`. -/
noncomputable def uniformizer : ↥K := (exists_uniformizer_valuation p K).choose

theorem uniformizer_ne_zero : uniformizer p K ≠ 0 :=
  (exists_uniformizer_valuation p K).choose_spec.1

theorem uniformizer_valuation_lt_one :
    Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) < 1 :=
  (exists_uniformizer_valuation p K).choose_spec.2.1

theorem uniformizer_valuation_pos :
    0 < Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) := by
  have h := (exists_uniformizer_valuation p K).choose_spec.1
  rcases eq_or_lt_of_le (zero_le (Valued.v (algebraMap ↥K (Ω p) (uniformizer p K))))
    with h0 | h0
  · exfalso
    exact h ((FaithfulSMul.algebraMap_injective ↥K (Ω p))
      ((Valuation.zero_iff Valued.v).mp h0.symm))
  · exact h0

/-- Every value of a nonzero element of `K` below `1` is at most the uniformizer
value. -/
theorem valuation_le_uniformizer {y : ↥K} (hy : y ≠ 0)
    (hyv : Valued.v (algebraMap ↥K (Ω p) y) < 1) :
    Valued.v (algebraMap ↥K (Ω p) y) ≤
      Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) :=
  (exists_uniformizer_valuation p K).choose_spec.2.2 y hy hyv

/-- The value group of `K^un` equals that of `K` (as a bound): any sub-unit value
of an element of `K^un` is at most the uniformizer value. -/
theorem maxUnramified_value_le_uniformizer {y : Ω p}
    (hy : y ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K)
    (hyv : Valued.v y < 1) :
    Valued.v y ≤ Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [Valuation.map_zero]
    exact zero_le _
  obtain ⟨a, ha, hva⟩ := exists_value_eq_of_mem_maxUnramified K hy0 hy
  rw [hva] at hyv ⊢
  exact valuation_le_uniformizer p K ha hyv

/-- **Maximal ideal of `K^un` is principal**: any element of `K^un` of valuation
`< 1` is the uniformizer times an integer of `K^un`. -/
theorem exists_uniformizer_mul_of_mem_maxUnramified {y : Ω p}
    (hy : y ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K)
    (hyv : Valued.v y < 1) :
    ∃ z : Ω p, z ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K ∧ Valued.v z ≤ 1 ∧
      y = algebraMap ↥K (Ω p) (uniformizer p K) * z := by
  classical
  refine ⟨y * (algebraMap ↥K (Ω p) (uniformizer p K))⁻¹, ?_, ?_, ?_⟩
  · exact mul_mem hy (inv_mem (IntermediateField.algebraMap_mem _ _))
  · rw [map_mul, map_inv₀]
    have hπ := uniformizer_valuation_pos p K
    calc Valued.v y * (Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)))⁻¹
        ≤ Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) *
          (Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)))⁻¹ :=
            mul_le_mul_of_nonneg_right (maxUnramified_value_le_uniformizer p K hy hyv)
              (zero_le _)
      _ = 1 := mul_inv_cancel₀ hπ.ne'
  · have hπ0 : algebraMap ↥K (Ω p) (uniformizer p K) ≠ 0 := by
      intro h0
      exact uniformizer_ne_zero p K ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h0)
    calc y = y * ((algebraMap ↥K (Ω p) (uniformizer p K)) *
          (algebraMap ↥K (Ω p) (uniformizer p K))⁻¹) := by
            rw [mul_inv_cancel₀ hπ0, mul_one]
      _ = algebraMap ↥K (Ω p) (uniformizer p K) *
            (y * (algebraMap ↥K (Ω p) (uniformizer p K))⁻¹) := by ring

end UniformizerAPI

section AxiomCheck

#print axioms NT0118Valuation.vΩ_equiv_qp
#print axioms NT0118Valuation.vΩ_eq_of_minpoly_aeval
#print axioms NT0118Valuation.vΩ_minpoly_coeff_zero
#print axioms NT0118Valuation.padic_nnnorm_eq_zpow
#print axioms NT0118Valuation.vΩ_pow_factorial_eq_zpow
#print axioms NT0118Valuation.exists_uniformizer_valuation
#print axioms NT0118Valuation.algHomLiftGal
#print axioms NT0118Valuation.algHomResidueMap_injective
#print axioms NT0118Valuation.exists_value_eq_of_mem_maxUnramified
#print axioms NT0118Valuation.maxUnramified_value_le_uniformizer
#print axioms NT0118Valuation.exists_uniformizer_mul_of_mem_maxUnramified

end AxiomCheck

end NT0118Valuation

/-! #### Inlined from the NT-0118 development file `NT0118Theta.lean` -/


/-!
NT-0118 scratch, Stage B3: the residue map on the integers of `C_p`.

* `resΩtotal`: the residue map on `Ω`, junk-extended by `0` off the unit ball;
  locally constant with modulus `1`, hence uniformly continuous.
* `θCp`: its extension to `C_p = Completion Ω`.
* `θ`: the induced ring homomorphism `O_{C_p} →+* kΩ` on the valuation integers
  of `C_p` (density of `O_Ω` in `O_{C_p}` + discrete target).
* Kernel characterization: `θ x = 0 ↔ v x < 1`; surjectivity.
* `G_K`-equivariance: `θ (σ • x) = residueAction K σ (θ x)`.
-/

namespace NT0118Valuation

open scoped NNReal IntermediateField
open Polynomial Filter Set UniformSpace
open scoped Uniformity

variable (p : ℕ) [Fact p.Prime]

/-- The discrete uniformity on the residue field. -/
noncomputable instance instUniformSpaceKΩ : UniformSpace (kΩ p) := ⊥

/-- The discrete uniformity instance. -/
noncomputable instance instDiscreteUniformityKΩ : DiscreteUniformity (kΩ p) :=
  ⟨rfl⟩

section Theta

/-- The residue map on integers vanishes iff the value is below `1`. -/
theorem resΩ_eq_zero_iff (a : OΩ p) : resΩ p a = 0 ↔ Valued.v (a : Ω p) < 1 := by
  have ha2 : Valued.v (a : Ω p) ≤ 1 := a.2
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_OΩ_iff]
  constructor
  · intro h
    exact lt_of_le_of_ne ha2 (fun h1 => h h1)
  · intro h
    exact ne_of_lt h

theorem resΩ_sub_eq_zero_iff (a b : OΩ p) :
    resΩ p a = resΩ p b ↔ Valued.v ((a : Ω p) - (b : Ω p)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, resΩ_eq_zero_iff p (a - b),
    show ((a - b : OΩ p) : Ω p) = (a : Ω p) - (b : Ω p) from rfl]

/-- The residue map, junk-extended by `0` outside the unit ball. -/
noncomputable def resΩtotal : Ω p → kΩ p := fun x =>
  if h : Valued.v x ≤ 1 then resΩ p ⟨x, h⟩ else 0

theorem resΩtotal_apply {x : Ω p} (hx : Valued.v x ≤ 1) :
    resΩtotal p x = resΩ p ⟨x, hx⟩ := dif_pos hx

theorem resΩtotal_apply_coe (a : OΩ p) : resΩtotal p (a : Ω p) = resΩ p a := by
  rw [resΩtotal_apply p a.2]

theorem resΩtotal_of_one_lt {x : Ω p} (hx : 1 < Valued.v x) : resΩtotal p x = 0 :=
  dif_neg (not_le_of_gt hx)

/-- The valuation of a difference below `1` forces equal residues. -/
theorem resΩtotal_eq_of_sub_lt_one {x y : Ω p} (h : Valued.v (x - y) < 1) :
    resΩtotal p x = resΩtotal p y := by
  by_cases hx : Valued.v x ≤ 1
  · have hy : Valued.v y ≤ 1 := by
      by_contra h1
      push Not at h1
      have hlt : Valued.v x < Valued.v y := lt_of_le_of_lt hx h1
      have h2 : Valued.v (y - x) = Valued.v y := by
        have h3 : Valued.v (y + (-x)) = Valued.v y := by
          apply Valuation.map_add_eq_of_lt_left
          rwa [Valuation.map_neg]
        simpa only [sub_eq_add_neg] using h3
      rw [show x - y = -(y - x) from by abel, Valuation.map_neg, h2] at h
      exact absurd h (not_lt_of_gt h1)
    rw [resΩtotal_apply p hx, resΩtotal_apply p hy, resΩ_sub_eq_zero_iff p]
    exact h
  · push Not at hx
    have hy : 1 < Valued.v y := by
      by_contra h1
      push Not at h1
      have hlt : Valued.v y < Valued.v x := lt_of_le_of_lt h1 hx
      have h2 : Valued.v (x - y) = Valued.v x := by
        have h3 : Valued.v (x + (-y)) = Valued.v x := by
          apply Valuation.map_add_eq_of_lt_left
          rwa [Valuation.map_neg]
        simpa only [sub_eq_add_neg] using h3
      rw [h2] at h
      exact absurd h (not_lt_of_gt hx)
    rw [resΩtotal_of_one_lt p hx, resΩtotal_of_one_lt p hy]

/-- The total residue map is uniformly continuous (modulus `1`). -/
theorem uniformContinuous_resΩtotal : UniformContinuous (resΩtotal p) := by
  show Tendsto (fun q : Ω p × Ω p => (resΩtotal p q.1, resΩtotal p q.2)) (𝓤 (Ω p)) (𝓤 (kΩ p))
  rw [DiscreteUniformity.eq_principal_setRelId (X := kΩ p), tendsto_principal]
  have hU : {q : Ω p × Ω p | Valued.v (q.1 - q.2) < 1} ∈ uniformity (Ω p) := by
    rw [Metric.mem_uniformity_dist]
    refine ⟨1, one_pos, fun {a b} hab => ?_⟩
    show Valued.v (a - b) < 1
    rw [dist_eq_norm] at hab
    rw [vΩ_eq_nnnorm, ← NNReal.coe_lt_coe]
    simp only [NNReal.coe_one, coe_nnnorm]
    exact hab
  filter_upwards [hU] with q hq
  show resΩtotal p q.1 = resΩtotal p q.2
  exact resΩtotal_eq_of_sub_lt_one p hq

/-- The residue map extended to `C_p`. -/
noncomputable def θCp : ℂ_[p] → kΩ p :=
  UniformSpace.Completion.extension (resΩtotal p)

theorem θCp_coe (x : Ω p) : θCp p (x : ℂ_[p]) = resΩtotal p x :=
  UniformSpace.Completion.extension_coe (uniformContinuous_resΩtotal p) x

theorem continuous_θCp : Continuous (θCp p) :=
  UniformSpace.Completion.continuous_extension

/-- The valuation integers of `C_p`, as a subring. -/
noncomputable abbrev OCp : Subring ℂ_[p] :=
  ((PadicComplex.valued p).v.valuationSubring).toSubring

/-- The norm on `C_p` is the valuation (as a real-valued function). -/
theorem normCp_eq (z : ℂ_[p]) : ‖z‖ = Valued.v.norm z := congrFun (PadicComplex.norm_eq_norm' p) z

/-- Bridge: `v z ≤ 1` iff the norm is at most `1`. -/
theorem vCp_le_one_iff (z : ℂ_[p]) : Valued.v z ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [normCp_eq]
  exact (Valued.toNormedField.norm_le_one_iff (x := z)).symm

/-- Bridge: `v z < 1` iff the norm is below `1`. -/
theorem vCp_lt_one_iff (z : ℂ_[p]) : Valued.v z < 1 ↔ ‖z‖ < 1 := by
  rw [normCp_eq]
  exact (Valued.toNormedField.norm_lt_one_iff (x := z)).symm

theorem vCp_coe (x : Ω p) : Valued.v ((x : ℂ_[p])) = Valued.v x :=
  PadicComplex.valuation_extends p x

/-- The coercion of integers of `Ω` into integers of `C_p`. -/
noncomputable def OΩToOCp : OΩ p →+* ↥(OCp p) :=
  RingHom.codRestrict
    ((algebraMap (Ω p) ℂ_[p]).comp (LeanNTBench.PAdicHodge.padicClosureIntegers p).subtype)
    (OCp p) (fun a => by
      show Valued.v ((algebraMap (Ω p) ℂ_[p]) ((a : Ω p))) ≤ 1
      rw [show (algebraMap (Ω p) ℂ_[p]) ((a : Ω p)) = (((a : Ω p) : ℂ_[p])) from rfl,
        vCp_coe p]
      exact a.2)

theorem OΩToOCp_apply (a : OΩ p) :
    ((OΩToOCp p a : ↥(OCp p)) : ℂ_[p]) = ((a : Ω p) : ℂ_[p]) := rfl

/-- The integers of `Ω` are dense in the integers of `C_p`. -/
theorem denseRange_OΩToOCp : DenseRange (OΩToOCp p) := by
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- approximate `x.1` by a point of `Ω`
  have hx2 : (x : ℂ_[p]) ∈ closure (Set.range ((↑) : Ω p → ℂ_[p])) := by
    have hd := UniformSpace.Completion.denseRange_coe (α := Ω p)
    rw [denseRange_iff_closure_range] at hd
    rw [hd]
    exact mem_univ _
  obtain ⟨y, ⟨a, rfl⟩, hdist⟩ := (Metric.mem_closure_iff.mp hx2) (min ε 1)
    (lt_min hε one_pos)
  -- `a` is integral (work with norms; convert at the end)
  have hav : Valued.v a ≤ 1 := by
    have h1 : ‖((a : ℂ_[p])) - (x : ℂ_[p])‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have h2 : ‖((a : ℂ_[p]))‖ ≤ max ‖(x : ℂ_[p])‖ ‖((a : ℂ_[p])) - (x : ℂ_[p])‖ := by
      have h3 := PadicComplex.isNonarchimedean p (x : ℂ_[p]) ((a : ℂ_[p]) - (x : ℂ_[p]))
      rwa [add_sub_cancel] at h3
    have h4 : ‖(x : ℂ_[p])‖ ≤ 1 := (vCp_le_one_iff p _).mp x.2
    have h5 : ‖((a : ℂ_[p]))‖ ≤ 1 := le_trans h2 (max_le h4 h1.le)
    rw [← vCp_coe p a]
    exact (vCp_le_one_iff p _).mpr h5
  refine ⟨OΩToOCp p ⟨a, hav⟩, ⟨⟨a, hav⟩, rfl⟩, ?_⟩
  show dist x (OΩToOCp p ⟨a, hav⟩) < ε
  rw [Subtype.dist_eq]
  show dist (x : ℂ_[p]) ((((⟨a, hav⟩ : OΩ p) : Ω p)) : ℂ_[p]) < ε
  exact lt_of_lt_of_le hdist (min_le_left _ _)

end Theta

section ThetaHom

/-- `θCp` is additive on integers. -/
theorem θCp_add_int (x y : ↥(OCp p)) :
    θCp p ((x : ℂ_[p]) + (y : ℂ_[p])) = θCp p x.1 + θCp p y.1 := by
  classical
  have hd : DenseRange (Prod.map (OΩToOCp p) (OΩToOCp p)) :=
    (denseRange_OΩToOCp p).prodMap (denseRange_OΩToOCp p)
  set F : ↥(OCp p) × ↥(OCp p) → kΩ p := fun q => θCp p ((q.1 : ℂ_[p]) + (q.2 : ℂ_[p]))
    with hF
  set G : ↥(OCp p) × ↥(OCp p) → kΩ p := fun q => θCp p q.1.1 + θCp p q.2.1 with hG
  have hcontF : Continuous F := (continuous_θCp p).comp
    ((continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hcontG : Continuous G :=
    ((continuous_θCp p).comp (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_θCp p).comp (continuous_subtype_val.comp continuous_snd))
  have hEq : F ∘ Prod.map (OΩToOCp p) (OΩToOCp p) =
      G ∘ Prod.map (OΩToOCp p) (OΩToOCp p) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    show θCp p (((OΩToOCp p a : ↥(OCp p)) : ℂ_[p]) + ((OΩToOCp p b : ↥(OCp p)) : ℂ_[p])) =
      θCp p ((OΩToOCp p a : ↥(OCp p)) : ℂ_[p]) + θCp p ((OΩToOCp p b : ↥(OCp p)) : ℂ_[p])
    rw [OΩToOCp_apply, OΩToOCp_apply, ← UniformSpace.Completion.coe_add,
      θCp_coe, θCp_coe, θCp_coe]
    show resΩtotal p (((a + b : OΩ p) : Ω p)) =
      resΩtotal p ((a : Ω p)) + resΩtotal p ((b : Ω p))
    rw [resΩtotal_apply_coe, resΩtotal_apply_coe, resΩtotal_apply_coe, map_add]
  have h := DenseRange.equalizer hd hcontF hcontG hEq
  exact congrFun h (x, y)

/-- `θCp` is multiplicative on integers. -/
theorem θCp_mul_int (x y : ↥(OCp p)) :
    θCp p ((x : ℂ_[p]) * (y : ℂ_[p])) = θCp p x.1 * θCp p y.1 := by
  classical
  have hd : DenseRange (Prod.map (OΩToOCp p) (OΩToOCp p)) :=
    (denseRange_OΩToOCp p).prodMap (denseRange_OΩToOCp p)
  set F : ↥(OCp p) × ↥(OCp p) → kΩ p := fun q => θCp p ((q.1 : ℂ_[p]) * (q.2 : ℂ_[p]))
    with hF
  set G : ↥(OCp p) × ↥(OCp p) → kΩ p := fun q => θCp p q.1.1 * θCp p q.2.1 with hG
  have hcontF : Continuous F := (continuous_θCp p).comp
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hcontG : Continuous G :=
    ((continuous_θCp p).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_θCp p).comp (continuous_subtype_val.comp continuous_snd))
  have hEq : F ∘ Prod.map (OΩToOCp p) (OΩToOCp p) =
      G ∘ Prod.map (OΩToOCp p) (OΩToOCp p) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    show θCp p (((OΩToOCp p a : ↥(OCp p)) : ℂ_[p]) * ((OΩToOCp p b : ↥(OCp p)) : ℂ_[p])) =
      θCp p ((OΩToOCp p a : ↥(OCp p)) : ℂ_[p]) * θCp p ((OΩToOCp p b : ↥(OCp p)) : ℂ_[p])
    rw [OΩToOCp_apply, OΩToOCp_apply, ← UniformSpace.Completion.coe_mul,
      θCp_coe, θCp_coe, θCp_coe]
    show resΩtotal p (((a * b : OΩ p) : Ω p)) =
      resΩtotal p ((a : Ω p)) * resΩtotal p ((b : Ω p))
    rw [resΩtotal_apply_coe, resΩtotal_apply_coe, resΩtotal_apply_coe, map_mul]
  have h := DenseRange.equalizer hd hcontF hcontG hEq
  exact congrFun h (x, y)

/-- **B3 core**: the residue homomorphism on the integers of `C_p`. -/
noncomputable def θ : ↥(OCp p) →+* kΩ p where
  toFun x := θCp p x.1
  map_zero' := by
    show θCp p ((0 : ↥(OCp p)) : ℂ_[p]) = 0
    rw [show ((0 : ↥(OCp p)) : ℂ_[p]) = ((0 : Ω p) : ℂ_[p]) from rfl,
      show (((0 : Ω p) : ℂ_[p])) = ((0 : OΩ p) : Ω p) from rfl]
    rw [θCp_coe, resΩtotal_apply_coe, map_zero]
  map_one' := by
    show θCp p ((1 : ↥(OCp p)) : ℂ_[p]) = 1
    rw [show ((1 : ↥(OCp p)) : ℂ_[p]) = ((1 : Ω p) : ℂ_[p]) from rfl,
      show (((1 : Ω p) : ℂ_[p])) = ((1 : OΩ p) : Ω p) from rfl]
    rw [θCp_coe, resΩtotal_apply_coe, map_one]
  map_add' := fun x y => by
    show θCp p (((x + y : ↥(OCp p)) : ℂ_[p])) = θCp p x.1 + θCp p y.1
    rw [show ((x + y : ↥(OCp p)) : ℂ_[p]) = (x : ℂ_[p]) + (y : ℂ_[p]) from rfl]
    exact θCp_add_int p x y
  map_mul' := fun x y => by
    show θCp p (((x * y : ↥(OCp p)) : ℂ_[p])) = θCp p x.1 * θCp p y.1
    rw [show ((x * y : ↥(OCp p)) : ℂ_[p]) = (x : ℂ_[p]) * (y : ℂ_[p]) from rfl]
    exact θCp_mul_int p x y

theorem θ_apply (x : ↥(OCp p)) : θ p x = θCp p x.1 := rfl

theorem θ_OΩToOCp (a : OΩ p) : θ p (OΩToOCp p a) = resΩ p a := by
  rw [θ_apply, OΩToOCp_apply, θCp_coe, resΩtotal_apply_coe]

/-- `θ` is surjective. -/
theorem θ_surjective : Function.Surjective (θ p) := by
  intro z
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective z
  exact ⟨OΩToOCp p a, by rw [θ_OΩToOCp, ha]⟩

/-- `θCp` is constant on each open unit ball centered at a coe point. -/
theorem θCp_eq_coe_of_dist_lt_one {a : Ω p} {z : ℂ_[p]}
    (h : dist z (a : ℂ_[p]) < 1) : θCp p z = resΩtotal p a := by
  -- the fiber through `↑a` is closed and contains `ball (↑a) 1 ∩ range coe`
  set T : Set ℂ_[p] := {w | θCp p w = θCp p (a : ℂ_[p])} with hT
  have hTclosed : IsClosed T :=
    show IsClosed (θCp p ⁻¹' {θCp p (a : ℂ_[p])}) from
      (isClosed_discrete _).preimage (continuous_θCp p)
  have hsub : Metric.ball ((a : ℂ_[p])) 1 ∩ Set.range ((↑) : Ω p → ℂ_[p]) ⊆ T := by
    rintro w ⟨hw, ⟨b, rfl⟩⟩
    show θCp p ((b : ℂ_[p])) = θCp p ((a : ℂ_[p]))
    rw [θCp_coe, θCp_coe]
    apply resΩtotal_eq_of_sub_lt_one
    rw [Metric.mem_ball] at hw
    rw [vΩ_eq_nnnorm, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one,
      ← PadicComplex.norm_extends p (b - a), UniformSpace.Completion.coe_sub,
      ← dist_eq_norm]
    exact hw
  have hclosure : Metric.ball ((a : ℂ_[p])) 1 ⊆ closure
      (Metric.ball ((a : ℂ_[p])) 1 ∩ Set.range ((↑) : Ω p → ℂ_[p])) := by
    intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < min ε (1 - dist w (a : ℂ_[p])) :=
      lt_min hε (sub_pos.mpr (by rwa [Metric.mem_ball] at hw))
    have hw2 : w ∈ closure (Set.range ((↑) : Ω p → ℂ_[p])) := by
      have hd := UniformSpace.Completion.denseRange_coe (α := Ω p)
      rw [denseRange_iff_closure_range] at hd
      rw [hd]
      exact mem_univ _
    obtain ⟨u, ⟨b, rfl⟩, hu⟩ :=
      (Metric.mem_closure_iff.mp hw2) (min ε (1 - dist w (a : ℂ_[p]))) hδ
    refine ⟨(b : ℂ_[p]), ⟨?_, ⟨b, rfl⟩⟩, ?_⟩
    · rw [Metric.mem_ball]
      calc dist ((b : ℂ_[p])) (a : ℂ_[p])
          ≤ dist ((b : ℂ_[p])) w + dist w (a : ℂ_[p]) := dist_triangle _ _ _
        _ < (1 - dist w (a : ℂ_[p])) + dist w (a : ℂ_[p]) := by
            have h1 : dist ((b : ℂ_[p])) w < 1 - dist w (a : ℂ_[p]) := by
              rw [dist_comm]
              exact lt_of_lt_of_le hu (min_le_right _ _)
            linarith
        _ = 1 := sub_add_cancel _ _
    · exact lt_of_lt_of_le hu (min_le_left _ _)
  have hzT : z ∈ T :=
    closure_minimal hsub hTclosed (hclosure (by rwa [Metric.mem_ball]))
  rw [hT] at hzT
  rw [hzT, θCp_coe]

/-- `θCp` is locally constant with modulus `1`. -/
theorem θCp_eq_of_dist_lt_one {x y : ℂ_[p]} (h : dist x y < 1) :
    θCp p x = θCp p y := by
  -- approximate `y` by a coe point well inside the unit ball around `x`
  have hδ : 0 < (1 - dist x y) / 2 := div_pos (sub_pos.mpr h) two_pos
  have hy2 : y ∈ closure (Set.range ((↑) : Ω p → ℂ_[p])) := by
    have hd := UniformSpace.Completion.denseRange_coe (α := Ω p)
    rw [denseRange_iff_closure_range] at hd
    rw [hd]
    exact mem_univ _
  obtain ⟨w, ⟨a, rfl⟩, hw⟩ := (Metric.mem_closure_iff.mp hy2) ((1 - dist x y) / 2) hδ
  have hxa : dist x (a : ℂ_[p]) < 1 := by
    have h1 : dist x (a : ℂ_[p]) ≤ dist x y + dist y (a : ℂ_[p]) := dist_triangle _ _ _
    have h2 : dist x y + (1 - dist x y) / 2 < 1 := by linarith [h, dist_nonneg (x := x) (y := y)]
    linarith [hw]
  have hya : dist y (a : ℂ_[p]) < 1 := by
    have h2 : (1 - dist x y) / 2 ≤ 1 := by
      have h3 := dist_nonneg (x := x) (y := y)
      linarith
    exact lt_of_lt_of_le hw h2
  rw [θCp_eq_coe_of_dist_lt_one p hxa, θCp_eq_coe_of_dist_lt_one p hya]

end ThetaHom

section ThetaKernel

/-- The kernel of `θ` is exactly the maximal ideal `{v < 1}`. -/
theorem θ_eq_zero_iff (x : ↥(OCp p)) : θ p x = 0 ↔ Valued.v (x : ℂ_[p]) < 1 := by
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have hv1 : Valued.v (x : ℂ_[p]) = 1 := le_antisymm x.2 h1
    have hx2 : (x : ℂ_[p]) ∈ closure (Set.range ((↑) : Ω p → ℂ_[p])) := by
      have hd := UniformSpace.Completion.denseRange_coe (α := Ω p)
      rw [denseRange_iff_closure_range] at hd
      rw [hd]
      exact mem_univ _
    obtain ⟨w, ⟨a, rfl⟩, hwa⟩ := (Metric.mem_closure_iff.mp hx2) 1 one_pos
    -- the approximant is a unit with vanishing residue: contradiction
    have hva : Valued.v a = 1 := by
      have hlt : Valued.v ((a : ℂ_[p]) - (x : ℂ_[p])) < Valued.v ((x : ℂ_[p])) := by
        rw [hv1, vCp_lt_one_iff, ← dist_eq_norm, dist_comm]
        exact hwa
      have h2 := Valuation.map_add_eq_of_lt_left (v := Valued.v)
        (x := (x : ℂ_[p])) (y := (a : ℂ_[p]) - (x : ℂ_[p])) hlt
      rw [add_sub_cancel] at h2
      rw [← vCp_coe p a, h2, hv1]
    have heq : resΩtotal p a = 0 := by
      have h3 : θCp p ((a : ℂ_[p])) = θCp p (x : ℂ_[p]) :=
        θCp_eq_of_dist_lt_one p (by rw [dist_comm]; exact hwa)
      rw [θCp_coe] at h3
      rw [h3]
      exact h
    rw [resΩtotal_apply p (le_of_eq hva)] at heq
    rw [resΩ_eq_zero_iff, hva] at heq
    exact lt_irrefl _ heq
  · intro h
    -- `θCp x = θCp 0 = 0` by local constancy
    show θCp p (x : ℂ_[p]) = 0
    have h0 : θCp p (x : ℂ_[p]) = θCp p (0 : ℂ_[p]) := by
      apply θCp_eq_of_dist_lt_one
      rw [dist_zero_right]
      exact (vCp_lt_one_iff p _).mp h
    rw [h0]
    rw [show (0 : ℂ_[p]) = ((0 : Ω p) : ℂ_[p]) from
      (map_zero (algebraMap (Ω p) ℂ_[p])).symm]
    rw [θCp_coe, resΩtotal_apply p (by simp)]
    exact map_zero _

end ThetaKernel

section ThetaEquivariant

variable (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]

open BrinonConrad_Thm_2_4_6.PAdicHodge.Section02 in
/-- **B3 equivariance**: `θCp` intertwines the `G_K`-action on `C_p` with the residue
action on `kΩ`. -/
theorem θCp_galois (σ : Ω p ≃ₐ[↥K] Ω p) (z : ℂ_[p]) :
    θCp p (σ • z) = residueAction K σ (θCp p z) := by
  have hcont1 : Continuous (fun z : ℂ_[p] => θCp p (σ • z)) :=
    (continuous_θCp p).comp (continuous_const_smul σ)
  have hcont2 : Continuous (fun z : ℂ_[p] => residueAction K σ (θCp p z)) :=
    (continuous_of_discreteTopology (α := kΩ p)).comp (continuous_θCp p)
  refine UniformSpace.Completion.ext' (Y := kΩ p) hcont1 hcont2 ?_ z
  intro a
  show θCp p (σ • ((a : ℂ_[p]))) = residueAction K σ (θCp p ((a : ℂ_[p])))
  rw [BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.PadicField.smul_coe, AlgEquiv.smul_def]
  rw [θCp_coe, θCp_coe]
  by_cases ha : Valued.v a ≤ 1
  · rw [resΩtotal_apply p ha,
      resΩtotal_apply p (by show Valued.v (σ a) ≤ 1; rw [vΩ_equiv K σ]; exact ha)]
    rw [residueAction_residue]
    have h1 : (σ • (⟨a, ha⟩ : OΩ p)) =
        ⟨σ a, by show Valued.v (σ a) ≤ 1; rw [vΩ_equiv K σ]; exact ha⟩ :=
      Subtype.ext (smul_OΩ_apply K σ ⟨a, ha⟩)
    rw [h1]
  · push Not at ha
    rw [resΩtotal_of_one_lt p ha,
      resΩtotal_of_one_lt p (by
        show 1 < Valued.v (σ a)
        rw [vΩ_equiv K σ]
        exact ha), map_zero]

end ThetaEquivariant

section CompletedUnramified

variable (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]

/-- The completed maximal unramified extension (concrete, inside `C_p`). -/
noncomputable abbrev KunCp : IntermediateField ↥K ℂ_[p] :=
  LeanNTBench.PAdicHodge.padicCompletedMaxUnramified p K

/-- The image of `K^un` in `C_p`. -/
noncomputable abbrev KunImageCp : IntermediateField ↥K ℂ_[p] :=
  LeanNTBench.PAdicHodge.padicMaxUnramifiedImage p K

/-- Elements of the image are coercions of elements of `K^un`. -/
theorem mem_KunImageCp {z : ℂ_[p]} :
    z ∈ KunImageCp p K ↔ ∃ y : Ω p, y ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K ∧
      (y : ℂ_[p]) = z := by
  show z ∈ (LeanNTBench.PAdicHodge.padicMaxUnramified p K).map
      (IsScalarTower.toAlgHom ↥K (Ω p) ℂ_[p]) ↔ _
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- The image sits inside the closure. -/
theorem kunImage_le : KunImageCp p K ≤ KunCp p K := by
  intro z hz
  exact (LeanNTBench.PAdicHodge.padicMaxUnramifiedImage p K).toSubfield.le_topologicalClosure hz

/-- Membership in the closure is topological closure of the image. -/
theorem mem_KunCp {z : ℂ_[p]} :
    z ∈ KunCp p K ↔ z ∈ closure (↑(KunImageCp p K) : Set ℂ_[p]) := Iff.rfl

/-- The valuation integers of the completed maximal unramified extension. -/
noncomputable def OKunCp : ValuationSubring ↥(KunCp p K) :=
  ((PadicComplex.valued p).v.valuationSubring).comap (algebraMap ↥(KunCp p K) ℂ_[p])

theorem mem_OKunCp {x : ↥(KunCp p K)} :
    x ∈ OKunCp p K ↔ Valued.v ((x : ↥(KunCp p K)) : ℂ_[p]) ≤ 1 := Iff.rfl

/-- The residue map on the integers of `Khat_un`. -/
noncomputable def θL : ↥(OKunCp p K) →+* kΩ p :=
  (θ p).comp (RingHom.codRestrict
    ((KunCp p K).toSubring.subtype.comp (OKunCp p K).subtype) (OCp p) (fun x => x.2))

theorem θL_apply (x : ↥(OKunCp p K)) :
    θL p K x = θCp p (((x : ↥(KunCp p K)) : ℂ_[p])) := by
  show θ p ⟨(((x : ↥(KunCp p K)) : ℂ_[p])), _⟩ = θCp p _
  rfl

/-- **B3, surjectivity on `O_L`**: the residue map of the completed maximal
unramified extension hits every residue class. -/
theorem θL_surjective : Function.Surjective (θL p K) := by
  intro z
  obtain ⟨y, hy, hvy, hres⟩ := exists_maxUnramified_residue K z
  -- the image of `y` in `C_p` lies in `L₀`
  have hym : ((y : ℂ_[p])) ∈ KunCp p K :=
    kunImage_le p K (by
      rw [mem_KunImageCp]
      exact ⟨y, hy, rfl⟩)
  refine ⟨⟨⟨(y : ℂ_[p]), hym⟩, by
    show Valued.v ((⟨(y : ℂ_[p]), hym⟩ : ↥(KunCp p K)) : ℂ_[p]) ≤ 1
    show Valued.v ((y : ℂ_[p])) ≤ 1
    rw [vCp_coe]
    exact hvy⟩, ?_⟩
  rw [θL_apply, θCp_coe, resΩtotal_apply p hvy]
  exact hres

/-- **B3, kernel**: the kernel of `θL` is the set of elements of value `< 1`. -/
theorem θL_eq_zero_iff (x : ↥(OKunCp p K)) :
    θL p K x = 0 ↔ Valued.v (((x : ↥(KunCp p K)) : ℂ_[p])) < 1 := by
  rw [θL_apply]
  exact θ_eq_zero_iff p ⟨(x : ↥(KunCp p K)) , x.2⟩

/-- The uniformizer of `K`, viewed in `C_p`. -/
noncomputable def uniformizerCp : ℂ_[p] :=
  algebraMap ↥K ℂ_[p] (uniformizer p K)

theorem uniformizerCp_ne_zero : uniformizerCp p K ≠ 0 := by
  show algebraMap ↥K ℂ_[p] (uniformizer p K) ≠ 0
  exact (FaithfulSMul.algebraMap_injective ↥K ℂ_[p]).ne (uniformizer_ne_zero p K)

theorem uniformizerCp_mem : uniformizerCp p K ∈ KunCp p K := by
  exact (KunCp p K).algebraMap_mem _

theorem vCp_uniformizer : Valued.v (uniformizerCp p K) =
    Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) := by
  show Valued.v (algebraMap ↥K ℂ_[p] (uniformizer p K)) = _
  have h : algebraMap ↥K ℂ_[p] (uniformizer p K) =
      ((algebraMap ↥K (Ω p) (uniformizer p K) : Ω p) : ℂ_[p]) := by
    rw [IsScalarTower.algebraMap_apply ↥K (Ω p) ℂ_[p]]
    rfl
  rw [h, vCp_coe]

/-- Value comparison on `C_p` is norm comparison. -/
theorem vCp_lt_iff (z w : ℂ_[p]) : Valued.v z < Valued.v w ↔ ‖z‖ < ‖w‖ := by
  rw [normCp_eq, normCp_eq]
  exact Iff.symm (Valued.toNormedField.norm_lt_iff)

/-- Values on the completed maximal unramified extension are values of `K^un`:
a nonzero element of the closure has the same value as an approximant. -/
theorem exists_image_value_eq {z : ℂ_[p]} (hz : z ∈ KunCp p K) (hz0 : z ≠ 0) :
    ∃ y : Ω p, y ∈ LeanNTBench.PAdicHodge.padicMaxUnramified p K ∧
      Valued.v y = Valued.v z := by
  have hzcl := (mem_KunCp p K).mp hz
  have hε : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨w, hw, hdist⟩ := (Metric.mem_closure_iff.mp hzcl) ‖z‖ hε
  have hwimg := hw
  rw [SetLike.mem_coe, mem_KunImageCp] at hwimg
  obtain ⟨y, hy, rfl⟩ := hwimg
  refine ⟨y, hy, ?_⟩
  -- `v y = v z` since `v (↑y - z) < v z`
  have hlt : Valued.v (((y : ℂ_[p])) - z) < Valued.v z := by
    rw [vCp_lt_iff, ← dist_eq_norm, dist_comm]
    exact hdist
  have h2 := Valuation.map_add_eq_of_lt_left (v := Valued.v) (x := z)
    (y := ((y : ℂ_[p])) - z) hlt
  rw [add_sub_cancel] at h2
  rw [← vCp_coe p y]
  exact h2

/-- **B1g consequence**: the value group of `Khat_un` equals that of `K`:
any sub-unit value in the closure is at most the uniformizer value. -/
theorem vCp_le_uniformizer_of_mem {z : ℂ_[p]} (hz : z ∈ KunCp p K)
    (hzv : Valued.v z < 1) :
    Valued.v z ≤ Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [Valuation.map_zero]
    exact zero_le _
  obtain ⟨y, hy, hyv⟩ := exists_image_value_eq p K hz hz0
  rw [← hyv]
  exact maxUnramified_value_le_uniformizer p K hy (hyv ▸ hzv)

/-- The uniformizer of `K` as an integer of the completed maximal unramified
extension. -/
noncomputable def uniformizerL : ↥(OKunCp p K) :=
  ⟨algebraMap ↥K (KunCp p K) (uniformizer p K), by
    show Valued.v (algebraMap ↥(KunCp p K) ℂ_[p]
      (algebraMap ↥K (KunCp p K) (uniformizer p K))) ≤ 1
    rw [← IsScalarTower.algebraMap_apply ↥K (KunCp p K) ℂ_[p]]
    rw [show algebraMap ↥K ℂ_[p] (uniformizer p K) = uniformizerCp p K from rfl,
      vCp_uniformizer]
    exact (uniformizer_valuation_lt_one p K).le⟩

theorem uniformizerL_ne_zero : uniformizerL p K ≠ 0 := by
  intro h0
  apply uniformizer_ne_zero p K
  apply (algebraMap ↥K ↥(KunCp p K)).injective
  show (uniformizerL p K : ↥(KunCp p K)) = 0
  rw [h0]
  rfl

theorem uniformizerL_coe_ne_zero : (uniformizerL p K : ↥(KunCp p K)) ≠ 0 :=
  fun h0 => uniformizerL_ne_zero p K (Subtype.ext h0)

/-- **B3, divisibility (kernel = `π·O_L`)**: an element of `O_L` with vanishing
residue is divisible by the uniformizer of `K`. -/
theorem θL_eq_zero_imp_dvd (x : ↥(OKunCp p K)) (hx : θL p K x = 0) :
    ∃ y : ↥(OKunCp p K), x = uniformizerL p K * y := by
  classical
  have hxv : Valued.v ((x : ↥(KunCp p K)) : ℂ_[p]) < 1 := (θL_eq_zero_iff p K x).mp hx
  -- the candidate quotient
  set q : ↥(KunCp p K) := x.1 / (uniformizerL p K : ↥(KunCp p K)) with hq
  have hqx : (uniformizerL p K : ↥(KunCp p K)) * q = x.1 := by
    rw [hq, div_eq_mul_inv, ← mul_assoc, mul_comm (uniformizerL p K : ↥(KunCp p K)) x.1,
      mul_assoc, mul_inv_cancel₀ (uniformizerL_coe_ne_zero p K), mul_one]
  -- it is integral
  have hvq : Valued.v ((q : ↥(KunCp p K)) : ℂ_[p]) ≤ 1 := by
    have h1 : ((q : ↥(KunCp p K)) : ℂ_[p]) =
        ((x : ↥(KunCp p K)) : ℂ_[p]) / (uniformizerCp p K) := by
      show ((x.1 / (uniformizerL p K : ↥(KunCp p K)) : ↥(KunCp p K)) : ℂ_[p]) = _
      rw [show ((x.1 / (uniformizerL p K : ↥(KunCp p K)) : ↥(KunCp p K)) : ℂ_[p]) =
          ((x : ↥(KunCp p K)) : ℂ_[p]) / (((uniformizerL p K : ↥(KunCp p K)) : ℂ_[p]))
        from rfl]
      rw [show (((uniformizerL p K : ↥(KunCp p K)) : ℂ_[p])) = uniformizerCp p K from by
        show (algebraMap ↥(KunCp p K) ℂ_[p])
            (algebraMap ↥K (KunCp p K) (uniformizer p K)) = _
        rw [← IsScalarTower.algebraMap_apply ↥K (KunCp p K) ℂ_[p]]
        rfl]
    rw [h1, map_div₀, vCp_uniformizer]
    have hπpos : 0 < Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) :=
      uniformizer_valuation_pos p K
    rw [div_le_one hπpos]
    exact vCp_le_uniformizer_of_mem p K x.1.2 hxv
  exact ⟨⟨q, hvq⟩, Subtype.ext hqx.symm⟩

end CompletedUnramified

section AxiomCheck

#print axioms NT0118Valuation.uniformContinuous_resΩtotal
#print axioms NT0118Valuation.denseRange_OΩToOCp
#print axioms NT0118Valuation.θ
#print axioms NT0118Valuation.θ_surjective
#print axioms NT0118Valuation.θ_eq_zero_iff
#print axioms NT0118Valuation.θCp_galois
#print axioms NT0118Valuation.θL_surjective
#print axioms NT0118Valuation.θL_eq_zero_iff
#print axioms NT0118Valuation.vCp_le_uniformizer_of_mem
#print axioms NT0118Valuation.θL_eq_zero_imp_dvd

end AxiomCheck

end NT0118Valuation

/-! #### Inlined from the NT-0118 development file `NT0118Lattice.lean` -/


/-!
NT-0118 scratch, Stage L1/L2: the lattice descent argument.

* Stage 1: `vK_eq_zpow_uniformizer` (value group of `K` cyclic),
  transfer to `L` (`vL_eq_zpow_uniformizer`), `OL` the integers of `L`,
  `θLAbs` the residue map (surjective, kernel `π·O_L`), `OL` a PID.
* Stage 2: the twisted `Γ = G_K/I_K` action on `DKun q` and the lattice.
* Stage 3: mod-π descent + successive approximation + assembly.
-/

namespace NT0118Valuation

open scoped NNReal IntermediateField
open Polynomial Filter Set UniformSpace

variable (p : ℕ) [Fact p.Prime]

section CyclicValueGroup

variable {p} (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]

/-- Auxiliary: sub-unit values of `K` are exactly the powers of the uniformizer
value. -/
theorem vK_eq_pow_uniformizer_of_le_one {a : ↥K} (ha : a ≠ 0)
    (ha1 : Valued.v (algebraMap ↥K (Ω p) a) ≤ 1) :
    ∃ j : ℕ, Valued.v (algebraMap ↥K (Ω p) a) =
      Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) ^ j := by
  classical
  set t := Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) with ht
  have ht0 : 0 < t := uniformizer_valuation_pos p K
  have ht1 : t < 1 := uniformizer_valuation_lt_one p K
  set va := Valued.v (algebraMap ↥K (Ω p) a) with hva
  have hva0 : 0 < va := by
    rcases eq_or_lt_of_le (zero_le va) with h | h
    · exfalso
      rw [hva, eq_comm, Valuation.zero_iff] at h
      exact ha ((FaithfulSMul.algebraMap_injective ↥K (Ω p)) h)
    · exact h
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one hva0 ht1
  have hP0 : va ≤ t ^ 0 := by
    rw [pow_zero]
    exact ha1
  set j₀ := Nat.findGreatest (fun j => va ≤ t ^ j) B with hj₀
  have hspec : va ≤ t ^ j₀ := by
    have h := Nat.findGreatest_spec (P := fun j => va ≤ t ^ j) (zero_le B) hP0
    rw [← hj₀] at h
    exact h
  have hj₀B : j₀ < B := by
    rcases eq_or_lt_of_le (Nat.findGreatest_le (P := fun j => va ≤ t ^ j) B) with h | h
    · exfalso
      rw [hj₀] at hspec
      rw [h] at hspec
      exact absurd hspec (not_le_of_gt hB)
    · exact h
  have hnext : t ^ (j₀ + 1) < va := by
    exact not_le.mp (Nat.findGreatest_is_greatest (P := fun j => va ≤ t ^ j) (Nat.lt_succ_self j₀)
      (Nat.succ_le_of_lt hj₀B))
  -- the quotient `b = a / π^{j₀}` has value in `(t, 1]`, hence `= 1`
  set πK : ↥K := uniformizer p K with hπK
  have hπK0 : πK ≠ 0 := uniformizer_ne_zero p K
  have hvπj : Valued.v (algebraMap ↥K (Ω p) πK ^ j₀) = t ^ j₀ := by
    rw [map_pow, ← ht]
  have hvπj0 : Valued.v (algebraMap ↥K (Ω p) (πK ^ j₀)) ≠ 0 := by
    rw [map_pow, hvπj]
    exact pow_ne_zero _ ht0.ne'
  set b : ↥K := a / πK ^ j₀ with hb
  have hvb : Valued.v (algebraMap ↥K (Ω p) b) = va / t ^ j₀ := by
    rw [hb, map_div₀, map_div₀, map_pow, map_pow, ← ht, ← hva]
  have hvb_gt : t < va / t ^ j₀ := by
    rw [lt_div_iff₀ (pow_pos ht0 j₀), mul_comm, ← pow_succ]
    exact hnext
  have hvb_le : va / t ^ j₀ ≤ 1 := by
    rw [div_le_iff₀ (pow_pos ht0 j₀), one_mul]
    exact hspec
  -- by the maximality of `t`, `vb = 1`
  have hvb1 : va / t ^ j₀ = 1 := by
    rcases eq_or_lt_of_le hvb_le with h | h
    · exact h
    · exfalso
      have hb0 : b ≠ 0 := by
        intro h0
        rw [hb, div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact ha h0
        · exact hπK0 (eq_zero_of_pow_eq_zero h0)
      have h2 := valuation_le_uniformizer p K hb0 (by rwa [hvb])
      rw [hvb] at h2
      have h6 : va ≤ t ^ (j₀ + 1) := by
        calc va = va / t ^ j₀ * t ^ j₀ := (div_mul_cancel₀ va (pow_ne_zero _ ht0.ne')).symm
          _ ≤ t * t ^ j₀ := mul_le_mul_of_nonneg_right h2 (zero_le _)
          _ = t ^ (j₀ + 1) := by rw [mul_comm, ← pow_succ]
      exact absurd h6 (not_le_of_gt hnext)
  refine ⟨j₀, ?_⟩
  have h3 : va = va / t ^ j₀ * t ^ j₀ := (div_mul_cancel₀ va (pow_ne_zero _ ht0.ne')).symm
  rw [h3, hvb1, one_mul]

/-- **The value group of `K` is cyclic** (generated by the uniformizer value). -/
theorem vK_eq_zpow_uniformizer {a : ↥K} (ha : a ≠ 0) :
    ∃ k : ℤ, Valued.v (algebraMap ↥K (Ω p) a) =
      Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) ^ k := by
  classical
  rcases le_or_gt (Valued.v (algebraMap ↥K (Ω p) a)) 1 with h | h
  · obtain ⟨j, hj⟩ := vK_eq_pow_uniformizer_of_le_one K ha h
    exact ⟨(j : ℤ), by rw [hj, zpow_natCast]⟩
  · obtain ⟨j, hj⟩ := vK_eq_pow_uniformizer_of_le_one K (inv_ne_zero ha) (by
      simp only [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le)
    refine ⟨-(j : ℤ), ?_⟩
    have e1 : Valued.v (algebraMap ↥K (Ω p) a⁻¹) =
        (Valued.v (algebraMap ↥K (Ω p) a))⁻¹ := map_inv₀ _ _
    rw [zpow_neg, zpow_natCast, ← hj, e1, inv_inv]

end CyclicValueGroup

section AbstractCompletedUnramified

/-- The valuation integers of the abstract completed maximal unramified extension. -/
noncomputable def OL (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]] :
    ValuationSubring L :=
  ((PadicComplex.valued p).v.valuationSubring).comap (algebraMap L ℂ_[p])

theorem mem_OL (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    {x : L} : x ∈ OL p K L ↔ Valued.v (algebraMap L ℂ_[p] x) ≤ 1 := Iff.rfl

/-- The image of `L` in `C_p` is exactly the concrete closure. -/
theorem algebraMap_mem_KunCp (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L) (x : L) :
    algebraMap L ℂ_[p] x ∈ KunCp p K := by
  have h2 : algebraMap L ℂ_[p] x ∈ Set.range (algebraMap L ℂ_[p]) := Set.mem_range_self x
  rw [hL] at h2
  exact h2

/-- **Value group of `Khat_un` = value group of `K`** (abstract form). -/
theorem vL_eq_zpow_uniformizer (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) {x : L} (hx : x ≠ 0) :
    ∃ k : ℤ, Valued.v (algebraMap L ℂ_[p] x) =
      Valued.v (algebraMap ↥K ℂ_[p] (uniformizer p K)) ^ k := by
  have hx0 : algebraMap L ℂ_[p] x ≠ 0 := fun h => hx (hinj (by
    rw [h, map_zero]))
  obtain ⟨y, hy, hyv⟩ := exists_image_value_eq p K (algebraMap_mem_KunCp p K L hL x) hx0
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hyv
    exact hx0 ((Valuation.zero_iff Valued.v).mp hyv.symm)
  obtain ⟨a, ha0, hav⟩ := exists_value_eq_of_mem_maxUnramified K hy0 hy
  obtain ⟨k, hk⟩ := vK_eq_zpow_uniformizer K ha0
  refine ⟨k, ?_⟩
  rw [← hyv, hav, hk]
  congr 1
  exact (vCp_uniformizer p K).symm

/-- The uniformizer of `K`, as an integer of `L`. -/
noncomputable def uniformizerAbs (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]] :
    ↥(OL p K L) :=
  ⟨algebraMap ↥K L (uniformizer p K), by
    show Valued.v (algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K))) ≤ 1
    rw [← IsScalarTower.algebraMap_apply ↥K L ℂ_[p]]
    show Valued.v (uniformizerCp p K) ≤ 1
    rw [vCp_uniformizer]
    exact (uniformizer_valuation_lt_one p K).le⟩

theorem uniformizerAbs_ne_zero (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]] :
    (uniformizerAbs p K L : L) ≠ 0 := by
  show algebraMap ↥K L (uniformizer p K) ≠ 0
  have h := (FaithfulSMul.algebraMap_injective ↥K L).ne (uniformizer_ne_zero p K)
  rw [map_zero] at h
  exact h

/-- The residue map on the integers of `L`. -/
noncomputable def θLAbs (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]] :
    ↥(OL p K L) →+* kΩ p :=
  (θ p).comp (RingHom.codRestrict ((algebraMap L ℂ_[p]).comp (OL p K L).subtype)
    (OCp p) (fun x => x.2))

theorem θLAbs_apply (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (x : ↥(OL p K L)) :
    θLAbs p K L x = θCp p (algebraMap L ℂ_[p] (x : L)) := rfl

/-- `θLAbs` vanishes exactly on the sub-unit elements. -/
theorem θLAbs_eq_zero_iff (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (x : ↥(OL p K L)) :
    θLAbs p K L x = 0 ↔ Valued.v (algebraMap L ℂ_[p] (x : L)) < 1 := by
  rw [θLAbs_apply]
  exact θ_eq_zero_iff p ⟨algebraMap L ℂ_[p] (x : L), x.2⟩

/-- `θLAbs` is surjective. -/
theorem θLAbs_surjective (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L) :
    Function.Surjective (θLAbs p K L) := by
  intro z
  obtain ⟨a, ha⟩ := θL_surjective p K z
  -- transfer `a` back to `L` along the range equality
  have hmem : ((a : ↥(KunCp p K)) : ℂ_[p]) ∈ Set.range (algebraMap L ℂ_[p]) := by
    rw [hL]
    exact a.1.2
  obtain ⟨x, hx⟩ := hmem
  refine ⟨⟨x, by
    show Valued.v (algebraMap L ℂ_[p] x) ≤ 1
    rw [hx]
    exact a.2⟩, ?_⟩
  rw [θLAbs_apply, hx]
  rw [θL_apply] at ha
  exact ha

/-- **Kernel of the residue map is principal**: `ker θLAbs = π · O_L`
(elementwise form). -/
theorem θLAbs_eq_zero_imp_dvd (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L) (x : ↥(OL p K L))
    (hx : θLAbs p K L x = 0) :
    ∃ y : ↥(OL p K L), x = uniformizerAbs p K L * y := by
  have hxv : Valued.v (algebraMap L ℂ_[p] (x : L)) < 1 :=
    (θLAbs_eq_zero_iff p K L x).mp hx
  have hxle : Valued.v (algebraMap L ℂ_[p] (x : L)) ≤
      Valued.v (algebraMap ↥K (Ω p) (uniformizer p K)) :=
    vCp_le_uniformizer_of_mem p K (algebraMap_mem_KunCp p K L hL x) hxv
  -- the quotient in `L`
  set q : L := (x : L) * (algebraMap ↥K L (uniformizer p K))⁻¹ with hq
  have hvq : Valued.v (algebraMap L ℂ_[p] q) ≤ 1 := by
    have e1 : algebraMap L ℂ_[p] q =
        algebraMap L ℂ_[p] (x : L) * (uniformizerCp p K)⁻¹ := by
      rw [hq, map_mul, map_inv₀,
        show algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K)) =
          algebraMap ↥K ℂ_[p] (uniformizer p K) from
          (IsScalarTower.algebraMap_apply ↥K L ℂ_[p] _).symm]
      rfl
    rw [e1, map_mul, map_inv₀, vCp_uniformizer]
    rw [mul_inv_le_iff₀ (uniformizer_valuation_pos p K), one_mul]
    exact hxle
  refine ⟨⟨q, hvq⟩, ?_⟩
  apply Subtype.ext
  have hπ0 : algebraMap ↥K L (uniformizer p K) ≠ 0 := uniformizerAbs_ne_zero p K L
  show (x : L) = algebraMap ↥K L (uniformizer p K) * q
  rw [hq, ← mul_assoc, mul_comm (algebraMap ↥K L (uniformizer p K)) (x : L),
    mul_assoc, mul_inv_cancel₀ hπ0, mul_one]

end AbstractCompletedUnramified

section QuotientGroupActions

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]

/-- The quotient group `Γ = G_K / I_K`. -/
noncomputable abbrev ΓK : Type := (Ω p ≃ₐ[↥K] Ω p) ⧸ LeanNTBench.PAdicHodge.padicInertia p K

/-- The residue action equivalence `Γ ≃* Gal(kΩ / k)`. -/
noncomputable def ΓEquivGal : ΓK p K ≃* (kΩ p ≃ₐ[kOf p K] kΩ p) :=
  residueActionEquiv K

/-- The residue action homeomorphism `Γ ≃ₜ Gal(kΩ / k)`. -/
noncomputable def ΓHomeoGal : ΓK p K ≃ₜ (kΩ p ≃ₐ[kOf p K] kΩ p) :=
  residueActionHomeo K

/-- The action of `Γ` on `kΩ` through the residue equivalence. -/
noncomputable instance mulSemiringActionΓkΩ : MulSemiringAction (ΓK p K) (kΩ p) where
  smul γ z := ΓEquivGal p K γ z
  one_smul z := by
    show ΓEquivGal p K 1 z = z
    rw [map_one]
    rfl
  mul_smul γ₁ γ₂ z := by
    show ΓEquivGal p K (γ₁ * γ₂) z = ΓEquivGal p K γ₁ (ΓEquivGal p K γ₂ z)
    rw [map_mul]
    rfl
  smul_add γ z w := by
    show ΓEquivGal p K γ (z + w) = ΓEquivGal p K γ z + ΓEquivGal p K γ w
    rw [map_add]
  smul_zero γ := by
    show ΓEquivGal p K γ 0 = 0
    rw [map_zero]
  smul_one γ := by
    show ΓEquivGal p K γ 1 = 1
    rw [map_one]
  smul_mul γ z w := by
    show ΓEquivGal p K γ (z * w) = ΓEquivGal p K γ z * ΓEquivGal p K γ w
    rw [map_mul]

theorem ΓEquivGal_apply_mk (g : Ω p ≃ₐ[↥K] Ω p) :
    ΓEquivGal p K (QuotientGroup.mk g) = residueAction K g := rfl

theorem smul_kΩ_mk (g : Ω p ≃ₐ[↥K] Ω p) (z : kΩ p) :
    (QuotientGroup.mk g : ΓK p K) • z = residueAction K g z := rfl

/-- `Γ` is compact. -/
noncomputable instance : CompactSpace (ΓK p K) := by
  infer_instance

end QuotientGroupActions

section QuotientActL

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]

/-- The `G_K`-action on the abstract completed maximal unramified extension. -/
@[reducible] noncomputable def actL (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    MulSemiringAction (Ω p ≃ₐ[↥K] Ω p) L :=
  NT0118Development.transportedScalarAction_instance p K hinj
    (NT0118Development.completedUnramified_supplied_stable p K L hL)

/-- The `G_K`-action on `L` is computed through `C_p`. -/
theorem actL_algebraMap (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (g : Ω p ≃ₐ[↥K] Ω p) (a : L) :
    letI := actL p K L hL hinj
    algebraMap L ℂ_[p] (g • a) = g • algebraMap L ℂ_[p] a :=
  NT0118Development.transportedScalarAction_spec p K hinj _ g a

/-- Inertia acts trivially on `L`. -/
theorem actL_inertia (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (g : Ω p ≃ₐ[↥K] Ω p)
    (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K) (a : L) :
    letI := actL p K L hL hinj
    g • a = a :=
  NT0118Development.transportedScalarAction_inertia p K L hL hinj g hg a

/-- The quotient action on `L` as a `RingAut`-valued hom out of `Γ = G_K / I_K`. -/
noncomputable def quotientActLAut
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) : ΓK p K →* RingAut L := by
  letI := actL p K L hL hinj
  exact QuotientGroup.lift (LeanNTBench.PAdicHodge.padicInertia p K)
    (MulSemiringAction.toRingAut _ _) (fun g hg => by
      rw [MonoidHom.mem_ker]
      ext a
      show (MulSemiringAction.toRingAut _ _) g a = a
      rw [MulSemiringAction.toRingAut_apply]
      exact actL_inertia p K L hL hinj g hg a)

/-- The quotient `RingAut`-action on a coset is the `G_K`-action. -/
theorem quotientActLAut_mk
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (g : Ω p ≃ₐ[↥K] Ω p) (a : L) :
    quotientActLAut p K L hL hinj (QuotientGroup.mk g) a =
      NT0118Development.transportedScalarAction p K hinj
        (NT0118Development.completedUnramified_supplied_stable p K L hL) g a := by
  unfold quotientActLAut
  rw [QuotientGroup.lift_mk']
  rfl

/-- The quotient action is `ℂ_[p]`-compatible on lifts. -/
theorem quotientActLAut_algebraMap_mk
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (g : Ω p ≃ₐ[↥K] Ω p) (a : L) :
    algebraMap L ℂ_[p] (quotientActLAut p K L hL hinj (QuotientGroup.mk g) a) =
      g • algebraMap L ℂ_[p] a := by
  rw [quotientActLAut_mk]
  exact NT0118Development.transportedScalarAction_spec p K hinj _ g a

/-- `G_K` acts by norm-isometries on `C_p`. -/
theorem normCp_galois_smul (σ : Ω p ≃ₐ[↥K] Ω p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ := by
  have hc1 : Continuous (fun x : ℂ_[p] => ‖σ • x‖) :=
    continuous_norm.comp (continuous_const_smul σ)
  refine UniformSpace.Completion.ext' (Y := ℝ) hc1 continuous_norm ?_ x
  intro a
  show ‖σ • (a : ℂ_[p])‖ = ‖(a : ℂ_[p])‖
  rw [BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.PadicField.smul_coe]
  rw [PadicComplex.norm_extends, PadicComplex.norm_extends]
  have h2 : ‖σ • a‖ = ‖a‖ := by
    have hd := (BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.PadicField.isometry_smul
      (p := p) (K := K) σ).dist_eq a 0
    rw [smul_zero, dist_zero_right, dist_zero_right] at hd
    exact hd
  exact h2

/-- The quotient action preserves the integers. -/
theorem quotientActLAut_mem_OL
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (γ : ΓK p K) {a : L} (ha : a ∈ OL p K L) :
    quotientActLAut p K L hL hinj γ a ∈ OL p K L := by
  induction γ using QuotientGroup.induction_on with | _ g =>
  rw [quotientActLAut_mk]
  show Valued.v (algebraMap L ℂ_[p]
    (NT0118Development.transportedScalarAction p K hinj _ g a)) ≤ 1
  rw [NT0118Development.transportedScalarAction_spec p K hinj _ g a]
  rw [vCp_le_one_iff]
  rw [normCp_galois_smul]
  exact (vCp_le_one_iff p _).mp ha

end QuotientActL

section TwistDescent

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [Module.Finite ℂ_[p] W]
  [Module L W] [IsScalarTower L ℂ_[p] W]
variable (ρW : (Ω p ≃ₐ[↥K] Ω p) → (W →+ W))
  (hρW_cont : Continuous (fun gw : (Ω p ≃ₐ[↥K] Ω p) × W => ρW gw.1 gw.2))
  (hρW_one : ρW 1 = AddMonoidHom.id W)
  (hρW_semilin : ∀ (g : Ω p ≃ₐ[↥K] Ω p) (c : ℂ_[p]) (w : W),
    ρW g (c • w) = (g • c) • ρW g w)
  (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
variable (χ : (Ω p ≃ₐ[↥K] Ω p) →* ℤ_[p]ˣ)
variable (q : ℤ)
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
variable (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun)
variable (heigen : ∀ (d : DKun) (g : Ω p ≃ₐ[↥K] Ω p),
    g ∈ LeanNTBench.PAdicHodge.padicInertia p K →
    ρW g (embKun d) =
      (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embKun d)
variable (hfull : ∀ w : W, (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
    ρW g w = (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
    w ∈ Set.range embKun)

/-- The twisted `G_K`-action on `DKun`. -/
noncomputable def twistAct
    (ρW : (Ω p ≃ₐ[↥K] Ω p) → (W →+ W))
    (hρW_semilin : ∀ (g : Ω p ≃ₐ[↥K] Ω p) (c : ℂ_[p]) (w : W),
      ρW g (c • w) = (g • c) • ρW g w)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (χ : (Ω p ≃ₐ[↥K] Ω p) →* ℤ_[p]ˣ) (q : ℤ)
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
    (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun)
    (heigen : ∀ (d : DKun) (g : Ω p ≃ₐ[↥K] Ω p),
      g ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρW g (embKun d) =
        (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embKun d)
    (hfull : ∀ w : W, (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      ρW g w = (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
      w ∈ Set.range embKun) :
    (Ω p ≃ₐ[↥K] Ω p) → DKun →+ DKun :=
  NT0118Development.inertia_eigenspace_twistAction p K ρW χ q hρW_semilin hρW_mul
    embKun.toAddMonoidHom hembKun_inj heigen hfull

/-- The twisted action is computed in `W` through the cyclotomic twist. -/
theorem twistAct_emb (g : Ω p ≃ₐ[↥K] Ω p) (d : DKun) :
    embKun (twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
        heigen hfull g d) =
      NT0118Development.cyclotomicTwist p K ρW χ q g (embKun d) :=
  NT0118Development.inertia_eigenspace_twistAction_emb p K ρW χ q hρW_semilin hρW_mul
    embKun.toAddMonoidHom hembKun_inj heigen hfull g d

/-- The twisted action is trivial at `1`. -/
theorem twistAct_one (hρW_one : ρW 1 = AddMonoidHom.id W) :
    twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull 1 =
      AddMonoidHom.id DKun :=
  NT0118Development.lift_additive_action_one (NT0118Development.cyclotomicTwist p K ρW χ q)
    (NT0118Development.cyclotomicTwist_one p K ρW χ q hρW_one)
    embKun.toAddMonoidHom hembKun_inj _

/-- The twisted action is multiplicative. -/
theorem twistAct_mul (g h : Ω p ≃ₐ[↥K] Ω p) :
    twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        (g * h) =
      (twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull g).comp
        (twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull h) :=
  NT0118Development.lift_additive_action_mul (NT0118Development.cyclotomicTwist p K ρW χ q)
    (fun g₁ g₂ w => NT0118Development.cyclotomicTwist_mul p K ρW χ q hρW_semilin hρW_mul
      g₁ g₂ w)
    embKun.toAddMonoidHom hembKun_inj _ _ _

/-- The twisted action is trivial on inertia. -/
theorem twistAct_inertia (g : Ω p ≃ₐ[↥K] Ω p)
    (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K) (d : DKun) :
    twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull g d =
      d :=
  NT0118Development.inertia_eigenspace_twistAction_inertia p K ρW χ q hρW_semilin hρW_mul
    embKun.toAddMonoidHom hembKun_inj heigen hfull g hg d

/-- The twisted action is trivial on inertia, as a hom equality. -/
theorem twistAct_inertia_id (g : Ω p ≃ₐ[↥K] Ω p)
    (hg : g ∈ LeanNTBench.PAdicHodge.padicInertia p K) :
    twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull g =
      AddMonoidHom.id DKun :=
  AddMonoidHom.ext fun d =>
    twistAct_inertia p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
      heigen hfull g hg d

/-- The twisted action is semilinear over the `G_K`-action on `L`. -/
theorem twistAct_semilinear
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (g : Ω p ≃ₐ[↥K] Ω p) (a : L) (d : DKun) :
    twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull g
        (a • d) =
      NT0118Development.transportedScalarAction p K hinj
          (NT0118Development.completedUnramified_supplied_stable p K L hL) g a •
        twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
          g d :=
  NT0118Development.inertia_eigenspace_twistAction_semilinear p K ρW χ q hρW_semilin hρW_mul
    (NT0118Development.transportedScalarAction p K hinj
      (NT0118Development.completedUnramified_supplied_stable p K L hL))
    (fun g' a' => NT0118Development.transportedScalarAction_spec p K hinj _ g' a')
    embKun hembKun_inj heigen hfull g a d

/-- **The twisted `Γ`-action on `DKun`** (descent to `Γ = G_K / I_K`). -/
noncomputable def twistΓ (hρW_one : ρW 1 = AddMonoidHom.id W) : ΓK p K →* AddAut DKun :=
  NT0118Development.inducedQuotientAction
    (twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull)
    (twistAct_one p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
      hρW_one)
    (twistAct_mul p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull)
    (LeanNTBench.PAdicHodge.padicInertia p K)
    (twistAct_inertia_id p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
      heigen hfull)

/-- The `Γ`-twist on a coset is the `G_K`-twist. -/
theorem twistΓ_mk (hρW_one : ρW 1 = AddMonoidHom.id W) (g : Ω p ≃ₐ[↥K] Ω p) (d : DKun) :
    twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull hρW_one
        (QuotientGroup.mk g) d =
      twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        g d :=
  NT0118Development.inducedQuotientAction_mk _ _ _ _ _ _ _

/-- The `Γ`-twist is semilinear over the quotient action on `L`. -/
theorem twistΓ_semilinear
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (γ : ΓK p K) (a : L) (d : DKun) :
    twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull hρW_one
        γ (a • d) =
      quotientActLAut p K L hL hinj γ a •
        twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
          hρW_one γ d := by
  induction γ using QuotientGroup.induction_on with | _ g =>
  rw [twistΓ_mk, quotientActLAut_mk, twistΓ_mk]
  exact twistAct_semilinear p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
    heigen hfull hL hinj g a d

end TwistDescent

section NormedStructures

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]

/-- The pullback normed field structure on the completed maximal unramified
extension. -/
@[reducible] noncomputable def normedFieldL (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    NormedField L :=
  NormedField.induced L ℂ_[p] (algebraMap L ℂ_[p]) hinj

/-- The induced norm on `L` is the `C_p`-norm of the image. -/
theorem normedFieldL_norm (hinj : Function.Injective (algebraMap L ℂ_[p])) (a : L) :
    letI := normedFieldL p L hinj
    ‖a‖ = ‖algebraMap L ℂ_[p] a‖ := rfl

/-- The `algebraMap` is an isometry for the induced structure. -/
theorem isometry_algebraMap_L (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    Isometry (algebraMap L ℂ_[p]) := by
  letI := normedFieldL p L hinj
  exact Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl

/-- `L` is complete for the induced metric. -/
theorem completeSpaceL (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    CompleteSpace L := by
  letI := normedFieldL p L hinj
  -- the range of `algebraMap` is the concrete closure, which is closed
  have hclosed : IsClosed (Set.range (algebraMap L ℂ_[p])) := by
    rw [hL]
    exact Subfield.isClosed_topologicalClosure _
  exact (completeSpace_iff_isComplete_range
    (isometry_algebraMap_L p L hinj).isUniformEmbedding.toIsUniformInducing).mpr
      hclosed.isComplete

/-- `L` has a nontrivial norm (the inverse uniformizer has norm `> 1`). -/
@[reducible] noncomputable def nontriviallyNormedFieldL
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    NontriviallyNormedField L := by
  letI := normedFieldL p L hinj
  refine ⟨(algebraMap ↥K L (uniformizer p K))⁻¹, ?_⟩
  show (1 : ℝ) < ‖algebraMap L ℂ_[p] ((algebraMap ↥K L (uniformizer p K))⁻¹)‖
  rw [map_inv₀]
  rw [show algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K)) = uniformizerCp p K from
    (IsScalarTower.algebraMap_apply ↥K L ℂ_[p] (uniformizer p K)).symm]
  rw [norm_inv, one_lt_inv_iff₀]
  refine ⟨norm_pos_iff.mpr (uniformizerCp_ne_zero p K), ?_⟩
  rw [← vCp_lt_one_iff, vCp_uniformizer]
  exact uniformizer_valuation_lt_one p K

/-- The `L`-scalar action on a `C_p`-normed module is continuous. -/
theorem continuousSMulLW (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W]
    [Module L W] [IsScalarTower L ℂ_[p] W] :
    letI := normedFieldL p L hinj
    ContinuousSMul L W := by
  letI := normedFieldL p L hinj
  refine ⟨?_⟩
  have hfactor : (fun cw : L × W => cw.1 • cw.2) =
      fun cw => algebraMap L ℂ_[p] cw.1 • cw.2 := by
    funext cw
    exact (IsScalarTower.algebraMap_smul ℂ_[p] cw.1 cw.2).symm
  rw [hfactor]
  exact ((isometry_algebraMap_L p L hinj).continuous.comp continuous_fst).smul
    continuous_snd
end NormedStructures

section DKunNormed

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]

/-- The pullback norm on `DKun` along the embedding into `W`. -/
@[reducible] noncomputable def normedAddCommGroupDKun
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W]
    [Module L W] [IsScalarTower L ℂ_[p] W]
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
    (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun) :
    NormedAddCommGroup DKun :=
  NormedAddCommGroup.induced DKun W embKun.toAddMonoidHom hembKun_inj

/-- The embedding is an isometry for the pullback norm. -/
theorem isometry_embKun
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W]
    [Module L W] [IsScalarTower L ℂ_[p] W]
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
    (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun) :
    letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
    Isometry (fun d => embKun d) := by
  letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
  exact Isometry.of_dist_eq fun x y => rfl

end DKunNormed


section TwistContinuous

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [Module.Finite ℂ_[p] W]
  [Module L W] [IsScalarTower L ℂ_[p] W]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
variable (embKun : DKun →ₗ[L] W)

/-- The twisted `G_K`-action on `DKun` is continuous in `g` at each `d`
(the cyclotomic scalar's continuity is a hypothesis, discharged at assembly). -/
theorem twistAct_continuous_at
    (ρW : (Ω p ≃ₐ[↥K] Ω p) → (W →+ W))
    (hρW_cont : Continuous (fun gw : (Ω p ≃ₐ[↥K] Ω p) × W => ρW gw.1 gw.2))
    (hρW_semilin : ∀ (g : Ω p ≃ₐ[↥K] Ω p) (c : ℂ_[p]) (w : W),
      ρW g (c • w) = (g • c) • ρW g w)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (χ : (Ω p ≃ₐ[↥K] Ω p) →* ℤ_[p]ˣ) (q : ℤ)
    (hscalar : Continuous fun g : Ω p ≃ₐ[↥K] Ω p =>
      (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ q)
    (hembKun_inj : Function.Injective embKun)
    (heigen : ∀ (d : DKun) (g : Ω p ≃ₐ[↥K] Ω p),
      g ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρW g (embKun d) =
        (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embKun d)
    (hfull : ∀ w : W, (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      ρW g w = (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
      w ∈ Set.range embKun)
    (d : DKun) :
    letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
    Continuous (fun g : Ω p ≃ₐ[↥K] Ω p =>
      twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        g d) := by
  letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
  have hisom : Isometry (fun d => embKun d) := Isometry.of_dist_eq fun x y => rfl
  rw [← hisom.comp_continuous_iff]
  have hct := NT0118Development.cyclotomicTwist_continuous_of_scalar_continuous p K
    ρW χ q hρW_cont hscalar
  have h2 : Continuous (fun g : Ω p ≃ₐ[↥K] Ω p => (g, embKun d)) :=
    continuous_id.prodMk continuous_const
  have hEq : ((fun gw : (Ω p ≃ₐ[↥K] Ω p) × W =>
        (NT0118Development.cyclotomicTwist p K ρW χ q gw.1) gw.2) ∘
      fun g : Ω p ≃ₐ[↥K] Ω p => (g, embKun d)) =
      ((fun d' => embKun d') ∘ fun g : Ω p ≃ₐ[↥K] Ω p =>
        twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
          g d) := by
    funext g
    show (NT0118Development.cyclotomicTwist p K ρW χ q g) (embKun d) =
      embKun (twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
        heigen hfull g d)
    exact (twistAct_emb p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj
      heigen hfull g d).symm
  rw [← hEq]
  exact hct.comp h2

/-- The `Γ`-twist is continuous in `γ` at each `d` (open-quotient descent). -/
theorem twistΓ_continuous_at
    (ρW : (Ω p ≃ₐ[↥K] Ω p) → (W →+ W))
    (hρW_cont : Continuous (fun gw : (Ω p ≃ₐ[↥K] Ω p) × W => ρW gw.1 gw.2))
    (hρW_semilin : ∀ (g : Ω p ≃ₐ[↥K] Ω p) (c : ℂ_[p]) (w : W),
      ρW g (c • w) = (g • c) • ρW g w)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (χ : (Ω p ≃ₐ[↥K] Ω p) →* ℤ_[p]ˣ) (q : ℤ)
    (hscalar : Continuous fun g : Ω p ≃ₐ[↥K] Ω p =>
      (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ q)
    (hembKun_inj : Function.Injective embKun)
    (heigen : ∀ (d : DKun) (g : Ω p ≃ₐ[↥K] Ω p),
      g ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρW g (embKun d) =
        (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embKun d)
    (hfull : ∀ w : W, (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      ρW g w = (NT0118Development.cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) →
      w ∈ Set.range embKun)
    (d : DKun) :
    letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
    Continuous (fun γ : ΓK p K =>
      twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        hρW_one γ d) := by
  letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
  apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
  show Continuous ((fun γ : ΓK p K =>
      twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        hρW_one γ d) ∘ QuotientGroup.mk)
  rw [show ((fun γ : ΓK p K =>
      twistΓ p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
        hρW_one γ d) ∘ QuotientGroup.mk) =
      (fun g : Ω p ≃ₐ[↥K] Ω p =>
        twistAct p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
          g d) from funext fun g =>
    twistΓ_mk p K L W ρW hρW_semilin hρW_mul χ q DKun embKun hembKun_inj heigen hfull
      hρW_one g d]
  exact twistAct_continuous_at p K L W DKun embKun ρW hρW_cont hρW_semilin hρW_mul χ q
    hscalar hembKun_inj heigen hfull d

end TwistContinuous

section LatticeCore

/-- The chosen `L`-basis of a finite `L`-module. -/
noncomputable def basisDKun (L : Type*) [Field L] (DKun : Type*) [AddCommGroup DKun]
    [Module L DKun] [Module.Finite L DKun] :
    Module.Basis (Fin (Module.finrank L DKun)) L DKun :=
  Module.finBasis L DKun

/-- The coordinate linear equivalence `DKun ≃ L^d`. -/
noncomputable def equivFunDKun (L : Type*) [Field L] (DKun : Type*) [AddCommGroup DKun]
    [Module L DKun] [Module.Finite L DKun] :
    DKun ≃ₗ[L] (Fin (Module.finrank L DKun) → L) :=
  (basisDKun L DKun).equivFun

/-- The sup-norm structure on `DKun`, transported from `L^d` along the basis. -/
@[reducible] noncomputable def supNormedDKun (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun] :
    NormedAddCommGroup DKun := by
  letI := normedFieldL p L hinj
  exact NormedAddCommGroup.induced DKun (Fin (Module.finrank L DKun) → L)
    (equivFunDKun L DKun).toAddMonoidHom (equivFunDKun L DKun).injective


/-- The scalar bound for the sup norm on `DKun` (as a Prop lemma). -/
theorem supNorm_smul_le (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (c : L) (x : DKun) :
    letI := normedFieldL p L hinj
    letI := supNormedDKun p K L hinj DKun
    ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
  letI := normedFieldL p L hinj
  letI := supNormedDKun p K L hinj DKun
  show ‖(equivFunDKun L DKun) (c • x)‖ ≤ ‖c‖ * ‖(equivFunDKun L DKun) x‖
  rw [LinearEquiv.map_smul]
  exact norm_smul_le _ _

/-- `L` with the induced norm is ultrametric. -/
theorem isUltrametricDistL (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    IsUltrametricDist L := by
  letI := normedFieldL p L hinj
  have hisom := isometry_algebraMap_L p L hinj
  refine ⟨fun x y z => ?_⟩
  rw [← hisom.dist_eq x z, ← hisom.dist_eq x y, ← hisom.dist_eq y z]
  exact IsUltrametricDist.dist_triangle_max _ _ _

/-- The sup norm on `DKun` is ultrametric. -/
theorem isUltrametricDistDKun (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun] :
    letI := supNormedDKun p K L hinj DKun
    IsUltrametricDist DKun := by
  letI := normedFieldL p L hinj
  letI := supNormedDKun p K L hinj DKun
  haveI : IsUltrametricDist L := isUltrametricDistL p L hinj
  refine ⟨fun x y z => ?_⟩
  set e := equivFunDKun L DKun
  show dist x z ≤ max (dist x y) (dist y z)
  rw [show dist x z = dist (e x) (e z) from rfl, show dist x y = dist (e x) (e y) from rfl,
    show dist y z = dist (e y) (e z) from rfl]
  exact IsUltrametricDist.dist_triangle_max _ _ _

end LatticeCore


section LatticeConstruction

/-- The Γ-orbit of a vector under the twist. -/
def twistOrbit (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (tΓ : ΓK p K →* AddAut DKun) (d : DKun) : Set DKun :=
  Set.range fun γ : ΓK p K => tΓ γ d

/-- Orbits are compact (Γ is compact, the action continuous). -/
theorem isCompact_twistOrbit (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_cont : letI := supNormedDKun p K L hinj DKun
      ∀ d : DKun, Continuous fun γ : ΓK p K => tΓ γ d)
    (d : DKun) :
    letI := supNormedDKun p K L hinj DKun
    IsCompact (twistOrbit p K L hinj DKun tΓ d) := by
  letI := supNormedDKun p K L hinj DKun
  exact isCompact_range (htΓ_cont d)

/-- The twist-stable lattice: the `O_L`-span of the orbit of the basis. -/
noncomputable def latticeΛ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (tΓ : ΓK p K →* AddAut DKun) : Submodule ↥(OL p K L) DKun :=
  Submodule.span ↥(OL p K L)
    (Set.range fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
      tΓ γi.1 (basisDKun L DKun γi.2))

/-- The lattice contains each basis vector. -/
theorem basis_mem_latticeΛ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (tΓ : ΓK p K →* AddAut DKun) (i : Fin (Module.finrank L DKun)) :
    basisDKun L DKun i ∈ latticeΛ p K L hinj DKun tΓ := by
  apply Submodule.subset_span
  exact ⟨(1, i), by
    show tΓ 1 (basisDKun L DKun i) = basisDKun L DKun i
    rw [map_one]
    rfl⟩

/-- The lattice is Γ-stable. -/
theorem latticeΛ_stable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p))
    [FiniteDimensional ℚ_[p] K]
    (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (γ : ΓK p K) {x : DKun} (hx : x ∈ latticeΛ p K L hinj DKun tΓ) :
    tΓ γ x ∈ latticeΛ p K L hinj DKun tΓ := by
  have hstab : ∀ y ∈ Set.range (fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
        tΓ γi.1 (basisDKun L DKun γi.2)),
      tΓ γ y ∈ latticeΛ p K L hinj DKun tΓ := by
    rintro y ⟨γi, rfl⟩
    apply Submodule.subset_span
    refine ⟨(γ * γi.1, γi.2), ?_⟩
    show tΓ (γ * γi.1) (basisDKun L DKun γi.2) =
      tΓ γ (tΓ γi.1 (basisDKun L DKun γi.2))
    rw [map_mul]
    rfl
  induction hx using Submodule.span_induction with
  | mem x hx => exact hstab x hx
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy hx' hy' =>
    rw [map_add]
    exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' =>
    rw [show (a • x : DKun) = ((a : ↥(OL p K L)) : L) • x from rfl]
    rw [htΓ_semi γ ((a : ↥(OL p K L)) : L) x]
    exact Submodule.smul_mem _
      (⟨quotientActLAut p K L hL hinj γ a.1,
        quotientActLAut_mem_OL p K L hL hinj γ a.2⟩ : ↥(OL p K L)) hx'


end LatticeConstruction

end NT0118Valuation


/-! #### Inlined from the NT-0118 development file `NT0118Cohom.lean` -/


/-!
NT-0118 scratch, Stage L1/L2 continued.

Strategy: all normed/topological arguments happen on the coordinate space
`Fin d → L` (a single canonical normed structure), via the conjugated twist
action `conjAct`. `DKun` stays purely algebraic, which avoids the
instance-shadowing problem between the ambient `Module L DKun` and the induced
`NormedAddCommGroup DKun` structures.

* `coordFunctional`/`twist_coord_continuous`: coordinates of the twist are
  continuous (finite-dimensionality over the complete nontrivially normed
  field `L`).
* `conjAct`: the twist conjugated to `Fin d → L`; continuity, semilinearity.
* `latticeΛP`: the `O_L`-span of the orbit of the standard basis; bounded.
-/

namespace NT0118Valuation

set_option synthInstance.maxHeartbeats 1000000

open scoped NNReal IntermediateField TensorProduct
open Polynomial Filter Set UniformSpace Topology

section SupContinuity

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [Module.Finite ℂ_[p] W]
  [Module L W] [IsScalarTower L ℂ_[p] W]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
variable (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun)

/-- Scalar multiplication on a submodule of a `C_p`-module, over `L`, is continuous. -/
theorem continuousSMulSubL (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (s : Submodule L W) :
    letI := normedFieldL p L hinj
    ContinuousSMul L ↥s := by
  letI := normedFieldL p L hinj
  letI := continuousSMulLW p L hinj W
  refine ⟨?_⟩
  have h : Continuous (fun q : L × W => q.1 • q.2) := continuous_smul
  exact (h.comp (Continuous.prodMap continuous_id continuous_subtype_val)).subtype_mk _

/-- The inverse of the range equivalence on an image element. -/
theorem ofInjective_symm_apply_coe (x : DKun) (hx : embKun x ∈ LinearMap.range embKun) :
    (LinearEquiv.ofInjective embKun hembKun_inj).symm ⟨embKun x, hx⟩ = x := by
  have h : LinearEquiv.ofInjective embKun hembKun_inj x = ⟨embKun x, hx⟩ := rfl
  rw [← h, LinearEquiv.symm_apply_apply]

/-- The `j`-th coordinate functional, pulled back to the range of `embKun`. -/
noncomputable def coordFunctional (j : Fin (Module.finrank L DKun)) :
    ↥(LinearMap.range embKun) →ₗ[L] L :=
  ((basisDKun L DKun).coord j).comp
    (LinearEquiv.ofInjective embKun hembKun_inj).symm.toLinearMap

/-- The pulled-back coordinate functional computes coordinates. -/
theorem coordFunctional_apply (j : Fin (Module.finrank L DKun)) (x : DKun)
    (hx : embKun x ∈ LinearMap.range embKun) :
    coordFunctional L W DKun embKun hembKun_inj j ⟨embKun x, hx⟩ =
      (equivFunDKun L DKun x) j := by
  show (basisDKun L DKun).coord j
      ((LinearEquiv.ofInjective embKun hembKun_inj).symm ⟨embKun x, hx⟩) = _
  rw [ofInjective_symm_apply_coe L W DKun embKun hembKun_inj x hx]
  rfl

/-- Coordinate functionals are continuous (finite-dimensionality over the complete
nontrivially normed field `L`). -/
theorem coordFunctional_continuous
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (j : Fin (Module.finrank L DKun)) :
    letI := normedFieldL p L hinj
    Continuous (coordFunctional L W DKun embKun hembKun_inj j) := by
  letI := normedFieldL p L hinj
  letI := nontriviallyNormedFieldL p K L hL hinj
  letI := completeSpaceL p K L hL hinj
  letI : Module.Finite L ↥(LinearMap.range embKun) :=
    Module.Finite.equiv (LinearEquiv.ofInjective embKun hembKun_inj)
  letI : ContinuousSMul L ↥(LinearMap.range embKun) :=
    continuousSMulSubL p L W hinj _
  exact LinearMap.continuous_of_finiteDimensional
    (coordFunctional L W DKun embKun hembKun_inj j)

/-- The image of the twist in `W` is continuous in `γ`. -/
theorem twist_emb_continuous
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_cont : letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
      ∀ d : DKun, Continuous fun γ : ΓK p K => tΓ γ d)
    (d : DKun) :
    Continuous fun γ : ΓK p K => embKun (tΓ γ d) := by
  letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
  have hisom : Isometry (fun d => embKun d) :=
    isometry_embKun p L W DKun embKun hembKun_inj
  exact (hisom.comp_continuous_iff).mpr (htΓ_cont d)

/-- Each coordinate of the twist action is continuous in `γ`. -/
theorem twist_coord_continuous
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_cont : letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
      ∀ d : DKun, Continuous fun γ : ΓK p K => tΓ γ d)
    (d : DKun) (j : Fin (Module.finrank L DKun)) :
    letI := normedFieldL p L hinj
    Continuous fun γ : ΓK p K => (equivFunDKun L DKun (tΓ γ d)) j := by
  letI := normedFieldL p L hinj
  have hF := coordFunctional_continuous p K L W DKun embKun hembKun_inj hL hinj j
  have hmem : ∀ γ : ΓK p K, embKun (tΓ γ d) ∈ LinearMap.range embKun :=
    fun γ => LinearMap.mem_range_self embKun _
  have hsub : Continuous (fun γ : ΓK p K =>
      (⟨embKun (tΓ γ d), hmem γ⟩ : ↥(LinearMap.range embKun))) :=
    (twist_emb_continuous p K L W DKun embKun hembKun_inj hinj tΓ htΓ_cont d).subtype_mk hmem
  have hcomp := hF.comp hsub
  have heq : (coordFunctional L W DKun embKun hembKun_inj j) ∘
        (fun γ : ΓK p K => (⟨embKun (tΓ γ d), hmem γ⟩ : ↥(LinearMap.range embKun))) =
      fun γ : ΓK p K => (equivFunDKun L DKun (tΓ γ d)) j :=
    funext fun γ => coordFunctional_apply L W DKun embKun hembKun_inj j (tΓ γ d) (hmem γ)
  rw [heq] at hcomp
  exact hcomp

end SupContinuity

section ConjAction

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- The twist action conjugated to the coordinate space `L^d`. -/
noncomputable def conjAct (tΓ : ΓK p K →* AddAut DKun) (γ : ΓK p K) :
    (Fin (Module.finrank L DKun) → L) ≃+ (Fin (Module.finrank L DKun) → L) :=
  ((equivFunDKun L DKun).symm.toAddEquiv.trans (tΓ γ)).trans
    (equivFunDKun L DKun).toAddEquiv

theorem conjAct_apply (tΓ : ΓK p K →* AddAut DKun) (γ : ΓK p K) (x : DKun) :
    conjAct p K L DKun tΓ γ (equivFunDKun L DKun x) = equivFunDKun L DKun (tΓ γ x) := by
  show equivFunDKun L DKun (tΓ γ ((equivFunDKun L DKun).symm (equivFunDKun L DKun x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem conjAct_one (tΓ : ΓK p K →* AddAut DKun) (v : Fin (Module.finrank L DKun) → L) :
    conjAct p K L DKun tΓ 1 v = v := by
  obtain ⟨x, rfl⟩ := (equivFunDKun L DKun).surjective v
  rw [conjAct_apply, map_one]
  show equivFunDKun L DKun ((1 : AddAut DKun) x) = _
  rfl

theorem conjAct_mul (tΓ : ΓK p K →* AddAut DKun) (γ δ : ΓK p K)
    (v : Fin (Module.finrank L DKun) → L) :
    conjAct p K L DKun tΓ (γ * δ) v = conjAct p K L DKun tΓ γ (conjAct p K L DKun tΓ δ v) := by
  obtain ⟨x, rfl⟩ := (equivFunDKun L DKun).surjective v
  rw [conjAct_apply, conjAct_apply, conjAct_apply, map_mul]
  show equivFunDKun L DKun ((tΓ γ * tΓ δ) x) = equivFunDKun L DKun (tΓ γ (tΓ δ x))
  rfl

/-- The conjugated action is semilinear over the quotient action on `L`. -/
theorem conjAct_semilinear
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (γ : ΓK p K) (c : L) (v : Fin (Module.finrank L DKun) → L) :
    conjAct p K L DKun tΓ γ (c • v) =
      (quotientActLAut p K L hL hinj γ) c • conjAct p K L DKun tΓ γ v := by
  obtain ⟨x, rfl⟩ := (equivFunDKun L DKun).surjective v
  rw [← LinearEquiv.map_smul, conjAct_apply, htΓ_semi, LinearEquiv.map_smul, conjAct_apply]

/-- The conjugated action is continuous in `γ` at each `v` (sup/`Pi` topology). -/
theorem conjAct_continuous
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [Module.Finite ℂ_[p] W]
    [Module L W] [IsScalarTower L ℂ_[p] W]
    (embKun : DKun →ₗ[L] W) (hembKun_inj : Function.Injective embKun)
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_cont : letI := normedAddCommGroupDKun p L W DKun embKun hembKun_inj
      ∀ d : DKun, Continuous fun γ : ΓK p K => tΓ γ d)
    (v : Fin (Module.finrank L DKun) → L) :
    letI := normedFieldL p L hinj
    Continuous fun γ : ΓK p K => conjAct p K L DKun tΓ γ v := by
  letI := normedFieldL p L hinj
  rw [continuous_pi_iff]
  intro j
  have h := twist_coord_continuous p K L W DKun embKun hembKun_inj hL hinj tΓ htΓ_cont
    ((equivFunDKun L DKun).symm v) j
  have heq : (fun γ : ΓK p K =>
      (equivFunDKun L DKun (tΓ γ ((equivFunDKun L DKun).symm v))) j) =
      fun γ : ΓK p K => (conjAct p K L DKun tΓ γ v) j := by
    funext γ
    have h2 : conjAct p K L DKun tΓ γ v =
        equivFunDKun L DKun (tΓ γ ((equivFunDKun L DKun).symm v)) := by
      conv_lhs => rw [← (equivFunDKun L DKun).apply_symm_apply v]
      rw [conjAct_apply]
    rw [h2]
  rw [heq] at h
  exact h

end ConjAction

section LatticePi

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- The standard basis vector of the coordinate space. -/
noncomputable def stdVec (i : Fin (Module.finrank L DKun)) : Fin (Module.finrank L DKun) → L :=
  Pi.single i 1

/-- Coordinates of the standard basis vector. -/
theorem stdVec_apply' {L : Type*} [Field L] (DKun : Type*) [AddCommGroup DKun] [Module L DKun]
    [Module.Finite L DKun] (i j : Fin (Module.finrank L DKun)) :
    stdVec L DKun i j = if j = i then 1 else 0 := by
  unfold stdVec
  rw [Pi.single_apply]

/-- The lattice in the coordinate space: `O_L`-span of the orbit of the standard basis. -/
noncomputable def latticeΛP (tΓ : ΓK p K →* AddAut DKun) :
    Submodule ↥(OL p K L) (Fin (Module.finrank L DKun) → L) :=
  Submodule.span ↥(OL p K L)
    (Set.range fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
      conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2))

/-- The standard basis lies in the lattice. -/
theorem stdVec_mem_latticeΛP (tΓ : ΓK p K →* AddAut DKun)
    (i : Fin (Module.finrank L DKun)) :
    stdVec L DKun i ∈ latticeΛP p K L DKun tΓ := by
  apply Submodule.subset_span
  refine ⟨(1, i), ?_⟩
  show conjAct p K L DKun tΓ 1 (stdVec L DKun i) = stdVec L DKun i
  exact conjAct_one p K L DKun tΓ _

/-- The lattice is stable under the conjugated action. -/
theorem latticeΛP_stable
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (γ : ΓK p K) {v : Fin (Module.finrank L DKun) → L}
    (hv : v ∈ latticeΛP p K L DKun tΓ) :
    conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ := by
  have hstab : ∀ w ∈ Set.range (fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
        conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2)),
      conjAct p K L DKun tΓ γ w ∈ latticeΛP p K L DKun tΓ := by
    rintro w ⟨γi, rfl⟩
    apply Submodule.subset_span
    refine ⟨(γ * γi.1, γi.2), ?_⟩
    show conjAct p K L DKun tΓ (γ * γi.1) (stdVec L DKun γi.2) =
      conjAct p K L DKun tΓ γ (conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2))
    rw [conjAct_mul]
  induction hv using Submodule.span_induction with
  | mem x hx => exact hstab x hx
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy hx' hy' =>
    rw [map_add]
    exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' =>
    rw [show (a • x : Fin (Module.finrank L DKun) → L) =
        ((a : ↥(OL p K L)) : L) • x from rfl]
    rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi γ]
    exact Submodule.smul_mem _
      (⟨quotientActLAut p K L hL hinj γ a.1,
        quotientActLAut_mem_OL p K L hL hinj γ a.2⟩ : ↥(OL p K L)) hx'

/-- The lattice is bounded in the sup norm. -/
theorem latticeΛP_bounded
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v) :
    letI := normedFieldL p L hinj
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Fin (Module.finrank L DKun) → L,
      v ∈ latticeΛP p K L DKun tΓ → ‖v‖ ≤ B := by
  letI := normedFieldL p L hinj
  classical
  letI := isUltrametricDistL p L hinj
  have hSeq : Set.range (fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
        conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2)) =
      ⋃ i : Fin (Module.finrank L DKun),
        Set.range (fun γ : ΓK p K => conjAct p K L DKun tΓ γ (stdVec L DKun i)) := by
    ext x
    constructor
    · rintro ⟨⟨γ, i⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, γ, rfl⟩
    · intro hx
      simp only [Set.mem_iUnion, Set.mem_range] at hx
      obtain ⟨i, γ, rfl⟩ := hx
      exact ⟨(γ, i), rfl⟩
  have hScompact : IsCompact (Set.range (fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
      conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2))) := by
    rw [hSeq]
    exact isCompact_iUnion fun i => isCompact_range (htΓ_contP _)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hScompact.isBounded
  have hball : ∀ v : Fin (Module.finrank L DKun) → L,
      v ∈ Set.range (fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
        conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2)) → ‖v‖ ≤ max C 0 := fun v hv =>
    (hC v hv).trans (le_max_left _ _)
  have hle : latticeΛP p K L DKun tΓ ≤
      ({ carrier := {v : (Fin (Module.finrank L DKun) → L) | ‖v‖ ≤ max C 0}
         zero_mem' := by
           simpa using le_max_right C 0
         add_mem' := fun {x y} (hx : ‖x‖ ≤ max C 0) (hy : ‖y‖ ≤ max C 0) =>
           (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
         smul_mem' := fun (a : ↥(OL p K L)) {x} (hx : ‖x‖ ≤ max C 0) => by
           have ha : ‖((a : ↥(OL p K L)) : L)‖ ≤ 1 := by
             rw [normedFieldL_norm]
             exact (vCp_le_one_iff p _).mp a.2
           rw [show a • x = ((a : ↥(OL p K L)) : L) • x from rfl]
           show ‖((a : ↥(OL p K L)) : L) • x‖ ≤ max C 0
           calc ‖((a : ↥(OL p K L)) : L) • x‖ ≤ ‖((a : ↥(OL p K L)) : L)‖ * ‖x‖ :=
                norm_smul_le _ _
             _ ≤ 1 * max C 0 := mul_le_mul ha hx (norm_nonneg _) zero_le_one
             _ = max C 0 := one_mul _ } :
      Submodule ↥(OL p K L) (Fin (Module.finrank L DKun) → L)) :=
    Submodule.span_le.mpr hball
  exact ⟨max C 0, le_max_right _ _, fun v hv => hle hv⟩

end LatticePi

section ValueOpenComplete

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]

/-- The `C_p` norm is the valuation, as a real number. -/
theorem vnorm_eq_coe (z : ℂ_[p]) :
    Valued.v.norm z = ((Valued.v z : ℝ≥0) : ℝ) := by
  simp only [Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  erw [Valuation.embedding_restrict (PadicComplex.valued p).v z]

/-- The real norm on `L` is the valuation of the image. -/
theorem normL_eq_val (hinj : Function.Injective (algebraMap L ℂ_[p])) (a : L) :
    letI := normedFieldL p L hinj
    ‖a‖ = ((Valued.v (algebraMap L ℂ_[p] a) : ℝ≥0) : ℝ) := by
  letI := normedFieldL p L hinj
  rw [normedFieldL_norm, normCp_eq]
  exact vnorm_eq_coe p _

/-- The norm of the uniformizer in `L`. -/
theorem normL_uniformizer (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ =
      ((Valued.v (uniformizerCp p K) : ℝ≥0) : ℝ) := by
  letI := normedFieldL p L hinj
  rw [normL_eq_val p L hinj]
  show ((Valued.v (algebraMap L ℂ_[p]
      (algebraMap ↥K L (uniformizer p K))) : ℝ≥0) : ℝ) = _
  rw [← IsScalarTower.algebraMap_apply ↥K L ℂ_[p]]
  unfold uniformizerCp
  rfl

/-- Norms of nonzero elements of `L` are integer powers of the uniformizer norm. -/
theorem normL_eq_zpow
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) {a : L} (ha : a ≠ 0) :
    letI := normedFieldL p L hinj
    ∃ k : ℤ, ‖a‖ = ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ k := by
  letI := normedFieldL p L hinj
  obtain ⟨k, hk⟩ := vL_eq_zpow_uniformizer p K L hL hinj ha
  refine ⟨k, ?_⟩
  rw [normL_eq_val p L hinj, hk, normL_uniformizer p K L hinj, ← NNReal.coe_zpow]
  rfl

/-- The uniformizer norm is in `(0, 1)`. -/
theorem normL_uniformizer_mem (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    letI := normedFieldL p L hinj
    0 < ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ∧
      ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ < 1 := by
  letI := normedFieldL p L hinj
  rw [normL_uniformizer p K L hinj]
  rw [vCp_uniformizer p K]
  constructor
  · rw [← NNReal.coe_zero, NNReal.coe_lt_coe]
    exact uniformizer_valuation_pos p K
  · rw [← NNReal.coe_one, NNReal.coe_lt_coe]
    exact uniformizer_valuation_lt_one p K

/-- Auxiliary: `q ^ m ≤ 1` for `0 ≤ q ≤ 1` and `m ≥ 0`. -/
theorem zpow_le_one_of_le_one_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m : ℤ} (hm : 0 ≤ m) : q ^ m ≤ 1 := by
  rw [show m = (m.toNat : ℤ) from (Int.toNat_of_nonneg hm).symm, zpow_natCast]
  exact pow_le_one₀ hq0 hq1

/-- Auxiliary: `1 ≤ q ^ m` for `0 < q ≤ 1` and `m ≤ 0`. -/
theorem one_le_zpow_of_le_one_of_nonpos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {m : ℤ} (hm : m ≤ 0) : 1 ≤ q ^ m := by
  have hneg : q ^ m = (q ^ (-m))⁻¹ := by
    rw [← zpow_neg, neg_neg]
  rw [hneg, one_le_inv₀ (zpow_pos hq0 _)]
  exact zpow_le_one_of_le_one_of_nonneg hq0.le hq1 (by omega)

/-- **Value gap**: the values of `‖·‖` on `L` strictly above `q' ^ n` are at least
`q' ^ (n-1)`. -/
theorem normL_le_zpow_iff
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (n : ℤ) (a : L) :
    letI := normedFieldL p L hinj
    ‖a‖ ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ n ↔
      ‖a‖ < (‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ n +
        ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ (n - 1)) / 2 := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  have hsplit : q' ^ n = q' * q' ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) from by omega]
    rw [zpow_add₀ hq0.ne', zpow_one]
  have hlt : q' ^ n < q' ^ (n - 1) := by
    rw [hsplit]
    exact mul_lt_of_lt_one_left (zpow_pos hq0 _) hq1
  have hr : (q' ^ n + q' ^ (n - 1)) / 2 < q' ^ (n - 1) := by linarith
  have hr2 : q' ^ n < (q' ^ n + q' ^ (n - 1)) / 2 := by linarith
  constructor
  · intro h
    exact lt_of_le_of_lt h hr2
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · rw [norm_zero]
      exact (zpow_pos hq0 _).le
    obtain ⟨k, hk⟩ := normL_eq_zpow p K L hL hinj ha
    rw [hk] at h ⊢
    by_contra hle
    push Not at hle
    have hkn : k < n := by
      by_contra hnk
      push Not at hnk
      have hk2 : q' ^ k ≤ q' ^ n := by
        conv_lhs => rw [show k = n + (k - n) from by omega]
        rw [zpow_add₀ hq0.ne']
        calc q' ^ n * q' ^ (k - n) ≤ q' ^ n * 1 :=
              mul_le_mul_of_nonneg_left
                (zpow_le_one_of_le_one_of_nonneg hq0.le hq1.le (by omega))
                (zpow_pos hq0 _).le
          _ = q' ^ n := mul_one _
      linarith
    have hnk : q' ^ (n - 1) ≤ q' ^ k := by
      conv_rhs => rw [show k = (n - 1) + (k - (n - 1)) from by omega]
      rw [zpow_add₀ hq0.ne']
      calc q' ^ (n - 1) = q' ^ (n - 1) * 1 := (mul_one _).symm
        _ ≤ q' ^ (n - 1) * q' ^ (k - (n - 1)) :=
          mul_le_mul_of_nonneg_left
            (one_le_zpow_of_le_one_of_nonpos hq0 hq1.le (by omega))
            (zpow_pos hq0 _).le
    linarith

/-- Membership in `O_L` is having norm at most `1`. -/
theorem mem_OL_iff_norm_le_one (hinj : Function.Injective (algebraMap L ℂ_[p])) (a : L) :
    letI := normedFieldL p L hinj
    a ∈ OL p K L ↔ ‖a‖ ≤ 1 := by
  letI := normedFieldL p L hinj
  rw [mem_OL, vCp_le_one_iff, ← normedFieldL_norm p L hinj a]

/-- A vector whose coordinates are `O_L`-multiples of `c` lies in the `O_L`-span
of `c • stdVec`. -/
theorem mem_span_smulStdVec_of_coords_mem
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    (c : L) {v : Fin (Module.finrank L DKun) → L}
    (hv : ∀ i, ∃ a : ↥(OL p K L), v i = (a : L) * c) :
    v ∈ Submodule.span ↥(OL p K L)
      (Set.range fun i => c • stdVec L DKun i) := by
  choose a ha using hv
  have hdecomp : v = ∑ i : Fin (Module.finrank L DKun), (a i) • (c • stdVec L DKun i) := by
    funext j
    have hsum : (∑ i : Fin (Module.finrank L DKun), (a i) • (c • stdVec L DKun i)) j =
        ∑ i : Fin (Module.finrank L DKun), if j = i then (a i : L) * c else 0 := by
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      show ((a i) • (c • stdVec L DKun i)) j = if j = i then (a i : L) * c else 0
      rw [Pi.smul_apply]
      rw [show (a i) • ((c • stdVec L DKun i) j) =
          ((a i : ↥(OL p K L)) : L) * ((c • stdVec L DKun i) j) from rfl]
      rw [Pi.smul_apply, smul_eq_mul, stdVec_apply']
      split_ifs with h
      · rw [mul_one]
      · rw [mul_zero, mul_zero]
    rw [hsum, Finset.sum_ite_eq Finset.univ j (fun i => (a i : L) * c),
      if_pos (Finset.mem_univ j)]
    exact ha j
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The `O_L`-span of the standard basis is the unit ball. -/
theorem span_stdVec_eq_unitBall
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun] :
    letI := normedFieldL p L hinj
    (↑(Submodule.span ↥(OL p K L) (Set.range (stdVec L DKun))) :
        Set (Fin (Module.finrank L DKun) → L)) =
      {v | ‖v‖ ≤ 1} := by
  letI := normedFieldL p L hinj
  ext v
  constructor
  · intro hv
    show ‖v‖ ≤ 1
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      show ‖(Pi.single i (1 : L) : Fin (Module.finrank L DKun) → L)‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Pi.single_apply]
      split_ifs with h
      · rw [norm_one]
      · rw [norm_zero]; exact zero_le_one
    | zero => rw [norm_zero]; exact zero_le_one
    | add x y _ _ hx hy =>
      letI := isUltrametricDistL p L hinj
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    | smul a x _ hx =>
      have ha : ‖((a : ↥(OL p K L)) : L)‖ ≤ 1 :=
        (mem_OL_iff_norm_le_one p K L hinj _).mp a.2
      rw [show a • x = ((a : ↥(OL p K L)) : L) • x from rfl]
      calc ‖((a : ↥(OL p K L)) : L) • x‖ ≤ ‖((a : ↥(OL p K L)) : L)‖ * ‖x‖ :=
            norm_smul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ha hx (norm_nonneg _) zero_le_one
        _ = 1 := mul_one _
  · intro hv
    have hv' : ∀ i, ∃ a : ↥(OL p K L), v i = (a : L) * 1 := by
      intro i
      refine ⟨⟨v i, ?_⟩, (mul_one _).symm⟩
      rw [mem_OL_iff_norm_le_one p K L hinj]
      exact (norm_le_pi_norm v i).trans hv
    have hmem := mem_span_smulStdVec_of_coords_mem p K L DKun (1 : L) hv'
    rw [show (fun i => (1 : L) • stdVec L DKun i) = stdVec L DKun from
      funext fun i => one_smul L _] at hmem
    exact hmem

/-- Vectors of norm `≤ ‖π‖` lie in the `O_L`-span of `π • stdVec`. -/
theorem norm_le_uniformizer_mem_piSpan
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
    {v : Fin (Module.finrank L DKun) → L}
    (hv : letI := normedFieldL p L hinj
      ‖v‖ ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖) :
    v ∈ Submodule.span ↥(OL p K L)
      (Set.range fun i => ((uniformizerAbs p K L : ↥(OL p K L)) : L) • stdVec L DKun i) := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set πL := ((uniformizerAbs p K L : ↥(OL p K L)) : L) with hπL
  have hπ0 : πL ≠ 0 := uniformizerAbs_ne_zero p K L
  apply mem_span_smulStdVec_of_coords_mem p K L DKun πL
  intro i
  refine ⟨⟨v i * πL⁻¹, ?_⟩, ?_⟩
  · rw [mem_OL_iff_norm_le_one p K L hinj]
    have hi : ‖v i‖ ≤ ‖πL‖ := (norm_le_pi_norm v i).trans hv
    rw [norm_mul, norm_inv]
    have hle := mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hq0.le)
    rwa [mul_inv_cancel₀ hq0.ne'] at hle
  · rw [mul_assoc, inv_mul_cancel₀ hπ0, mul_one]

/-- A set containing `0`, closed under addition, and containing a ball around `0`
is open. -/
theorem isOpen_of_add_mem_ball_subset {X : Type*} [NormedAddCommGroup X] {S : Set X}
    (h0 : (0 : X) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball 0 r ⊆ S) : IsOpen S := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 : y - x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball] at hy
    rwa [dist_eq_norm] at hy
  have := hadd x hx (y - x) (hball h1)
  rwa [add_sub_cancel] at this

/-- The unit ball of `L^d` is open (the value group of `L` is discrete). -/
theorem isOpen_unitBall
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun] :
    letI := normedFieldL p L hinj
    IsOpen {v : Fin (Module.finrank L DKun) → L | ‖v‖ ≤ 1} := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  have hq1' : (1 : ℝ) < q'⁻¹ := one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩
  have hq0' : (0 : ℝ) < q'⁻¹ := inv_pos.mpr hq0
  have hball : {v : Fin (Module.finrank L DKun) → L | ‖v‖ ≤ 1} =
      Metric.ball 0 ((1 + q'⁻¹) / 2) := by
    ext v
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      exact lt_of_le_of_lt h (by linarith)
    · intro h
      rw [pi_norm_lt_iff (by linarith : (0 : ℝ) < (1 + q'⁻¹) / 2)] at h
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have key := normL_le_zpow_iff p K L hL hinj 0 (v i)
      rw [zpow_zero, show ((0 : ℤ) - 1) = -1 from by omega, zpow_neg_one] at key
      exact key.mpr (h i)
  rw [hball]
  exact Metric.isOpen_ball

/-- The ball of radius `‖π‖` is open in `L^d`. -/
theorem isOpen_ballUniformizer
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun] :
    letI := normedFieldL p L hinj
    IsOpen {v : Fin (Module.finrank L DKun) → L |
      ‖v‖ ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖} := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  have hball : {v : Fin (Module.finrank L DKun) → L | ‖v‖ ≤ q'} =
      Metric.ball 0 ((q' + 1) / 2) := by
    ext v
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      exact lt_of_le_of_lt h (by linarith)
    · intro h
      rw [pi_norm_lt_iff (by linarith : (0 : ℝ) < (q' + 1) / 2)] at h
      rw [pi_norm_le_iff_of_nonneg hq0.le]
      intro i
      have key := normL_le_zpow_iff p K L hL hinj 1 (v i)
      rw [zpow_one, show ((1 : ℤ) - 1) = 0 from by omega, zpow_zero] at key
      exact key.mpr (h i)
  rw [hball]
  exact Metric.isOpen_ball

end ValueOpenComplete

section PiLattice

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- `π • Λ` as a submodule of the coordinate space (span of the `π`-scaled orbit). -/
noncomputable def piLatticeΛP (tΓ : ΓK p K →* AddAut DKun) :
    Submodule ↥(OL p K L) (Fin (Module.finrank L DKun) → L) :=
  Submodule.span ↥(OL p K L)
    (Set.range fun (γi : ΓK p K × Fin (Module.finrank L DKun)) =>
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) •
        conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2))

/-- `πΛ ⊆ Λ`. -/
theorem piLatticeΛP_le (tΓ : ΓK p K →* AddAut DKun) :
    piLatticeΛP p K L DKun tΓ ≤ latticeΛP p K L DKun tΓ := by
  apply Submodule.span_le.mpr
  rintro x ⟨γi, rfl⟩
  show ((uniformizerAbs p K L : ↥(OL p K L)) : L) •
      conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2) ∈ _
  exact Submodule.smul_mem _ (uniformizerAbs p K L) (Submodule.subset_span ⟨γi, rfl⟩)

/-- Elements of `πΛ` are `π` times an element of `Λ`. -/
theorem mem_piLatticeΛP (tΓ : ΓK p K →* AddAut DKun) {x : Fin (Module.finrank L DKun) → L}
    (hx : x ∈ piLatticeΛP p K L DKun tΓ) :
    ∃ y ∈ latticeΛP p K L DKun tΓ,
      x = ((uniformizerAbs p K L : ↥(OL p K L)) : L) • y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γi, rfl⟩ := hx
    exact ⟨conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2),
      Submodule.subset_span ⟨γi, rfl⟩, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, (smul_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'₁, hx'₂⟩ := hx
    obtain ⟨y', hy'₁, hy'₂⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ hx'₁ hy'₁, by rw [hx'₂, hy'₂, smul_add]⟩
  | smul a x _ hx =>
    obtain ⟨x', hx'₁, hx'₂⟩ := hx
    refine ⟨((a : ↥(OL p K L)) : L) • x', ?_, ?_⟩
    · rw [show ((a : ↥(OL p K L)) : L) • x' = a • x' from rfl]
      exact Submodule.smul_mem _ _ hx'₁
    · rw [hx'₂]
      show a • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x') = _
      rw [show a • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x') =
          ((a : ↥(OL p K L)) : L) • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x') from rfl]
      rw [← mul_smul, mul_comm, mul_smul]

/-- The span of `π • stdVec` is contained in `πΛ`. -/
theorem span_piStdVec_le_piLatticeΛP (tΓ : ΓK p K →* AddAut DKun) :
    Submodule.span ↥(OL p K L)
        (Set.range fun i => ((uniformizerAbs p K L : ↥(OL p K L)) : L) • stdVec L DKun i) ≤
      piLatticeΛP p K L DKun tΓ := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  apply Submodule.subset_span
  refine ⟨(1, i), ?_⟩
  show ((uniformizerAbs p K L : ↥(OL p K L)) : L) • conjAct p K L DKun tΓ 1 (stdVec L DKun i) =
    ((uniformizerAbs p K L : ↥(OL p K L)) : L) • stdVec L DKun i
  rw [conjAct_one]

/-- `πΛ` is open in `L^d`. -/
theorem isOpen_piLatticeΛP
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun) :
    letI := normedFieldL p L hinj
    IsOpen (↑(piLatticeΛP p K L DKun tΓ) : Set (Fin (Module.finrank L DKun) → L)) := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  apply isOpen_of_add_mem_ball_subset (zero_mem _) (fun x hx y hy => add_mem hx hy)
    (r := (q' + 1) / 2) (by linarith)
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  -- `‖v‖ ≤ q'` coordinatewise
  have hcoord : ∀ i, ‖v i‖ ≤ q' := by
    intro i
    have hi : ‖v i‖ < (q' + 1) / 2 := lt_of_le_of_lt (norm_le_pi_norm v i) hv
    have key := normL_le_zpow_iff p K L hL hinj 1 (v i)
    rw [zpow_one, show ((1 : ℤ) - 1) = 0 from by omega, zpow_zero] at key
    exact key.mpr hi
  have hvq : ‖v‖ ≤ q' := (pi_norm_le_iff_of_nonneg hq0.le).mpr hcoord
  exact span_piStdVec_le_piLatticeΛP p K L DKun tΓ
    (norm_le_uniformizer_mem_piSpan p K L hL hinj DKun hvq)

/-- The span of the standard basis is contained in the lattice. -/
theorem span_stdVec_le_latticeΛP (tΓ : ΓK p K →* AddAut DKun) :
    Submodule.span ↥(OL p K L) (Set.range (stdVec L DKun)) ≤ latticeΛP p K L DKun tΓ := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  exact stdVec_mem_latticeΛP p K L DKun tΓ i

/-- `Λ` is open in `L^d`. -/
theorem isOpen_latticeΛP
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun) :
    letI := normedFieldL p L hinj
    IsOpen (↑(latticeΛP p K L DKun tΓ) : Set (Fin (Module.finrank L DKun) → L)) := by
  letI := normedFieldL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  have hq1' : (1 : ℝ) < q'⁻¹ := one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩
  have hq0' : (0 : ℝ) < q'⁻¹ := inv_pos.mpr hq0
  apply isOpen_of_add_mem_ball_subset (zero_mem _) (fun x hx y hy => add_mem hx hy)
    (r := (1 + q'⁻¹) / 2) (by linarith)
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv1 : ‖v‖ ≤ 1 := by
    have hcoord : ∀ i, ‖v i‖ ≤ 1 := by
      intro i
      have hi : ‖v i‖ < (1 + q'⁻¹) / 2 := lt_of_le_of_lt (norm_le_pi_norm v i) hv
      have key := normL_le_zpow_iff p K L hL hinj 0 (v i)
      rw [zpow_zero, show ((0 : ℤ) - 1) = -1 from by omega, zpow_neg_one] at key
      exact key.mpr hi
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hcoord
  have hv2 : v ∈ {v : Fin (Module.finrank L DKun) → L | ‖v‖ ≤ 1} := hv1
  rw [← span_stdVec_eq_unitBall p K L hinj DKun] at hv2
  exact span_stdVec_le_latticeΛP p K L DKun tΓ hv2

/-- `Λ` is complete (open, hence closed, in the complete space `L^d`). -/
theorem completeSpace_latticeΛP
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun) :
    letI := normedFieldL p L hinj
    CompleteSpace ↥(latticeΛP p K L DKun tΓ) := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  have hopen := isOpen_latticeΛP p K L DKun hL hinj tΓ
  have hclosed : IsClosed (↑(latticeΛP p K L DKun tΓ) :
      Set (Fin (Module.finrank L DKun) → L)) := by
    have h := AddSubgroup.isClosed_of_isOpen
      (latticeΛP p K L DKun tΓ).toAddSubgroup (G := Fin (Module.finrank L DKun) → L) ?_
    · rwa [Submodule.coe_toAddSubgroup] at h
    · rw [Submodule.coe_toAddSubgroup]
      exact hopen
  exact (completeSpace_coe_iff_isComplete).mpr hclosed.isComplete

end PiLattice

section QuotientModule

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- The quotient action on `L` fixes the uniformizer. -/
theorem quotientActLAut_uniformizer
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (γ : ΓK p K) :
    quotientActLAut p K L hL hinj γ ((uniformizerAbs p K L : ↥(OL p K L)) : L) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) := by
  induction γ using QuotientGroup.induction_on with | _ g =>
  apply hinj
  rw [quotientActLAut_algebraMap_mk]
  show g • algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K)) =
    algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K))
  have hcoe : algebraMap L ℂ_[p] (algebraMap ↥K L (uniformizer p K)) =
      ((algebraMap ↥K (Ω p) (uniformizer p K) : Ω p) : ℂ_[p]) := by
    rw [← IsScalarTower.algebraMap_apply ↥K L ℂ_[p]]
    rw [IsScalarTower.algebraMap_apply ↥K (Ω p) ℂ_[p]]
    rfl
  rw [hcoe, BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.PadicField.smul_coe]
  show (((g • algebraMap ↥K (Ω p) (uniformizer p K)) : Ω p) : ℂ_[p]) = _
  rw [AlgEquiv.smul_def, AlgEquiv.commutes]

/-- `π • y ∈ πΛ` for `y ∈ Λ`. -/
theorem smul_mem_piLatticeΛP (tΓ : ΓK p K →* AddAut DKun)
    {y : Fin (Module.finrank L DKun) → L} (hy : y ∈ latticeΛP p K L DKun tΓ) :
    ((uniformizerAbs p K L : ↥(OL p K L)) : L) • y ∈ piLatticeΛP p K L DKun tΓ := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γi, rfl⟩ := hx
    exact Submodule.subset_span ⟨γi, rfl⟩
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : ((uniformizerAbs p K L : ↥(OL p K L)) : L) • (a • x) =
        a • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x) := by
      rw [show a • x = ((a : ↥(OL p K L)) : L) • x from rfl]
      rw [show (a • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x)) =
          ((a : ↥(OL p K L)) : L) • (((uniformizerAbs p K L : ↥(OL p K L)) : L) • x) from rfl]
      rw [← mul_smul, ← mul_smul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ _ hx

/-- `πΛ` as a submodule of `Λ`. -/
noncomputable def piLatA (tΓ : ΓK p K →* AddAut DKun) :
    Submodule ↥(OL p K L) ↥(latticeΛP p K L DKun tΓ) :=
  (piLatticeΛP p K L DKun tΓ).comap (latticeΛP p K L DKun tΓ).subtype

/-- Membership in `πΛ ⊆ Λ`. -/
theorem mem_piLatA (tΓ : ΓK p K →* AddAut DKun) {x : ↥(latticeΛP p K L DKun tΓ)} :
    x ∈ piLatA p K L DKun tΓ ↔
      (x : Fin (Module.finrank L DKun) → L) ∈ piLatticeΛP p K L DKun tΓ :=
  Iff.rfl

/-- The quotient module `Λ / πΛ`. -/
abbrev quotientΛ (tΓ : ΓK p K →* AddAut DKun) : Type _ :=
  ↥(latticeΛP p K L DKun tΓ) ⧸ piLatA p K L DKun tΓ

/-- The Γ-action on `Λ`, additively. -/
noncomputable def actA (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) : ↥(latticeΛP p K L DKun tΓ) →+ ↥(latticeΛP p K L DKun tΓ) :=
  AddMonoidHom.mk' (fun x => ⟨conjAct p K L DKun tΓ γ x.1, hstab γ x.1 x.2⟩) (fun x y => by
    apply Subtype.ext
    show conjAct p K L DKun tΓ γ (x.1 + y.1) =
      conjAct p K L DKun tΓ γ x.1 + conjAct p K L DKun tΓ γ y.1
    exact map_add _ _ _)

/-- The action on `Λ` evaluated. -/
theorem actA_apply (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) (x : ↥(latticeΛP p K L DKun tΓ)) :
    (actA p K L DKun tΓ hstab γ x : Fin (Module.finrank L DKun) → L) =
      conjAct p K L DKun tΓ γ x.1 :=
  rfl

/-- The `Λ`-action at `1`. -/
theorem actA_one (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    actA p K L DKun tΓ hstab 1 x = x := by
  apply Subtype.ext
  show conjAct p K L DKun tΓ 1 x.1 = x.1
  rw [conjAct_one]

/-- The `Λ`-action is multiplicative. -/
theorem actA_mul (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ δ : ΓK p K) (x : ↥(latticeΛP p K L DKun tΓ)) :
    actA p K L DKun tΓ hstab (γ * δ) x = actA p K L DKun tΓ hstab γ (actA p K L DKun tΓ hstab δ x) := by
  apply Subtype.ext
  show conjAct p K L DKun tΓ (γ * δ) x.1 = conjAct p K L DKun tΓ γ (conjAct p K L DKun tΓ δ x.1)
  rw [conjAct_mul]

/-- The Γ-action preserves `πΛ`. -/
theorem actA_mem_piLatA
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)} (hx : x ∈ piLatA p K L DKun tΓ) :
    actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ := by
  rw [mem_piLatA] at hx
  obtain ⟨y, hy, he⟩ := mem_piLatticeΛP p K L DKun tΓ hx
  rw [mem_piLatA, actA_apply, he]
  rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi, quotientActLAut_uniformizer]
  exact smul_mem_piLatticeΛP p K L DKun tΓ (hstab γ y hy)

/-- The Γ-action on the quotient `Λ/πΛ`. -/
noncomputable def actQ (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (γ : ΓK p K) :
    quotientΛ p K L DKun tΓ →+ quotientΛ p K L DKun tΓ where
  toFun := Quotient.lift (fun a => Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ a))
    (fun a b hab => by
      have hab' : a - b ∈ piLatA p K L DKun tΓ := (Submodule.quotientRel_def _).mp hab
      rw [Submodule.Quotient.eq]
      have e : actA p K L DKun tΓ hstab γ a - actA p K L DKun tΓ hstab γ b =
          actA p K L DKun tΓ hstab γ (a - b) := (map_sub _ _ _).symm
      rw [e]
      exact hstabπ γ hab')
  map_zero' := by
    show Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ 0) = 0
    rw [map_zero]
    rfl
  map_add' := fun x y => by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    show Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ (a + b)) =
      Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ a) +
        Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ b)
    rw [map_add]
    rfl

/-- The quotient action on a generator. -/
theorem actQ_mk (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (γ : ΓK p K) (a : ↥(latticeΛP p K L DKun tΓ)) :
    actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (actA p K L DKun tΓ hstab γ a) :=
  rfl

/-- The quotient action at `1`. -/
theorem actQ_one (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (x : quotientΛ p K L DKun tΓ) :
    actQ p K L DKun tΓ hstab hstabπ 1 x = x := by
  induction x using Submodule.Quotient.induction_on with | _ a =>
  rw [actQ_mk]
  show Submodule.Quotient.mk (actA p K L DKun tΓ hstab 1 a) = _
  rw [actA_one]

/-- The quotient action is multiplicative. -/
theorem actQ_mul (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (γ δ : ΓK p K) (x : quotientΛ p K L DKun tΓ) :
    actQ p K L DKun tΓ hstab hstabπ (γ * δ) x =
      actQ p K L DKun tΓ hstab hstabπ γ (actQ p K L DKun tΓ hstab hstabπ δ x) := by
  induction x using Submodule.Quotient.induction_on with | _ a =>
  rw [actQ_mk, actQ_mk, actQ_mk]
  show Submodule.Quotient.mk (actA p K L DKun tΓ hstab (γ * δ) a) = _
  rw [actA_mul]

end QuotientModule

section KOmegaModule

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- The `kΩ`-scalar action on `Λ/πΛ`, via choice of `θLAbs`-preimage. -/
@[reducible] noncomputable def smulKΩ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun) :
    SMul (kΩ p) (quotientΛ p K L DKun tΓ) where
  smul c q := (Classical.choose (θLAbs_surjective p K L hL c)) • q

/-- The `O_L`-action on `Λ/πΛ` is unchanged along `θLAbs`-fibers. -/
theorem smulKΩ_eq_of_θLAbs_eq
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    {a₁ a₂ : ↥(OL p K L)} (h : θLAbs p K L a₁ = θLAbs p K L a₂)
    (q : quotientΛ p K L DKun tΓ) : a₁ • q = a₂ • q := by
  obtain ⟨d, hd⟩ := θLAbs_eq_zero_imp_dvd p K L hL (a₁ - a₂) (by
    rw [map_sub, h, sub_self])
  have ha : a₁ = a₂ + uniformizerAbs p K L * d := by
    have hd' : a₁ = uniformizerAbs p K L * d + a₂ := sub_eq_iff_eq_add.mp hd
    rw [hd', add_comm]
  rw [ha, add_smul]
  suffices (uniformizerAbs p K L * d) • q = 0 by rw [this, add_zero]
  induction q using Submodule.Quotient.induction_on with | _ x =>
  show Submodule.Quotient.mk ((uniformizerAbs p K L * d) • x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rw [mem_piLatA]
  rw [Submodule.coe_smul]
  rw [show (uniformizerAbs p K L * d) • (x : Fin (Module.finrank L DKun) → L) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) •
        (d • (x : Fin (Module.finrank L DKun) → L)) from by
    rw [show (uniformizerAbs p K L * d) • (x : Fin (Module.finrank L DKun) → L) =
        (((uniformizerAbs p K L * d : ↥(OL p K L)) : ↥(OL p K L)) : L) •
          (x : Fin (Module.finrank L DKun) → L) from rfl]
    rw [show (((uniformizerAbs p K L * d : ↥(OL p K L)) : ↥(OL p K L)) : L) •
          (x : Fin (Module.finrank L DKun) → L) =
        (((uniformizerAbs p K L : ↥(OL p K L)) : L) * ((d : ↥(OL p K L)) : L)) •
          (x : Fin (Module.finrank L DKun) → L) from rfl]
    rw [mul_smul]
    rw [show ((d : ↥(OL p K L)) : L) • (x : Fin (Module.finrank L DKun) → L) =
        d • (x : Fin (Module.finrank L DKun) → L) from rfl]]
  exact smul_mem_piLatticeΛP p K L DKun tΓ (Submodule.smul_mem _ _ x.2)

/-- Computing the `kΩ`-action through a chosen preimage (core form). -/
theorem smulKΩ_spec_core
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    {c : kΩ p} {a : ↥(OL p K L)} (h : θLAbs p K L a = c)
    (q : quotientΛ p K L DKun tΓ) :
    letI := smulKΩ p K L DKun hL tΓ
    c • q = a • q := by
  show (Classical.choose (θLAbs_surjective p K L hL c)) • q = a • q
  exact smulKΩ_eq_of_θLAbs_eq p K L DKun hL tΓ
    ((Classical.choose_spec (θLAbs_surjective p K L hL c)).trans h.symm) q

/-- The `kΩ`-module structure on `Λ/πΛ`. -/
@[reducible] noncomputable def moduleKΩ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun) :
    Module (kΩ p) (quotientΛ p K L DKun tΓ) := by
  letI := smulKΩ p K L DKun hL tΓ
  exact Function.Surjective.moduleLeft (θLAbs p K L) (θLAbs_surjective p K L hL)
    (fun a q => smulKΩ_spec_core p K L DKun hL tΓ rfl q)

/-- The `kΩ`-action respects multiplication (module-level form). -/
theorem smulKΩ_mul
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    (c₁ c₂ : kΩ p) (q : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    (c₁ * c₂) • q = c₁ • c₂ • q := by
  letI := moduleKΩ p K L DKun hL tΓ
  exact mul_smul c₁ c₂ q

/-- Computing the `kΩ`-module action through a chosen preimage. -/
theorem smulKΩ_spec
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    {c : kΩ p} {a : ↥(OL p K L)} (h : θLAbs p K L a = c)
    (q : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    c • q = a • q := by
  show (Classical.choose (θLAbs_surjective p K L hL c)) • q = a • q
  exact smulKΩ_eq_of_θLAbs_eq p K L DKun hL tΓ
    ((Classical.choose_spec (θLAbs_surjective p K L hL c)).trans h.symm) q

/-- The `kOf`-module structure on `Λ/πΛ` via the residue inclusion. -/
@[reducible] noncomputable def moduleKOf
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun) :
    Module (kOf p K) (quotientΛ p K L DKun tΓ) :=
  letI := moduleKΩ p K L DKun hL tΓ
  Module.compHom (quotientΛ p K L DKun tΓ) (algebraMap (kOf p K) (kΩ p))

/-- The `kOf`-action on `Λ/πΛ` factors through `kΩ`. -/
theorem moduleKOf_smul
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun) (x : kOf p K) (q : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    letI := moduleKOf p K L DKun hL tΓ
    x • q = (algebraMap (kOf p K) (kΩ p) x) • q := by
  letI := moduleKΩ p K L DKun hL tΓ
  letI := moduleKOf p K L DKun hL tΓ
  rfl

/-- The scalar tower `kOf / kΩ / (Λ/πΛ)`. -/
theorem towerKΩ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun) :
    letI := moduleKΩ p K L DKun hL tΓ
    letI := moduleKOf p K L DKun hL tΓ
    IsScalarTower (kOf p K) (kΩ p) (quotientΛ p K L DKun tΓ) := by
  letI := moduleKΩ p K L DKun hL tΓ
  letI := moduleKOf p K L DKun hL tΓ
  exact IsScalarTower.of_algebraMap_smul (fun r x =>
    (moduleKOf_smul p K L DKun hL tΓ r x).symm)

/-- `θLAbs` is Γ-equivariant. -/
theorem θLAbs_quotientAct
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (γ : ΓK p K) (a : ↥(OL p K L)) :
    θLAbs p K L ⟨quotientActLAut p K L hL hinj γ a.1,
        quotientActLAut_mem_OL p K L hL hinj γ a.2⟩ =
      (ΓEquivGal p K γ) (θLAbs p K L a) := by
  induction γ using QuotientGroup.induction_on with | _ g =>
  rw [ΓEquivGal_apply_mk]
  rw [θLAbs_apply, θLAbs_apply]
  rw [quotientActLAut_algebraMap_mk]
  exact θCp_galois p K g _

/-- The quotient action is semilinear over `O_L`. -/
theorem actQ_smul_ol
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (γ : ΓK p K) (a : ↥(OL p K L)) (q : quotientΛ p K L DKun tΓ) :
    actQ p K L DKun tΓ hstab hstabπ γ (a • q) =
      (⟨quotientActLAut p K L hL hinj γ a.1,
        quotientActLAut_mem_OL p K L hL hinj γ a.2⟩ : ↥(OL p K L)) •
        actQ p K L DKun tΓ hstab hstabπ γ q := by
  induction q using Submodule.Quotient.induction_on with | _ x =>
  show actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk (a • x)) =
    Submodule.Quotient.mk
      ((⟨quotientActLAut p K L hL hinj γ a.1, _⟩ : ↥(OL p K L)) • actA p K L DKun tΓ hstab γ x)
  rw [actQ_mk]
  congr 1
  apply Subtype.ext
  show conjAct p K L DKun tΓ γ ((a • x : ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L) = _
  rw [Submodule.coe_smul]
  show conjAct p K L DKun tΓ γ (((a : ↥(OL p K L)) : L) • x.1) = _
  rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi]
  rw [Submodule.coe_smul]
  rw [actA_apply]
  rfl

/-- The quotient action is semilinear over `kΩ`. -/
theorem actQ_smul_kΩ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (γ : ΓK p K) (c : kΩ p) (q : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    actQ p K L DKun tΓ hstab hstabπ γ (c • q) =
      (ΓEquivGal p K γ) c • actQ p K L DKun tΓ hstab hstabπ γ q := by
  letI := moduleKΩ p K L DKun hL tΓ
  obtain ⟨a, ha⟩ := θLAbs_surjective p K L hL c
  rw [smulKΩ_spec p K L DKun hL tΓ ha]
  rw [actQ_smul_ol p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ]
  rw [smulKΩ_spec p K L DKun hL tΓ
    (a := ⟨quotientActLAut p K L hL hinj γ a.1,
      quotientActLAut_mem_OL p K L hL hinj γ a.2⟩) (c := (ΓEquivGal p K γ) c)
    (by rw [θLAbs_quotientAct, ha])]

end KOmegaModule

section StabilizerAndFinite

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
variable (tΓ : ΓK p K →* AddAut DKun)

/-- The stabilizer of a quotient element is open in `Γ`. -/
theorem isOpen_stab_actQ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (x : quotientΛ p K L DKun tΓ) :
    IsOpen {γ : ΓK p K | actQ p K L DKun tΓ hstab hstabπ γ x = x} := by
  letI := normedFieldL p L hinj
  induction x using Submodule.Quotient.induction_on with | _ v =>
  have hcont : Continuous fun γ : ΓK p K => conjAct p K L DKun tΓ γ v.1 - v.1 :=
    (htΓ_contP v.1).sub continuous_const
  have hopen := (isOpen_piLatticeΛP p K L DKun hL hinj tΓ).preimage hcont
  have hset : {γ : ΓK p K | actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk v} =
      (fun γ : ΓK p K => conjAct p K L DKun tΓ γ v.1 - v.1) ⁻¹'
        ↑(piLatticeΛP p K L DKun tΓ) := by
    ext γ
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [actQ_mk, Submodule.Quotient.eq, mem_piLatA]
    show ((actA p K L DKun tΓ hstab γ v - v : ↥(latticeΛP p K L DKun tΓ)) :
        Fin (Module.finrank L DKun) → L) ∈ _ ↔ _
    rw [Submodule.coe_sub, actA_apply, SetLike.mem_coe]
  rw [hset]
  exact hopen

/-- The `Gal(kΩ/k)`-action on the quotient, for descent. -/
noncomputable def actGalQ
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ) :
    (kΩ p ≃ₐ[kOf p K] kΩ p) → quotientΛ p K L DKun tΓ →+ quotientΛ p K L DKun tΓ :=
  fun τ => actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm τ)

theorem actGalQ_one
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (x : quotientΛ p K L DKun tΓ) :
    actGalQ p K L DKun tΓ hstab hstabπ 1 x = x := by
  show actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm 1) x = x
  rw [map_one]
  exact actQ_one p K L DKun tΓ hstab hstabπ x

theorem actGalQ_mul
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (τ σ : kΩ p ≃ₐ[kOf p K] kΩ p) (x : quotientΛ p K L DKun tΓ) :
    actGalQ p K L DKun tΓ hstab hstabπ (τ * σ) x =
      actGalQ p K L DKun tΓ hstab hstabπ τ (actGalQ p K L DKun tΓ hstab hstabπ σ x) := by
  show actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm (τ * σ)) x = _
  rw [map_mul]
  exact actQ_mul p K L DKun tΓ hstab hstabπ _ _ x

/-- The Gal-action is semilinear. -/
theorem actGalQ_semilinear
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (τ : kΩ p ≃ₐ[kOf p K] kΩ p) (c : kΩ p) (x : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    actGalQ p K L DKun tΓ hstab hstabπ τ (c • x) =
      (τ c) • actGalQ p K L DKun tΓ hstab hstabπ τ x := by
  letI := moduleKΩ p K L DKun hL tΓ
  show actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm τ) (c • x) = _
  rw [actQ_smul_kΩ p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ]
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Stabilizers for the Gal-action are open. -/
theorem actGalQ_stab_open
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (x : quotientΛ p K L DKun tΓ) :
    IsOpen {τ : kΩ p ≃ₐ[kOf p K] kΩ p | actGalQ p K L DKun tΓ hstab hstabπ τ x = x} := by
  have h1 : IsOpen {γ : ΓK p K | actQ p K L DKun tΓ hstab hstabπ γ x = x} :=
    isOpen_stab_actQ p K L DKun tΓ hL hinj hstab hstabπ htΓ_contP x
  have hset : {τ : kΩ p ≃ₐ[kOf p K] kΩ p | actGalQ p K L DKun tΓ hstab hstabπ τ x = x} =
      (ΓEquivGal p K).symm ⁻¹' {γ : ΓK p K | actQ p K L DKun tΓ hstab hstabπ γ x = x} := rfl
  rw [hset]
  exact h1.preimage (ΓHomeoGal p K).symm.continuous

/-- The finite covering lemma: `Λ/πΛ` is spanned over `O_L` by the classes of a
finite subset of the orbit. -/
theorem fg_quotientΛ_ol
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v) :
    ∃ T : Finset (quotientΛ p K L DKun tΓ),
      Submodule.span ↥(OL p K L) (T : Set (quotientΛ p K L DKun tΓ)) = ⊤ := by
  letI := normedFieldL p L hinj
  classical
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'
  set S : Set (Fin (Module.finrank L DKun) → L) := Set.range (fun (γi : ΓK p K ×
      Fin (Module.finrank L DKun)) => conjAct p K L DKun tΓ γi.1 (stdVec L DKun γi.2)) with hSdef
  have hSeq : S = ⋃ i : Fin (Module.finrank L DKun),
      Set.range (fun γ : ΓK p K => conjAct p K L DKun tΓ γ (stdVec L DKun i)) := by
    rw [hSdef]
    ext x
    constructor
    · rintro ⟨⟨γ, i⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, γ, rfl⟩
    · intro hx
      simp only [Set.mem_iUnion, Set.mem_range] at hx
      obtain ⟨i, γ, rfl⟩ := hx
      exact ⟨(γ, i), rfl⟩
  have hSc : IsCompact S := by
    rw [hSeq]
    exact isCompact_iUnion fun i => isCompact_range (htΓ_contP _)
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover
    (fun x : ↥S => Metric.ball (x : Fin (Module.finrank L DKun) → L) ((q' + 1) / 2))
    (fun x => Metric.isOpen_ball) (fun x hx => by
      rw [Set.mem_iUnion]
      exact ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith)⟩)
  have hSsub : ∀ x, x ∈ S → x ∈ latticeΛP p K L DKun tΓ := fun x hx => by
    rw [hSdef] at hx
    exact Submodule.subset_span hx
  set Tfin : Finset (quotientΛ p K L DKun tΓ) :=
    t.image fun c => (Submodule.Quotient.mk (⟨c.1, hSsub c.1 c.2⟩ :
      ↥(latticeΛP p K L DKun tΓ)) : quotientΛ p K L DKun tΓ) with hTfin
  refine ⟨Tfin, ?_⟩
  -- every class of an orbit point equals a class of a cover point
  have hclass : ∀ x : ↥(latticeΛP p K L DKun tΓ), x.1 ∈ S →
      Submodule.Quotient.mk x ∈ Submodule.span ↥(OL p K L)
        (Tfin : Set (quotientΛ p K L DKun tΓ)) := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := Set.mem_iUnion₂.mp (ht hx)
    rw [Metric.mem_ball, dist_eq_norm] at hcx
    have hcoord : ‖(x : Fin (Module.finrank L DKun) → L) - c.1‖ ≤ q' := by
      have h1 : ∀ i, ‖((x : Fin (Module.finrank L DKun) → L) - c.1) i‖ < (q' + 1) / 2 := by
        intro i
        exact lt_of_le_of_lt (norm_le_pi_norm _ i) hcx
      have h2 : ∀ i, ‖((x : Fin (Module.finrank L DKun) → L) - c.1) i‖ ≤ q' := by
        intro i
        have key := normL_le_zpow_iff p K L hL hinj 1
          (((x : Fin (Module.finrank L DKun) → L) - c.1) i)
        rw [zpow_one, show ((1 : ℤ) - 1) = 0 from by omega, zpow_zero] at key
        exact key.mpr (h1 i)
      exact (pi_norm_le_iff_of_nonneg hq0.le).mpr h2
    have hmem : (x : Fin (Module.finrank L DKun) → L) - c.1 ∈ piLatticeΛP p K L DKun tΓ :=
      span_piStdVec_le_piLatticeΛP p K L DKun tΓ
        (norm_le_uniformizer_mem_piSpan p K L hL hinj DKun hcoord)
    have h2 : x - (⟨c.1, hSsub c.1 c.2⟩ : ↥(latticeΛP p K L DKun tΓ)) ∈
        piLatA p K L DKun tΓ := by
      rw [mem_piLatA]
      show ((x - ⟨c.1, hSsub c.1 c.2⟩ : ↥(latticeΛP p K L DKun tΓ)) :
          Fin (Module.finrank L DKun) → L) ∈ _
      rw [Submodule.coe_sub]
      exact hmem
    have heq : Submodule.Quotient.mk x =
        Submodule.Quotient.mk (⟨c.1, hSsub c.1 c.2⟩ : ↥(latticeΛP p K L DKun tΓ)) :=
      (Submodule.Quotient.eq _).mpr h2
    rw [heq]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  -- assemble: `Λ` is the `O_L`-span of the orbit *inside itself*
  set S' : Set ↥(latticeΛP p K L DKun tΓ) := {w | w.1 ∈ S} with hS'
  have himg : (latticeΛP p K L DKun tΓ).subtype '' S' = S := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hy
      exact ⟨⟨y, hSsub y hy⟩, hy, rfl⟩
  have key : Submodule.span ↥(OL p K L) S' = ⊤ := by
    have h1 : Submodule.map (latticeΛP p K L DKun tΓ).subtype
        (Submodule.span ↥(OL p K L) S') = latticeΛP p K L DKun tΓ := by
      rw [Submodule.map_span (latticeΛP p K L DKun tΓ).subtype S', himg]
      rw [hSdef]
      rfl
    have h2 : Submodule.map (latticeΛP p K L DKun tΓ).subtype
        (⊤ : Submodule ↥(OL p K L) ↥(latticeΛP p K L DKun tΓ)) =
        latticeΛP p K L DKun tΓ := Submodule.map_subtype_top _
    have hinjS := Submodule.map_injective_of_injective
      (Submodule.injective_subtype (latticeΛP p K L DKun tΓ))
    exact hinjS (h1.trans h2.symm)
  rw [eq_top_iff]
  intro q _
  induction q using Submodule.Quotient.induction_on with | _ w =>
  have e1 : Submodule.span ↥(OL p K L)
        ((fun w => (Submodule.Quotient.mk w : quotientΛ p K L DKun tΓ)) '' S') = ⊤ := by
    have e2 : (fun w => (Submodule.Quotient.mk w : quotientΛ p K L DKun tΓ)) '' S' =
        (piLatA p K L DKun tΓ).mkQ '' S' := by
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, (Submodule.mkQ_apply _ w).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, Submodule.mkQ_apply _ w⟩
    rw [e2, ← Submodule.map_span (piLatA p K L DKun tΓ).mkQ S', key, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  have hsub : (fun w => (Submodule.Quotient.mk w : quotientΛ p K L DKun tΓ)) '' S' ⊆
      ↑(Submodule.span ↥(OL p K L) (Tfin : Set (quotientΛ p K L DKun tΓ))) := by
    rintro q ⟨w, hw, rfl⟩
    show (Submodule.Quotient.mk w : quotientΛ p K L DKun tΓ) ∈ _
    exact hclass w hw
  have hmem : Submodule.Quotient.mk w ∈ Submodule.span ↥(OL p K L)
      ((fun w => (Submodule.Quotient.mk w : quotientΛ p K L DKun tΓ)) '' S') := by
    rw [e1]
    exact Submodule.mem_top
  exact Submodule.span_le.mpr hsub hmem

/-- `Λ/πΛ` is finite over `kΩ`. -/
theorem moduleFinite_quotientΛ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v) :
    letI := moduleKΩ p K L DKun hL tΓ
    Module.Finite (kΩ p) (quotientΛ p K L DKun tΓ) := by
  letI := normedFieldL p L hinj
  letI := moduleKΩ p K L DKun hL tΓ
  classical
  obtain ⟨T, hT⟩ := fg_quotientΛ_ol p K L DKun tΓ hL hinj htΓ_contP
  rw [Module.finite_def]
  refine ⟨T, ?_⟩
  have hsub : ∀ q : quotientΛ p K L DKun tΓ,
      q ∈ Submodule.span (kΩ p) (T : Set (quotientΛ p K L DKun tΓ)) := by
    intro q
    have hq : q ∈ Submodule.span ↥(OL p K L) (T : Set (quotientΛ p K L DKun tΓ)) := by
      rw [hT]
      exact Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      exact smulKΩ_spec p K L DKun hL tΓ rfl x ▸ Submodule.smul_mem _ _ hx
  exact top_unique fun q _ => hsub q

end StabilizerAndFinite

section SuccessiveApprox

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- Decomposition over the standard basis. -/
theorem eq_sum_smul_stdVec (v : Fin (Module.finrank L DKun) → L) :
    v = ∑ i : Fin (Module.finrank L DKun), (v i) • stdVec L DKun i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVec_apply', mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq Finset.univ j v, if_pos (Finset.mem_univ j)]

/-- The quotient action on `L` is an isometry. -/
theorem isometry_quotientActLAut
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (γ : ΓK p K) :
    letI := normedFieldL p L hinj
    Isometry (quotientActLAut p K L hL hinj γ) := by
  letI := normedFieldL p L hinj
  induction γ using QuotientGroup.induction_on with | _ g =>
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  rw [normedFieldL_norm, normedFieldL_norm]
  rw [quotientActLAut_algebraMap_mk]
  rw [normCp_galois_smul]

/-- For fixed `γ`, the conjugated action is continuous on `L^d`. -/
theorem conjAct_self_continuous
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (γ : ΓK p K) :
    letI := normedFieldL p L hinj
    Continuous (fun v : Fin (Module.finrank L DKun) → L => conjAct p K L DKun tΓ γ v) := by
  letI := normedFieldL p L hinj
  letI := nontriviallyNormedFieldL p K L hL hinj
  letI := completeSpaceL p K L hL hinj
  classical
  have hAcont : Continuous (Fintype.linearCombination L
      (fun i => conjAct p K L DKun tΓ γ (stdVec L DKun i))) :=
    LinearMap.continuous_of_finiteDimensional _
  have hσcont : Continuous (quotientActLAut p K L hL hinj γ) :=
    (isometry_quotientActLAut p K L hL hinj γ).continuous
  have hpi : Continuous (fun v : Fin (Module.finrank L DKun) → L =>
      fun i => (quotientActLAut p K L hL hinj γ) (v i)) :=
    Continuous.piMap fun i => hσcont
  have heq : (fun v : Fin (Module.finrank L DKun) → L => conjAct p K L DKun tΓ γ v) =
      fun v => (Fintype.linearCombination L (fun i => conjAct p K L DKun tΓ γ (stdVec L DKun i)))
        (fun i => (quotientActLAut p K L hL hinj γ) (v i)) := by
    funext v
    conv_lhs => rw [eq_sum_smul_stdVec L DKun v]
    rw [map_sum]
    rw [Fintype.linearCombination_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi]
  rw [heq]
  exact hAcont.comp hpi

/-- For fixed `γ`, the action on `Λ` is continuous. -/
theorem actA_continuous
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) :
    letI := normedFieldL p L hinj
    Continuous (actA p K L DKun tΓ hstab γ) := by
  letI := normedFieldL p L hinj
  have hmain := conjAct_self_continuous p K L DKun hL hinj tΓ htΓ_semi γ
  exact (hmain.comp continuous_subtype_val).subtype_mk (fun x => hstab γ x.1 x.2)

/-- The action on `Λ` commutes with the uniformizer. -/
theorem actA_smul_pi
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) (z : ↥(latticeΛP p K L DKun tΓ)) :
    actA p K L DKun tΓ hstab γ ((uniformizerAbs p K L) • z) =
      (uniformizerAbs p K L) • actA p K L DKun tΓ hstab γ z := by
  apply Subtype.ext
  show conjAct p K L DKun tΓ γ (((uniformizerAbs p K L : ↥(OL p K L)) • z) :
      ↥(latticeΛP p K L DKun tΓ)).1 = _
  rw [Submodule.coe_smul]
  show conjAct p K L DKun tΓ γ (((uniformizerAbs p K L : ↥(OL p K L)) : L) • z.1) = _
  rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi, quotientActLAut_uniformizer]
  show ((uniformizerAbs p K L : ↥(OL p K L)) : L) • conjAct p K L DKun tΓ γ z.1 = _
  rw [Submodule.coe_smul, actA_apply]
  rfl

/-- The fiber of `mk ∘ u` over a quotient point is open (for continuous `u`). -/
theorem isOpen_fiber_mk
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (u : ΓK p K → ↥(latticeΛP p K L DKun tΓ))
    (hu : letI := normedFieldL p L hinj; Continuous u)
    (m : quotientΛ p K L DKun tΓ) :
    IsOpen ((fun γ => Submodule.Quotient.mk (u γ)) ⁻¹' {m}) := by
  letI := normedFieldL p L hinj
  induction m using Submodule.Quotient.induction_on with | _ v =>
  rw [isOpen_iff_mem_nhds]
  intro γ₀ hγ₀
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hγ₀
  have hmem0 : u γ₀ - v ∈ piLatA p K L DKun tΓ := (Submodule.Quotient.eq _).mp hγ₀
  have hV : IsOpen {y : ↥(latticeΛP p K L DKun tΓ) | y - v ∈ piLatA p K L DKun tΓ} := by
    have h1 : IsOpen {y : ↥(latticeΛP p K L DKun tΓ) | y ∈ piLatA p K L DKun tΓ} := by
      have hset : {y : ↥(latticeΛP p K L DKun tΓ) | y ∈ piLatA p K L DKun tΓ} =
          Subtype.val ⁻¹' ↑(piLatticeΛP p K L DKun tΓ) := rfl
      rw [hset]
      exact (isOpen_piLatticeΛP p K L DKun hL hinj tΓ).preimage continuous_subtype_val
    exact h1.preimage (continuous_id.sub continuous_const)
  have hpre : u ⁻¹' {y | y - v ∈ piLatA p K L DKun tΓ} ∈ 𝓝 γ₀ :=
    (hV.preimage hu).mem_nhds hmem0
  apply Filter.mem_of_superset hpre
  intro γ hγ
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact (Submodule.Quotient.eq _).mpr hγ

/-- **Mod-π coboundary**: every continuous cocycle into `Λ` is a coboundary modulo `π`.
This is the `H¹_cont(Γ, Λ/πΛ) = 0` step, via M3 (`additive_hilbert90_module`). -/
theorem exists_modpi_coboundary
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (u : ΓK p K → ↥(latticeΛP p K L DKun tΓ))
    (hu_coc : ∀ γ δ, u (γ * δ) = u γ + actA p K L DKun tΓ hstab γ (u δ))
    (hu_cont : letI := normedFieldL p L hinj; Continuous u) :
    ∃ a : ↥(latticeΛP p K L DKun tΓ), ∀ γ : ΓK p K,
      Submodule.Quotient.mk (u γ) =
        actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk a) - Submodule.Quotient.mk a := by
  letI := normedFieldL p L hinj
  letI := moduleKΩ p K L DKun hL tΓ
  letI := moduleKOf p K L DKun hL tΓ
  letI := towerKΩ p K L DKun hL tΓ
  letI := moduleFinite_quotientΛ p K L DKun tΓ hL hinj htΓ_contP
  have hcoc : ∀ σ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      (fun τ' => Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ'))) (σ * τ) =
      (fun τ' => Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ'))) σ +
        actGalQ p K L DKun tΓ hstab hstabπ σ
          ((fun τ' => Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ'))) τ) := by
    intro σ τ
    show Submodule.Quotient.mk (u ((ΓEquivGal p K).symm (σ * τ))) =
      Submodule.Quotient.mk (u ((ΓEquivGal p K).symm σ)) +
        actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm σ)
          (Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ)))
    rw [map_mul, hu_coc]
    rw [show Submodule.Quotient.mk (u ((ΓEquivGal p K).symm σ) +
        actA p K L DKun tΓ hstab ((ΓEquivGal p K).symm σ) (u ((ΓEquivGal p K).symm τ))) =
      Submodule.Quotient.mk (u ((ΓEquivGal p K).symm σ)) +
        Submodule.Quotient.mk (actA p K L DKun tΓ hstab ((ΓEquivGal p K).symm σ)
          (u ((ΓEquivGal p K).symm τ))) from map_add (piLatA p K L DKun tΓ).mkQ _ _]
    rw [actQ_mk]
  have hf : ∀ m : quotientΛ p K L DKun tΓ,
      IsOpen ((fun τ => Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ))) ⁻¹' {m}) := by
    intro m
    rw [show (fun τ => Submodule.Quotient.mk (u ((ΓEquivGal p K).symm τ))) =
        (fun γ => Submodule.Quotient.mk (u γ)) ∘ (ΓEquivGal p K).symm from rfl]
    rw [Set.preimage_comp]
    exact (isOpen_fiber_mk p K L DKun hL hinj tΓ u hu_cont m).preimage
      (ΓHomeoGal p K).symm.continuous
  obtain ⟨m, hm⟩ := NT0118Descent.additive_hilbert90_module
    (actGalQ p K L DKun tΓ hstab hstabπ)
    (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)
    (actGalQ_one p K L DKun tΓ hstab hstabπ)
    (actGalQ_mul p K L DKun tΓ hstab hstabπ)
    (actGalQ_stab_open p K L DKun tΓ hL hinj hstab hstabπ htΓ_contP)
    _ hcoc hf
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective (piLatA p K L DKun tΓ) m
  rw [Submodule.mkQ_apply] at ha
  refine ⟨a, fun γ => ?_⟩
  have h1 := hm (ΓEquivGal p K γ)
  rw [← ha] at h1
  rw [MulEquiv.symm_apply_apply] at h1
  -- h1 : mk (u γ) = actGalQ (ΓEquivGal γ) (mk a) - mk a
  rw [h1]
  show actQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K).symm (ΓEquivGal p K γ))
      (Submodule.Quotient.mk a) - Submodule.Quotient.mk a = _
  rw [MulEquiv.symm_apply_apply]

end SuccessiveApprox

section SuccessiveApprox

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]

/-- Topology on the coordinate space from the induced normed field structure on `L`. -/
noncomputable def topLd (hinj : Function.Injective (algebraMap L ℂ_[p])) :
    TopologicalSpace (Fin (Module.finrank L DKun) → L) := by
  letI := normedFieldL p L hinj
  exact inferInstance

/-- Topology on `↥ΛP`. -/
noncomputable def topΛ (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun) :
    TopologicalSpace ↥(latticeΛP p K L DKun tΓ) := by
  letI := normedFieldL p L hinj
  exact inferInstance

/-- A continuous cocycle into the lattice. -/
structure CocycleΛ (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ) where
  u : ΓK p K → ↥(latticeΛP p K L DKun tΓ)
  coc : ∀ γ δ, u (γ * δ) = u γ + actA p K L DKun tΓ hstab γ (u δ)
  cont : @Continuous (ΓK p K) ↥(latticeΛP p K L DKun tΓ) _ (topΛ p K L DKun hinj tΓ) u

/-- Powers of the uniformizer in `O_L`, evaluated in `L`. -/
theorem uniformizerAbs_pow_val (i : ℕ) :
    (((uniformizerAbs p K L) ^ i : ↥(OL p K L)) : L) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    show ((((uniformizerAbs p K L) ^ k) * uniformizerAbs p K L : ↥(OL p K L)) : L) = _
    rw [show (((uniformizerAbs p K L ^ k) * uniformizerAbs p K L : ↥(OL p K L)) : L) =
        (((uniformizerAbs p K L) ^ k : ↥(OL p K L)) : L) *
          ((uniformizerAbs p K L : ↥(OL p K L)) : L) from rfl, ih]

/-- The action on `Λ` commutes with powers of the uniformizer. -/
theorem actA_smul_pipow
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (γ : ΓK p K) (i : ℕ) (x : ↥(latticeΛP p K L DKun tΓ)) :
    actA p K L DKun tΓ hstab γ (((uniformizerAbs p K L) ^ i : ↥(OL p K L)) • x) =
      ((uniformizerAbs p K L) ^ i : ↥(OL p K L)) • actA p K L DKun tΓ hstab γ x := by
  apply Subtype.ext
  show conjAct p K L DKun tΓ γ ((((uniformizerAbs p K L) ^ i : ↥(OL p K L)) • x) :
      ↥(latticeΛP p K L DKun tΓ)).1 = _
  rw [Submodule.coe_smul]
  rw [show (uniformizerAbs p K L ^ i : ↥(OL p K L)) • (x : Fin (Module.finrank L DKun) → L) =
      (((uniformizerAbs p K L ^ i : ↥(OL p K L))) : L) • (x : Fin (Module.finrank L DKun) → L)
      from rfl]
  rw [uniformizerAbs_pow_val]
  show conjAct p K L DKun tΓ γ ((((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i) • x.1) = _
  rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi]
  rw [show (quotientActLAut p K L hL hinj γ)
      ((((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i)) =
      (((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i) from by
    rw [map_pow, quotientActLAut_uniformizer]]
  rw [Submodule.coe_smul]
  rw [show (uniformizerAbs p K L ^ i : ↥(OL p K L)) • ((actA p K L DKun tΓ hstab γ x) :
      Fin (Module.finrank L DKun) → L) =
      (((uniformizerAbs p K L ^ i : ↥(OL p K L))) : L) •
        ((actA p K L DKun tΓ hstab γ x) : Fin (Module.finrank L DKun) → L) from rfl]
  rw [uniformizerAbs_pow_val, actA_apply]

/-- The quotient action on `L` fixes `π⁻¹`. -/
theorem quotientActLAut_uniformizer_inv
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p])) (γ : ΓK p K) :
    quotientActLAut p K L hL hinj γ (((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹ := by
  rw [map_inv₀, quotientActLAut_uniformizer]

/-- The conjugated action commutes with `π⁻¹`. -/
theorem conjAct_smul_piInv
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L) :
    conjAct p K L DKun tΓ γ ((((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹) • v) =
      (((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹) • conjAct p K L DKun tΓ γ v := by
  rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi, quotientActLAut_uniformizer_inv]

/-- One step of successive approximation. -/
noncomputable def saStep
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s : CocycleΛ p K L DKun hinj tΓ hstab) :
    ↥(latticeΛP p K L DKun tΓ) × CocycleΛ p K L DKun hinj tΓ hstab := by
  have hscont : letI := normedFieldL p L hinj; Continuous s.u := by
    letI := normedFieldL p L hinj
    exact s.cont
  have hmod := exists_modpi_coboundary p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ
    htΓ_contP s.u s.coc hscont
  set a := Classical.choose hmod with ha_def
  have ha : ∀ γ, Submodule.Quotient.mk (s.u γ) =
      actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk a) - Submodule.Quotient.mk a :=
    Classical.choose_spec hmod
  have hmk : ∀ x y : ↥(latticeΛP p K L DKun tΓ),
      Submodule.Quotient.mk (x - y) =
        (Submodule.Quotient.mk x - Submodule.Quotient.mk y : quotientΛ p K L DKun tΓ) :=
    fun x y => map_sub (piLatA p K L DKun tΓ).mkQ x y
  have hres : ∀ γ, s.u γ - (actA p K L DKun tΓ hstab γ a - a) ∈ piLatA p K L DKun tΓ := by
    intro γ
    have h1 := ha γ
    rw [actQ_mk] at h1
    have h2 : Submodule.Quotient.mk (s.u γ - (actA p K L DKun tΓ hstab γ a - a)) =
        (0 : quotientΛ p K L DKun tΓ) := by
      rw [hmk, hmk, h1]
      exact sub_self _
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  -- the residual cocycle
  have hres_coc : ∀ γ δ, (s.u (γ * δ) - (actA p K L DKun tΓ hstab (γ * δ) a - a)) =
      (s.u γ - (actA p K L DKun tΓ hstab γ a - a)) +
        actA p K L DKun tΓ hstab γ (s.u δ - (actA p K L DKun tΓ hstab δ a - a)) := by
    intro γ δ
    apply Subtype.ext
    show ((s.u (γ * δ) - (actA p K L DKun tΓ hstab (γ * δ) a - a) :
        ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) = _
    rw [s.coc, actA_mul]
    simp only [Submodule.coe_sub, Submodule.coe_add, actA_apply]
    rw [map_sub, map_sub]
    abel
  set πL := ((uniformizerAbs p K L : ↥(OL p K L)) : L) with hπL
  have hπ0 : πL ≠ 0 := uniformizerAbs_ne_zero p K L
  refine ⟨a, ⟨fun γ => ⟨πL⁻¹ • ((s.u γ - (actA p K L DKun tΓ hstab γ a - a)) :
    ↥(latticeΛP p K L DKun tΓ)).1, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨z, hz, hz'⟩ := mem_piLatticeΛP p K L DKun tΓ (mem_piLatA p K L DKun tΓ |>.mp (hres γ))
    have hz0 : πL⁻¹ • ((s.u γ - (actA p K L DKun tΓ hstab γ a - a)) :
        ↥(latticeΛP p K L DKun tΓ)).1 = z := by
      rw [hz', inv_smul_smul₀ hπ0]
    rw [hz0]
    exact hz
  · intro γ δ
    apply Subtype.ext
    show πL⁻¹ • ((s.u (γ * δ) - (actA p K L DKun tΓ hstab (γ * δ) a - a)) :
        ↥(latticeΛP p K L DKun tΓ)).1 = _
    rw [hres_coc]
    show πL⁻¹ • (((s.u γ - (actA p K L DKun tΓ hstab γ a - a)) +
        actA p K L DKun tΓ hstab γ (s.u δ - (actA p K L DKun tΓ hstab δ a - a))) :
        ↥(latticeΛP p K L DKun tΓ)).1 = _
    rw [Submodule.coe_add, actA_apply, smul_add]
    show πL⁻¹ • (s.u γ - (actA p K L DKun tΓ hstab γ a - a)).1 +
        πL⁻¹ • conjAct p K L DKun tΓ γ (s.u δ - (actA p K L DKun tΓ hstab δ a - a)).1 = _
    rw [← conjAct_smul_piInv p K L DKun hL hinj tΓ htΓ_semi γ]
    rfl
  · show @Continuous (ΓK p K) ↥(latticeΛP p K L DKun tΓ) _ (topΛ p K L DKun hinj tΓ) _
    letI := normedFieldL p L hinj
    have hA : Continuous fun γ : ΓK p K =>
        ((actA p K L DKun tΓ hstab γ a : ↥(latticeΛP p K L DKun tΓ)) :
          Fin (Module.finrank L DKun) → L) := by
      have h2 := htΓ_contP a.1
      show Continuous fun γ : ΓK p K => (actA p K L DKun tΓ hstab γ a).1
      exact h2
    have hsub : Continuous fun γ : ΓK p K =>
        (s.u γ - (actA p K L DKun tΓ hstab γ a - a) : ↥(latticeΛP p K L DKun tΓ)).1 := by
      have h1 : Continuous fun γ : ΓK p K => (s.u γ).1 := hscont.subtype_val
      show Continuous fun γ : ΓK p K => (s.u γ).1 - ((actA p K L DKun tΓ hstab γ a).1 - a.1)
      exact (h1.sub (hA.sub continuous_const))
    have h3 : Continuous fun γ : ΓK p K =>
        πL⁻¹ • (s.u γ - (actA p K L DKun tΓ hstab γ a - a) : ↥(latticeΛP p K L DKun tΓ)).1 :=
      (continuous_const_smul πL⁻¹).comp hsub
    exact h3.subtype_mk _

/-- The successive-approximation sequence of cocycles. -/
noncomputable def saSeq
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) :
    ℕ → CocycleΛ p K L DKun hinj tΓ hstab :=
  fun n => Nat.rec (motive := fun _ => CocycleΛ p K L DKun hinj tΓ hstab) s₀
    (fun n ih => (saStep p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP ih).2) n

/-- The mod-π witnesses along the sequence. -/
noncomputable def saA
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) (n : ℕ) :
    ↥(latticeΛP p K L DKun tΓ) :=
  (saStep p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
    (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n)).1

/-- The partial sums of the coboundary approximants. -/
noncomputable def saSum
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) (n : ℕ) :
    ↥(latticeΛP p K L DKun tΓ) :=
  ∑ i ∈ Finset.range n,
    ((uniformizerAbs p K L) ^ i : ↥(OL p K L)) •
      saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i

/-- The next cocycle in the sequence: `uₙ₊₁ γ = π⁻¹ • (uₙ γ - (γ·aₙ - aₙ))`. -/
theorem saSeq_succ_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) (n : ℕ) (γ : ΓK p K) :
    (((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ (n + 1)).u γ :
        ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹ •
        (((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ -
          (actA p K L DKun tΓ hstab γ
            (saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n) -
            saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n)) :
          ↥(latticeΛP p K L DKun tΓ)).1 := by
  unfold saSeq saA saStep
  rfl

/-- The residual identity: `u γ - (γ·sₙ - sₙ) = πⁿ • uₙ γ`. -/
theorem sa_residual
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) (n : ℕ) (γ : ΓK p K) :
    s₀.u γ - (actA p K L DKun tΓ hstab γ
        (saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n) -
        (saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n)) =
      ((uniformizerAbs p K L) ^ n : ↥(OL p K L)) •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ) := by
  induction n with
  | zero =>
    rw [saSum, Finset.sum_range_zero, map_zero, sub_self, sub_zero, pow_zero, one_smul]
    rfl
  | succ k ih =>
    have hA : saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k =
        (saStep p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
          (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k)).1 := rfl
    have hU : (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ (k + 1)).u γ =
        ((saStep p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
          (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k)).2).u γ := rfl
    set a := saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k with ha
    set uk := (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k).u with huk
    set uk1 := (saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ (k + 1)).u with huk1
    set sk := saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k with hsk
    set sk1 := saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ (k + 1) with hsk1
    have hsum : sk1 = sk + ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a := by
      rw [hsk1, hsk]
      show (∑ i ∈ Finset.range (k + 1), ((uniformizerAbs p K L) ^ i : ↥(OL p K L)) •
          saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i) =
        saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ k +
          ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a
      rw [Finset.sum_range_succ]
      rfl
    -- the key step: `π • uk1 γ = uk γ - (γ·a - a)`
    have hstep : ((uniformizerAbs p K L : ↥(OL p K L)) • uk1 γ) =
        uk γ - (actA p K L DKun tΓ hstab γ a - a) := by
      apply Subtype.ext
      show (((uniformizerAbs p K L : ↥(OL p K L)) • uk1 γ) :
          ↥(latticeΛP p K L DKun tΓ)).1 = _
      rw [Submodule.coe_smul]
      show ((uniformizerAbs p K L : ↥(OL p K L)) : L) • (uk1 γ).1 = _
      rw [huk1, saSeq_succ_val]
      rw [smul_inv_smul₀ (uniformizerAbs_ne_zero p K L)]
    -- assemble
    rw [hsum]
    show s₀.u γ - (actA p K L DKun tΓ hstab γ
        (sk + ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a) -
        (sk + ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a)) = _
    rw [map_add, actA_smul_pipow p K L DKun hL hinj tΓ htΓ_semi hstab γ k a]
    rw [show s₀.u γ - (actA p K L DKun tΓ hstab γ sk +
        ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • actA p K L DKun tΓ hstab γ a -
        (sk + ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a)) =
        (s₀.u γ - (actA p K L DKun tΓ hstab γ sk - sk)) -
        (((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • actA p K L DKun tΓ hstab γ a -
        ((uniformizerAbs p K L) ^ k : ↥(OL p K L)) • a) from by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_add, actA_apply, Submodule.coe_smul]
      abel]
    rw [ih]
    rw [pow_succ, mul_smul, hstep, smul_sub, smul_sub]

/-- Sums of ultrametric-bounded terms are bounded by the common bound. -/
theorem norm_sum_le_of_forall_le {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (s : Finset ι) (f : ι → X) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  letI := Classical.decEq ι
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, norm_zero]
    exact hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The lattice is closed in `L^d`. -/
theorem isClosed_latticeΛP
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun) :
    letI := normedFieldL p L hinj
    IsClosed (↑(latticeΛP p K L DKun tΓ) : Set (Fin (Module.finrank L DKun) → L)) := by
  letI := normedFieldL p L hinj
  have h := AddSubgroup.isClosed_of_isOpen (latticeΛP p K L DKun tΓ).toAddSubgroup
    (G := Fin (Module.finrank L DKun) → L) ?_
  · rwa [Submodule.coe_toAddSubgroup] at h
  · rw [Submodule.coe_toAddSubgroup]
    exact isOpen_latticeΛP p K L DKun hL hinj tΓ

/-- The value of the partial sums, coordinatewise. -/
theorem saSum_apply
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) (n : ℕ) :
    letI := normedFieldL p L hinj
    ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
        ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) =
      fun j => ∑ i ∈ Finset.range n, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
        ((saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
          ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j := by
  letI := normedFieldL p L hinj
  funext j
  show (∑ i ∈ Finset.range n, ((uniformizerAbs p K L) ^ i : ↥(OL p K L)) •
      saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
      ↥(latticeΛP p K L DKun tΓ)).1 j = _
  rw [Submodule.coe_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  show ((((uniformizerAbs p K L) ^ i : ↥(OL p K L)) •
      saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
      ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j = _
  rw [Submodule.coe_smul, Pi.smul_apply]
  rw [show ((uniformizerAbs p K L ^ i : ↥(OL p K L)) •
      (((saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
        ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j)) =
      (((uniformizerAbs p K L ^ i : ↥(OL p K L))) : L) •
        (((saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
          ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j) from rfl]
  rw [smul_eq_mul, uniformizerAbs_pow_val]

/-- The partial sums are Cauchy in `L^d`. -/
theorem saSum_cauchy
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (s₀ : CocycleΛ p K L DKun hinj tΓ hstab) :
    letI := normedFieldL p L hinj
    CauchySeq fun n => ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
      ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) := by
  letI := normedFieldL p L hinj
  letI := isUltrametricDistL p L hinj
  obtain ⟨B, hB0, hB⟩ := latticeΛP_bounded p K L DKun hinj tΓ htΓ_contP
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'def
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hpow : Filter.Tendsto (fun n => q' ^ n * B) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h1 := h0.mul_const B
    rw [zero_mul] at h1
    exact h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
  -- the tail bound: for `n ≤ m`, `‖s̃ m − s̃ n‖ ≤ q' ^ n * B`
  have htail : ∀ m n : ℕ, n ≤ m →
      ‖((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ m :
          ↥(latticeΛP p K L DKun tΓ)) -
        (saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L)‖ ≤
        q' ^ n * B := by
    intro m n hnm
    have hdiff : ∀ j, ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ m :
          ↥(latticeΛP p K L DKun tΓ)) -
        (saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) :
          Fin (Module.finrank L DKun) → L) j =
        ∑ i ∈ Finset.Ico n m, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
          ((saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
            ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j := by
      intro j
      rw [Pi.sub_apply, saSum_apply p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP,
        saSum_apply p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP]
      rw [Finset.sum_Ico_eq_sub _ hnm]
    -- norm is sup of coordinate norms
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hB0)]
    intro j
    rw [hdiff j]
    refine norm_sum_le_of_forall_le _ _ _ (mul_nonneg (pow_nonneg hq0.le _) hB0) ?_
    intro i hi
    have hi' : n ≤ i := (Finset.mem_Ico.mp hi).1
    rw [norm_mul, norm_pow, ← hq'def]
    calc q' ^ i * ‖((saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ i :
          ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) j‖
        ≤ q' ^ i * B := mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm _ j).trans (hB _ (saA p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ
            htΓ_contP s₀ i).2)) (pow_nonneg hq0.le _)
      _ ≤ q' ^ n * B := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0.le hq1.le hi') hB0
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total n m with hnm | hmn
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt (htail m n hnm) (by
      have := hN n hn
      rwa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hB0)] at this)
  · rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (htail n m hmn) (by
      have := hN m hm
      rwa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hB0)] at this)

/-- **H¹_cont(Γ, Λ) = 0**: every continuous cocycle into the lattice is a coboundary.
(Brinon–Conrad's successive approximation.) -/
theorem exists_coboundary_lattice
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (u : ΓK p K → ↥(latticeΛP p K L DKun tΓ))
    (hu_coc : ∀ γ δ, u (γ * δ) = u γ + actA p K L DKun tΓ hstab γ (u δ))
    (hu_cont : letI := normedFieldL p L hinj; Continuous u) :
    ∃ s : ↥(latticeΛP p K L DKun tΓ), ∀ γ, u γ = actA p K L DKun tΓ hstab γ s - s := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  obtain ⟨B, hB0, hB⟩ := latticeΛP_bounded p K L DKun hinj tΓ htΓ_contP
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'def
  -- the initial cocycle, bundled
  have hucont' : @Continuous (ΓK p K) ↥(latticeΛP p K L DKun tΓ) _
      (topΛ p K L DKun hinj tΓ) u := hu_cont
  set s₀ : CocycleΛ p K L DKun hinj tΓ hstab := ⟨u, hu_coc, hucont'⟩ with hs₀
  -- the limit of the partial sums
  obtain ⟨slim, hlim⟩ := cauchySeq_tendsto_of_complete (saSum_cauchy p K L DKun hL hinj tΓ
    htΓ_semi hstab hstabπ htΓ_contP s₀)
  have hmem : slim ∈ latticeΛP p K L DKun tΓ := by
    apply (isClosed_latticeΛP p K L DKun hL hinj tΓ).mem_of_tendsto hlim
    exact Filter.Eventually.of_forall fun n =>
      (saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).2
  refine ⟨⟨slim, hmem⟩, fun γ => ?_⟩
  apply Subtype.ext
  show ((s₀.u γ : ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) = _
  -- the key limit argument
  have key : ∀ n, ((s₀.u γ : ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) =
      (conjAct p K L DKun tΓ γ ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
          s₀ n : ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L) -
        ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L)) +
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
          ↥(latticeΛP p K L DKun tΓ)).1 := by
    intro n
    have h := sa_residual p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n γ
    apply_fun (fun x : ↥(latticeΛP p K L DKun tΓ) =>
      (x : Fin (Module.finrank L DKun) → L)) at h
    -- h : ↑(u γ − (γ·sₙ − sₙ)) = ↑(πⁿ • uₙ γ)
    rw [Submodule.coe_sub, Submodule.coe_sub, actA_apply, Submodule.coe_smul] at h
    rw [show (((uniformizerAbs p K L) ^ n : ↥(OL p K L)) •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
          ↥(latticeΛP p K L DKun tΓ)).1) =
        (((uniformizerAbs p K L ^ n : ↥(OL p K L))) : L) •
          ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
            ↥(latticeΛP p K L DKun tΓ)).1 from rfl] at h
    rw [uniformizerAbs_pow_val] at h
    -- rearrange: u γ = (γ·sₙ − sₙ) + πⁿ • uₙ γ
    have h' := sub_eq_iff_eq_add.mp h
    rw [add_comm] at h'
    exact h'
  have htendsto : Filter.Tendsto (fun n =>
      (conjAct p K L DKun tΓ γ ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
          s₀ n : ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L) -
        ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L)) +
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
          ↥(latticeΛP p K L DKun tΓ)).1) Filter.atTop
      (𝓝 (conjAct p K L DKun tΓ γ slim - slim + 0)) := by
    apply Filter.Tendsto.add
    · apply Filter.Tendsto.sub
      · exact ((conjAct_self_continuous p K L DKun hL hinj tΓ htΓ_semi γ).tendsto slim).comp hlim
      · exact hlim
    · have hlim' : Filter.Tendsto (fun n => q' ^ n * B) Filter.atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const B
        rwa [zero_mul] at h
      refine squeeze_zero_norm (a := fun n => q' ^ n * B) ?_ hlim'
      intro n
      calc ‖(((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n) •
            ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
              ↥(latticeΛP p K L DKun tΓ)).1‖
          ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n‖ *
            ‖((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
              ↥(latticeΛP p K L DKun tΓ)).1‖ := norm_smul_le _ _
        _ = q' ^ n * ‖((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
              ↥(latticeΛP p K L DKun tΓ)).1‖ := by rw [norm_pow, hq'def]
        _ ≤ q' ^ n * B := mul_le_mul_of_nonneg_left
          (hB _ ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ).2)
          (pow_nonneg hq0.le _)
  rw [add_zero] at htendsto
  -- the sequence is constantly `↑(s₀.u γ)`
  have hconst : Filter.Tendsto (fun n =>
      (conjAct p K L DKun tΓ γ ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
          s₀ n : ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L) -
        ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L)) +
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
          ↥(latticeΛP p K L DKun tΓ)).1) Filter.atTop
      (𝓝 (((s₀.u γ : ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L))) := by
    rw [show (fun n => (conjAct p K L DKun tΓ γ ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab
          hstabπ htΓ_contP s₀ n : ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L) -
        ((saSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n :
          ↥(latticeΛP p K L DKun tΓ)) : Fin _ → L)) +
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n •
        ((saSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP s₀ n).u γ :
          ↥(latticeΛP p K L DKun tΓ)).1) =
        fun _ => ((s₀.u γ : ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L)
      from funext fun n => (key n).symm]
    exact tendsto_const_nhds
  have hfin := tendsto_nhds_unique hconst htendsto
  -- conclude: `(u γ).1 = conjAct γ slim − slim`, i.e. `u γ = γ·s − s` in `Λ`
  show ((s₀.u γ : ↥(latticeΛP p K L DKun tΓ)) : Fin (Module.finrank L DKun) → L) =
    conjAct p K L DKun tΓ γ slim - slim
  exact hfin

/-- **Fixed lifts exist**: the map `Λ^Γ → (Λ/πΛ)^Γ` is surjective
(connecting map + `H¹_cont(Γ, Λ) = 0`). -/
theorem exists_fixed_lift
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (x : ↥(latticeΛP p K L DKun tΓ))
    (hx : ∀ γ, actQ p K L DKun tΓ hstab hstabπ γ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x) :
    ∃ y : ↥(latticeΛP p K L DKun tΓ),
      (∀ γ, actA p K L DKun tΓ hstab γ y = y) ∧
      (Submodule.Quotient.mk y : quotientΛ p K L DKun tΓ) = Submodule.Quotient.mk x := by
  letI := normedFieldL p L hinj
  classical
  set πL := ((uniformizerAbs p K L : ↥(OL p K L)) : L) with hπL
  have hπ0 : πL ≠ 0 := uniformizerAbs_ne_zero p K L
  have hmem : ∀ γ, actA p K L DKun tΓ hstab γ x - x ∈ piLatA p K L DKun tΓ :=
    fun γ => (Submodule.Quotient.eq _).mp (hx γ)
  -- the connecting cocycle `u γ = π⁻¹ (γ·x − x)`
  have hmemL : ∀ γ, (actA p K L DKun tΓ hstab γ x - x : ↥(latticeΛP p K L DKun tΓ)).1 ∈
      piLatticeΛP p K L DKun tΓ := fun γ => (mem_piLatA p K L DKun tΓ).mp (hmem γ)
  set u : ΓK p K → ↥(latticeΛP p K L DKun tΓ) :=
    fun γ => ⟨πL⁻¹ • (actA p K L DKun tΓ hstab γ x - x :
      ↥(latticeΛP p K L DKun tΓ)).1, by
      obtain ⟨z, hz, hz'⟩ := mem_piLatticeΛP p K L DKun tΓ (hmemL γ)
      have hz0 : πL⁻¹ • (actA p K L DKun tΓ hstab γ x - x :
          ↥(latticeΛP p K L DKun tΓ)).1 = z := by
        rw [hz', inv_smul_smul₀ hπ0]
      rw [hz0]
      exact hz⟩ with hu
  -- `π • u γ = γ·x − x`
  have hu_spec : ∀ γ, ((uniformizerAbs p K L : ↥(OL p K L)) • u γ) =
      actA p K L DKun tΓ hstab γ x - x := by
    intro γ
    apply Subtype.ext
    show (((uniformizerAbs p K L : ↥(OL p K L)) • u γ) :
        ↥(latticeΛP p K L DKun tΓ)).1 = _
    rw [Submodule.coe_smul]
    show πL • (u γ).1 = _
    rw [hu]
    show πL • (πL⁻¹ • (actA p K L DKun tΓ hstab γ x - x :
        ↥(latticeΛP p K L DKun tΓ)).1) = _
    rw [smul_inv_smul₀ hπ0]
  -- the same, at the `L^d`-level
  have hu_spec_L : ∀ γ', πL • (u γ').1 =
      ((actA p K L DKun tΓ hstab γ' x - x : ↥(latticeΛP p K L DKun tΓ)) :
        Fin (Module.finrank L DKun) → L) := by
    intro γ'
    have h : ((uniformizerAbs p K L : ↥(OL p K L)) • u γ').1 =
        (actA p K L DKun tΓ hstab γ' x - x).1 := by
      rw [hu_spec γ']
    rw [Submodule.coe_smul] at h
    show πL • (u γ').1 = _
    rw [show πL • (u γ').1 = ((uniformizerAbs p K L : ↥(OL p K L)) • (u γ').1) from rfl]
    exact h
  -- `u` is a cocycle
  have hu_coc : ∀ γ δ, u (γ * δ) = u γ + actA p K L DKun tΓ hstab γ (u δ) := by
    intro γ δ
    apply Subtype.ext
    have cancel : ∀ A B : Fin (Module.finrank L DKun) → L, πL • A = πL • B → A = B := by
      intro A B h
      have hA : A = πL⁻¹ • (πL • A) := (inv_smul_smul₀ hπ0 A).symm
      have hB : B = πL⁻¹ • (πL • B) := (inv_smul_smul₀ hπ0 B).symm
      rw [hA, hB, h]
    apply cancel
    rw [hu_spec_L]
    rw [Submodule.coe_add, actA_apply, smul_add, hu_spec_L]
    rw [show πL • conjAct p K L DKun tΓ γ ((u δ).1) =
        conjAct p K L DKun tΓ γ (πL • ((u δ).1)) from by
      rw [conjAct_semilinear p K L DKun hL hinj tΓ htΓ_semi γ πL (u δ).1]
      rw [show quotientActLAut p K L hL hinj γ πL = πL from
        quotientActLAut_uniformizer p K L hL hinj γ]]
    rw [hu_spec_L]
    simp only [Submodule.coe_sub, actA_apply]
    rw [map_sub, ← conjAct_mul]
    abel
  -- `u` is continuous
  have hu_cont : Continuous u := by
    rw [hu]
    have hA : Continuous fun γ : ΓK p K =>
        ((actA p K L DKun tΓ hstab γ x : ↥(latticeΛP p K L DKun tΓ)) :
          Fin (Module.finrank L DKun) → L) := by
      show Continuous fun γ : ΓK p K => (actA p K L DKun tΓ hstab γ x).1
      exact htΓ_contP x.1
    have hsub : Continuous fun γ : ΓK p K =>
        (actA p K L DKun tΓ hstab γ x - x : ↥(latticeΛP p K L DKun tΓ)).1 := by
      show Continuous fun γ : ΓK p K => (actA p K L DKun tΓ hstab γ x).1 - x.1
      exact hA.sub continuous_const
    have h3 : Continuous fun γ : ΓK p K =>
        πL⁻¹ • (actA p K L DKun tΓ hstab γ x - x : ↥(latticeΛP p K L DKun tΓ)).1 :=
      (continuous_const_smul πL⁻¹).comp hsub
    exact h3.subtype_mk _
  obtain ⟨t, ht⟩ := exists_coboundary_lattice p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ
    htΓ_contP u hu_coc hu_cont
  -- `y := x − π • t` is fixed and congruent to `x`
  refine ⟨x - (uniformizerAbs p K L) • t, fun γ => ?_, ?_⟩
  · -- fixed: γ·(x − π t) = γ·x − (γ·x − x) − π·t = x − π·t
    have h2 : actA p K L DKun tΓ hstab γ t = u γ + t :=
      sub_eq_iff_eq_add.mp (ht γ).symm
    show actA p K L DKun tΓ hstab γ (x - (uniformizerAbs p K L) • t) =
      x - (uniformizerAbs p K L) • t
    rw [map_sub, actA_smul_pi p K L DKun hL hinj tΓ htΓ_semi hstab γ t, h2, smul_add, hu_spec]
    rw [sub_add_eq_sub_sub, sub_sub_self]
  · -- congruence: `y − x = −(π • t) ∈ πΛ`
    rw [Submodule.Quotient.eq]
    show (x - (uniformizerAbs p K L) • t) - x ∈ piLatA p K L DKun tΓ
    have hneg : (x - (uniformizerAbs p K L) • t) - x = -((uniformizerAbs p K L) • t) := by
      apply Subtype.ext
      show (((x - (uniformizerAbs p K L) • t) - x : ↥(latticeΛP p K L DKun tΓ)) :
          Fin (Module.finrank L DKun) → L) = _
      simp only [Submodule.coe_sub, Submodule.coe_smul]
      show (x : ↥(latticeΛP p K L DKun tΓ)).1 -
          (((uniformizerAbs p K L : ↥(OL p K L)) : L) • (t :
            ↥(latticeΛP p K L DKun tΓ)).1) - (x : ↥(latticeΛP p K L DKun tΓ)).1 =
        (-((uniformizerAbs p K L : ↥(OL p K L)) • t : ↥(latticeΛP p K L DKun tΓ))).1
      rw [Submodule.coe_neg]
      abel
    rw [hneg]
    apply neg_mem
    rw [mem_piLatA]
    show (((uniformizerAbs p K L : ↥(OL p K L)) • t : ↥(latticeΛP p K L DKun tΓ)) :
        Fin (Module.finrank L DKun) → L) ∈ _
    rw [Submodule.coe_smul]
    exact smul_mem_piLatticeΛP p K L DKun tΓ t.2

end SuccessiveApprox

section Spanning

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Ω p)) [FiniteDimensional ℚ_[p] K]
variable (L : Type*) [Field L] [Algebra ↥K L] [Algebra L ℂ_[p]] [IsScalarTower ↥K L ℂ_[p]]
variable (DKun : Type*) [AddCommGroup DKun] [Module L DKun] [Module.Finite L DKun]
variable (tΓ : ΓK p K →* AddAut DKun)

/-- **Finite fixed span**: there is a finite set of `Γ`-fixed classes spanning `Λ/πΛ`
over `kΩ` (via M2 descent + finite generation). -/
theorem exists_finite_fixed_span
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v) :
    ∃ F : Finset (quotientΛ p K L DKun tΓ),
      (∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p, actGalQ p K L DKun tΓ hstab hstabπ τ m = m) ∧
      letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤ := by
  letI := normedFieldL p L hinj
  letI := moduleKΩ p K L DKun hL tΓ
  letI := moduleKOf p K L DKun hL tΓ
  letI := towerKΩ p K L DKun hL tΓ
  letI := moduleFinite_quotientΛ p K L DKun tΓ hL hinj htΓ_contP
  classical
  letI := moduleKΩ p K L DKun hL tΓ
  letI := moduleKOf p K L DKun hL tΓ
  letI := towerKΩ p K L DKun hL tΓ
  letI := moduleFinite_quotientΛ p K L DKun tΓ hL hinj htΓ_contP
  -- M2: the descent map is bijective
  have hbij := NT0118Descent.infinite_discrete_descent_bijective
    (actGalQ p K L DKun tΓ hstab hstabπ)
    (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)
    (actGalQ_one p K L DKun tΓ hstab hstabπ)
    (actGalQ_mul p K L DKun tΓ hstab hstabπ)
    (actGalQ_stab_open p K L DKun tΓ hL hinj hstab hstabπ htΓ_contP)
  -- the fixed classes span `Q` over `kΩ`
  have htop : Submodule.span (kΩ p)
      (Set.range fun m : ↥(NT0118Descent.fixedSubmodule (actGalQ p K L DKun tΓ hstab hstabπ)
        (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)) =>
        (m : quotientΛ p K L DKun tΓ)) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨s, hs⟩ := hbij.2 q
    rw [← hs]
    clear hs
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul a m =>
      rw [NT0118Descent.descentMap_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self m))
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  -- a finite spanning set of `Q` over `kΩ` from finite generation
  obtain ⟨T, hT⟩ := Module.finite_def.mp (moduleFinite_quotientΛ p K L DKun tΓ hL hinj htΓ_contP)
  -- each `t ∈ T` needs only finitely many fixed classes
  have hfin : ∀ t : ↥T, ∃ Ft : Finset (quotientΛ p K L DKun tΓ),
      (↑Ft ⊆ Set.range fun m : ↥(NT0118Descent.fixedSubmodule (actGalQ p K L DKun tΓ hstab hstabπ)
          (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)) =>
        (m : quotientΛ p K L DKun tΓ)) ∧
      (t.1 : quotientΛ p K L DKun tΓ) ∈ Submodule.span (kΩ p) ↑Ft := by
    intro t
    have hmem : (t.1 : quotientΛ p K L DKun tΓ) ∈ Submodule.span (kΩ p)
        (Set.range fun m : ↥(NT0118Descent.fixedSubmodule (actGalQ p K L DKun tΓ hstab hstabπ)
          (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)) =>
          (m : quotientΛ p K L DKun tΓ)) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨Ft, hFt1, hFt3⟩ := Submodule.mem_span_finite_of_mem_span hmem
    exact ⟨Ft, hFt1, hFt3⟩
  choose Ft hFt1 hFt2 using hfin
  -- collect
  refine ⟨T.attach.biUnion Ft, ?_, ?_⟩
  · intro m hm τ
    rw [Finset.mem_biUnion] at hm
    obtain ⟨t, ht, hm⟩ := hm
    obtain ⟨m', hm'⟩ := hFt1 t hm
    subst hm'
    exact (NT0118Descent.mem_fixedSubmodule (actGalQ p K L DKun tΓ hstab hstabπ)
      (actGalQ_semilinear p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ)).mp m'.2 τ
  · apply top_unique
    rw [← hT]
    apply Submodule.span_le.mpr
    intro q hq
    exact SetLike.le_def.mp
      (Submodule.span_mono (fun x hx =>
        Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, hx⟩))
      (hFt2 ⟨q, hq⟩)

/-- The chosen lattice preimage of a class. -/
noncomputable def mkPreimage
    (tΓ : ΓK p K →* AddAut DKun) (q : quotientΛ p K L DKun tΓ) :
    ↥(latticeΛP p K L DKun tΓ) :=
  Classical.choose (Submodule.mkQ_surjective (piLatA p K L DKun tΓ) q)

/-- The preimage projects to the class. -/
theorem mkPreimage_mk
    (tΓ : ΓK p K →* AddAut DKun) (q : quotientΛ p K L DKun tΓ) :
    (Submodule.Quotient.mk (mkPreimage p K L DKun tΓ q) : quotientΛ p K L DKun tΓ) = q := by
  have h := Classical.choose_spec (Submodule.mkQ_surjective (piLatA p K L DKun tΓ) q)
  rw [Submodule.mkQ_apply] at h
  exact h

/-- The preimage of a Γ-fixed class is Γ-fixed modulo `πΛ`. -/
theorem mkPreimage_fixed_of_fixed
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (m : ↥F) (γ : ΓK p K) :
    actQ p K L DKun tΓ hstab hstabπ γ
      (Submodule.Quotient.mk (mkPreimage p K L DKun tΓ m.1)) =
      (Submodule.Quotient.mk (mkPreimage p K L DKun tΓ m.1) : quotientΛ p K L DKun tΓ) := by
  rw [mkPreimage_mk]
  have h2 := hFfix m.1 m.2 ((ΓEquivGal p K) γ)
  show actQ p K L DKun tΓ hstab hstabπ γ m.1 = m.1
  rw [show actQ p K L DKun tΓ hstab hstabπ γ m.1 =
      actGalQ p K L DKun tΓ hstab hstabπ ((ΓEquivGal p K) γ) m.1 from by
    conv_lhs => rw [← MulEquiv.symm_apply_apply (ΓEquivGal p K) γ]
    rfl]
  exact h2

/-- The fixed lift of a fixed class. -/
noncomputable def fixedLift
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m) :
    ↥F → ↥(latticeΛP p K L DKun tΓ) :=
  fun m => (exists_fixed_lift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
    (mkPreimage p K L DKun tΓ m.1)
    (mkPreimage_fixed_of_fixed p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ F hFfix m)).choose

/-- The fixed lift is twist-fixed. -/
theorem fixedLift_fixed
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (m : ↥F) (γ : ΓK p K) :
    actA p K L DKun tΓ hstab γ (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP
      F hFfix m) =
      fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix m := by
  exact (exists_fixed_lift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
    (mkPreimage p K L DKun tΓ m.1)
    (mkPreimage_fixed_of_fixed p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ F hFfix m)
    ).choose_spec.1 γ

/-- The fixed lift projects to the class. -/
theorem fixedLift_mk
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (m : ↥F) :
    (Submodule.Quotient.mk (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP
      F hFfix m) : quotientΛ p K L DKun tΓ) = m.1 := by
  exact ((exists_fixed_lift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
    (mkPreimage p K L DKun tΓ m.1)
    (mkPreimage_fixed_of_fixed p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ F hFfix m)
    ).choose_spec.2.trans (mkPreimage_mk p K L DKun tΓ m.1))

/-- The `kΩ`-coefficients of a class in the span of `F`. -/
noncomputable def coeffΩ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (q : quotientΛ p K L DKun tΓ) : ↥F → kΩ p := by
  letI := moduleKΩ p K L DKun hL tΓ
  have hq : q ∈ Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) := by
    rw [hFspan]
    exact Submodule.mem_top
  exact Classical.choose (Submodule.mem_span_finset'.mp hq)

/-- The coefficient representation. -/
theorem coeffΩ_spec
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (q : quotientΛ p K L DKun tΓ) :
    letI := moduleKΩ p K L DKun hL tΓ
    q = ∑ j : ↥F, (coeffΩ p K L DKun tΓ hL F hFspan q j) • (j : ↥F).1 := by
  letI := moduleKΩ p K L DKun hL tΓ
  have hq : q ∈ Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) := by
    rw [hFspan]
    exact Submodule.mem_top
  exact (Classical.choose_spec (Submodule.mem_span_finset'.mp hq)).symm

/-- The `O_L`-lift of the coefficients. -/
noncomputable def aOf
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) : ↥(OL p K L) :=
  Classical.choose (θLAbs_surjective p K L hL
    (coeffΩ p K L DKun tΓ hL F hFspan (Submodule.Quotient.mk x) j))

/-- The residue of `aOf`. -/
theorem aOf_spec
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (tΓ : ΓK p K →* AddAut DKun)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    θLAbs p K L (aOf p K L DKun hL tΓ F hFspan x j) =
      coeffΩ p K L DKun tΓ hL F hFspan (Submodule.Quotient.mk x) j :=
  Classical.choose_spec (θLAbs_surjective p K L hL _)

/-- One step of the spanning iteration. -/
noncomputable def spanStep
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤) :
    ↥(latticeΛP p K L DKun tΓ) → ↥(latticeΛP p K L DKun tΓ) :=
  fun x => ⟨((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹ •
    (x - ∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) •
      (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)).1, by
    letI := normedFieldL p L hinj
    letI := moduleKΩ p K L DKun hL tΓ
    -- the residual is in `πΛ`: its class vanishes
    have hmk : ∀ x y : ↥(latticeΛP p K L DKun tΓ),
        (Submodule.Quotient.mk (x - y) : quotientΛ p K L DKun tΓ) =
        (Submodule.Quotient.mk x - Submodule.Quotient.mk y : quotientΛ p K L DKun tΓ) :=
      fun x y => Submodule.Quotient.mk_sub (piLatA p K L DKun tΓ)
    have hmk_smul : ∀ (a : ↥(OL p K L)) (y : ↥(latticeΛP p K L DKun tΓ)),
        (Submodule.Quotient.mk (a • y) : quotientΛ p K L DKun tΓ) =
        a • (Submodule.Quotient.mk y : quotientΛ p K L DKun tΓ) :=
      fun a y => rfl
    have hmksum : ∀ (s : Finset ↥F) (f : ↥F → ↥(latticeΛP p K L DKun tΓ)),
        (Submodule.Quotient.mk (∑ j ∈ s, f j) : quotientΛ p K L DKun tΓ) =
        ∑ j ∈ s, (Submodule.Quotient.mk (f j) : quotientΛ p K L DKun tΓ) := by
      intro s f
      letI := Classical.decEq ↥F
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        show (Submodule.Quotient.mk (0 : ↥(latticeΛP p K L DKun tΓ)) :
            quotientΛ p K L DKun tΓ) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (zero_mem _)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [Submodule.Quotient.mk_add]
        rw [ih]
    have hzero : (Submodule.Quotient.mk (x - ∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) •
        (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) :
        quotientΛ p K L DKun tΓ) = 0 := by
      rw [hmk]
      rw [hmksum]
      rw [show (∑ j ∈ (Finset.univ : Finset ↥F), (Submodule.Quotient.mk
          ((aOf p K L DKun hL tΓ F hFspan x j) •
            (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) :
          quotientΛ p K L DKun tΓ)) =
          ∑ j : ↥F, (coeffΩ p K L DKun tΓ hL F hFspan
            (Submodule.Quotient.mk x) j) • (j : ↥F).1 from by
        apply Finset.sum_congr rfl
        intro j _
        rw [hmk_smul]
        rw [smulKΩ_spec p K L DKun hL tΓ (aOf_spec p K L DKun hL tΓ F hFspan x j)]
        rw [fixedLift_mk p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j]]
      rw [← coeffΩ_spec p K L DKun tΓ hL F hFspan (Submodule.Quotient.mk x)]
      exact sub_self _
    -- conclude via `mk = 0 → ∈ πΛ`
    have hmem : (x - ∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) •
        (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) ∈
        piLatA p K L DKun tΓ :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨z, hz, hz'⟩ := mem_piLatticeΛP p K L DKun tΓ
      ((mem_piLatA p K L DKun tΓ).mp hmem)
    have hz0 : ((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹ •
        ((x - ∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) •
          (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) :
          ↥(latticeΛP p K L DKun tΓ)).1 = z := by
      rw [hz', inv_smul_smul₀ (uniformizerAbs_ne_zero p K L)]
    rw [hz0]
    exact hz⟩

/-- The spanning iteration sequence. -/
noncomputable def spanSeq
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) : ℕ → ↥(latticeΛP p K L DKun tΓ) :=
  fun n => Nat.rec (motive := fun _ => ↥(latticeΛP p K L DKun tΓ)) x
    (fun n ih => spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan ih) n

/-- The step relation: `x = Σ_j a_j • e_j + π • spanStep x`. -/
theorem spanStep_spec
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    x = (∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) •
        (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) +
      (uniformizerAbs p K L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP
        F hFfix hFspan x)     := by
  letI := normedFieldL p L hinj
  apply Subtype.ext
  have hsum : ((∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) : ↥(latticeΛP p K L DKun tΓ)).1 = ∑ j : ↥F, (((aOf p K L DKun hL tΓ F hFspan x j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
    rw [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    show (((aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j))).1 = (((aOf p K L DKun hL tΓ F hFspan x j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1
    rfl
  show (x : ↥(latticeΛP p K L DKun tΓ)).1 = ((∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) : ↥(latticeΛP p K L DKun tΓ)).1 + (((uniformizerAbs p K L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x)) : ↥(latticeΛP p K L DKun tΓ)).1
  rw [hsum]
  rw [show ((uniformizerAbs p K L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x)).1 = (((uniformizerAbs p K L : ↥(OL p K L)) : L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x).1) from by
    rw [Submodule.coe_smul]
    rfl]
  show (x : ↥(latticeΛP p K L DKun tΓ)).1 = (∑ j : ↥F, (((aOf p K L DKun hL tΓ F hFspan x j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) +
      (((uniformizerAbs p K L : ↥(OL p K L)) : L) • (((uniformizerAbs p K L : ↥(OL p K L)) : L)⁻¹ • ((x - (∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j))) : ↥(latticeΛP p K L DKun tΓ)).1))
  rw [smul_inv_smul₀ (uniformizerAbs_ne_zero p K L)]
  rw [show ((x - (∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j))) : ↥(latticeΛP p K L DKun tΓ)).1 = (x : ↥(latticeΛP p K L DKun tΓ)).1 - ((∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) : ↥(latticeΛP p K L DKun tΓ)).1 from Submodule.coe_sub (latticeΛP p K L DKun tΓ) _ _]
  rw [hsum]
  abel

/-- The `L`-valued partial sums of the spanning coefficients. -/
noncomputable def coeffSum
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) (n : ℕ) : L :=
  ∑ i ∈ Finset.range n, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
    (((aOf p K L DKun hL tΓ F hFspan
      (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x i) j) :
        ↥(OL p K L)) : L)

/-- The coefficient sums at `0`. -/
theorem coeffSum_zero
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x j 0 = 0 := by
  show (∑ i ∈ Finset.range 0, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
    (((aOf p K L DKun hL tΓ F hFspan
      (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x i) j) :
        ↥(OL p K L)) : L)) = 0
  rw [Finset.sum_range_zero]

/-- The coefficient sums step. -/
theorem coeffSum_succ
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) (k : ℕ) :
    coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x j (k + 1) =
      coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x j k +
        ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ k *
          (((aOf p K L DKun hL tΓ F hFspan
            (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x k) j) :
              ↥(OL p K L)) : L) := by
  show (∑ i ∈ Finset.range (k + 1), ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
    (((aOf p K L DKun hL tΓ F hFspan
      (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x i) j) :
        ↥(OL p K L)) : L)) = _
  rw [Finset.sum_range_succ]
  rfl

/-- The coefficient-sum coerced termwise over the fixed lifts. -/
theorem sum_coe_fixedLift
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (c : ↥F → ↥(OL p K L)) :
    letI := normedFieldL p L hinj
    ((∑ j : ↥F, (c j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j) : ↥(latticeΛP p K L DKun tΓ)).1) =
      ∑ j : ↥F, (((c j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
  letI := normedFieldL p L hinj
  rw [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  show (((c j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) : ↥(latticeΛP p K L DKun tΓ)).1 = (((c j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1
  rw [Submodule.coe_smul]
  rfl

/-- The step relation, valued in `L^d`. -/
theorem spanStep_spec_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    letI := normedFieldL p L hinj
    (x : ↥(latticeΛP p K L DKun tΓ)).1 =
      (∑ j : ↥F, (((aOf p K L DKun hL tΓ F hFspan x j) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) +
      (((uniformizerAbs p K L : ↥(OL p K L)) : L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x).1) := by
  letI := normedFieldL p L hinj
  letI := moduleKΩ p K L DKun hL tΓ
  have h0 := spanStep_spec p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x
  have h : (x : ↥(latticeΛP p K L DKun tΓ)).1 = (((∑ j : ↥F, (aOf p K L DKun hL tΓ F hFspan x j) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j)) + (uniformizerAbs p K L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x)) : ↥(latticeΛP p K L DKun tΓ)).1 :=
    congrArg Subtype.val h0
  rw [Submodule.coe_add, sum_coe_fixedLift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix, Submodule.coe_smul] at h
  rw [show ((uniformizerAbs p K L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x).1) =
      (((uniformizerAbs p K L : ↥(OL p K L)) : L) • (spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan x).1) from rfl] at h
  exact h




/-- The norm of a coefficient lift is at most `1`. -/
theorem aOf_norm_le
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    letI := normedFieldL p L hinj
    ‖(((aOf p K L DKun hL tΓ F hFspan (x) (j)) : ↥(OL p K L)) : L)‖ ≤ 1 := by
  letI := normedFieldL p L hinj
  exact (mem_OL_iff_norm_le_one p K L hinj _).mp (aOf p K L DKun hL tΓ F hFspan (x) (j)).2


/-- The partial sums of the spanning expansion, valued in `L^d`. -/
noncomputable def spanSum
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (n : ℕ) : Fin (Module.finrank L DKun) → L :=
  ∑ j : ↥F, (coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1


/-- The partial sums coincide with the `π`-power expansion. -/
theorem spanSum_eq_sum_pow
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (n : ℕ) :
    spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n) = ∑ i ∈ Finset.range n, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i •
      (∑ j : ↥F, (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) := by
  show ∑ j : ↥F, (∑ i ∈ Finset.range n, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
      (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 = _
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_smul)]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => mul_smul _ _ _))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => Finset.smul_sum.symm)]


/-- The full expansion of `x` after `n` spanning steps. -/
theorem spanSeq_iterate_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (n : ℕ) :
    (x : ↥(latticeΛP p K L DKun tΓ)).1 =
      spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n) + ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n • (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).1 := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    rw [show spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (0) = 0 from by
      show (∑ j : ↥F, (coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (0)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) = 0
      apply Finset.sum_eq_zero
      intro j _
      rw [coeffSum_zero p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
        hFspan x j, zero_smul]]
    rw [show spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (0) = x from rfl]
    exact (zero_add _).symm
  | succ k ih =>
    rw [spanSum_eq_sum_pow p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
        hFspan x (k + 1),
      Finset.sum_range_succ]
    rw [spanSum_eq_sum_pow p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan x k] at ih
    rw [show spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (k + 1) = spanStep p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (k)) from rfl]
    rw [spanStep_spec_val p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (k))] at ih
    rw [smul_add, ← mul_smul, ← pow_succ] at ih
    rw [ih]
    exact (add_assoc _ _ _).symm


/-- The coefficient sums are Cauchy in `L`. -/
theorem coeffSum_cauchy
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    letI := normedFieldL p L hinj
    CauchySeq fun n => coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n) := by
  letI := normedFieldL p L hinj
  letI := isUltrametricDistL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'def
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1) ε hε
  have htail : ∀ a b : ℕ, a ≤ b →
      ‖coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (b) - coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (a)‖ ≤ q' ^ a := by
    intro a b hab
    have hdiff : coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (b) - coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (a) =
        ∑ i ∈ Finset.Ico a b, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
          (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L) := by
      show (∑ i ∈ Finset.range b, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
          (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)) -
        (∑ i ∈ Finset.range a, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
          (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)) = _
      rw [← Finset.sum_Ico_eq_sub _ hab]
    rw [hdiff]
    refine norm_sum_le_of_forall_le _ _ _ (pow_nonneg hq0.le _) ?_
    intro i hi
    have hi' : a ≤ i := (Finset.mem_Ico.mp hi).1
    rw [norm_mul, norm_pow]
    calc q' ^ i * ‖(((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)‖
        ≤ q' ^ i * 1 := mul_le_mul_of_nonneg_left
          (aOf_norm_le p K L DKun hL hinj tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) j)
          (pow_nonneg hq0.le _)
      _ = q' ^ i := mul_one _
      _ ≤ q' ^ a := pow_le_pow_of_le_one hq0.le hq1.le hi'
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total n m with hnm | hmn
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt (htail n m hnm) (by
      have h2 := hN n hn
      rwa [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hq0.le _)] at h2)
  · rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (htail m n hmn) (by
      have h2 := hN m hm
      rwa [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hq0.le _)] at h2)


/-- The limiting coefficient of the spanning expansion. -/
noncomputable def coeffLim
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) : L :=
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  (cauchySeq_tendsto_of_complete (coeffSum_cauchy p K L DKun hL hinj tΓ htΓ_semi hstab
    hstabπ htΓ_contP F hFfix hFspan x j)).choose

/-- The coefficient sums converge to the limiting coefficient. -/
theorem coeffLim_tendsto
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    letI := normedFieldL p L hinj
    Filter.Tendsto (fun n => coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n)) Filter.atTop (𝓝 (coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j))) := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  exact (cauchySeq_tendsto_of_complete (coeffSum_cauchy p K L DKun hL hinj tΓ htΓ_semi
    hstab hstabπ htΓ_contP F hFfix hFspan x j)).choose_spec


/-- Each coefficient sum has norm at most `1`. -/
theorem coeffSum_norm_le_one
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) (n : ℕ) :
    letI := normedFieldL p L hinj
    ‖coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n)‖ ≤ 1 := by
  letI := normedFieldL p L hinj
  letI := isUltrametricDistL p L hinj
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  show ‖∑ i ∈ Finset.range n, ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ i *
      (((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)‖ ≤ 1
  refine norm_sum_le_of_forall_le _ _ 1 zero_le_one ?_
  intro i _
  rw [norm_mul, norm_pow]
  calc ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ i * ‖(((aOf p K L DKun hL tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) (j)) : ↥(OL p K L)) : L)‖
      ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ i * 1 := mul_le_mul_of_nonneg_left
        (aOf_norm_le p K L DKun hL hinj tΓ F hFspan (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (i)) j)
        (pow_nonneg (norm_nonneg _) _)
    _ = ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ ^ i := mul_one _
    _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hq1.le


/-- The limiting coefficient has norm at most `1`. -/
theorem coeffLim_norm_le_one
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) :
    letI := normedFieldL p L hinj
    ‖coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)‖ ≤ 1 := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  have hball : coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) ∈ Metric.closedBall (0 : L) 1 := by
    apply IsClosed.mem_of_tendsto Metric.isClosed_closedBall
      (coeffLim_tendsto p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
        hFspan x j)
    exact Filter.Eventually.of_forall fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact coeffSum_norm_le_one p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
        F hFfix hFspan x j n
  rwa [Metric.mem_closedBall, dist_zero_right] at hball

/-- The limiting coefficient as an integer of `L`. -/
noncomputable def coeffLimOL
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) (j : ↥F) : ↥(OL p K L) :=
  ⟨coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j), by
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    exact (mem_OL_iff_norm_le_one p K L hinj _).mpr
      (coeffLim_norm_le_one p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
        F hFfix hFspan x j)⟩


/-- The partial sums converge to the limiting combination. -/
theorem spanSum_tendsto_lim
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    letI := normedFieldL p L hinj
    Filter.Tendsto (fun n => spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) Filter.atTop
      (𝓝 (∑ j : ↥F, (coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1)) := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  rw [show (∑ j : ↥F, (coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) =
      (fun i => ∑ j : ↥F, (coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) * ((fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) i) from by
    funext i
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply, smul_eq_mul]]
  apply tendsto_pi_nhds.mpr
  intro i
  rw [show (fun n => (spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) i) =
      fun n => ∑ j : ↥F, (coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n)) * ((fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) i from by
    funext n
    show ((∑ j : ↥F, (coeffSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j) (n)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) : Fin (Module.finrank L DKun) → L) i = _
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply, smul_eq_mul]]
  apply tendsto_finset_sum
  intro j _
  exact (coeffLim_tendsto p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
    hFspan x j).mul_const _


/-- The partial sums converge to `x`. -/
theorem spanSum_tendsto_x
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    letI := normedFieldL p L hinj
    Filter.Tendsto (fun n => spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) Filter.atTop (𝓝 (x : ↥(latticeΛP p K L DKun tΓ)).1) := by
  letI := normedFieldL p L hinj
  obtain ⟨B, hB0, hB⟩ := latticeΛP_bounded p K L DKun hinj tΓ htΓ_contP
  obtain ⟨hq0, hq1⟩ := normL_uniformizer_mem p K L hinj
  set q' := ‖((uniformizerAbs p K L : ↥(OL p K L)) : L)‖ with hq'def
  have hdiff : ∀ n, (x : ↥(latticeΛP p K L DKun tΓ)).1 - spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n) =
      ((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n • (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).1 := by
    intro n
    have h := spanSeq_iterate_val p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
      F hFfix hFspan x n
    rw [h]
    exact add_sub_cancel_left _ _
  have h0 : Filter.Tendsto (fun n => (x : ↥(latticeΛP p K L DKun tΓ)).1 - spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) Filter.atTop
      (𝓝 0) := by
    have hlim : Filter.Tendsto (fun n => q' ^ n * B) Filter.atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const B
      rwa [zero_mul] at h
    refine squeeze_zero_norm (a := fun n => q' ^ n * B) ?_ hlim
    intro n
    rw [hdiff n]
    calc ‖((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n • (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).1‖
        ≤ ‖((uniformizerAbs p K L : ↥(OL p K L)) : L) ^ n‖ * ‖(spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).1‖ := norm_smul_le _ _
      _ = q' ^ n * ‖(spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).1‖ := by rw [norm_pow]
      _ ≤ q' ^ n * B := mul_le_mul_of_nonneg_left
        (hB _ (spanSeq p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)).2) (pow_nonneg hq0.le _)
  have hEq : (fun n => spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) =
      fun n => (x : ↥(latticeΛP p K L DKun tΓ)).1 - ((x : ↥(latticeΛP p K L DKun tΓ)).1 - spanSum p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (n)) :=
    funext fun n => (sub_sub_self _ _).symm
  rw [hEq]
  have h := (tendsto_const_nhds (x := (x : ↥(latticeΛP p K L DKun tΓ)).1)).sub h0
  rwa [sub_zero] at h


/-- **Spanning, valued form**: every lattice element is the limiting combination of the
fixed lifts. -/
theorem spanning_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    (x : ↥(latticeΛP p K L DKun tΓ)).1 = ∑ j : ↥F, (coeffLim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  exact tendsto_nhds_unique (spanSum_tendsto_x p K L DKun hL hinj tΓ htΓ_semi hstab
    hstabπ htΓ_contP F hFfix hFspan x)
    (spanSum_tendsto_lim p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan x)


/-- **Spanning, subtype form**: every lattice element is an `O_L`-combination of the
fixed lifts. -/
theorem spanning_subtype
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (x : ↥(latticeΛP p K L DKun tΓ)) :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    x = ∑ j : ↥F, (coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j) := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  apply Subtype.ext
  rw [show ((∑ j : ↥F, (coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j) : ↥(latticeΛP p K L DKun tΓ))).1 =
      ∑ j : ↥F, (((coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (x) (j)) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 from
    sum_coe_fixedLift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix _]
  exact spanning_val p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
    hFspan x


/-- Each standard basis vector lies in the `L`-span of the fixed lifts. -/
theorem stdVec_span_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (i : Fin (Module.finrank L DKun)) :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    (stdVec L DKun i : Fin (Module.finrank L DKun) → L) ∈
      Submodule.span L (Set.range fun j : ↥F => (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  have hx := spanning_subtype p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP
    F hFfix hFspan ⟨stdVec L DKun i, stdVec_mem_latticeΛP p K L DKun tΓ i⟩
  have hxv : (stdVec L DKun i : Fin (Module.finrank L DKun) → L) =
      ∑ j : ↥F, (((coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (⟨stdVec L DKun i, stdVec_mem_latticeΛP p K L DKun tΓ i⟩) (j)) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
    have h := congrArg Subtype.val hx
    rw [show ((∑ j : ↥F, (coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (⟨stdVec L DKun i, stdVec_mem_latticeΛP p K L DKun tΓ i⟩) (j)) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j) : ↥(latticeΛP p K L DKun tΓ))).1 =
        ∑ j : ↥F, (((coeffLimOL p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan (⟨stdVec L DKun i, stdVec_mem_latticeΛP p K L DKun tΓ i⟩) (j)) : ↥(OL p K L)) : L) • (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 from
      sum_coe_fixedLift p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix _] at h
    exact h
  rw [hxv]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))


/-- The fixed lifts span the coordinate space over `L`. -/
theorem top_span_fixed_val
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    Submodule.span L (Set.range fun j : ↥F => (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) = ⊤ := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  apply top_unique
  intro v _
  rw [eq_sum_smul_stdVec L DKun v]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (stdVec_span_val p K L DKun hL hinj tΓ htΓ_semi hstab
    hstabπ htΓ_contP F hFfix hFspan i)


/-- The fixed vectors (pulled back to `DKun`) span `DKun` over `L`. -/
theorem dkun_span_fixed
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    Submodule.span L (Set.range fun j : ↥F =>
      (equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) = ⊤ := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  apply top_unique
  intro d _
  have h3 : d = (equivFunDKun L DKun).symm (equivFunDKun L DKun d) :=
    ((equivFunDKun L DKun).symm_apply_apply d).symm
  rw [h3]
  have hmem : equivFunDKun L DKun d ∈
      Submodule.span L (Set.range fun j : ↥F => (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) := by
    rw [top_span_fixed_val p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan]
    exact Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := (equivFunDKun L DKun).symm.toLinearMap) hmem
  rw [Submodule.map_span, ← Set.range_comp] at h2
  have h2' : (equivFunDKun L DKun).symm (equivFunDKun L DKun d) ∈
      Submodule.span L (Set.range fun j : ↥F =>
        (equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) := h2
  exact h2'


/-- The pulled-back fixed vectors are `tΓ`-fixed. -/
theorem dkun_fixed_vec
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    (j : ↥F) (γ : ΓK p K) :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    tΓ γ ((equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1) =
      (equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  have hfix := fixedLift_fixed p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP
    F hFfix j γ
  have h2 : conjAct p K L DKun tΓ γ (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 = (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 := by
    have h := congrArg Subtype.val hfix
    rw [actA_apply p K L DKun tΓ hstab] at h
    exact h
  have h3 : conjAct p K L DKun tΓ γ (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1 =
      equivFunDKun L DKun (tΓ γ ((equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1)) := by
    conv_lhs => rw [← (equivFunDKun L DKun).apply_symm_apply (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1]
    rw [conjAct_apply]
  rw [h2] at h3
  apply (equivFunDKun L DKun).injective
  rw [(equivFunDKun L DKun).apply_symm_apply]
  exact h3.symm


/-- **L2 conclusion**: `DKun` is spanned over `L` by finitely many `tΓ`-fixed
vectors. -/
theorem exists_finite_set_fixed_span
    (hL : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K L)
    (hinj : Function.Injective (algebraMap L ℂ_[p]))
    (tΓ : ΓK p K →* AddAut DKun)
    (htΓ_semi : ∀ (γ : ΓK p K) (c : L) (d : DKun),
      tΓ γ (c • d) = (quotientActLAut p K L hL hinj γ) c • tΓ γ d)
    (hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank L DKun) → L),
      v ∈ latticeΛP p K L DKun tΓ → conjAct p K L DKun tΓ γ v ∈ latticeΛP p K L DKun tΓ)
    (hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K L DKun tΓ)},
      x ∈ piLatA p K L DKun tΓ → actA p K L DKun tΓ hstab γ x ∈ piLatA p K L DKun tΓ)
    (htΓ_contP : letI := normedFieldL p L hinj
      ∀ v : Fin (Module.finrank L DKun) → L, Continuous fun γ : ΓK p K =>
        conjAct p K L DKun tΓ γ v)
    (F : Finset (quotientΛ p K L DKun tΓ))
    (hFfix : ∀ m ∈ F, ∀ τ : kΩ p ≃ₐ[kOf p K] kΩ p,
      actGalQ p K L DKun tΓ hstab hstabπ τ m = m)
    (hFspan : letI := moduleKΩ p K L DKun hL tΓ
      Submodule.span (kΩ p) (F : Set (quotientΛ p K L DKun tΓ)) = ⊤)
    :
    letI := normedFieldL p L hinj
    letI := completeSpaceL p K L hL hinj
    ∃ s : Set DKun, s.Finite ∧ (∀ d ∈ s, ∀ γ : ΓK p K, tΓ γ d = d) ∧
      Submodule.span L s = ⊤ := by
  letI := normedFieldL p L hinj
  letI := completeSpaceL p K L hL hinj
  exact ⟨Set.range fun j : ↥F => (equivFunDKun L DKun).symm (fixedLift p K L DKun tΓ hL hinj htΓ_semi hstab hstabπ htΓ_contP F hFfix j).1,
    Set.finite_range _,
    fun d hd γ => by
      obtain ⟨j, rfl⟩ := hd
      exact dkun_fixed_vec p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
        hFspan j γ,
    dkun_span_fixed p K L DKun hL hinj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix
      hFspan⟩

end Spanning

end NT0118Valuation

/-! #### Inlined from the NT-0118 development file `NT0118Assembly.lean` -/


open BrinonConrad_Thm_2_4_6.PAdicHodge.Section02
open BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.PadicField
open scoped TensorProduct Topology
open Polynomial

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-! Assembly layer for NT-0118: continuity of the cyclotomic character (from the
`hχ_cyclo` pinning hypothesis), surjectivity of the completed-unramified base-change
map `φun` (via the lattice machine of `NT0118Cohom.lean`), and the final
four-part comparison theorem matching `BrinonConrad_Thm_2_4_6.thm_2_4_6`. -/

namespace NT0118Assembly

open NT0118Valuation NT0118Development

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

section ChiContinuity

/-- A primitive `p^n`-th root of unity exists in the algebraic closure. -/
theorem exists_primitiveRoot (n : ℕ) :
    ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ n) := by
  haveI : NeZero ((p ^ n : ℕ) : PadicAlgCl p) := ⟨by
    rw [Nat.cast_pow]
    exact pow_ne_zero n (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out (p := Nat.Prime p))))⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)

/-- The stabilizer of a root of unity in `G_K` is open (Krull topology). -/
theorem isOpen_stab_root {n : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    IsOpen {g : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) | g • ζ = ζ} := by
  have hInt : IsIntegral ↥K ζ := by
    refine ⟨X ^ (p ^ n) - 1,
      Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n (Nat.Prime.ne_zero (Fact.out))), ?_⟩
    rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, map_one, hζ.pow_eq_one, sub_self]
  haveI : FiniteDimensional ↥K ↥(IntermediateField.adjoin ↥K {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hInt
  have hopen := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ↥K {ζ})
  have hS : ({g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | g • ζ = ζ} : Set _) =
      ↑(MulAction.stabilizer (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ζ) := by
    ext g
    exact (MulAction.mem_stabilizer_iff).symm
  rw [hS]
  apply Subgroup.isOpen_of_mem_nhds _ (g := (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
  apply Filter.mem_of_superset (hopen.mem_nhds (Subgroup.one_mem _))
  intro g hg
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  exact hg ζ (IntermediateField.mem_adjoin_simple_self ↥K ζ)

/-- The cyclotomic character is locally constant modulo `p^n`: the set of `g` with
`χ g ≡ χ g₀ (mod p^n)` is open. -/
theorem isOpen_chi_congr
    (χ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} → g • ζ = ζ ^ k)
    (n : ℕ) (g₀ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    IsOpen {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p |
      ((χ g : ℤ_[p]) - (χ g₀ : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)}} := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot p n
  have hstab := isOpen_stab_root p K hζ
  -- stabilizer elements have `χ ≡ 1 (mod p^n)`
  have key : ∀ h : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, h • ζ = ζ →
      ((χ h : ℤ_[p]) - 1) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} := by
    intro h hh
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    · have hprim : IsPrimitiveRoot (ζ : ℂ_[p]) (p ^ n) :=
        hζ.map_of_injective (f := UniformSpace.Completion.coeRingHom)
          (UniformSpace.Completion.coe_injective _)
      -- the residue representative of `χ h` modulo `p^n`
      set k₀ := (PadicInt.toZModPow n (χ h : ℤ_[p])).val with hk₀
      have hcast : ((k₀ : ZMod (p ^ n))) = PadicInt.toZModPow n (χ h : ℤ_[p]) := by
        rw [hk₀, ZMod.natCast_val, ZMod.cast_id]
      have hmem0 : ((χ h : ℤ_[p]) - (k₀ : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} := by
        rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, map_natCast, hcast,
          sub_self]
      -- the pinning hypothesis computes the action on `ζ`
      have hact := hχ_cyclo n (ζ : ℂ_[p]) hprim h k₀ hmem0
      have hact2 : h • (ζ : ℂ_[p]) = (ζ : ℂ_[p]) := by
        rw [PadicField.smul_coe, hh]
      rw [hact2] at hact
      -- transport back to `PadicAlgCl p`
      have hpow : ζ ^ k₀ = ζ ^ 1 := by
        have hcp : ((ζ : ℂ_[p]) ^ k₀) = (((ζ ^ k₀ : PadicAlgCl p)) : ℂ_[p]) :=
          (map_pow (UniformSpace.Completion.coeRingHom (α := PadicAlgCl p)) ζ k₀).symm
        rw [hcp] at hact
        have hinj := UniformSpace.Completion.coe_injective (PadicAlgCl p) hact
        rw [← hinj, pow_one]
      have hklt : k₀ < p ^ n := ZMod.val_lt _
      have h1lt : 1 < p ^ n := Nat.one_lt_pow hnpos.ne' (Nat.Prime.one_lt (Fact.out))
      have hk1 : k₀ = 1 := hζ.pow_inj hklt h1lt hpow
      have hv : PadicInt.toZModPow n (χ h : ℤ_[p]) = 1 := by
        rw [← hcast, hk1, Nat.cast_one]
      rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, hv, map_one, sub_self]
  -- the congruence set is a union of cosets of the stabilizer
  apply isOpen_iff_forall_mem_open.mpr
  intro g₁ hg₁
  refine ⟨⇑(Homeomorph.mulLeft g₁) '' {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | g • ζ = ζ},
    ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := hg
    show ((χ (g₁ * h) : ℤ_[p]) - (χ g₀ : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)}
    have h1mem := key h hh
    have hmul : ((χ (g₁ * h)) : ℤ_[p]) = (χ g₁ : ℤ_[p]) * (χ h : ℤ_[p]) := by
      rw [map_mul, Units.val_mul]
    have hdecomp : ((χ (g₁ * h) : ℤ_[p]) - (χ g₀ : ℤ_[p])) =
        (χ g₁ : ℤ_[p]) * ((χ h : ℤ_[p]) - 1) + ((χ g₁ : ℤ_[p]) - (χ g₀ : ℤ_[p])) := by
      rw [hmul]; ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1mem) hg₁
  · exact (Homeomorph.mulLeft g₁).isOpen_image.mpr hstab
  · exact ⟨1, one_smul (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ζ, mul_one g₁⟩

/-- The cyclotomic character `G_K → ℤ_[p]` is continuous (Krull topology on `G_K`,
`p`-adic topology on `ℤ_[p]`). -/
theorem chi_continuous_val
    (χ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} → g • ζ = ζ ^ k) :
    Continuous fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p => (χ g : ℤ_[p]) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  show Filter.Tendsto _ (𝓝 g₀) (𝓝 _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast Nat.Prime.one_lt (Fact.out (p := Nat.Prime p))
  have h0 : Filter.Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    have hrew : (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
      funext n
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [hrew]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  have hS := (isOpen_chi_congr p K χ hχ_cyclo N g₀).mem_nhds (by
    show ((χ g₀ : ℤ_[p]) - (χ g₀ : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ N)}
    rw [sub_self]; exact zero_mem _)
  apply Filter.mem_of_superset hS
  intro g hg
  show dist ((χ g : ℤ_[p])) ((χ g₀ : ℤ_[p])) < ε
  have hle : ‖(χ g : ℤ_[p]) - (χ g₀ : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr hg
  have hdist := hN N le_rfl
  rw [dist_zero_right, Real.norm_of_nonneg (zpow_nonneg (by positivity) _)] at hdist
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hle hdist

/-- The `q`-th cyclotomic scalar power is continuous in `g : G_K`. -/
theorem chi_zpow_continuous
    (χ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} → g • ζ = ζ ^ k)
    (q : ℤ) :
    Continuous fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p =>
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ q := by
  have h2 : Continuous fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p =>
      cyclotomicScalar p (χ g : ℤ_[p]) :=
    (cyclotomicScalar_continuous p).comp (chi_continuous_val p K χ hχ_cyclo)
  rw [continuous_iff_continuousAt]
  intro g
  apply ContinuousAt.comp (g := fun x : ℂ_[p] => x ^ q)
    (f := fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p => cyclotomicScalar p (χ g : ℤ_[p]))
    (x := g)
  · exact continuousAt_zpow₀ _ q (Or.inl (((Units.isUnit (χ g)).map
      (cyclotomicScalar p : ℤ_[p] →+* ℂ_[p])).ne_zero))
  · exact h2.continuousAt

end ChiContinuity

/-- The Bench `zpEmbed` coincides with the development's `cyclotomicScalar`. -/
theorem zpEmbed_eq_cyclo (u : ℤ_[p]) :
    zpEmbed p (CK p) u = cyclotomicScalar p u := rfl

/-- **Surjectivity of the completed-unramified base-change map** — the L2 conclusion
transported through `inertia_eigenspace_twistAction_fixed_range`. -/
theorem φun_surjective
    (χ : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} → g • ζ = ζ ^ k)
    (Khat_un : Type*) [Field Khat_un] [Algebra K Khat_un] [Algebra Khat_un (CK p)]
    [IsScalarTower K Khat_un (CK p)]
    (hKhat_un : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K Khat_un)
    (hjun_inj : Function.Injective (algebraMap Khat_un (CK p)))
    (G_un : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    (hG_un : G_un = LeanNTBench.PAdicHodge.padicInertia p K)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W] [Module Khat_un W]
    [IsScalarTower Khat_un (CK p) W]
    (ρW : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) → (W →+ W))
    (hρW_cont : Continuous (fun gw : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) × W => ρW gw.1 gw.2))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    (DK : ℤ → Type*) [∀ q, AddCommGroup (DK q)] [∀ q, Module K (DK q)]
    (embK : ∀ q, DK q →ₗ[K] W)
    (hembK_inj : ∀ q, Function.Injective (embK q))
    (hembK_eigen : ∀ (q) (d : DK q) (g),
      ρW g (embK q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embK q d)
    (hembK_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (embK q))
    (DKun : ℤ → Type*) [∀ q, AddCommGroup (DKun q)] [∀ q, Module Khat_un (DKun q)]
    (embKun : ∀ q, DKun q →ₗ[Khat_un] W)
    (hembKun_inj : ∀ q, Function.Injective (embKun q))
    (hembKun_eigen : ∀ (q) (d : DKun q), ∀ g ∈ G_un,
      ρW g (embKun q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embKun q d)
    (hembKun_full : ∀ (q) (w : W),
      (∀ g ∈ G_un, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
      w ∈ Set.range (embKun q))
    (φun : ∀ q, (Khat_un ⊗[K] DK q) →ₗ[Khat_un] DKun q)
    (hφun : ∀ (q) (a : Khat_un) (d : DK q),
      embKun q (φun q (a ⊗ₜ[K] d)) = (algebraMap Khat_un (CK p) a) • embK q d)
    (q : ℤ) :
    Function.Surjective (φun q) := by
  -- the eigen/fullness conditions in `cyclotomicScalar` form
  have heigen : ∀ (q' : ℤ) (d : DKun q') (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      g ∈ LeanNTBench.PAdicHodge.padicInertia p K →
      ρW g (embKun q' d) = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q') • embKun q' d := by
    intro q' d g hg
    exact hembKun_eigen q' d g (hG_un.symm ▸ hg)
  have hfull : ∀ (q' : ℤ) (w : W), (∀ g ∈ LeanNTBench.PAdicHodge.padicInertia p K,
      ρW g w = (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q') • w) →
      w ∈ Set.range (embKun q') := by
    intro q' w hw
    apply hembKun_full q' w
    intro g hg
    exact hw g (hG_un ▸ hg)
  have heigenK : ∀ x g, ρW g (embK q x) =
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • embK q x := by
    intro x g
    exact hembK_eigen q x g
  have hfullK : ∀ w : W, (∀ g, ρW g w =
      (cyclotomicScalar p (χ g : ℤ_[p])) ^ (-q) • w) → w ∈ Set.range (embK q) := by
    intro w hw
    apply hembK_full q w
    intro g
    exact hw g
  -- finiteness of the inertia eigenspace
  haveI : Module.Finite Khat_un (DKun q) :=
    actual_completed_unramified_eigenspace_finite p K χ Khat_un hKhat_un G_un hG_un
      ρW hρW_semilin DKun embKun hembKun_inj (fun q' d g hg => hembKun_eigen q' d g hg) q
  -- the twist action and its continuity
  set tΓ := twistΓ p K Khat_un W ρW hρW_semilin hρW_mul χ q (DKun q) (embKun q)
    (hembKun_inj q) (heigen q) (hfull q) hρW_one with htΓdef
  have hscalar := chi_zpow_continuous p K χ hχ_cyclo q
  have htΓ_cont := fun d : DKun q =>
    twistΓ_continuous_at p K Khat_un W (DKun q) (embKun q) ρW hρW_cont hρW_semilin
      hρW_mul hρW_one χ q hscalar (hembKun_inj q) (heigen q) (hfull q) d
  have htΓ_semi : ∀ (γ : ΓK p K) (c : Khat_un) (d : DKun q),
      tΓ γ (c • d) = (quotientActLAut p K Khat_un hKhat_un hjun_inj γ) c • tΓ γ d :=
    fun γ c d => twistΓ_semilinear p K Khat_un W ρW hρW_semilin hρW_mul χ q (DKun q)
      (embKun q) (hembKun_inj q) (heigen q) (hfull q) hKhat_un hjun_inj hρW_one γ c d
  have hstab : ∀ (γ : ΓK p K) (v : Fin (Module.finrank Khat_un (DKun q)) → Khat_un),
      v ∈ latticeΛP p K Khat_un (DKun q) tΓ →
        conjAct p K Khat_un (DKun q) tΓ γ v ∈ latticeΛP p K Khat_un (DKun q) tΓ :=
    fun γ v hv => latticeΛP_stable p K Khat_un (DKun q) hKhat_un hjun_inj tΓ htΓ_semi γ hv
  have hstabπ : ∀ (γ : ΓK p K) {x : ↥(latticeΛP p K Khat_un (DKun q) tΓ)},
      x ∈ piLatA p K Khat_un (DKun q) tΓ →
        actA p K Khat_un (DKun q) tΓ hstab γ x ∈ piLatA p K Khat_un (DKun q) tΓ :=
    fun γ {x} hx => actA_mem_piLatA p K Khat_un (DKun q) hKhat_un hjun_inj tΓ htΓ_semi
      hstab γ hx
  have htΓ_contP := fun v : Fin (Module.finrank Khat_un (DKun q)) → Khat_un =>
    conjAct_continuous p K Khat_un (DKun q) hKhat_un hjun_inj W (embKun q)
      (hembKun_inj q) tΓ htΓ_cont v
  obtain ⟨F, hFfix, hFspan⟩ := exists_finite_fixed_span p K Khat_un (DKun q) tΓ
    hKhat_un hjun_inj htΓ_semi hstab hstabπ htΓ_contP
  obtain ⟨s, -, hsfix, hsspan⟩ := exists_finite_set_fixed_span p K Khat_un (DKun q)
    hKhat_un hjun_inj tΓ htΓ_semi hstab hstabπ htΓ_contP F hFfix hFspan
  -- every fixed vector is in the range of `φun q`
  have hsub : s ⊆ LinearMap.range (φun q) := by
    intro d hd
    have hfixΓ : ∀ γ : ΓK p K, tΓ γ d = d := hsfix d hd
    have hfixG : ∀ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
        inertia_eigenspace_twistAction p K ρW χ q hρW_semilin hρW_mul
          (embKun q).toAddMonoidHom (hembKun_inj q) (heigen q) (hfull q) g d = d := by
      intro g
      have h1 := hfixΓ (QuotientGroup.mk g)
      rw [htΓdef, twistΓ_mk p K Khat_un W ρW hρW_semilin hρW_mul χ q (DKun q) (embKun q)
        (hembKun_inj q) (heigen q) (hfull q) hρW_one g d] at h1
      exact h1
    have hmem := (inertia_eigenspace_twistAction_fixed_range p K ρW χ q hρW_semilin hρW_mul
      (embKun q).toAddMonoidHom (hembKun_inj q) (heigen q) (hfull q)
      (fun x => embK q x) (fun x g => heigenK x g)
      (fun w hw => hfullK w hw) d).mp hfixG
    obtain ⟨dK, hdK⟩ := hmem
    refine ⟨(1 : Khat_un) ⊗ₜ[K] dK, ?_⟩
    apply hembKun_inj q
    rw [hφun q 1 dK, map_one, one_smul]
    exact hdK
  -- the range is a `Khat_un`-submodule containing a spanning set
  have htop : LinearMap.range (φun q) = ⊤ :=
    top_unique (hsspan.symm ▸ Submodule.span_le.mpr hsub)
  exact LinearMap.range_eq_top.mp htop

#print axioms NT0118Assembly.φun_surjective

/-- **Brinon–Conrad, Theorem 2.4.6** — the full four-part comparison theorem:
finite-level base change, Hodge–Tate equivalence over `K'`, completed-unramified
base change, and Hodge–Tate equivalence over the inertia subgroup. -/
theorem thm_2_4_6_final
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g) (k : ℕ), ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k)
    (K' : IntermediateField K (CK p))
    (hK'le : (K' : Set (CK p)) ⊆ Set.range ((↑) : PadicAlgCl p → CK p))
    [Module.Finite K ↥K']
    (G' : Subgroup (GK p K))
    (hG' : ∀ g, g ∈ G' ↔ ∀ x : CK p, x ∈ K' → g • x = x)
    (Khat_un : Type*) [Field Khat_un] [Algebra K Khat_un]
    [Algebra Khat_un (CK p)] [IsScalarTower K Khat_un (CK p)]
    (hKhat_un : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K Khat_un)
    (hjun_inj : Function.Injective (algebraMap Khat_un (CK p)))
    (G_un : Subgroup (GK p K))
    (hG_un : G_un = LeanNTBench.PAdicHodge.padicInertia p K)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    [Module ↥K' W] [IsScalarTower ↥K' (CK p) W]
    [Module Khat_un W] [IsScalarTower Khat_un (CK p) W]
    (ρW : GK p K → (W →+ W))
    (hρW_cont : Continuous (fun gw : GK p K × W => ρW gw.1 gw.2))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    (DK : ℤ → Type*) [∀ q, AddCommGroup (DK q)] [∀ q, Module K (DK q)]
    (embK : ∀ q, DK q →ₗ[K] W)
    (hembK_inj : ∀ q, Function.Injective (embK q))
    (hembK_eigen : ∀ (q) (d : DK q) (g),
      ρW g (embK q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embK q d)
    (hembK_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (embK q))
    (DKp : ℤ → Type*) [∀ q, AddCommGroup (DKp q)] [∀ q, Module ↥K' (DKp q)]
    (embKp : ∀ q, DKp q →ₗ[↥K'] W)
    (hembKp_inj : ∀ q, Function.Injective (embKp q))
    (hembKp_eigen : ∀ (q) (d : DKp q), ∀ g ∈ G',
      ρW g (embKp q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embKp q d)
    (hembKp_full : ∀ (q) (w : W),
      (∀ g ∈ G', ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embKp q))
    (φ : ∀ q, (↥K' ⊗[K] DK q) →ₗ[↥K'] DKp q)
    (hφ : ∀ (q) (a : ↥K') (d : DK q),
      embKp q (φ q (a ⊗ₜ[K] d)) = (a : CK p) • embK q d)
    (ξK : (DirectSum ℤ fun q => CK p ⊗[K] DK q) →ₗ[CK p] W)
    (hξK : ∀ (q) (c : CK p) (d : DK q),
      ξK (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DK q) q (c ⊗ₜ[K] d)) = c • embK q d)
    (ξKp : (DirectSum ℤ fun q => CK p ⊗[↥K'] DKp q) →ₗ[CK p] W)
    (hξKp : ∀ (q) (c : CK p) (d : DKp q),
      ξKp (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[↥K'] DKp q) q (c ⊗ₜ[↥K'] d))
        = c • embKp q d)
    (DKun : ℤ → Type*) [∀ q, AddCommGroup (DKun q)] [∀ q, Module Khat_un (DKun q)]
    (embKun : ∀ q, DKun q →ₗ[Khat_un] W)
    (hembKun_inj : ∀ q, Function.Injective (embKun q))
    (hembKun_eigen : ∀ (q) (d : DKun q), ∀ g ∈ G_un,
      ρW g (embKun q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embKun q d)
    (hembKun_full : ∀ (q) (w : W),
      (∀ g ∈ G_un, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embKun q))
    (φun : ∀ q, (Khat_un ⊗[K] DK q) →ₗ[Khat_un] DKun q)
    (hφun : ∀ (q) (a : Khat_un) (d : DK q),
      embKun q (φun q (a ⊗ₜ[K] d)) = (algebraMap Khat_un (CK p) a) • embK q d)
    (ξKun : (DirectSum ℤ fun q => CK p ⊗[Khat_un] DKun q) →ₗ[CK p] W)
    (hξKun : ∀ (q) (c : CK p) (d : DKun q),
      ξKun (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[Khat_un] DKun q) q (c ⊗ₜ[Khat_un] d))
        = c • embKun q d) :
    (∀ q, Function.Bijective (φ q)) ∧
    (Function.Bijective ξK ↔ Function.Bijective ξKp) ∧
    (∀ q, Function.Bijective (φun q)) ∧
    (Function.Bijective ξK ↔ Function.Bijective ξKun) := by
  have hsurj : ∀ q, Function.Surjective (φun q) := fun q =>
    φun_surjective p K χ hχ_cyclo Khat_un hKhat_un hjun_inj G_un hG_un W ρW hρW_cont
      hρW_one hρW_mul hρW_semilin DK embK hembK_inj hembK_eigen hembK_full DKun embKun
      hembKun_inj hembKun_eigen hembKun_full φun hφun q
  have hfin := actual_finite_comparisons p K χ K' hK'le G' hG' ρW hρW_one hρW_mul
    hρW_semilin DK embK hembK_inj hembK_eigen hembK_full DKp embKp hembKp_inj hembKp_eigen
    φ hφ ξK hξK ξKp hξKp
  have hunr := actual_unramified_comparisons_of_surjective p K χ Khat_un ρW hρW_semilin
    DK embK hembK_inj hembK_eigen DKun embKun φun hφun hsurj ξK hξK ξKun hξKun
  exact ⟨hfin.1, hfin.2, hunr.1, hunr.2⟩

#print axioms NT0118Assembly.thm_2_4_6_final

end NT0118Assembly

namespace BrinonConrad_Thm_2_4_6

namespace PAdicHodge.Section02

section BrinonConrad_2_4_6
open PadicField
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [thm:2.4.6] For any `W ∈ Rep_{C_K}(G_K)`: (1) for every finite extension `K'/K`
inside `\overline K`, the natural map `K' ⊗_K D_K(W) → D_{K'}(W)` in `Gr_{K',f}` is an
isomorphism, and `W` is Hodge-Tate over `K` iff it is Hodge-Tate over `K'`; and (2) for
the completed maximal unramified extension `\widehat{K^{un}}`, the natural map
`\widehat{K^{un}} ⊗_K D_K(W) → D_{\widehat{K^{un}}}(W)` in `Gr_{\widehat{K^{un}},f}` is
an isomorphism, and `W` is Hodge-Tate over `K` iff it is Hodge-Tate when viewed for the
inertia subgroup `I_K = G_{\widehat{K^{un}}}`.

Constructed pinning (see module docstring): the constructed `p`-adic carriers
`CK p = \widehat{\overline K}` and `G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` of
the `PadicField` foundation, and the cyclotomic `χ`; `K'` an intermediate field of
`CK p / K` inside `\overline K` (= image of `PadicAlgCl p`), finite over `K`; `G_{K'}`
is the subgroup `G'` of `G_K` pinned as the pointwise stabilizer of `K'` (`hG'`).
The completed maximal unramified extension `\widehat{K^{un}}` is carried as a field
`Khat_un` of scalars with `Algebra K Khat_un` and a `K`-algebra embedding into `CK p`
(`jun = algebraMap Khat_un (CK p)`, injective by `hjun_inj`). Its image is pinned
by `hKhat_un` to the closure in `C_K` of the actual inertia fixed field in
`PadicAlgCl p`. The subgroup `G_un` is the actual residue-field inertia subgroup
(`hG_un`). The action on the finite-dimensional normed `C_K`-space `W` is
continuous (`hρW_cont`), as required by the source representation category
and its inertial descent argument. `DK q = D_K(W)_q`, `DKp q = D_{K'}(W)_q`
and `DKun q = D_{\widehat{K^{un}}}(W)_q` are the **full** `χ^{-q}`-eigenspaces of `W` for
`G_K`, `G' = G_{K'}` resp. `G_un = I_K` (injective embeddings + eigenspace equations +
fullness, in the `W[q]`-form of Remark 2.3.2); `φ q` resp. `φun q` are the natural
base-change maps, pinned through the injective `embKp q`/`embKun q` by the
multiplication formulas (`hφ`, `hφun`); the Hodge-Tate property over `K`, `K'`,
`\widehat{K^{un}}` is bijectivity of the Serre-Tate maps `ξK`, `ξKp`, `ξKun`, each
pinned to its natural multiplication map (`hξK`, `hξKp`, `hξKun`). -/
theorem thm_2_4_6
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g) (k : ℕ), ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k)
    -- `K'/K` finite inside `\overline K`, with `G_{K'} = G'` its pointwise stabilizer:
    (K' : IntermediateField K (CK p))
    (hK'le : (K' : Set (CK p)) ⊆ Set.range ((↑) : PadicAlgCl p → CK p)) [Module.Finite K ↥K']
    (G' : Subgroup (GK p K))
    (hG' : ∀ g, g ∈ G' ↔ ∀ x : CK p, x ∈ K' → g • x = x)
    -- `\widehat{K^{un}}/K`: the completed maximal unramified extension, carried as a
    -- field `Khat_un` with `Algebra K Khat_un` and a `K`-algebra embedding into `CK p`
    -- Its image is the actual closed intermediate field constructed in Common;
    -- the named carrier is retained only to express its scalar actions.
    (Khat_un : Type*) [Field Khat_un] [Algebra K Khat_un]
    [Algebra Khat_un (CK p)] [IsScalarTower K Khat_un (CK p)]
    (hKhat_un : LeanNTBench.PAdicHodge.IsPadicCompletedMaxUnramified p K Khat_un)
    (hjun_inj : Function.Injective (algebraMap Khat_un (CK p)))
    (G_un : Subgroup (GK p K))
    (hG_un : G_un = LeanNTBench.PAdicHodge.padicInertia p K)
    -- `W ∈ Rep_{C_K}(G_K)`:
    (W : Type*) [NormedAddCommGroup W] [NormedSpace (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    [Module ↥K' W] [IsScalarTower ↥K' (CK p) W]
    [Module Khat_un W] [IsScalarTower Khat_un (CK p) W]
    (ρW : GK p K → (W →+ W))
    (hρW_cont : Continuous (fun gw : GK p K × W => ρW gw.1 gw.2))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    -- `DK q = D_K(W)_q`: the full `χ^{-q}`-eigenspace of `W` for the full group `G_K`:
    (DK : ℤ → Type*) [∀ q, AddCommGroup (DK q)] [∀ q, Module K (DK q)]
    (embK : ∀ q, DK q →ₗ[K] W)
    (hembK_inj : ∀ q, Function.Injective (embK q))
    (hembK_eigen : ∀ (q) (d : DK q) (g),
      ρW g (embK q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embK q d)
    (hembK_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (embK q))
    -- `DKp q = D_{K'}(W)_q`: the full `χ^{-q}`-eigenspace of `W` for `G' = G_{K'}`:
    (DKp : ℤ → Type*) [∀ q, AddCommGroup (DKp q)] [∀ q, Module ↥K' (DKp q)]
    (embKp : ∀ q, DKp q →ₗ[↥K'] W)
    (hembKp_inj : ∀ q, Function.Injective (embKp q))
    (hembKp_eigen : ∀ (q) (d : DKp q), ∀ g ∈ G',
      ρW g (embKp q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embKp q d)
    (hembKp_full : ∀ (q) (w : W),
      (∀ g ∈ G', ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embKp q))
    -- the natural base-change map `φ q : K' ⊗_K D_K(W)_q → D_{K'}(W)_q`, pinned through
    -- the injective `embKp q` by the multiplication formula:
    (φ : ∀ q, (↥K' ⊗[K] DK q) →ₗ[↥K'] DKp q)
    (hφ : ∀ (q) (a : ↥K') (d : DK q),
      embKp q (φ q (a ⊗ₜ[K] d)) = (a : CK p) • embK q d)
    -- the Serre-Tate maps over `K` and over `K'`, pinned to their natural
    -- multiplication maps:
    (ξK : (DirectSum ℤ fun q => CK p ⊗[K] DK q) →ₗ[CK p] W)
    (hξK : ∀ (q) (c : CK p) (d : DK q),
      ξK (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DK q) q (c ⊗ₜ[K] d)) = c • embK q d)
    (ξKp : (DirectSum ℤ fun q => CK p ⊗[↥K'] DKp q) →ₗ[CK p] W)
    (hξKp : ∀ (q) (c : CK p) (d : DKp q),
      ξKp (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[↥K'] DKp q) q (c ⊗ₜ[↥K'] d))
        = c • embKp q d)
    -- `DKun q = D_{\widehat{K^{un}}}(W)_q`: the full `χ^{-q}`-eigenspace of `W` for the
    -- inertia subgroup `G_un = G_{\widehat{K^{un}}} = I_K`:
    (DKun : ℤ → Type*) [∀ q, AddCommGroup (DKun q)] [∀ q, Module Khat_un (DKun q)]
    (embKun : ∀ q, DKun q →ₗ[Khat_un] W)
    (hembKun_inj : ∀ q, Function.Injective (embKun q))
    (hembKun_eigen : ∀ (q) (d : DKun q), ∀ g ∈ G_un,
      ρW g (embKun q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embKun q d)
    (hembKun_full : ∀ (q) (w : W),
      (∀ g ∈ G_un, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embKun q))
    -- the natural base-change map `φun q : \widehat{K^{un}} ⊗_K D_K(W)_q →
    -- D_{\widehat{K^{un}}}(W)_q`, pinned through the injective `embKun q`:
    (φun : ∀ q, (Khat_un ⊗[K] DK q) →ₗ[Khat_un] DKun q)
    (hφun : ∀ (q) (a : Khat_un) (d : DK q),
      embKun q (φun q (a ⊗ₜ[K] d)) = (algebraMap Khat_un (CK p) a) • embK q d)
    -- the Serre-Tate map over `\widehat{K^{un}}`, pinned to its natural multiplication map:
    (ξKun : (DirectSum ℤ fun q => CK p ⊗[Khat_un] DKun q) →ₗ[CK p] W)
    (hξKun : ∀ (q) (c : CK p) (d : DKun q),
      ξKun (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[Khat_un] DKun q) q (c ⊗ₜ[Khat_un] d))
        = c • embKun q d) :
    -- the natural base-change map is an isomorphism in every degree:
    (∀ q, Function.Bijective (φ q)) ∧
    -- `W` is Hodge-Tate over `K` iff it is Hodge-Tate over `K'`:
    (Function.Bijective ξK ↔ Function.Bijective ξKp) ∧
    -- LIKEWISE the completed-maximal-unramified base-change map is an isomorphism in
    -- every degree (`\widehat{K^{un}} ⊗_K D_K(W) → D_{\widehat{K^{un}}}(W)`):
    (∀ q, Function.Bijective (φun q)) ∧
    -- `W` is Hodge-Tate over `K` iff it is Hodge-Tate over the inertia subgroup
    -- `I_K = G_{\widehat{K^{un}}}`:
    (Function.Bijective ξK ↔ Function.Bijective ξKun) :=
  NT0118Assembly.thm_2_4_6_final p K χ hχ_cyclo K' hK'le G' hG' Khat_un hKhat_un
    hjun_inj G_un hG_un W ρW hρW_cont hρW_one hρW_mul hρW_semilin DK embK hembK_inj
    hembK_eigen hembK_full DKp embKp hembKp_inj hembKp_eigen hembKp_full φ hφ ξK hξK
    ξKp hξKp DKun embKun hembKun_inj hembKun_eigen hembKun_full φun hφun ξKun hξKun

end BrinonConrad_2_4_6
end PAdicHodge.Section02

end BrinonConrad_Thm_2_4_6

#print axioms BrinonConrad_Thm_2_4_6.PAdicHodge.Section02.thm_2_4_6
