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
import Common.PAdicHodge.UnramifiedCompletion
import Mathlib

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
    (Function.Bijective ξK ↔ Function.Bijective ξKun) := by
  sorry

end BrinonConrad_2_4_6

end PAdicHodge.Section02

end BrinonConrad_Thm_2_4_6
