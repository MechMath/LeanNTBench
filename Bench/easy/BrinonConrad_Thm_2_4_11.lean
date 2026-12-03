/- @problem
id:          NT-0117
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.2.4.11
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Thm_2_4_11.lean
status:      in-review
targets:     thm_2_4_11
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/126
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_2_4_11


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
section BrinonConrad_2_4_11
open PadicField
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [thm:2.4.11] The covariant functors `D` and `V` between Hodge-Tate objects of
`Rep_{C_K}(G_K)` and finite objects of `Gr_K` are quasi-inverse equivalences. Moreover
for Hodge-Tate `W, W'` the natural map `D(W) ⊗ D(W') → D(W ⊗ W')` in `Gr_K` is an
isomorphism, and `D(W){q} ⊗ D(W^∨){-q} → K` is a perfect duality for all `q`, so
`D(W^∨) → D(W)^∨` is an isomorphism in `Gr_{K,f}`.

Pinning and scoping (see module docstring): the constructed `p`-adic carriers
`CK p = \widehat{\overline K}` and `G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` of
the `PadicField` foundation, and the cyclotomic `χ`.
* **Hodge-Tate is a hypothesis**: `hHT_W`, `hHT_W'` assert bijectivity of the pinned
  Serre-Tate maps `ξW`, `ξW'` of `W`, `W'`. By Lemma 2.4.10 the **counit**
  `V(D(W)) ≃ W` *is* the map `ξW`, so its bijectivity is literally this hypothesis and
  is not restated as a conclusion.
* **Unit**: for an arbitrary object `Dgr` of `Gr_{K,f}` (finitely many nonzero graded
  pieces, each finite-dimensional over `K`), `V(Dgr) = ⊕_q C_K(-q) ⊗_K Dgr q` is the
  direct sum with the `G_K`-action `ρV` pinned on elementary tensors (`hρV`);
  `DVD r = D(V(Dgr))_r` is its full `χ^{-r}`-eigenspace (injective embedding +
  eigenspace + fullness); the unit `Dgr r → D(V(Dgr))_r` is pinned by `d ↦ 1 ⊗ d`
  (`hunit`). The conclusion `Bijective (unit r)` for all `r` is the genuine equivalence
  content `D ∘ V ≅ id` (degreewise).
* **Tensor**: `W ⊗_{C_K} W'` carries the diagonal action `ρWW'` pinned on elementary
  tensors; `DWW' r = D(W ⊗ W')_r` is its full eigenspace; `μ r` is the natural map
  `⊕_{i+j=r} D(W)_i ⊗_K D(W')_j → D(W ⊗ W')_r` (the `j = r - i` indexing), pinned
  through the injective `embWW' r` by `μ(d ⊗ d') = embW i d ⊗ embW' (r-i) d'` (`hμ`).
* **Duality**: `W^∨ = Module.Dual C_K W` carries the genuine dual action `ρWd` pinned
  pointwise by `(g·ℓ)(w) = g(ℓ(g⁻¹ w))` (`hρWd`); `Wd q = D(W^∨)_q` is its full
  eigenspace; the pairing `pair q : D(W)_q → (D(W^∨)_{-q} →ₗ K)` is pinned through
  `algebraMap K (CK p)` by genuine evaluation (`hpair` — the evaluation lands in `K`
  for the genuine objects). Perfectness is `Bijective (pair q)` together with
  `Bijective (pair q).flip`; bijectivity of `(pair q).flip` is literally the assertion
  that `D(W^∨)_{-q} → (D(W)_q)^∨` is an isomorphism. -/
theorem thm_2_4_11
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g) (k : ℕ), ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k)
    -- `W, W' ∈ Rep_{C_K}(G_K)`:
    (W : Type*) [AddCommGroup W] [Module (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    (W' : Type*) [AddCommGroup W'] [Module (CK p) W'] [Module.Finite (CK p) W']
    [Module K W'] [IsScalarTower K (CK p) W']
    (ρW : GK p K → (W →+ W))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    (ρW' : GK p K → (W' →+ W'))
    (hρW'_one : ρW' 1 = AddMonoidHom.id W')
    (hρW'_mul : ∀ g h, ρW' (g * h) = (ρW' g).comp (ρW' h))
    (hρW'_semilin : ∀ (g) (c : CK p) (w : W'), ρW' g (c • w) = (g • c) • ρW' g w)
    -- `DW q = D(W)_q` and `DW' q = D(W')_q`: full eigenspaces:
    (DW : ℤ → Type*) [∀ q, AddCommGroup (DW q)] [∀ q, Module K (DW q)]
    (embW : ∀ q, DW q →ₗ[K] W)
    (hembW_inj : ∀ q, Function.Injective (embW q))
    (hembW_eigen : ∀ (q) (d : DW q) (g),
      ρW g (embW q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embW q d)
    (hembW_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (embW q))
    (DW' : ℤ → Type*) [∀ q, AddCommGroup (DW' q)] [∀ q, Module K (DW' q)]
    (embW' : ∀ q, DW' q →ₗ[K] W')
    (hembW'_inj : ∀ q, Function.Injective (embW' q))
    (hembW'_eigen : ∀ (q) (d : DW' q) (g),
      ρW' g (embW' q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embW' q d)
    (hembW'_full : ∀ (q) (w : W'),
      (∀ g, ρW' g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) →
        w ∈ Set.range (embW' q))
    -- the Hodge-Tate hypotheses: the pinned Serre-Tate maps are bijective:
    (ξW : (DirectSum ℤ fun q => CK p ⊗[K] DW q) →ₗ[CK p] W)
    (hξW : ∀ (q) (c : CK p) (d : DW q),
      ξW (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW q) q (c ⊗ₜ[K] d)) = c • embW q d)
    (hHT_W : Function.Bijective ξW)
    (ξW' : (DirectSum ℤ fun q => CK p ⊗[K] DW' q) →ₗ[CK p] W')
    (hξW' : ∀ (q) (c : CK p) (d : DW' q),
      ξW' (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] DW' q) q (c ⊗ₜ[K] d)) = c • embW' q d)
    (hHT_W' : Function.Bijective ξW')
    -- unit data: `Dgr ∈ Gr_{K,f}`, `V(Dgr)` with its pinned action, and the full
    -- eigenspaces `DVD r = D(V(Dgr))_r`:
    (Dgr : ℤ → Type*) [∀ r, AddCommGroup (Dgr r)] [∀ r, Module K (Dgr r)]
    [∀ r, Module.Finite K (Dgr r)]
    (hDgr_fin : { r : ℤ | Nontrivial (Dgr r) }.Finite)
    (ρV : GK p K →
      ((DirectSum ℤ fun q => CK p ⊗[K] Dgr q) →+ (DirectSum ℤ fun q => CK p ⊗[K] Dgr q)))
    (hρV : ∀ (g) (q) (c : CK p) (d : Dgr q),
      ρV g (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q (c ⊗ₜ[K] d)) =
        DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) q
          ((zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) * g • c) ⊗ₜ[K] d))
    (DVD : ℤ → Type*) [∀ r, AddCommGroup (DVD r)] [∀ r, Module K (DVD r)]
    (embDVD : ∀ r, DVD r →ₗ[K] (DirectSum ℤ fun q => CK p ⊗[K] Dgr q))
    (hembDVD_inj : ∀ r, Function.Injective (embDVD r))
    (hembDVD_eigen : ∀ (r) (x : DVD r) (g),
      ρV g (embDVD r x) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • embDVD r x)
    (hembDVD_full : ∀ (r) (v : DirectSum ℤ fun q => CK p ⊗[K] Dgr q),
      (∀ g, ρV g v = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • v) → v ∈ Set.range (embDVD r))
    -- the unit `Dgr r → D(V(Dgr))_r`, pinned by `d ↦ 1 ⊗ d`:
    (unit : ∀ r, Dgr r →ₗ[K] DVD r)
    (hunit : ∀ (r) (d : Dgr r),
      embDVD r (unit r d) =
        DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dgr q) r ((1 : CK p) ⊗ₜ[K] d))
    -- tensor data: the diagonal action on `W ⊗_{C_K} W'`, its full eigenspaces, and
    -- the natural map `μ`:
    (ρWW' : GK p K → ((W ⊗[CK p] W') →+ (W ⊗[CK p] W')))
    (hρWW' : ∀ (g) (w : W) (w' : W'),
      ρWW' g (w ⊗ₜ[CK p] w') = ρW g w ⊗ₜ[CK p] ρW' g w')
    (DWW' : ℤ → Type*) [∀ r, AddCommGroup (DWW' r)] [∀ r, Module K (DWW' r)]
    (embWW' : ∀ r, DWW' r →ₗ[K] (W ⊗[CK p] W'))
    (hembWW'_inj : ∀ r, Function.Injective (embWW' r))
    (hembWW'_eigen : ∀ (r) (x : DWW' r) (g),
      ρWW' g (embWW' r x) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • embWW' r x)
    (hembWW'_full : ∀ (r) (t : W ⊗[CK p] W'),
      (∀ g, ρWW' g t = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-r) • t) →
        t ∈ Set.range (embWW' r))
    (μ : ∀ r, (DirectSum ℤ fun i => DW i ⊗[K] DW' (r - i)) →ₗ[K] DWW' r)
    (hμ : ∀ (r) (i) (d : DW i) (d' : DW' (r - i)),
      embWW' r (μ r (DirectSum.lof K ℤ (fun i => DW i ⊗[K] DW' (r - i)) i
          (d ⊗ₜ[K] d'))) = embW i d ⊗ₜ[CK p] embW' (r - i) d')
    -- duality data: the dual action on `W^∨`, its full eigenspaces, and the pinned
    -- evaluation pairing:
    (ρWd : GK p K → (Module.Dual (CK p) W →+ Module.Dual (CK p) W))
    (hρWd : ∀ (g) (ℓ : Module.Dual (CK p) W) (w : W),
      ρWd g ℓ w = g • (ℓ (ρW g⁻¹ w)))
    (Wd : ℤ → Type*) [∀ q, AddCommGroup (Wd q)] [∀ q, Module K (Wd q)]
    (embWd : ∀ q, Wd q →ₗ[K] Module.Dual (CK p) W)
    (hembWd_inj : ∀ q, Function.Injective (embWd q))
    (hembWd_eigen : ∀ (q) (e : Wd q) (g),
      ρWd g (embWd q e) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • embWd q e)
    (hembWd_full : ∀ (q) (ℓ : Module.Dual (CK p) W),
      (∀ g, ρWd g ℓ = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • ℓ) →
        ℓ ∈ Set.range (embWd q))
    (pair : ∀ q, DW q →ₗ[K] (Wd (-q) →ₗ[K] K))
    (hpair : ∀ (q) (d : DW q) (e : Wd (-q)),
      algebraMap K (CK p) (pair q d e) = embWd (-q) e (embW q d)) :
    -- unit of the equivalence is an isomorphism (degreewise); the counit is `ξW`,
    -- whose bijectivity is the Hodge-Tate hypothesis `hHT_W`:
    (∀ r, Function.Bijective (unit r)) ∧
    -- `D(W) ⊗ D(W') → D(W ⊗ W')` is an isomorphism (degreewise):
    (∀ r, Function.Bijective (μ r)) ∧
    -- the duality pairing is perfect; bijectivity of `(pair q).flip` is the
    -- isomorphism `D(W^∨)_{-q} ≃ (D(W)_q)^∨`:
    (∀ q, Function.Bijective (pair q)) ∧
    (∀ q, Function.Bijective (pair q).flip) := by
  sorry

end BrinonConrad_2_4_11

end PAdicHodge.Section02

end BrinonConrad_Thm_2_4_11
