/- @problem
id:          NT-0110
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.2.3.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Lem_2_3_1.lean
status:      in-review
targets:     lem_2_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/119
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.PAdicHodge.DeRhamStatement

namespace BrinonConrad_Lem_2_3_1.Foundation.PAdicHodge.Section02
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

end BrinonConrad_Lem_2_3_1.Foundation.PAdicHodge.Section02
namespace BrinonConrad_Lem_2_3_1


namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-- The canonical ring embedding `ℤ_p →+* C_K` (through `ℚ_p`), used to interpret values
of the `p`-adic cyclotomic character (and its integer powers) as scalars of `C_K`. -/
noncomputable def zpEmbed (p : ℕ) [Fact p.Prime] (CK : Type*) [Field CK] [Algebra ℚ_[p] CK] :
    ℤ_[p] →+* CK :=
  (algebraMap ℚ_[p] CK).comp PadicInt.Coe.ringHom

section BrinonConrad_2_3_1
open BrinonConrad_Lem_2_3_1.Foundation.PAdicHodge.Section02.PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [lem:2.3.1] (Serre-Tate) For `W ∈ Rep_{C_K}(G_K)`, the natural `C_K`-linear
`G_K`-equivariant map `ξ_W : ⊕_q (C_K ⊗_K W[q]) → W` (the form of Remark 2.3.2;
equivalently `⊕_q (C_K(-q) ⊗_K W{q}) → W`) is injective. In particular `W[q] = 0` for
all but finitely many `q`, `dim_K W[q] < ∞` for all `q`, and
`∑_q dim_K W[q] ≤ dim_{C_K} W`, with equality iff `ξ_W` is an isomorphism.

Constructed pinning (see module docstring): the constructed `p`-adic carriers
`CK p = \widehat{\overline K}` and `G_K = GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p` of
the `PadicField` foundation, with the cyclotomically pinned `χ` of `thm_2_2_7`; `ρW` is
a semilinear group action of `G_K` on the finite-dimensional `C_K`-vector space `W`;
`Dq q` is the full `χ^{-q}`-eigenspace of `W` (injective `emb`, eigenspace equation,
fullness); `ξ` is pinned on each summand by `ξ (c ⊗ d) = c • emb q d` (`hξ`), which
determines it on all of the direct sum. Continuity of `ρW` is not carried (the source
proof does not use it). -/
theorem lem_2_3_1
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g) (k : ℕ), ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k)
    -- `W ∈ Rep_{C_K}(G_K)`: a finite-dimensional `C_K`-vector space with a semilinear
    -- `G_K`-action:
    (W : Type*) [AddCommGroup W] [Module (CK p) W] [Module.Finite (CK p) W]
    [Module K W] [IsScalarTower K (CK p) W]
    (ρW : GK p K → (W →+ W))
    (hρW_one : ρW 1 = AddMonoidHom.id W)
    (hρW_mul : ∀ g h, ρW (g * h) = (ρW g).comp (ρW h))
    (hρW_semilin : ∀ (g) (c : CK p) (w : W), ρW g (c • w) = (g • c) • ρW g w)
    -- `Dq q = W[q]`: the **full** `χ^{-q}`-eigenspace of `W`:
    (Dq : ℤ → Type*) [∀ q, AddCommGroup (Dq q)] [∀ q, Module K (Dq q)]
    (emb : ∀ q, Dq q →ₗ[K] W)
    (hemb_inj : ∀ q, Function.Injective (emb q))
    (hemb_eigen : ∀ (q) (d : Dq q) (g),
      ρW g (emb q d) = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • emb q d)
    (hemb_full : ∀ (q) (w : W),
      (∀ g, ρW g w = zpEmbed p (CK p) (χ g : ℤ_[p]) ^ (-q) • w) → w ∈ Set.range (emb q))
    -- the natural multiplication map `ξ_W`, pinned by `c ⊗ d ↦ c • emb q d`:
    (ξ : (DirectSum ℤ fun q => CK p ⊗[K] Dq q) →ₗ[CK p] W)
    (hξ : ∀ (q) (c : CK p) (d : Dq q),
      ξ (DirectSum.lof (CK p) ℤ (fun q => CK p ⊗[K] Dq q) q (c ⊗ₜ[K] d)) = c • emb q d) :
    Function.Injective ξ ∧
    { q : ℤ | Nontrivial (Dq q) }.Finite ∧
    (∀ q, Module.Finite K (Dq q)) ∧
    (Function.support fun q : ℤ => Module.finrank K (Dq q)).Finite ∧
    (∑' q : ℤ, Module.finrank K (Dq q)) ≤ Module.finrank (CK p) W ∧
    ((∑' q : ℤ, Module.finrank K (Dq q)) = Module.finrank (CK p) W ↔
      Function.Bijective ξ) := by
  sorry

end BrinonConrad_2_3_1

end PAdicHodge.Section02

end BrinonConrad_Lem_2_3_1
