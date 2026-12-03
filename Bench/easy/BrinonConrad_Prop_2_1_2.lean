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
import Mathlib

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
  sorry

end BrinonConrad_2_1_2

end PAdicHodge.Section02

end BrinonConrad_Prop_2_1_2
