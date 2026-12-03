/- @problem
id:          NT-0107
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.2.5.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Exer_2_5_1.lean
status:      staging
targets:     exer_2_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/116
upstream:
reviewed_by:
defects:
-/
import Mathlib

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
section BrinonConrad_2_5_1
open PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
/-- [exer:2.5.1] For a subextension `L/K` of `\overline K/K`, the completed subfield
`\widehat L ⊆ C_K` determines `L`: more precisely `\widehat L ∩ \overline K = L`.

Constructed pinning (see module docstring): `K` a finite intermediate field of
`PadicAlgCl p = \overline{ℚ_p}`; `CK p = C_K = \widehat{\overline K}` (defeq `ℂ_[p]`);
`\overline K` is the image of `PadicAlgCl p` in `CK p`; `L` an intermediate field of
`CK p / K` contained in `\overline K` (so `L/K` is a subextension of `\overline K/K`);
`\widehat L` is `closure (L : Set (CK p))`. The conclusion is
`\widehat L ∩ \overline K = L`. -/
theorem exer_2_5_1
    (L : IntermediateField K (CK p))
    (hLK : (L : Set (CK p)) ⊆ Set.range ((↑) : PadicAlgCl p → CK p)) :
    closure (L : Set (CK p)) ∩ Set.range ((↑) : PadicAlgCl p → CK p) = (L : Set (CK p)) := by
  classical
  ext z
  constructor
  · rintro ⟨hzcl, hzalg⟩
    rcases hzalg with ⟨x, rfl⟩
    let F := PadicAlgCl p
    let S : Finset F := {x' ∈ ((minpoly ℚ_[p] x).rootSet F).toFinset | x' ≠ x}
    let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x' => ‖x - x'‖)
      (Finset.image_nonempty.mpr hS) else 1
    have norm_sub_le : ∀ x' : F, IsConjRoot ℚ_[p] x x' → x ≠ x' → δ ≤ ‖x - x'‖ := by
      intro x' conj ne
      by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
      · apply Finset.min'_le (S.image fun x' => ‖x - x'‖) (‖x - x'‖)
        apply Finset.mem_image_of_mem
        simp only [Finset.mem_filter, Set.mem_toFinset, S]
        rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)]
        exact ⟨conj, ne.symm⟩
      · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
          Set.mem_toFinset, not_not, S] at hS
        rw [isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)] at conj
        exact (ne (hS conj).symm).elim
    have δpos : 0 < δ := by
      by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
      · simp only [Finset.lt_min'_iff, Finset.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        rintro x' hx'
        simp only [Finset.mem_filter, Set.mem_toFinset, S] at hx'
        rw [norm_pos_iff, sub_ne_zero]
        exact hx'.2.symm
      · simp
    obtain ⟨y, hyL, hyDist⟩ := Metric.mem_closure_iff.mp hzcl δ δpos
    obtain ⟨d, hd⟩ := hLK hyL
    have hdist : ‖x - d‖ < δ := by
      have hn : ‖x - d‖ = dist (x : CK p) y := by
        rw [dist_eq_norm, ← hd]
        simp only [PadicComplex.coe_eq, ← map_sub]
        rw [← PadicComplex.coe_eq p (x - d), ← PadicComplex.norm_extends]
      rw [hn]
      simpa [dist_comm] using hyDist
    have hc : x ∈ IntermediateField.adjoin ℚ_[p] ({d} : Set F) := by
      apply IsKrasner.krasner
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable
        (IsAlgClosed.splits ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] F)))
        (Algebra.IsIntegral.isIntegral d)
      intro x' hconj hne
      exact lt_of_lt_of_le hdist (norm_sub_le x' hconj hne)
    let LQ : IntermediateField ℚ_[p] (CK p) := L.restrictScalars ℚ_[p]
    let iF : F →ₐ[F] (CK p) :=
      { toRingHom := algebraMap F (CK p)
        commutes' := fun _ => rfl }
    let iQ : F →ₐ[ℚ_[p]] (CK p) := AlgHom.restrictScalars ℚ_[p] iF
    let LF : IntermediateField ℚ_[p] F := IntermediateField.comap iQ LQ
    have hdi : iQ d = y := by
      simpa [iQ, iF, PadicComplex.coe_eq] using hd
    have hdLF : d ∈ LF := by
      change (iQ d) ∈ LQ
      rw [hdi]
      exact hyL
    have hgen : IntermediateField.adjoin ℚ_[p] ({d} : Set F) ≤ LF := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      simp only [Set.mem_singleton_iff] at ha
      subst a
      exact hdLF
    have hxLF : x ∈ LF := hgen hc
    change (iQ x) ∈ L at hxLF
    simpa [iQ, iF, PadicComplex.coe_eq] using hxLF

  · intro hz
    exact ⟨subset_closure hz, hLK hz⟩

end BrinonConrad_2_5_1

end PAdicHodge.Section02
