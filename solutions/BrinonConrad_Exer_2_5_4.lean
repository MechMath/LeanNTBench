/- @problem
id:          NT-0120
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.2.5.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Exer_2_5_4.lean
status:      staging
targets:     exer_2_5_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/129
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
end PAdicHodge.Section02
namespace PAdicHodge.Section03
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped TensorProduct
section Exercises
section BrinonConrad_2_5_4
open PAdicHodge.Section02.PadicField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
set_option maxHeartbeats 1000000
/-- [exer:2.5.4] (Carried over from the start of the section's source file.) Given
`W ∈ Rep_{C_K}(G_K)` and an exact sequence `0 → W → W' → C_K → 0` of compatible
`C_K`-semilinear `G_K`-representations with a `C_K`-linear splitting `s`, the
function `τ : G_K → W` pinned through `incl` by `incl (τ g) = g • s 1 - s 1`
(equivalently, the `G_K`-action reads `g(w,c) = (g·w + g(c)·τ(g), g(c))` on
`W ⊕ C_K`) satisfies the 1-cocycle identity `τ(g'g) = g'·τ(g) + τ(g')` — the
source's identity; an earlier draft had the wrong final term `τ(g)`. Changing the
splitting, or passing to an equivariantly isomorphic extension, changes `τ` by a
1-coboundary `g ↦ g·w₀ - w₀` (so the class of `τ` in cocycles mod coboundaries
depends only on the extension class); and every 1-cocycle arises from an extension,
realized on `W × C_K` by the source's action formula. Together these package the
bijection `Ext¹_{C_K[G_K]}(C_K, W) → H¹(G_K, W)` through genuine extension data.

The `C_K` carrier and `G_K` action are now the constructed ones of the `PadicField`
foundation (`CK p = \widehat{\overline K}`, `GK p K = PadicAlgCl p ≃ₐ[K] PadicAlgCl p`
with `mulSemiringActionGK`); the `C_K`-semilinear `G_K`-representation `W` is still
abstract data (additive group, `C_K`-module, `G_K`-action with the explicit
semilinearity hypothesis), as in `Rep_{C_K}(G_K)`.

DEVIATIONS (honest omissions): continuity of the `G_K`-actions and of `τ` is not
modelled (the original did not model it either), so `H¹` here is plain (not
continuous) cohomology; part (4) of the exercise (`C_K`-linearity of the bijection)
is not stated, since the `C_K`-structures on both sides require the
pushout/pullback constructions that are not carried. -/
theorem exer_2_5_4
    (W : Type*) [AddCommGroup W] [Module (CK p) W] [DistribMulAction (GK p K) W]
    (hsemilinW : ∀ (g : GK p K) (c : CK p) (w : W), g • (c • w) = (g • c) • (g • w))
    -- the extension `0 → W → W' → C_K → 0` with compatible semilinear `G_K`-action
    (W' : Type*) [AddCommGroup W'] [Module (CK p) W'] [DistribMulAction (GK p K) W']
    (hsemilinW' : ∀ (g : GK p K) (c : CK p) (x : W'), g • (c • x) = (g • c) • (g • x))
    (incl : W →ₗ[CK p] W') (proj : W' →ₗ[CK p] CK p)
    (hincl : Function.Injective incl) (hproj : Function.Surjective proj)
    (hexact : LinearMap.range incl = LinearMap.ker proj)
    (hincl_equiv : ∀ (g : GK p K) (w : W), incl (g • w) = g • incl w)
    (hproj_equiv : ∀ (g : GK p K) (x : W'), proj (g • x) = g • proj x)
    -- a `C_K`-linear splitting, and the cocycle it defines, pinned through `incl`
    (s : CK p →ₗ[CK p] W') (hs : ∀ c : CK p, proj (s c) = c)
    (τ : GK p K → W) (hτ : ∀ g : GK p K, incl (τ g) = g • s 1 - s 1) :
    -- (i) `τ` is a 1-cocycle: `τ(g'g) = g'·τ(g) + τ(g')`.
    (∀ g' g : GK p K, τ (g' * g) = g' • τ g + τ g') ∧
    -- (ii) changing the splitting changes `τ` by a 1-coboundary.
    (∀ (s₂ : CK p →ₗ[CK p] W'), (∀ c : CK p, proj (s₂ c) = c) →
      ∀ (τ₂ : GK p K → W), (∀ g : GK p K, incl (τ₂ g) = g • s₂ 1 - s₂ 1) →
      ∃ w₀ : W, ∀ g : GK p K, τ g - τ₂ g = g • w₀ - w₀) ∧
    -- (iii-a) equivariantly isomorphic extension data give the same class in
    -- cocycles mod coboundaries.
    (∀ (W₂ : Type*) [AddCommGroup W₂] [Module (CK p) W₂] [DistribMulAction (GK p K) W₂]
        (incl₂ : W →ₗ[CK p] W₂) (proj₂ : W₂ →ₗ[CK p] CK p) (θ : W' ≃ₗ[CK p] W₂),
        (∀ (g : GK p K) (x : W'), θ (g • x) = g • θ x) →
        (∀ w : W, θ (incl w) = incl₂ w) →
        (∀ x : W', proj₂ (θ x) = proj x) →
        ∀ (s₂ : CK p →ₗ[CK p] W₂), (∀ c : CK p, proj₂ (s₂ c) = c) →
        ∀ (τ₂ : GK p K → W), (∀ g : GK p K, incl₂ (τ₂ g) = g • s₂ 1 - s₂ 1) →
        ∃ w₀ : W, ∀ g : GK p K, τ g - τ₂ g = g • w₀ - w₀) ∧
    -- (iii-b) every 1-cocycle arises from an extension: the source's action formula
    -- `g(w,c) = (g·w + g(c)·τ₀(g), g(c))` defines a semilinear `G_K`-action on
    -- `W × C_K` for which `w ↦ (w,0)` and `(w,c) ↦ c` are equivariant.
    (∀ τ₀ : GK p K → W, (∀ g' g : GK p K, τ₀ (g' * g) = g' • τ₀ g + τ₀ g') →
      ∀ act : GK p K → W × CK p → W × CK p,
        (∀ (g : GK p K) (w : W) (c : CK p),
          act g (w, c) = (g • w + (g • c) • τ₀ g, g • c)) →
        (∀ x : W × CK p, act 1 x = x) ∧
        (∀ (g' g : GK p K) (x : W × CK p), act (g' * g) x = act g' (act g x)) ∧
        (∀ (g : GK p K) (x y : W × CK p), act g (x + y) = act g x + act g y) ∧
        (∀ (g : GK p K) (c : CK p) (x : W × CK p), act g (c • x) = (g • c) • act g x) ∧
        (∀ (g : GK p K) (w : W), act g (w, 0) = (g • w, 0)) ∧
        (∀ (g : GK p K) (x : W × CK p), (act g x).2 = g • x.2)) := by
  constructor
  · intro g' g
    apply hincl
    have hg : g • s 1 = incl (τ g) + s 1 :=
      (sub_eq_iff_eq_add).mp (hτ g).symm
    rw [hτ (g' * g), ← smul_smul, hg, smul_add, map_add, hincl_equiv]
    rw [add_sub_assoc, ← hτ g']
  constructor
  · intro s₂ hs₂ τ₂ hτ₂
    have hker : s 1 - s₂ 1 ∈ LinearMap.ker proj := by
      simp [LinearMap.mem_ker, map_sub, hs, hs₂]
    rw [← hexact] at hker
    obtain ⟨w₀, hw₀⟩ := hker
    refine ⟨w₀, ?_⟩
    intro g
    apply hincl
    simp only [map_sub, hincl_equiv, hw₀, hτ g, hτ₂ g, smul_sub]
    abel
  constructor
  · intro W₂ _ _ _ incl₂ proj₂ θ hθ hincl₂ hproj₂ s₂ hs₂ τ₂ hτ₂
    have hproj_symm : proj (θ.symm (s₂ 1)) = 1 := by
      have hh := hproj₂ (θ.symm (s₂ 1))
      rw [θ.apply_symm_apply, hs₂] at hh
      exact hh.symm
    have hker : s 1 - θ.symm (s₂ 1) ∈ LinearMap.ker proj := by
      simp [LinearMap.mem_ker, map_sub, hs, hproj_symm]
    rw [← hexact] at hker
    obtain ⟨w₀, hw₀⟩ := hker
    refine ⟨w₀, ?_⟩
    intro g
    have hθw : θ (incl w₀) = θ (s 1) - s₂ 1 := by
      rw [hw₀]
      simp [map_sub]
    have hincl₂_equiv : ∀ (g : GK p K) (w : W),
        incl₂ (g • w) = g • incl₂ w := by
      intro g w
      calc
        incl₂ (g • w) = θ (incl (g • w)) := (hincl₂ (g • w)).symm
        _ = θ (g • incl w) := congrArg θ (hincl_equiv g w)
        _ = g • θ (incl w) := hθ g (incl w)
        _ = g • incl₂ w := by rw [hincl₂]
    have hτtransport : incl₂ (τ g) = g • θ (s 1) - θ (s 1) := by
      calc
        incl₂ (τ g) = θ (incl (τ g)) := (hincl₂ (τ g)).symm
        _ = θ (g • s 1 - s 1) := congrArg θ (hτ g)
        _ = g • θ (s 1) - θ (s 1) := by rw [map_sub, hθ]
    apply hincl
    apply θ.injective
    simp only [map_sub, hincl₂]
    rw [hτtransport, hτ₂ g, hincl₂_equiv g w₀, ← hincl₂ w₀, hθw]
    simp only [smul_sub]
    abel
  · intro τ₀ hτ₀ act hact
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rcases x with ⟨w, c⟩
      have hτone : τ₀ 1 = 0 := by
        have hh := hτ₀ 1 1
        simp only [one_mul, one_smul] at hh
        have hh' : τ₀ 1 + τ₀ 1 = τ₀ 1 + 0 := by simpa using hh.symm
        exact add_left_cancel hh'
      rw [hact 1 w c]
      simp [hτone]
    · intro g' g x
      rcases x with ⟨w, c⟩
      rw [hact (g' * g) w c, hact g w c,
        hact g' (g • w + (g • c) • τ₀ g) (g • c)]
      apply Prod.ext
      · simp only [smul_smul]
        rw [hτ₀ g' g]
        conv_lhs => rw [smul_add]
        conv_rhs => rw [smul_add]
        rw [hsemilinW g' (g • c) (τ₀ g)]
        simp only [smul_smul]
        abel
      · exact (smul_smul g' g c).symm
    · intro g x y
      rcases x with ⟨w₁, c₁⟩
      rcases y with ⟨w₂, c₂⟩
      change act g (w₁ + w₂, c₁ + c₂) = act g (w₁, c₁) + act g (w₂, c₂)
      rw [hact g (w₁ + w₂) (c₁ + c₂), hact g w₁ c₁, hact g w₂ c₂]
      apply Prod.ext
      · change g • (w₁ + w₂) + (g • (c₁ + c₂)) • τ₀ g =
          (g • w₁ + (g • c₁) • τ₀ g) + (g • w₂ + (g • c₂) • τ₀ g)
        simp only [smul_add, add_smul]
        abel
      · change g • (c₁ + c₂) = g • c₁ + g • c₂
        exact smul_add g c₁ c₂
    · intro g c x
      rcases x with ⟨w, d⟩
      change act g (c • w, c • d) = (g • c) • act g (w, d)
      rw [hact g (c • w) (c • d), hact g w d]
      apply Prod.ext
      · change g • (c • w) + (g • (c * d)) • τ₀ g =
          (g • c) • (g • w + (g • d) • τ₀ g)
        rw [hsemilinW g c w, smul_mul' g c d, mul_smul, smul_add]
      · change g • (c * d) = (g • c) * (g • d)
        exact smul_mul' g c d
    · intro g w
      rw [hact g w 0]
      simp
    · intro g x
      rcases x with ⟨w, c⟩
      rw [hact g w c]

end BrinonConrad_2_5_4

end Exercises

end PAdicHodge.Section03
