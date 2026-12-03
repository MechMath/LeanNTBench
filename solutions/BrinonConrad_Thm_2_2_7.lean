/- @problem
id:          NT-0116
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.2.2.7
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Thm_2_2_7.lean
status:      in-review
targets:     thm_2_2_7, thm_2_2_7'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/125
upstream:
reviewed_by:
defects:
-/
import UntwistedRank
import DegreeZero
import OriginalCompleteGeneral



namespace PAdicHodge.Section02

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

section BrinonConrad_2_2_7
noncomputable section
set_option synthInstance.maxHeartbeats 1000000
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
/-- `G_K` fixes the image of `K` in `C_K`. -/
theorem smul_algebraMap (σ : GK p K) (a : K) :
    σ • (algebraMap K (CK p) a) = algebraMap K (CK p) a := by
  have h : algebraMap K (CK p) a = ((algebraMap K (PadicAlgCl p) a : PadicAlgCl p) : CK p) := by
    rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p) (CK p)]; rfl
  rw [h, smul_coe, AlgEquiv.smul_def, σ.commutes]

variable (p K)

/-- The canonical embedding `ℤ_p → C_K` (through `ℚ_p`), used to read cyclotomic
character values as scalars of `C_K`. -/
def zpToCK : ℤ_[p] →+* CK p := (algebraMap ℚ_[p] (CK p)).comp PadicInt.Coe.ringHom

end PadicField

/-! ## §2.2 — Continuous cohomology of `C_K(θ)`. -/

open PadicField

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]

/-- Continuous `1`-cocycles for the `θ`-twisted semilinear action `g · x = θ(g)·(g • x)`
on `C_K` (`θ : G_K → C_Kˣ`), as a `K`-submodule of `G_K → C_K`.  `θ = χ^r` gives the
Tate twist `C_K(r)`; `θ = η` gives `C_K(η)`; `θ = 1` gives `C_K` itself.  `K`-scaling
preserves the cocycle condition because `G_K` fixes `K` (`PadicField.smul_algebraMap`). -/
def continuousTwistedCocycle (θ : GK p K → (CK p)ˣ) : Submodule K (GK p K → CK p) where
  carrier := { c | Continuous c ∧ ∀ g h : GK p K, c (g * h) = c g + (θ g : CK p) * g • c h }
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    refine ⟨ha.add hb, fun g h => ?_⟩
    simp only [Pi.add_apply, ha2 g h, hb2 g h, smul_add]; ring
  smul_mem' := by
    rintro a c ⟨hc, hc2⟩
    refine ⟨hc.const_smul a, fun g h => ?_⟩
    simp only [Pi.smul_apply, hc2 g h, Algebra.smul_def, smul_mul',
      PadicField.smul_algebraMap]
    ring

/-- `1`-coboundaries `g ↦ θ(g)·(g • m) − m` for the `θ`-twisted action, as a
`K`-submodule of `G_K → C_K`. -/
def twistedCoboundary (θ : GK p K → (CK p)ˣ) : Submodule K (GK p K → CK p) :=
  Submodule.span K { c | ∃ m : CK p, c = fun g => (θ g : CK p) * g • m - m }

/-- `H¹_cont(G_K, C_K(θ))` as the genuine quotient of continuous `θ`-twisted cocycles by
coboundaries (a `K`-vector space). -/
def H1cont (θ : GK p K → (CK p)ˣ) : Type _ :=
  continuousTwistedCocycle p K θ ⧸
    (twistedCoboundary p K θ).comap (continuousTwistedCocycle p K θ).subtype

instance (θ : GK p K → (CK p)ˣ) : AddCommGroup (H1cont p K θ) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (θ : GK p K → (CK p)ˣ) : Module K (H1cont p K θ) :=
  inferInstanceAs (Module K (_ ⧸ _))

/-- The cyclotomic twist `θ = χ^r : G_K → C_Kˣ`, sending `g` to the image in `C_Kˣ`
of `χ(g)^r ∈ ℤ_pˣ`.  `θ = χ^r` encodes the Tate twist `C_K(r)`. -/
def cyclotomicTwist (χ : GK p K →* ℤ_[p]ˣ) (r : ℤ) : GK p K → (CK p)ˣ :=
  fun g => Units.map (zpToCK p).toMonoidHom (χ g) ^ r

/-! ## [2.2.7] Tate–Sen. -/

/-- [thm:2.2.7(a)] (Tate–Sen) For a `p`-adic field `K` with absolute Galois group
`G_K`, `C_K = \widehat{\overline K}`, and `χ : G_K → ℤ_pˣ` the `p`-adic cyclotomic
character (pinned by its action on `p`-power roots of unity, `hχ_cyclo`):
`K = C_K^{G_K}` (no transcendental invariants); `C_K(r)^{G_K} = 0` for `r ≠ 0`;
`H¹_cont(G_K, C_K(r)) = 0` for `r ≠ 0`; and `H¹_cont(G_K, C_K)` is `1`-dimensional
over `K`.  The whole `C_K`/action infrastructure is constructed (see `PadicField`),
so no isometry/pinning hypotheses are needed. -/
theorem thm_2_2_7
    (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (χ : GK p K →* ℤ_[p]ˣ)
    (hχ_cyclo : ∀ (n : ℕ) (ζ : CK p), IsPrimitiveRoot ζ (p ^ n) →
      ∀ (g : GK p K) (k : ℕ),
        ((χ g : ℤ_[p]) - (k : ℤ_[p])) ∈ Ideal.span {((p : ℤ_[p]) ^ n)} →
        g • ζ = ζ ^ k) :
    -- `K = C_K^{G_K}`:
    ({ x : CK p | ∀ g : GK p K, g • x = x } = Set.range (algebraMap K (CK p))) ∧
    -- `C_K(r)^{G_K} = 0` for `r ≠ 0`:
    (∀ r : ℤ, r ≠ 0 →
      { x : CK p | ∀ g : GK p K, (cyclotomicTwist p K χ r g : CK p) * g • x = x } = {0}) ∧
    -- `H¹_cont(G_K, C_K(r)) = 0` for `r ≠ 0`:
    (∀ r : ℤ, r ≠ 0 → Subsingleton (H1cont p K (cyclotomicTwist p K χ r))) ∧
    -- `H¹_cont(G_K, C_K)` is `1`-dimensional over `K`:
    (Module.finrank K (H1cont p K (fun _ => 1)) = 1) := by
  obtain ⟨h0,hr⟩ := BrinonConrad_Thm_2_2_7.PAdicHodge.Section02.cyclotomic_degree_zero p K χ hχ_cyclo
  exact ⟨h0,hr,BrinonConrad_Thm_2_2_7.PAdicHodge.Section02.cyclotomic_nonzero_H1 p K χ hχ_cyclo,
    BrinonConrad_Thm_2_2_7.PAdicHodge.Section02.untwisted_H1_finrank p K χ hχ_cyclo⟩

/-- [thm:2.2.7(b)] (Tate–Sen, general character) For a continuous character
`η : G_K → 𝒪_K^×` such that `η(G_K)` is a commutative `p`-adic Lie group of dimension
`≤ 1` (finite, or containing `ℤ_p` as an open subgroup), with `C_K(η)` the twisted
module `g · c = η(g) g(c)` and `I_K` the inertia subgroup:
`H^i_cont(G_K, C_K(η)) = 0` for `i = 0, 1` when `η(I_K)` is infinite, and these are
`1`-dimensional over `K` when `η(I_K)` is finite.

Pinning: `η` is valued in `𝒪_K^×` (`hη_K`: values in the image of `K`; `hη_int`: norm
`1`); the Lie condition `hη_lie` (finite image, or a continuous injective `ℤ_p ↪ C_Kˣ`
onto a relatively open part of the image); inertia `I_K` via its residue-field
characterization `hIK`. -/
theorem thm_2_2_7'
    (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (η : GK p K →* (CK p)ˣ)
    (hη_cont : Continuous fun g : GK p K => ((η g : (CK p)ˣ) : CK p))
    (hη_K : ∀ g, ((η g : (CK p)ˣ) : CK p) ∈ Set.range (algebraMap K (CK p)))
    (hη_int : ∀ g, ‖((η g : (CK p)ˣ) : CK p)‖ = 1)
    (hη_lie : (Set.range fun g => η g).Finite ∨
      ∃ j : Multiplicative ℤ_[p] →* (CK p)ˣ,
        Continuous (fun z => ((j z : (CK p)ˣ) : CK p)) ∧ Function.Injective j ∧
        (Set.range fun z => ((j z : (CK p)ˣ) : CK p)) ⊆
          (Set.range fun g => ((η g : (CK p)ˣ) : CK p)) ∧
        ∃ V : Set (CK p), IsOpen V ∧
          (Set.range fun g => ((η g : (CK p)ˣ) : CK p)) ∩ V =
            (Set.range fun z => ((j z : (CK p)ˣ) : CK p)))
    (IK : Subgroup (GK p K))
    (hIK : ∀ g, g ∈ IK ↔ ∀ x : CK p, x ∈ Set.range ((↑) : PadicAlgCl p → CK p) →
      ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) :
    -- `η(I_K)` infinite: `H⁰ = H¹ = 0`:
    ((Set.range fun g : IK => η (g : GK p K)).Infinite →
      ({ x : CK p | ∀ g, ((η g : (CK p)ˣ) : CK p) * g • x = x } = {0}) ∧
      Subsingleton (H1cont p K (fun g => η g))) ∧
    -- `η(I_K)` finite: `H⁰` and `H¹` are `1`-dimensional over `K`:
    ((Set.range fun g : IK => η (g : GK p K)).Finite →
      (∃ s : Submodule K (CK p),
        (s : Set (CK p)) = { x : CK p | ∀ g, ((η g : (CK p)ˣ) : CK p) * g • x = x } ∧
        Module.finrank K s = 1) ∧
      Module.finrank K (H1cont p K (fun g => η g)) = 1) := by
  exact BrinonConrad_Thm_2_2_7.PAdicHodge.Section02.original_complete_general p K η hη_cont hη_K hη_int hη_lie IK hIK

end
end BrinonConrad_2_2_7
end PAdicHodge.Section02
