/- @problem
id:          NT-0123
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.3.2.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_3_2_3.lean
status:      in-review
targets:     lem_3_2_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/132
upstream:
reviewed_by:
defects:
-/
import solutions.ProofSupport.NT0123MixedUniverse

namespace BrinonConrad_Lem_3_2_3


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-! ## §3.0 Semilinear algebra preliminaries. -/

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

/-! ## §3.2 Torsion and lattice representations

We now lift coefficients from `F_p` to `Z_p`. We fix a Cohen ring `𝒪` (= `𝒪_ℰ`): a
complete DVR of characteristic `0` with uniformizer `p` and residue field `E`, with a
Frobenius lift `φ : 𝒪 → 𝒪` of `φ_E`. We carry `𝒪` as a `variable` with its instances,
and the extra structural data (`φ`, residue iso, uniformizer) as hypotheses. -/

section Cohen

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
-- the Frobenius lift `φ : 𝒪_ℰ → 𝒪_ℰ`
variable (φ : 𝒪 →+* 𝒪)

section BrinonConrad_3_2_3

/-- [lem:3.2.3] The category `ΦM_{𝒪_ℰ}^ét` is abelian: for a morphism `f : ℳ' → ℳ`
of étale φ-modules over `𝒪_ℰ`, the *induced* Frobenii of `ker f`, `im f`, `coker f`
are again étale, pinned exactly as in Lemma 3.1.3 (restriction of `φ_{ℳ'}`/`φ_ℳ` on
kernel and image, the residue-class map on the cokernel). The Cohen pair is pinned:
a surjective residue map `π𝒪 : 𝒪 → E` with kernel `(p)` (so `p` is a uniformizer of
the DVR `𝒪`), under which the Frobenius lift `φ` reduces to the `p`-power Frobenius
`φ_E` of `E` (`hπ𝒪_frob`). DEVIATION: `p`-adic completeness of `𝒪` is not carried,
and étaleness is the span form of `IsEtaleSemilinear` (equivalent over the genuine
Cohen ring). -/
theorem lem_3_2_3
    (π𝒪 : 𝒪 →+* E) (hπ𝒪_surj : Function.Surjective π𝒪)
    (hπ𝒪_ker : RingHom.ker π𝒪 = Ideal.span {(p : 𝒪)})
    (hπ𝒪_frob : ∀ x : 𝒪, π𝒪 (φ x) = (π𝒪 x) ^ p)
    (M' M : Type*) [AddCommGroup M'] [Module 𝒪 M'] [Module.Finite 𝒪 M']
    [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    (φM' : SemilinearEnd 𝒪 φ M') (φM : SemilinearEnd 𝒪 φ M)
    (hM' : IsEtaleSemilinear 𝒪 φ M' φM') (hM : IsEtaleSemilinear 𝒪 φ M φM)
    (f : M' →ₗ[𝒪] M) (hcomm : ∀ x, f (φM'.toFun x) = φM.toFun (f x)) :
    (∃ φker : SemilinearEnd 𝒪 φ (LinearMap.ker f),
        (∀ x : LinearMap.ker f, (φker.toFun x : M') = φM'.toFun (x : M')) ∧
        IsEtaleSemilinear 𝒪 φ (LinearMap.ker f) φker) ∧
    (∃ φim : SemilinearEnd 𝒪 φ (LinearMap.range f),
        (∀ y : LinearMap.range f, (φim.toFun y : M) = φM.toFun (y : M)) ∧
        IsEtaleSemilinear 𝒪 φ (LinearMap.range f) φim) ∧
    (∃ φcoker : SemilinearEnd 𝒪 φ (M ⧸ LinearMap.range f),
        (∀ x : M, φcoker.toFun (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (φM.toFun x)) ∧
        IsEtaleSemilinear 𝒪 φ (M ⧸ LinearMap.range f) φcoker) := by
  have hp : (p : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [← IsLocalRing.ker_eq_maximalIdeal π𝒪 hπ𝒪_surj, hπ𝒪_ker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hflat := NT0123ProofSupport.frobeniusLift_flat p 𝒪 φ hp
  have hinj := NT0123MixedUniverse.finite_linearization_injective p 𝒪 φ E
    π𝒪 hπ𝒪_surj hπ𝒪_ker M φM.toFun φM.map_add' φM.map_smul' hM.span_range
  let φker : SemilinearEnd 𝒪 φ (LinearMap.ker f) :=
    { toFun := NT0123MixedUniverse.kernelT f φM'.toFun φM.toFun φM.map_add' hcomm
      map_add' := NT0123MixedUniverse.kernelT_add f φM'.toFun φM.toFun
        φM'.map_add' φM.map_add' hcomm
      map_smul' := NT0123MixedUniverse.kernelT_smul φ f φM'.toFun φM.toFun
        φM'.map_smul' φM.map_add' hcomm }
  have hker : IsEtaleSemilinear 𝒪 φ (LinearMap.ker f) φker := by
    constructor
    exact NT0123MixedUniverse.kernelT_span_of_injective_linearization φ f
      φM'.toFun φM.toFun φM'.map_add' φM'.map_smul'
      φM.map_add' φM.map_smul' hcomm hflat
      ((NT0123MixedUniverse.linearization_surjective_iff φ
        φM'.toFun φM'.map_add' φM'.map_smul').mpr hM'.span_range) hinj
  let φim : SemilinearEnd 𝒪 φ (LinearMap.range f) :=
    { toFun := NT0123ProofSupport.imageT φM'.toFun φM.toFun f hcomm
      map_add' := NT0123ProofSupport.imageT_add φM'.toFun φM.toFun
        φM.map_add' f hcomm
      map_smul' := NT0123ProofSupport.imageT_smul φ φM'.toFun φM.toFun
        φM.map_smul' f hcomm }
  have him : IsEtaleSemilinear 𝒪 φ (LinearMap.range f) φim := by
    constructor
    exact NT0123ProofSupport.imageT_span φM'.toFun φM.toFun f hcomm hM'.span_range
  have hpres : ∀ x ∈ LinearMap.range f, φM.toFun x ∈ LinearMap.range f := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨φM'.toFun y, hcomm y⟩
  have hzero : φM.toFun 0 = 0 := by
    have h := φM.map_add' 0 0
    simpa using h
  let φcoker : SemilinearEnd 𝒪 φ (M ⧸ LinearMap.range f) :=
    { toFun := NT0123ProofSupport.quotientT φM.toFun φM.map_add' hzero
        (LinearMap.range f) hpres
      map_add' := NT0123ProofSupport.quotientT_add φM.toFun φM.map_add' hzero
        (LinearMap.range f) hpres
      map_smul' := NT0123ProofSupport.quotientT_smul φ φM.toFun φM.map_add' hzero
        φM.map_smul' (LinearMap.range f) hpres }
  have hcoker : IsEtaleSemilinear 𝒪 φ (M ⧸ LinearMap.range f) φcoker := by
    constructor
    exact NT0123ProofSupport.quotientT_span φM.toFun φM.map_add' hzero
      (LinearMap.range f) hpres hM.span_range
  refine ⟨⟨φker, ?_, hker⟩, ⟨φim, ?_, him⟩, ⟨φcoker, ?_, hcoker⟩⟩
  · intro x
    rfl
  · intro x
    rfl
  · intro x
    rfl


end BrinonConrad_3_2_3

end Cohen

end PAdicHodge.Section03

end BrinonConrad_Lem_3_2_3
