import Common.Iwasawa.UnramifiedGalois
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

set_option autoImplicit false

/-! Canonically valued finite p-adic fields and their unramified elliptic cohomology. -/

namespace LeanNTBench.Iwasawa

open scoped NNReal
open scoped Pointwise

variable (l : ℕ) [Fact l.Prime]

/-- The valuation ring of the fixed `l`-adic algebraic closure. -/
noncomputable def padicClosureIntegerRing : ValuationSubring (PadicAlgCl l) :=
  (Valued.v : Valuation (PadicAlgCl l) ℝ≥0).valuationSubring

/-- The valuation ring induced on an intermediate finite extension of `ℚ_l`. -/
noncomputable def finitePadicIntegerRing
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : ValuationSubring K :=
  (padicClosureIntegerRing l).comap (algebraMap K (PadicAlgCl l))

variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical integer ring of a finite p-adic extension is a DVR.
This supplies the ring structure required to state intrinsic good reduction. -/
noncomputable instance finitePadicIntegerRing_isDiscreteValuationRing
    [FiniteDimensional ℚ_[l] K] :
    IsDiscreteValuationRing (finitePadicIntegerRing l K) := by
  letI : NormedField K := SubfieldClass.toNormedField K
  letI : IsUltrametricDist K := IsUltrametricDist.subtype (fun x => x ∈ K)
  letI : Valued K ℝ≥0 := @NormedField.toValued K (SubfieldClass.toNormedField K) (IsUltrametricDist.subtype (fun x => x ∈ K))
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[l] K
  letI : CompactSpace (Valued.integer K) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact {x : K | ‖x‖₊ ≤ 1}
    simpa only [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : K) 1)
  letI : (Valued.v : Valuation K ℝ≥0).IsNontrivial := by
    rw [Valuation.isNontrivial_iff_exists_lt_one]
    obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, norm_pos_iff.mp hx0, hx1⟩
  have h := Valued.integer.isDiscreteValuationRing_of_compactSpace (K := K) (Γ₀ := ℝ≥0)
  exact h

/-- Every automorphism over a p-adic subfield preserves the spectral norm. -/
private theorem padicAut_nnnorm (σ : PadicAlgCl l ≃ₐ[K] PadicAlgCl l)
    (x : PadicAlgCl l) : ‖σ x‖₊ = ‖x‖₊ := by
  apply NNReal.coe_injective
  change ‖σ x‖ = ‖x‖
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[l]) x).symm

/-- The canonical valuation on the p-adic algebraic closure is invariant under
the full absolute Galois group. -/
theorem padicClosureIntegerRing_decomposition_eq_top :
    (padicClosureIntegerRing l).decompositionSubgroup K = ⊤ := by
  apply top_unique
  intro σ _
  rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
  apply ValuationSubring.toSubring_injective
  ext x
  rw [ValuationSubring.pointwise_smul_toSubring,
    Subring.mem_pointwise_smul_iff_inv_smul_mem]
  change (Valued.v : Valuation (PadicAlgCl l) ℝ≥0) ((σ⁻¹) x) ≤ 1 ↔
    (Valued.v : Valuation (PadicAlgCl l) ℝ≥0) x ≤ 1
  rw [PadicAlgCl.valuation_def, PadicAlgCl.valuation_def,
    padicAut_nnnorm l K σ⁻¹ x]

/-- An algebraic subextension is unramified when the actual inertia kernel
of the canonical `l`-adic valuation fixes every element of it. -/
def IsUnramifiedSubextension
    (L : IntermediateField K (PadicAlgCl l)) : Prop :=
  ∀ i : (padicClosureIntegerRing l).inertiaSubgroup K,
    ∀ x : L, (i.1.1 : PadicAlgCl l ≃ₐ[K] PadicAlgCl l) (x : PadicAlgCl l) = x

end LeanNTBench.Iwasawa
