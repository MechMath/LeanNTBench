import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Data.NNReal.Basic

/-! Construction support for Fontaine's actual theta map: the valuation integer
ring of a complete real-valued field is complete for every nonzero topologically
nilpotent principal ideal. Discreteness of the valuation is not required. -/
namespace LeanNTBench.LocalField
open Topology
open scoped NNReal
noncomputable section
variable {K : Type*} [Field K] [Valued K ℝ≥0]

private theorem mem_principal_pow_iff
    (a x : (Valued.v : Valuation K ℝ≥0).valuationSubring) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      Valued.v (x : K) ≤ Valued.v (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (Valued.v : Valuation K ℝ≥0)
      (Valued.v : Valuation K ℝ≥0).valuationSubring := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

/-- The subspace topology on the valuation integer ring is the `(a)`-adic topology. -/
theorem valuationSubring_isAdic
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdic (Ideal.span {a}) := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : val.restrict ((a : K) ^ n) ≠ 0 := by
      have h : val ((a : K) ^ n) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero n ha0
      exact fun hz => h ((Valuation.restrict_eq_zero_iff val).mp hz)
    have hopen := Valued.isOpen_closedBall K hn
    have hpre := hopen.preimage
      (continuous_subtype_val : Continuous (fun x : val.valuationSubring => (x : K)))
    convert hpre using 1
    ext x
    change x ∈ Ideal.span {a} ^ n ↔ val.restrict (x : K) ≤ val.restrict ((a : K) ^ n)
    rw [Valuation.restrict_le_iff, map_pow]
    exact mem_principal_pow_iff a x n
  · intro s hs
    obtain ⟨t, ht, hts⟩ :=
      (mem_nhds_subtype (val.valuationSubring : Set K) (0 : val.valuationSubring) s).mp hs
    obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero K ℝ≥0).mem_iff.mp ht
    have hγpos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (val : K →*₀ ℝ≥0)) γ.1 := by
      apply pos_iff_ne_zero.mpr
      exact (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff a x n).mp hx) hn

/-- This supplies the completeness instance required to construct Fontaine theta. -/
theorem valuationSubring_isAdicComplete [CompleteSpace K]
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdicComplete (Ideal.span {a})
      (Valued.v : Valuation K ℝ≥0).valuationSubring := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact (valuationSubring_isAdic a ha0 ha1).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩
end
end LeanNTBench.LocalField
