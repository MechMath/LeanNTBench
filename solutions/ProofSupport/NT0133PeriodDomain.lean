import Common.PAdicHodge.GeneralPeriodObjects
import Mathlib.RingTheory.WittVector.Domain

/-! Domain facts for the actual tilt and rational Witt vectors, used only
inside the proof of NT-0133. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

instance nt0133TiltDomain : IsDomain (Tilt C p) := by
  exact @PreTilt.isDomain C _ (Valued.v : Valuation C ℝ≥0) (Integers C) _
    (((Valued.v : Valuation C ℝ≥0).valuationSubring.subtype).toAlgebra)
    (Valuation.integer.integers _) p _ _

instance nt0133AInfDomain : IsDomain (AInf C p) := inferInstance

instance nt0133AInfInvertPDomain : IsDomain (AInfInvertP C p) := by
  apply IsLocalization.isDomain_localization
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (WittVector.p_nonzero p (Tilt C p)))

/-- Any two actual generators of the rational theta kernel differ by a unit. -/
theorem nt0133ThetaGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated a.val b.val := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  exact a.property.symm.trans b.property

/-- Their images in the theta-adic completion still differ by a unit. -/
theorem nt0133CompletedGeneratorsAssociated
    (a b : {x : AInfInvertP C p // x ∈ thetaKernelGenerators C p}) :
    Associated (toDeRhamPlus C p a.val) (toDeRhamPlus C p b.val) := by
  obtain ⟨u, hu⟩ := nt0133ThetaGeneratorsAssociated C p a b
  exact ⟨u.map (toDeRhamPlus C p), by
    simpa only [Units.coe_map, map_mul] using congrArg (toDeRhamPlus C p) hu⟩

end
end LeanNTBench.PAdicHodge.ValuedFontaine
