import Common.PAdicHodge.DeRhamStatement
import solutions.ProofSupport.NT0133FilteredComparison
import solutions.ProofSupport.NT0133GeneratorMultiplication

/-! Forward filtration preservation for the actual general de Rham
comparison map. This is a genuine part of NT-0133 and needs no de Rham or
Hodge--Tate hypothesis. -/
namespace LeanNTBench.PAdicHodge.GeneralBase
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open scoped NNReal

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
variable (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
variable [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
variable [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))

omit [FiniteDimensional ℚ_[p] V] in
theorem nt0133ComparisonPreservesFiltration :
    ComparisonPreservesFiltration K p V ρ := by
  intro n x hx
  exact PeriodComparison.comparison_preserves_of_mul
    (generalDeRhamGaloisAlgHom K p) ρ (generalGeneratorFiltrationK K p)
    (fun i j a b ha hb => nt0133GeneratorFiltration_mul K p i j a b ha hb)
    n x hx

end
end LeanNTBench.PAdicHodge.GeneralBase
