import Common.PAdicHodge.GeneralDeRhamAction
import Common.PAdicHodge.PeriodComparison

/-! The de Rham comparison statement over a general complete discretely
valued field with perfect residue field. The period ring, its filtration,
the base-field embedding, and the Galois action are all constructed objects.
No comparison isomorphism or filtration strictness is an input. -/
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

/-- The actual de Rham period module of a p-adic representation. -/
abbrev deRhamInvariants :=
  PeriodComparison.invariants (generalDeRhamGaloisAlgHom K p) ρ

/-- The source definition: D_dR is finite dimensional and has the same
dimension over K as V has over Q_p. In particular, an infinite-dimensional
invariant space is not accepted when V has dimension zero. -/
def IsDeRhamByDimension : Prop :=
  FiniteDimensional K (deRhamInvariants K p V ρ) ∧
    Module.finrank K (deRhamInvariants K p V ρ) = Module.finrank ℚ_[p] V

/-- The canonical multiplication comparison for the actual period ring. -/
abbrev deRhamComparison :=
  PeriodComparison.comparison (generalDeRhamGaloisAlgHom K p) ρ

/-- The actual filtration on B_dR tensor V. -/
abbrev deRhamAmbientFiltration (n : ℤ) :=
  PeriodComparison.ambientFiltration (F := ℚ_[p]) (V := V)
    (generalGeneratorFiltrationK K p) n

/-- The convolution filtration on B_dR tensor D_dR(V). -/
abbrev deRhamSourceFiltration (n : ℤ) :=
  PeriodComparison.sourceFiltration (generalDeRhamGaloisAlgHom K p) ρ
    (generalGeneratorFiltrationK K p) n

/-- Filtration preservation in the forward direction. -/
def ComparisonPreservesFiltration : Prop :=
  ∀ (n : ℤ) (x), x ∈ deRhamSourceFiltration K p V ρ n →
    deRhamComparison K p V ρ x ∈ deRhamAmbientFiltration K p V n

/-- Filtration preservation by the inverse, formulated without choosing an
inverse before bijectivity has been proved. -/
def ComparisonInversePreservesFiltration : Prop :=
  ∀ (n : ℤ) (y), y ∈ deRhamAmbientFiltration K p V n →
    ∃ x, x ∈ deRhamSourceFiltration K p V ρ n ∧
      deRhamComparison K p V ρ x = y

/-- The full conclusion of Brinon--Conrad Proposition 6.3.7: the canonical
comparison is an isomorphism of filtered modules. -/
def FilteredDeRhamComparison : Prop :=
  Function.Bijective (deRhamComparison K p V ρ) ∧
    ComparisonPreservesFiltration K p V ρ ∧
    ComparisonInversePreservesFiltration K p V ρ

/-- Source-faithful proposition statement. Continuity is the representation
condition; de Rham is only the source's dimension condition. -/
def DeRhamComparisonProposition : Prop :=
  Continuous (fun z : (Algebraic K ≃ₐ[K] Algebraic K) × V => ρ z.1 z.2) →
    IsDeRhamByDimension K p V ρ → FilteredDeRhamComparison K p V ρ

end
end LeanNTBench.PAdicHodge.GeneralBase
