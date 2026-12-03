/- @problem
id:          NT-0133
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.7
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_7.lean
status:      in-review
targets:     prop_6_3_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/143
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.DeRhamStatement

/-!
Brinon--Conrad Proposition 6.3.7, printed pages 79--80.

The base field has the full scope of Definition 1.3.1: complete discretely
valued characteristic zero, with perfect residue field of characteristic p.
The residue field need not be finite, and K need not be finite over Q_p.

Common constructs the completed algebraic closure, actual Fontaine theta
completion/localization, canonical Cohen and etale base-field embedding,
absolute Galois action, invariant subspace, and convolution filtration.
De Rham is the source's dimension condition. Neither a comparison theorem
nor filtration strictness is a hypothesis.
-/
namespace BrinonConrad_Prop_6_3_7.PAdicHodge.Section06
noncomputable section
open LeanNTBench.PAdicHodge.GeneralBase
open scoped NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

/-- The actual de Rham comparison is an isomorphism preserving the
filtrations in both directions, for every de Rham p-adic representation. -/
theorem prop_6_3_7
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [IsDiscreteValuationRing (baseIntegers K)]
    (p : ℕ) [Fact p.Prime] [Fact (‖(p : K)‖ < 1)]
    [CharP (IsLocalRing.ResidueField (baseIntegers K)) p]
    [PerfectRing (IsLocalRing.ResidueField (baseIntegers K)) p]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (ρ : (Algebraic K ≃ₐ[K] Algebraic K) →* (V ≃ₗ[ℚ_[p]] V))
    (hρ : Continuous (fun z : (Algebraic K ≃ₐ[K] Algebraic K) × V => ρ z.1 z.2))
    (hdeRham : IsDeRhamByDimension K p V ρ) :
    Function.Bijective (deRhamComparison K p V ρ) ∧
      ComparisonPreservesFiltration K p V ρ ∧
      ComparisonInversePreservesFiltration K p V ρ := by
  sorry

end
end BrinonConrad_Prop_6_3_7.PAdicHodge.Section06
