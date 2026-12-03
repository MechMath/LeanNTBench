/- @problem
id:          NT-0183
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P188
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P188.lean
status:      in-review
targets:     prop_2_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/193
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.CompleteDiscrete
import Common.EllipticCurve.PointReduction

namespace GTM106Arith_Ch7_P188

open ValuativeRel
open LeanNTBench.EllipticCurve

namespace GTM106.NumberTheoryBenchmark.Ch7

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K]

/-- Silverman VII.2.1. For a minimal equation of an elliptic curve, reduction
induces the exact sequence `0 → E₁(K) → E₀(K) → Ẽ_ns(k) → 0`.
Here both subgroups are determined by the actual coordinate reduction map,
and the homomorphism is required to agree with that map on every point. -/
theorem prop_2_1 (W : WeierstrassCurve K) [W.IsElliptic]
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] [DecidableEq 𝓀[K]] :
    ∃ E₀ E₁ : AddSubgroup W.toAffine.Point,
      (∀ P : W.toAffine.Point,
        P ∈ E₀ ↔ IsNonsingularReduced K W (pointReduction K W P)) ∧
      (∀ P : W.toAffine.Point,
        P ∈ E₁ ↔ InReductionKernel K W P) ∧
      E₁ ≤ E₀ ∧
      ∃ r : E₀ →+ (W.reduction 𝒪[K]).toAffine.Point,
        (∀ P : E₀,
          nonsingularPointToReduced K W (r P) = pointReduction K W P.1) ∧
        Function.Surjective r ∧
        (∀ P : E₀, r P = 0 ↔ (P : W.toAffine.Point) ∈ E₁) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P188
