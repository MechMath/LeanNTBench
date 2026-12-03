/- @problem
id:          NT-0174
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P203
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch7_P203.lean
status:      in-review
targets:     ex_7_6_a, ex_7_6_b, ex_7_6_c, ex_7_6_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/184
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.EllipticCurve.PointTopology

namespace GTM106Arith_Ch7_P203

open ValuativeRel
open LeanNTBench.EllipticCurve

namespace GTM106.NumberTheoryBenchmark.Ch7

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Silverman VII, Exercise 7.6(a): projective space over a local field is
compact in the quotient topology of its homogeneous coordinates. -/
theorem ex_7_6_a (N : ℕ) :
    @CompactSpace (Projectivization K (Fin (N + 1) → K))
      (projectiveTopology K N) := by
  sorry

/-- Exercise 7.6(b): the point set of a minimal Weierstrass model is compact
in its projective subspace topology, and translations are continuous. -/
theorem ex_7_6_b (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    @CompactSpace W.toAffine.Point (pointTopology K W) ∧
      ∀ P : W.toAffine.Point,
        @Continuous _ _ (pointTopology K W) (pointTopology K W)
          (fun Q : W.toAffine.Point => Q + P) := by
  sorry

/-- Exercise 7.6(c): points with nonsingular reduction form an open subset
for the canonical projective topology. -/
theorem ex_7_6_c (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | IsNonsingularReduced K W (pointReduction K W P)} := by
  sorry

/-- Exercise 7.6(d): the quotient by the subgroup of points with nonsingular
reduction is finite. The existence and closure of that concrete subgroup are
part of the conclusion. -/
theorem ex_7_6_d (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    ∃ E₀ : AddSubgroup W.toAffine.Point,
      (∀ P : W.toAffine.Point,
        P ∈ E₀ ↔ IsNonsingularReduced K W (pointReduction K W P)) ∧
      Finite (W.toAffine.Point ⧸ E₀) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P203
