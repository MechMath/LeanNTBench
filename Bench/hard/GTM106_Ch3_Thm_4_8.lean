/- @problem
id:          NT-0197
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Thm.4.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Thm_4_8.lean
status:      in-review
targets:     thm_4_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/207
upstream:
reviewed_by:
defects:
-/
import Common.EllipticCurve.RegularCurveMap

namespace GTM106_Ch3_Thm_4_8.GTM106.Chapter03Benchmark

open WeierstrassCurve LeanNTBench.EllipticCurve
open scoped Classical WeierstrassCurve.Affine

/-- Silverman III.4.8: a regular map of elliptic curves fixing the origin
preserves addition. Regularity is expressed by local homogeneous formulas;
additivity is solely the conclusion. -/
theorem thm_4_8 {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : RegularCurveMap (Kbar := AlgebraicClosure K) W₁ W₂)
    (hzero : φ.toFun 0 = 0)
    (P Q : W₁⟮AlgebraicClosure K⟯) :
    φ.toFun (P + Q) = φ.toFun P + φ.toFun Q := by
  sorry

end GTM106_Ch3_Thm_4_8.GTM106.Chapter03Benchmark
