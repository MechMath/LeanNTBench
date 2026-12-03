/- @problem
id:          NT-0184
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P192
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P192.lean
status:      in-review
targets:     prop_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/194
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.CompleteDiscrete
import Common.EllipticCurve.PointReduction

namespace GTM106Arith_Ch7_P192

open ValuativeRel
open LeanNTBench.EllipticCurve

namespace GTM106.NumberTheoryBenchmark.Ch7

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K]

/-- Silverman VII.3.1. Prime-to-residue-characteristic torsion cannot lie in
the kernel of reduction. When the reduced curve is nonsingular, reduction is
injective on that torsion. The kernel and reduction map are the coordinate
constructions for the actual minimal integral Weierstrass model. -/
theorem prop_3_1 (W : WeierstrassCurve K) [DecidableEq K] [W.IsElliptic]
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    [W.IsMinimal 𝒪[K]]
    (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (ringChar 𝓀[K])) :
    (∀ P : W.toAffine.Point,
      InReductionKernel K W P → m • P = 0 → P = 0) ∧
    ((W.reduction 𝒪[K]).IsElliptic →
      Function.Injective
        (fun P : {P : W.toAffine.Point // m • P = 0} => pointReduction K W P.1)) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P192
