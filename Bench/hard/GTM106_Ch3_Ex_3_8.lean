/- @problem
id:          NT-0190
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/GTM106_Ch3_Ex_3_8.lean
status:      in-review
targets:     ex_3_8_a, ex_3_8_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/200
upstream:
reviewed_by:
defects:
-/
import Common.EllipticCurve.IsogenyDegree
import Common.EllipticCurve.ComplexUniformization

set_option autoImplicit false

namespace GTM106_Ch3_Ex_3_8
namespace GTM106.Chapter03Benchmark
namespace Silverman_3_8

open LeanNTBench.EllipticCurve
open scoped Classical WeierstrassCurve.Affine

/-- **Silverman III Exercise 3.8(a).** Assuming complex analytic lattice
uniformization, multiplication by a positive integer m is a finite regular
isogeny of actual function-field degree m^2, and its geometric torsion group
is (Z/mZ)^2. The regular map is constructed in the conclusion; neither its
degree nor its relation to kernel cardinality is supplied as a hypothesis. -/
theorem ex_3_8_a (W : WeierstrassCurve ℂ) [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m)
    (hUniform : Nonempty (ComplexUniformization W)) :
    (∃ mulm : FiniteRegularIsogeny (Kbar := ℂ) W W,
      (∀ P, mulm.toRegular.toPointHom P = m • P) ∧ mulm.degree = m ^ 2) ∧
    Nonempty ((torsionBy (Kbar := ℂ) W m) ≃+ (ZMod m × ZMod m)) := by
  sorry

/-- **Silverman III Exercise 3.8(b).** Over any characteristic-zero field,
multiplication by a positive integer m is represented by a finite regular
isogeny whose actual function-field degree is m^2. In particular, the
separable degree m^2 is not a hypothesis. -/
theorem ex_3_8_b (K : Type*) [Field K] [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) :
    ∃ mulm : FiniteRegularIsogeny (Kbar := AlgebraicClosure K) W W,
      (∀ P, mulm.toRegular.toPointHom P = m • P) ∧ mulm.degree = m ^ 2 := by
  sorry

end Silverman_3_8
end GTM106.Chapter03Benchmark
end GTM106_Ch3_Ex_3_8
