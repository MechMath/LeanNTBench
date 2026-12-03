/- @problem
id:          NT-0192
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.17
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Ex_3_17.lean
status:      in-review
targets:     ex_3_17
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/202
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106_Ch3_Ex_3_17


set_option maxErrors 800

namespace GTM106.Chapter03Benchmark

open WeierstrassCurve
open scoped Classical TensorProduct

/-! ## Shared shells (real data; never tautological) -/

/-- Shell: a **definite quaternion algebra over `ℚ`** `K = ℚ + ℚα + ℚβ + ℚαβ` with
`α² = a < 0`, `β² = b < 0`, `βα = -αβ`. -/
structure DefQuaternionAlgebra where
  /-- `a = α² ∈ ℚ`. -/
  a : ℚ
  /-- `b = β² ∈ ℚ`. -/
  b : ℚ
  /-- `α² < 0` (definite). -/
  a_neg : a < 0
  /-- `β² < 0` (definite). -/
  b_neg : b < 0

/-- The underlying `ℚ`-algebra `ℍ[ℚ, a, b]` (`i²=a`, `j²=b`, `ji=-ij`). -/
abbrev DefQuaternionAlgebra.toAlg (Q : DefQuaternionAlgebra) : Type :=
  QuaternionAlgebra ℚ Q.a 0 Q.b

/-- "Splits at `∞`": `K ⊗ ℝ ≅ M₂(ℝ)`. -/
def SplitsAtInfinity (Q : DefQuaternionAlgebra) : Prop :=
  Nonempty ((ℝ ⊗[ℚ] Q.toAlg) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)

section Silverman_3_17

/-- **Exercise 3.17.** A definite quaternion algebra is ramified at `∞`
(`K ⊗ ℝ ≇ M₂(ℝ)`). -/
theorem ex_3_17 (Q : DefQuaternionAlgebra) :
    ¬ SplitsAtInfinity Q := by
  sorry

end Silverman_3_17

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_17
