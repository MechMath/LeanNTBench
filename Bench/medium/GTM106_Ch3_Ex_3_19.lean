/- @problem
id:          NT-0193
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.19
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Ex_3_19.lean
status:      in-review
targets:     ex_3_19_a, ex_3_19_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/203
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106_Ch3_Ex_3_19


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

section Silverman_3_19

/-- **Exercise 3.19(a).** `K ⊗ ℚ̄ ≅ M₂(ℚ̄)`. -/
theorem ex_3_19_a (Q : DefQuaternionAlgebra) :
    Nonempty ((AlgebraicClosure ℚ ⊗[ℚ] Q.toAlg) ≃ₐ[AlgebraicClosure ℚ]
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) := by
  sorry

/-- **Exercise 3.19(b).** `K ⊗_ℚ K ≅ M₄(ℚ)`. -/
theorem ex_3_19_b (Q : DefQuaternionAlgebra) :
    Nonempty ((Q.toAlg ⊗[ℚ] Q.toAlg) ≃ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ) := by
  sorry

end Silverman_3_19

end GTM106.Chapter03Benchmark

end GTM106_Ch3_Ex_3_19
