/- @problem
id:          NT-0179
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P138a
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch5_P138a.lean
status:      in-review
targets:     thm_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/189
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch5_P138a


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ## V.1  Number of Rational Points -/

/-- **(V.1.1) Theorem (Hasse).** Let `E/𝔽_q` be an elliptic curve defined over a
finite field. Then
`|#E(𝔽_q) - q - 1| ≤ 2√q`. -/
theorem thm_1_1 (F : Type*) [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1|
      ≤ 2 * Real.sqrt (Fintype.card F) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch5

end GTM106Arith_Ch5_P138a
