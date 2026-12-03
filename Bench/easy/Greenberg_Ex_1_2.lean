/- @problem
id:          NT-0207
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_2.lean
status:      in-review
targets:     ex_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/217
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_2


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

section Greenberg_1_2

/-- **Exercise 1.2.** Suppose `A ≅ (ℚ_p/ℤ_p)^r` for some `r ≥ 1`.  Prove that the
automorphism group of `A` is isomorphic to `GL_r(ℤ_p)`.

`(ℚ_p/ℤ_p)` is modeled by `ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup`; `Aut(A)`
is `A ≃+ A` made a group via `AddAut`. -/
theorem ex_1_2 (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 1 ≤ r)
    (A : Type) [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)))) :
    Nonempty (AddAut A ≃* GL (Fin r) ℤ_[p]) := by
  sorry

end Greenberg_1_2

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_2
