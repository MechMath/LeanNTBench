/- @problem
id:          NT-0217
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_1_8.lean
status:      in-review
targets:     ex_1_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/227
upstream:
reviewed_by:
defects:
-/
import Mathlib

-- Match rational algebra instance synthesis in the October proved reference.
attribute [-instance] DivisionRing.toRatAlgebra

namespace Greenberg_Ex_1_8


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

section Greenberg_1_8

/-- **Exercise 1.8.** Let `K` be the compositum of all quadratic extensions of
`ℚ`.  Show that `E(K)` has infinite rank.

Same encoding of `K` as in exercise 1.5; "infinite rank" is unbounded rank over
finite subextensions. -/
theorem ex_1_8 (W : WeierstrassCurve ℚ) [W.IsElliptic] (K : Type) [Field K]
    [Algebra ℚ K] [IsGalois ℚ K]
    (hexp2 : ∀ g : K ≃ₐ[ℚ] K, g ^ 2 = 1)
    (hmax : ∀ L : Type, ∀ _ : Field L, ∀ _ : Algebra ℚ L, ∀ _ : NumberField L,
      Module.finrank ℚ L = 2 → Nonempty (L →ₐ[ℚ] K)) :
    ∀ B : ℕ, ∃ L : IntermediateField ℚ K, FiniteDimensional ℚ L ∧
      B < Module.finrank ℤ (W⟮L⟯) := by
  sorry

end Greenberg_1_8

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_8
