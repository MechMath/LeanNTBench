/- @problem
id:          NT-0215
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_1_6.lean
status:      in-review
targets:     ex_1_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/225
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_6


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- `E(K)` for `E = W` an elliptic curve over `ℚ` and `K` a field extension of `ℚ`:
the group of `K`-rational points of the base change `W.baseChange K`. -/
abbrev MW (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] : Type _ :=
  W⟮K⟯

section Greenberg_1_6

/-- **Exercise 1.6.** Prove that there exist infinitely many quadratic fields `F`
with `rank_ℤ(E(F)) > rank_ℤ(E(ℚ))`.

"Infinitely many quadratic fields" is encoded as: an injective family
`F : ℕ → Type` of quadratic number fields, pairwise non-isomorphic, each with the
rank-increase property. -/
theorem ex_1_6 (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (F : ℕ → Type) (_ : ∀ n, Field (F n)) (_ : ∀ n, Algebra ℚ (F n))
      (_ : ∀ n, NumberField (F n)),
      (∀ n, Module.finrank ℚ (F n) = 2) ∧
      (∀ m n, m ≠ n → IsEmpty (F m ≃ₐ[ℚ] F n)) ∧
      (∀ n, Module.finrank ℤ (MW W ℚ) < Module.finrank ℤ (MW W (F n))) := by
  sorry

end Greenberg_1_6

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_6
