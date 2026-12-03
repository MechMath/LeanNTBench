/- @problem
id:          NT-0216
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_1_7.lean
status:      in-review
targets:     ex_1_7
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/226
upstream:
reviewed_by:
defects:
-/
import Mathlib

-- Match rational algebra instance synthesis in the October proved reference.
attribute [-instance] DivisionRing.toRatAlgebra

namespace Greenberg_Ex_1_7


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

noncomputable local instance (K : Type*) [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) : DecidableEq F := Classical.decEq F

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- `E(K)` for `E = W` an elliptic curve over `ℚ` and `K` a field extension of `ℚ`:
the group of `K`-rational points of the base change `W.baseChange K`. -/
abbrev MW (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] : Type _ :=
  W⟮K⟯

section Greenberg_1_7

/-- **Exercise 1.7.** Let `K/ℚ` be Galois with `Gal(K/ℚ) ≅ (ℤ/2ℤ)^n` for some
`n ≥ 1`.  Prove
`rank_ℤ(E(K)) = rank_ℤ(E(ℚ)) + Σ_F rank_ℤ(E(F)/E(ℚ))`, the sum over all quadratic
subfields `F` of `K`.

`Gal(K/ℚ) ≅ (ℤ/2)^n` is encoded by `[Fintype (K ≃ₐ[ℚ] K)]` with
`∀ g, g^2 = 1` and `card = 2^n`.  The sum is over quadratic intermediate fields,
collected as a `Finset` `quads`; `rank(E(F)/E(ℚ))` is
`finrank ℤ (W⟮F⟯) - finrank ℤ E(ℚ)`. -/
theorem ex_1_7 (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ℕ) (hn : 1 ≤ n)
    (K : Type) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)]
    (hexp2 : ∀ g : K ≃ₐ[ℚ] K, g ^ 2 = 1)
    (hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 ^ n)
    (quads : Finset (IntermediateField ℚ K))
    (hquads : ∀ F, F ∈ quads ↔ Module.finrank ℚ F = 2) :
    Module.finrank ℤ (MW W K)
      = Module.finrank ℤ (MW W ℚ)
        + ∑ F ∈ quads, (Module.finrank ℤ (W⟮F⟯) - Module.finrank ℤ (MW W ℚ)) := by
  sorry

end Greenberg_1_7

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_7
