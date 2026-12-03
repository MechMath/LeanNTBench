/- @problem
id:          NT-0354
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 2.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_2_Ex2.lean
status:      in-review
targets:     exercise_2_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/363
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.NumberField.AdeleBaseChange
import Common.NumberField.IdeleAbsNorm
import Common.NumberField.IdeleNorm

namespace Neukirch_ANT_VI_2_Ex2


open scoped Classical
open NumberField
open LeanNTBench.NumberField

namespace Neukirch.Chapter6.Exercises

/-- §2 Exercise 2: Let `L|K` be a finite extension.  The absolute norm `𝔑` of
idèles behaves as follows under the inclusion `i_{L|K} : I_K → I_L` and the idèle
norm `N_{L|K} : I_L → I_K`:
`𝔑(i_{L|K}(α)) = 𝔑(α)^{[L:K]}` for `α ∈ I_K`, and `𝔑(N_{L|K}(α)) = 𝔑(α)` for
`α ∈ I_L`. Here the inclusion and norm are the maps on the actual idèle
groups of the number fields, and `𝔑` is the product of local absolute values. -/
theorem exercise_2_2 (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    (∀ α : IdeleGroup (𝓞 K) K,
      ideleAbsNormHom L
        (ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) α) =
        (ideleAbsNormHom K α) ^ Module.finrank K L) ∧
    (∀ α : IdeleGroup (𝓞 L) L,
      ideleAbsNormHom K (ideleNorm K L α) = ideleAbsNormHom L α) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_2_Ex2
