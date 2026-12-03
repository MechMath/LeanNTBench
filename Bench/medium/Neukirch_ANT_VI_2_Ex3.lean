/- @problem
id:          NT-0355
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 2.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_2_Ex3.lean
status:      in-review
targets:     exercise_2_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/364
upstream:
reviewed_by:
defects:
-/
import Common.NumberField.IdeleNorm
import Common.NumberField.IdealNorm

namespace Neukirch_ANT_VI_2_Ex3


open scoped Classical NumberField nonZeroDivisors
open NumberField

namespace Neukirch.Chapter6.Exercises

/-- §2 Exercise 3: For a Galois extension `L|K`, the ideal of the idèle
norm equals the norm of the idèle's ideal. Both sides are actual fractional
ideals: the idèle norm uses local field norms, and the ideal norm uses
prime-ideal factorization weighted by residue degrees. -/
theorem exercise_2_3 (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (α : LeanNTBench.NumberField.IdeleGroup (𝓞 L) L) :
    LeanNTBench.NumberField.ideleIdealHom (𝓞 K) K
      (LeanNTBench.NumberField.ideleNorm K L α) =
      LeanNTBench.NumberField.relativeIdealNormHom K L
        (LeanNTBench.NumberField.ideleIdealHom (𝓞 L) L α) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_2_Ex3
