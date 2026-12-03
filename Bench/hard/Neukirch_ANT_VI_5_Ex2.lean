/- @problem
id:          NT-0360
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 5.Ex2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VI_5_Ex2.lean
status:      in-review
targets:     exercise_5_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/369
upstream:
reviewed_by:
defects:
-/
import Common.FieldTheory.MaximalAbelianExtension
import Common.NumberField.PlaceCompletion

namespace Neukirch_ANT_VI_5_Ex2
namespace Neukirch.Chapter6.Exercises

open LeanNTBench.FieldTheory LeanNTBench.NumberField

/-- Neukirch VI.5 Exercise 2 (printed p.394): for every place v of K,
K_v^ab is the compositum of K^ab and K_v.

Both finite and infinite places are included. The completion is the actual
Mathlib completion at v. In its algebraic closure, each maximal abelian
extension is defined as the compositum of all finite abelian Galois
intermediate fields. Restriction of scalars puts all fields in the same
lattice over K, so the supremum on the right is the actual compositum. -/
theorem exercise_5_2
    (K : Type*) [Field K] [NumberField K] (v : Place K) :
    let Kp := Place.Completion K v
    let Ω := AlgebraicClosure Kp
    (maximalAbelianExtension Kp Ω).restrictScalars K =
      maximalAbelianExtension K Ω ⊔
        (⊥ : IntermediateField Kp Ω).restrictScalars K := by
  sorry

end Neukirch.Chapter6.Exercises
end Neukirch_ANT_VI_5_Ex2
