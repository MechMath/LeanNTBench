/- @problem
id:          NT-0352
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 1.Ex12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_1_Ex12.lean
status:      in-review
targets:     exercise_1_12
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/361
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_1_Ex12


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

/-- §1 Exercise 12: Let `𝓞 = 𝓞_K`.  Every class in `(𝓞/𝔪)^*` can be represented
by a totally positive number in `𝓞` which is prime to an arbitrary fixed ideal.

We state: for any nonzero ideals `𝔪, 𝔞 ⊆ 𝓞_K`, every unit class `u ∈ (𝓞_K/𝔪)^*`
is the reduction of a totally positive element `a ∈ 𝓞_K` coprime to `𝔞`.

DEVIATION: "totally positive" = positive under every real embedding
`φ : K →+* ℝ` (`InfinitePlace`, real); encoded via the real embeddings. -/
theorem exercise_1_12 (K : Type*) [Field K] [NumberField K]
    (𝔪 𝔞 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ 0) (h𝔞 : 𝔞 ≠ 0) :
    ∀ u : (𝓞 K ⧸ 𝔪)ˣ, ∃ a : 𝓞 K,
      Ideal.Quotient.mk 𝔪 a = (u : 𝓞 K ⧸ 𝔪) ∧
      IsCoprime (Ideal.span {a}) 𝔞 ∧
      (∀ φ : K →+* ℝ, 0 < φ (algebraMap (𝓞 K) K a)) := by
  sorry

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex12
