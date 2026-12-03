/- @problem
id:          NT-0342
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex1.lean
status:      in-review
targets:     exercise_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/351
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_3_Ex1


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- **Hilbert symbol setup** over a field `K` containing `μ_n`: the symbol
`( · , · ) : K* × K* → μ_n = rootsOfUnity n K`, bimultiplicative. At `n = 2`,
its value `1` is pinned by splitting of the associated quaternion algebra. -/
structure HilbertSetup (K : Type) [Field K] (n : ℕ) where
  /-- The Hilbert symbol. -/
  hilbert : Kˣ → Kˣ → rootsOfUnity n K
  /-- Bimultiplicativity in the first slot. -/
  hilbert_mul_left : ∀ a₁ a₂ b : Kˣ,
    hilbert (a₁ * a₂) b = hilbert a₁ b * hilbert a₂ b
  /-- Bimultiplicativity in the second slot. -/
  hilbert_mul_right : ∀ a b₁ b₂ : Kˣ,
    hilbert a (b₁ * b₂) = hilbert a b₁ * hilbert a b₂
  /-- The Hilbert symbol detects the split quaternion algebra. -/
  split_iff : n = 2 → ∀ a b : Kˣ,
    hilbert a b = 1 ↔
      Nonempty ((QuaternionAlgebra K (a : K) 0 (b : K)) ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) K)

/-- §3 Exercise 1: For `n = 2` the Hilbert symbol has the concrete meaning
`(a, b)/𝔭 = 1 ⟺ aX² + bY² - Z² = 0` has a nontrivial solution in `K`.
The input identifies the symbol through quaternion splitting; the equivalence
with the displayed conic remains the proof obligation. -/
theorem exercise_3_1
    {K : Type} [Field K] (hchar : (2 : K) ≠ 0)
    (S : HilbertSetup K 2) (a b : Kˣ) :
    (S.hilbert a b = 1) ↔
      (∃ X Y Z : K, ¬ (X = 0 ∧ Y = 0 ∧ Z = 0) ∧
        (a : K) * X ^ 2 + (b : K) * Y ^ 2 - Z ^ 2 = 0) := by
  sorry

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex1
