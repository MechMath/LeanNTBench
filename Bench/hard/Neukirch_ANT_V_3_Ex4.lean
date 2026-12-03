/- @problem
id:          NT-0348
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_3_Ex4.lean
status:      in-review
targets:     exercise_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/357
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_3_Ex4


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- §3 Exercise 4: Abstract Kummer theory (chap. IV (3.3)) yields, for the maximal
abelian extension `L|K` of exponent `n`,
`W_n(K) → Hom(G(L|K), W_n(𝔽_p))`,  `x ↦ χ_x`,
where `χ_x(σ) = σξ - ξ` for `σ ∈ G(L|K)` and any `ξ ∈ W_n(L)` with `℘ξ = x`. Show that
`x ↦ χ_x` has kernel `℘ W_n(K)`. The operator is pinned to Frobenius
minus identity, while `χ_x` is pinned by a Witt-vector lift in a Galois
extension and the formula `χ_x(σ) = σξ - ξ`. -/
theorem exercise_3_4
    {K : Type} {p : ℕ} [Field K] [CharP K p] (n : ℕ) (hn : 1 ≤ n) [hp : Fact p.Prime]
    (L : Type) [Field L] [Algebra K L] [CharP L p]
    [Algebra (ZMod p) L] [IsGalois K L]
    -- `χ_• : W_n(K) → Hom(G(L/K), W_n(𝔽_p))`, with the Galois group
    -- written additively in the target hom type:
    (χ : (TruncatedWittVector p n K) →+
      (Additive (L ≃ₐ[K] L) →+ TruncatedWittVector p n (ZMod p)))
    -- the Artin–Schreier–Witt operator `℘` on `W_n(K)`:
    (wp : (TruncatedWittVector p n K) →+ (TruncatedWittVector p n K))
    (hwp : ∀ x, wp x = TruncatedWittVector.mk p (fun i => x i ^ p) - x)
    -- Every `x` has a lift `ξ` in `W_n(L)` and `χ_x(σ) = σξ - ξ`.
    (hχ : ∀ x : TruncatedWittVector p n K,
      ∃ ξ : TruncatedWittVector p n L,
        TruncatedWittVector.mk p (fun i => ξ i ^ p) - ξ =
          TruncatedWittVector.mk p (fun i => algebraMap K L (x i)) ∧
        ∀ σ : L ≃ₐ[K] L,
          TruncatedWittVector.mk p
              (fun i => algebraMap (ZMod p) L ((χ x (Additive.ofMul σ)) i)) =
            TruncatedWittVector.mk p (fun i => σ (ξ i)) - ξ) :
    (χ.ker : AddSubgroup _) = wp.range := by
  sorry

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex4
