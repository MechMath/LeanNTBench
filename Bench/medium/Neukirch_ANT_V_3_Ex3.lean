/- @problem
id:          NT-0343
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex3.lean
status:      in-review
targets:     exercise_3_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/352
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_3_Ex3


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- Frobenius minus identity on truncated Witt vectors in characteristic `p`. -/
noncomputable def artinSchreierWitt {p n : ℕ} [Fact p.Prime]
    {R : Type} [Field R] [CharP R p]
    (x : TruncatedWittVector p n R) : TruncatedWittVector p n R :=
  TruncatedWittVector.mk p (fun i => x i ^ p) - x

/-- The coefficientwise inclusion of constant-field Witt vectors. -/
noncomputable def constantWittIncl {p n : ℕ} [Fact p.Prime]
    {R : Type} [Field R] [Algebra (ZMod p) R]
    (x : TruncatedWittVector p n (ZMod p)) : TruncatedWittVector p n R :=
  TruncatedWittVector.mk p (fun i => algebraMap (ZMod p) R (x i))

/-- §3 Exercise 3: Let `K` be a local field of characteristic `p`, `K̄` its separable
closure, and `W_n(K̄)` the ring of Witt vectors of length `n`, with operator
`℘ = F - 1` (Frobenius minus identity). Then `ker(℘) = W_n(𝔽_p)`. -/
theorem exercise_3_3
    {K : Type} {p : ℕ} [Field K] [CharP K p] (n : ℕ) (hn : 1 ≤ n) [hp : Fact p.Prime]
    -- `W_n(K̄)` modelled by truncated Witt vectors over the separable closure `Kbar`:
    (Kbar : Type) [Field Kbar] [Algebra K Kbar] [CharP Kbar p]
    [Algebra (ZMod p) Kbar] :
    Set.range (constantWittIncl (p := p) (n := n) (R := Kbar)) =
      {x | artinSchreierWitt (p := p) (n := n) x = 0} := by
  sorry

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex3
