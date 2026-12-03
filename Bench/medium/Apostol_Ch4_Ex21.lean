/- @problem
id:          NT-0029
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex21
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch4_Ex21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/38
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators
open Asymptotics Filter

/-! ## Exercise 21 (Apostol Ch.4, Ex. 21) -/

namespace Apostol_Ch4_Ex21

/-- Given real-valued functions `S, T` with `T(x) = ∑_{n ≤ x} S(x/n)` for all `x ≥ 1`.
If `S(x) = O(x)` uniformly for `x ≥ 1` and `c > 0`, then
`S(x) ∼ c x` (as `x → ∞`) implies
`T(x) ∼ c x log x` (as `x → ∞`).  (Apostol Ch.4, Ex. 21) -/
theorem statement (S T : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hST : ∀ x : ℝ, 1 ≤ x → T x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, S (x / n))
    (hSbound : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |S x| ≤ C * x)
    (hSeq : S ~[atTop] (fun x : ℝ => c * x)) :
    T ~[atTop] (fun x : ℝ => c * x * Real.log x) := by
  sorry

end Apostol_Ch4_Ex21
