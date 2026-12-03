/- @problem
id:          NT-0034
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex15.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/43
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex15

/-- Exercise 6.15. Let `χ` be any nonprincipal Dirichlet character mod `k`.
Then for all integers `a < b`,
`|∑_{n=a}^{b} χ(n)| ≤ φ(k)/2`.

Here `∑_{n=a}^{b}` is the sum over the contiguous integer range `[a,b]`, and
`χ(n)` denotes `χ` evaluated at the residue class of `n` mod `k`.

(Apostol Ch.6, Ex. 15) -/
theorem statement {k : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (a b : ℤ) (hab : a < b) :
    ‖∑ n ∈ Finset.Icc a b, χ ((n : ZMod k))‖ ≤ (Nat.totient k : ℝ) / 2 := by
  sorry

end Apostol_Ch6_Ex15
