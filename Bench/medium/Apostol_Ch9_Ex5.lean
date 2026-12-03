/- @problem
id:          NT-0045
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex5.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/54
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch9_Ex5

/-- The counting function `N(α, β)`: the number of integers `x` among `1, 2, …, p-2`
such that `(x | p) = α` and `(x+1 | p) = β`. -/
def N (p : ℕ) [Fact p.Prime] (α β : ℤ) : ℕ :=
  ((Finset.Icc 1 (p - 2)).filter
    (fun x : ℕ => legendreSym p x = α ∧ legendreSym p (x + 1) = β)).card

/-- **Exercise 5(a)** (Apostol Ch.9, Ex. 5).
Let `α` and `β` be integers whose possible values are `±1`, and let `p` be an odd
prime.  Let `N(α, β)` denote the number of integers `x` among `1, 2, …, p-2` such
that `(x | p) = α` and `(x+1 | p) = β`.  Then
`4 N(α, β) = ∑_{x=1}^{p-2} {1 + α(x | p)} {1 + β(x+1 | p)}`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (α β : ℤ)
    (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) :
    4 * (N p α β : ℤ) =
      ∑ x ∈ Finset.Icc 1 (p - 2),
        (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) := by
  sorry

/-- **Exercise 5(b)** (Apostol Ch.9, Ex. 5).
Using Exercise 4, deduce the closed form
`4 N(α, β) = p - 2 - β - αβ - α(-1 | p)`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (α β : ℤ)
    (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) :
    4 * (N p α β : ℤ) =
      (p : ℤ) - 2 - β - α * β - α * legendreSym p (-1) := by
  sorry

end Apostol_Ch9_Ex5
