/- @problem
id:          NT-0017
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch14_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/26
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.2 -/
namespace Apostol_Ch14_Ex2

/-- Exercise 2.  If `|x| < 1` then
`∏_{m=1}^∞ (1 + xᵐ) = ∏_{m=1}^∞ (1 - x^{2m-1})⁻¹`,
and one deduces that the number of partitions of `n` into unequal (distinct)
parts equals the number of partitions of `n` into odd parts.

In LaTeX:
`\prod_{m=1}^{\infty}(1+x^{m}) = \prod_{m=1}^{\infty}(1-x^{2m-1})^{-1}`, hence
`\#\{\text{partitions of } n \text{ into unequal parts}\}
   = \#\{\text{partitions of } n \text{ into odd parts}\}`.

(The product side ranges over `m ≥ 1`, encoded as `m+1` for `m : ℕ`; the
exponent `2m-1` is encoded as `2*m+1`.)

(Apostol Ch.14, Ex. 2) -/
theorem statement :
    (∀ x : ℝ, 0 ≤ x → x < 1 →
        ∏' m : ℕ, (1 + x ^ (m + 1)) = ∏' m : ℕ, (1 - x ^ (2 * m + 1))⁻¹) ∧
    (∀ n : ℕ,
        Finset.card (Nat.Partition.distincts n) = Finset.card (Nat.Partition.odds n)) := by
  sorry

end Apostol_Ch14_Ex2
