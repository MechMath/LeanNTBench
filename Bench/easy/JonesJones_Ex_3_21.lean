/- @problem
id:          NT-0231
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 3.21
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_3_21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/241
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_3_21



open scoped BigOperators


/-! ### Exercise 3.21 -/
namespace ENT_3_ex21

/-- A *complete set of residues* mod $(m)$ (J&J §3.2): a set of $m$ integers
containing one representative from each of the $m$ congruence classes
mod $(m)$.  Encoded as: the finset has exactly `m` elements and meets every
class of `ZMod m` (cardinality + surjectivity forces exactly one
representative per class). -/
def IsCompleteResidueSystem (m : ℕ) (S : Finset ℤ) : Prop :=
  S.card = m ∧ ∀ a : ZMod m, ∃ x ∈ S, (x : ZMod m) = a

/-- (J&J, Ex 3.21)
"Show that if $n = n_1 \cdots n_k$ where $n_1, \ldots, n_k$ are mutually
coprime integers, and $R_i$ is a complete set of residues mod $(n_i)$ for each
$i$, then the integers
$r = r_1 + r_2 n_1 + r_3 n_1 n_2 + \cdots + r_k n_1 n_2 \cdots n_{k-1}$
$(r_i \in R_i)$ form a complete set of residues mod $(n)$."

The moduli are taken positive (`1 ≤ n i`), as required for "complete set of
residues mod $(n_i)$" to make sense.  The term for index `i` is
`r i * ∏_{j < i} n j` (empty product `= 1` for `i = 0`), matching the book's
formula.  The resulting integers are collected as a `Finset.image`, so the
cardinality clause of `IsCompleteResidueSystem` asserts that distinct choices
of $(r_1,\dots,r_k)$ give distinct values — part of the content. -/
theorem statement (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j))
    (R : Fin k → Finset ℤ) (hR : ∀ i, IsCompleteResidueSystem (n i) (R i)) :
    IsCompleteResidueSystem (∏ i, n i)
      ((Fintype.piFinset R).image fun r =>
        ∑ i, r i * ∏ j ∈ Finset.Iio i, (n j : ℤ)) := by
  sorry

end ENT_3_ex21

end JonesJones_Ex_3_21
