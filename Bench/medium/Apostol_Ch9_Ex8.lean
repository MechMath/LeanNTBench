/- @problem
id:          NT-0048
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex8.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/57
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 8 -/

namespace Apostol_Ch9_Ex8

/-- **Exercise 8(a)** (Apostol Ch.9, Ex. 8).
Let `p` be an odd prime with `p ≡ 3 (mod 4)`, and let `q = (p-1)/2`.  Then
`{1 - 2(2 | p)}·∑_{r=1}^{q} r·(r | p) = p·((1 - (2 | p))/2)·∑_{r=1}^{q} (r | p)`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    (1 - 2 * legendreSym p 2) *
        ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (r : ℤ) * legendreSym p r =
      (p : ℤ) * ((1 - legendreSym p 2) / 2) *
        ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p r := by
  sorry

/-- **Exercise 8(b)** (Apostol Ch.9, Ex. 8).
Under the same hypotheses (`p ≡ 3 (mod 4)`, `q = (p-1)/2`),
`{(2 | p) - 2}·∑_{r=1}^{p-1} r·(r | p) = p·∑_{r=1}^{q} (r | p)`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    (legendreSym p 2 - 2) *
        ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r =
      (p : ℤ) * ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p r := by
  sorry

end Apostol_Ch9_Ex8
