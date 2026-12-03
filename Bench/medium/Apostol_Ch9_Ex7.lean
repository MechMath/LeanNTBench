/- @problem
id:          NT-0047
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex7.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/56
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 7 -/

namespace Apostol_Ch9_Ex7

/-- **Exercise 7(a)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then
`∑_{r=1}^{p-1} r·(r | p) = 0`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r = 0 := by
  sorry

/-- **Exercise 7(b)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then the sum of the quadratic
residues `r` in `{1, …, p-1}` (those `r` with `(r | p) = 1`) is `p(p-1)/4`:
`∑_{r=1, (r|p)=1}^{p-1} r = p(p-1)/4`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    ∑ r ∈ (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => legendreSym p (r : ℤ) = 1),
        (r : ℤ) =
      (p : ℤ) * (p - 1) / 4 := by
  sorry

/-- **Exercise 7(c)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 3 (mod 4)` then
`∑_{r=1}^{p-1} r²·(r | p) = p·∑_{r=1}^{p-1} r·(r | p)`. -/
theorem statement_c (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r =
      (p : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r := by
  sorry

/-- **Exercise 7(d)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 1 (mod 4)` then
`∑_{r=1}^{p-1} r³·(r | p) = (3/2)·p·∑_{r=1}^{p-1} r²·(r | p)`.

Formalization: stated in cleared-denominator form
`2·∑ r³(r|p) = 3p·∑ r²(r|p)` to avoid rational division (equivalent to Apostol's). -/
theorem statement_d (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h1 : p % 4 = 1) :
    (2 : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 3 * legendreSym p r =
      3 * (p : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r := by
  sorry

/-- **Exercise 7(e)** (Apostol Ch.9, Ex. 7).
Let `p` be an odd prime.  If `p ≡ 3 (mod 4)` then
`∑_{r=1}^{p-1} r⁴·(r | p) = 2p·∑_{r=1}^{p-1} r³·(r | p) - p²·∑_{r=1}^{p-1} r²·(r | p)`. -/
theorem statement_e (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 4 * legendreSym p r =
      2 * (p : ℤ) * (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 3 * legendreSym p r)
        - (p : ℤ) ^ 2 * ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ 2 * legendreSym p r := by
  sorry

end Apostol_Ch9_Ex7
