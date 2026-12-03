/- @problem
id:          NT-0003
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex7.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/12
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.7 -/
namespace Apostol_Ch10_Ex7

/-- Exercise 7.  Let `S_n(p) = ∑_{k=1}^{p-1} kⁿ`, where `p` is an odd prime and
`n ≥ 1`.  Then
`S_n(p) ≡ 0 (mod p)`  if `n ≢ 0 (mod p-1)` (equivalently `(p-1) ∤ n`), and
`S_n(p) ≡ -1 (mod p)` if `n ≡ 0 (mod p-1)` (equivalently `(p-1) ∣ n`).

In LaTeX: with `S_n(p) = \sum_{k=1}^{p-1} k^{n}`,
`S_n(p) \equiv \begin{cases} 0 \pmod p & \text{if } (p-1)\nmid n,\\
-1 \pmod p & \text{if } (p-1)\mid n. \end{cases}`

(Apostol Ch.10, Ex. 7) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (n : ℕ) (hn : 1 ≤ n) :
    ((¬ (p - 1) ∣ n) →
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n) ≡ 0 [ZMOD p]) ∧
    ((p - 1) ∣ n →
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n) ≡ -1 [ZMOD p]) := by
  sorry

end Apostol_Ch10_Ex7
