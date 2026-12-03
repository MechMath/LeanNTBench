/- @problem
id:          NT-0049
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/58
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 9 -/

namespace Apostol_Ch9_Ex9

/-- The Gauss sum `G(n, χ)` associated with the quadratic character `χ(m) = (m | p)`:
`G(n, χ) = ∑_{m mod p} χ(m) · e^{2π i m n / p} = ∑_{m=0}^{p-1} (m | p)·e^{2π i m n / p}`. -/
noncomputable def gaussSumChi (p : ℕ) [Fact p.Prime] (n : ℤ) : ℂ :=
  ∑ m ∈ Finset.range p,
    (legendreSym p m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * n / p)

/-- The quadratic Gauss sum `G(n; p) = ∑_{r=1}^{p} e^{2π i n r² / p}` (Apostol, Ex. 8.16). -/
noncomputable def quadGaussSum (n : ℤ) (p : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 p, Complex.exp (2 * Real.pi * Complex.I * n * (r : ℂ) ^ 2 / p)

/-- **Exercise 9** (Apostol Ch.9, Ex. 9).
If `p` is an odd prime, let `χ(n) = (n | p)`.  Then, provided `(n, p) = 1`
(equivalently `p ∤ n`), the Gauss sum `G(n, χ)` associated with `χ` equals the
quadratic Gauss sum `G(n; p)`:
`G(n, χ) = ∑_{m mod p} χ(m) e^{2π i m n / p} = ∑_{r=1}^{p} e^{2π i n r² / p} = G(n; p)`. -/
theorem statement (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℤ) (hn : (n : ZMod p) ≠ 0) :
    gaussSumChi p n = quadGaussSum n p := by
  sorry

end Apostol_Ch9_Ex9
