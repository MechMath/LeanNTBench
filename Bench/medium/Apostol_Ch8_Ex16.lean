/- @problem
id:          NT-0041
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex16
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex16.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/50
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.16 -/
namespace Apostol_Ch8_Ex16

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

/-- The quadratic Gauss sum `G(k; n) = ∑_{r=1}^{n} e^{2πi k r² / n}` (for `n > 0`). -/
noncomputable def quadGaussSum (k : ℤ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 n, e (((k * (r : ℤ) ^ 2 : ℤ) : ℝ) / n)

/-- Exercise 8.16(a).  `G(k; mn) = G(km; n) · G(kn; m)` whenever `(m, n) = 1`.

In LaTeX: `G(k;mn) = G(km;n)\,G(kn;m)` when `(m,n)=1`.

(Apostol Ch.8, Ex. 16a) -/
theorem statement_a (k : ℤ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    quadGaussSum k (m * n) = quadGaussSum (k * m) n * quadGaussSum (k * n) m := by
  sorry

/-- Exercise 8.16(b).  Let `p` be an odd prime, `p ∤ k`, `α ≥ 2`.  Then
`G(k; p^α) = p · G(k; p^{α-2})`, and consequently
`G(k; p^α) = p^{α/2}` if `α` is even, and `= p^{(α-1)/2} · G(k; p)` if `α` is odd.

In LaTeX: `G(k;p^{\alpha}) = p\,G(k;p^{\alpha-2})`, hence
`G(k;p^{\alpha}) = p^{\alpha/2}` for even `\alpha`, and
`= p^{(\alpha-1)/2} G(k;p)` for odd `\alpha`.

(Apostol Ch.8, Ex. 16b) -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hodd : Odd p) (k : ℤ)
    (hpk : ¬ (p : ℤ) ∣ k) (α : ℕ) (hα : 2 ≤ α) :
    quadGaussSum k (p ^ α) = (p : ℂ) * quadGaussSum k (p ^ (α - 2)) ∧
    quadGaussSum k (p ^ α)
      = (if Even α then (p : ℂ) ^ (α / 2)
          else (p : ℂ) ^ ((α - 1) / 2) * quadGaussSum k p) := by
  sorry

end Apostol_Ch8_Ex16
