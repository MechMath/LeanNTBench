/- @problem
id:          NT-0020
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/29
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 12 -/
namespace Apostol_Ch3_Ex12

/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient

/-- (Apostol Ch.3, Ex. 12)
For real $s>0$ and integer $k\ge 1$, find an asymptotic formula (error $\to 0$) for
$\sum_{\substack{n\le x\\(n,k)=1}} n^{-s}$.

Standard answer.  If $s\ne 1$, there is a constant $C(s,k)$ with
\[ \sum_{\substack{n\le x\\(n,k)=1}}\frac{1}{n^s}
   = \frac{\varphi(k)}{k}\cdot\frac{x^{1-s}}{1-s} + C(s,k) + o(1)\quad(x\to\infty); \]
and if $s=1$, there is a constant $C(1,k)$ with
\[ \sum_{\substack{n\le x\\(n,k)=1}}\frac{1}{n}
   = \frac{\varphi(k)}{k}\,\log x + C(1,k) + o(1)\quad(x\to\infty). \] -/
theorem statement (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    -- case `s ≠ 1`: main term `(φ k / k) · x^{1-s}/(1-s)`
    (s ≠ 1 → ∃ C : ℝ,
      (fun x : ℝ => (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
            (1 / (n : ℝ) ^ s))
          - ((φ k : ℝ) / k) * (x ^ (1 - s) / (1 - s)) - C)
        =o[atTop] (fun _ : ℝ => (1 : ℝ)))
    ∧ -- case `s = 1`: main term `(φ k / k) · log x`
    (s = 1 → ∃ C : ℝ,
      (fun x : ℝ => (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
            (1 / (n : ℝ) ^ s))
          - ((φ k : ℝ) / k) * Real.log x - C)
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) := by
  sorry

end Apostol_Ch3_Ex12
