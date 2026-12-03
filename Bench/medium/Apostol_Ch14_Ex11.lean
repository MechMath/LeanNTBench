/- @problem
id:          NT-0016
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch14_Ex11.lean
status:      in-review
targets:     statement_a, statement_b, statement_b_cases
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/25
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators

/-! ### Exercise 14.11 -/
namespace Apostol_Ch14_Ex11

/-- Exercise 11(a).  Let `ε = e^{2πi/k}` with `k ≥ 1`.  Then for all `x`,
`∏_{h=1}^k (1 - x εʰ) = 1 - xᵏ`.

In LaTeX:
`\varepsilon = e^{2\pi i/k},\qquad
   \prod_{h=1}^{k}(1-x\varepsilon^{h}) = 1-x^{k}`.

(`εʰ` is written `Complex.exp (2π i h / k)`.)

(Apostol Ch.14, Ex. 11a) -/
theorem statement_a (k : ℕ) (hk : 1 ≤ k) (x : ℂ) :
    (∏ h ∈ Finset.Icc 1 k, (1 - x * Complex.exp (2 * Real.pi * Complex.I * h / k))) =
      1 - x ^ k := by
  sorry

/-- Exercise 11(b), main identity.  Let `ε = e^{2πi/k}` with `k ≥ 1`.  If
`(n, k) = d` then
`∏_{h=1}^k (1 - x ε^{nh}) = (1 - x^{k/d})ᵈ`.

In LaTeX (with `d = (n,k)`):
`\prod_{h=1}^{k}(1-x\varepsilon^{nh}) = (1-x^{k/d})^{d}`.

(`ε^{nh} = e^{2πi n h / k}` is written `Complex.exp (2π i (n*h) / k)`.)

(Apostol Ch.14, Ex. 11b) -/
theorem statement_b (n k : ℕ) (hk : 1 ≤ k) (x : ℂ) (d : ℕ) (hd : d = Nat.gcd n k) :
    (∏ h ∈ Finset.Icc 1 k, (1 - x * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
      (1 - x ^ (k / d)) ^ d := by
  sorry

/-- Exercise 11(b), deduced special cases.  Substituting `x ↦ xⁿ` and using the
two extreme cases of `(n, k)`:
`∏_{h=1}^k (1 - xⁿ e^{2πi n h / k}) = 1 - x^{nk}`  if `(n, k) = 1`, and
`∏_{h=1}^k (1 - xⁿ e^{2πi n h / k}) = (1 - xⁿ)ᵏ`  if `k ∣ n`.

In LaTeX:
`\prod_{h=1}^{k}(1-x^{n}e^{2\pi i nh/k}) =
   \begin{cases} 1-x^{nk} & \text{if }(n,k)=1,\\
   (1-x^{n})^{k} & \text{if }k\mid n. \end{cases}`

(Apostol Ch.14, Ex. 11b) -/
theorem statement_b_cases (n k : ℕ) (hk : 1 ≤ k) (x : ℂ) :
    (Nat.Coprime n k →
        (∏ h ∈ Finset.Icc 1 k,
            (1 - x ^ n * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
          1 - x ^ (n * k)) ∧
    (k ∣ n →
        (∏ h ∈ Finset.Icc 1 k,
            (1 - x ^ n * Complex.exp (2 * Real.pi * Complex.I * (n * h) / k))) =
          (1 - x ^ n) ^ k) := by
  sorry

end Apostol_Ch14_Ex11
