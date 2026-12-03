/- @problem
id:          NT-0033
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex22
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch5_Ex22.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/42
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 22 -/

namespace Apostol_Ch5_Ex22

/-- **Exercise 22 (a)** (Apostol Ch.5, Ex. 22a).
Let `p` be a prime, `p ≡ 1 (mod 4)`, let `q = (p-1)/2`, and let `a = q!`.
Prove that there exist positive integers `x` and `y` satisfying `0 < x < √p` and
`0 < y < √p` such that `a²x² − y² ≡ 0 (mod p)`. -/
theorem statement_a (p : ℕ) (hp : p.Prime) (hp1 : p ≡ 1 [MOD 4]) (q : ℕ)
    (hq : q = (p - 1) / 2) (a : ℤ) (ha : a = (q.factorial : ℤ)) :
    ∃ x y : ℤ, 0 < x ∧ (x : ℝ) < Real.sqrt p ∧ 0 < y ∧ (y : ℝ) < Real.sqrt p ∧
      a ^ 2 * x ^ 2 - y ^ 2 ≡ 0 [ZMOD (p : ℤ)] := by
  sorry

/-- **Exercise 22 (b)** (Apostol Ch.5, Ex. 22b).
For the `x` and `y` in part (a), prove that `p = x² + y²`.  (This shows that every
prime `p ≡ 1 (mod 4)` is the sum of two squares.)

Formalization: we carry the part-(a) hypotheses on `p, q, a` and on the witnesses
`x, y` (positivity, the `< √p` bounds, and `a²x² − y² ≡ 0 (mod p)`), and conclude
`p = x² + y²`, faithfully tying the conclusion to "the `x` and `y` in part (a)". -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hp1 : p ≡ 1 [MOD 4]) (q : ℕ)
    (hq : q = (p - 1) / 2) (a : ℤ) (ha : a = (q.factorial : ℤ))
    (x y : ℤ) (hx0 : 0 < x) (hxlt : (x : ℝ) < Real.sqrt p)
    (hy0 : 0 < y) (hylt : (y : ℝ) < Real.sqrt p)
    (hcong : a ^ 2 * x ^ 2 - y ^ 2 ≡ 0 [ZMOD (p : ℤ)]) :
    (p : ℤ) = x ^ 2 + y ^ 2 := by
  sorry

/-- **Exercise 22 (c)** (Apostol Ch.5, Ex. 22c).
Prove that no prime `p ≡ 3 (mod 4)` is the sum of two squares. -/
theorem statement_c (p : ℕ) (hp : p.Prime) (hp3 : p ≡ 3 [MOD 4]) :
    ¬ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 := by
  sorry

end Apostol_Ch5_Ex22
