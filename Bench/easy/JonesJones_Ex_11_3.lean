/- @problem
id:          NT-0224
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 11.3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_11_3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/234
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_11_3



open scoped BigOperators

open Filter Topology


/-! ### Exercise 11.3 -/
namespace ENT_11_ex3

/-- **J&J Exercise 11.3.** "[A Pythagorean triple is a triple `(a, b, c)` of
positive integers satisfying `a² + b² = c²`; it is said to contain an integer
`k` if `k` appears among its entries.]  Prove that for each integer `k` there
are only finitely many Pythagorean triples containing `k`."

Triples are triples of *positive* integers (so Mathlib's all-integer
`PythagoreanTriple` predicate is deliberately not used: with signs and zeros
allowed the claim would be false, e.g. `(0, y, y)` for `k = 0`). -/
theorem statement (k : ℤ) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 ∧
      ((t.1 : ℤ) = k ∨ (t.2.1 : ℤ) = k ∨ (t.2.2 : ℤ) = k)}.Finite := by
  sorry

end ENT_11_ex3

end JonesJones_Ex_11_3
