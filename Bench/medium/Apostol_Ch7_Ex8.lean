/- @problem
id:          NT-0038
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch7_Ex8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/47
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics

namespace Apostol_Ch7_Ex8

/-- **Apostol Ch. 7, Ex. 8.**
Let `f` be an integer-coefficient polynomial of degree `n ≥ 1` with the property:
for each prime `p` there exist a prime `q` and an integer `m` such that
`f(p) = qᵐ`.  Prove that `q = p`, `m = n` and `f(x) = xⁿ` for all `x`.

Formalized faithfully with all three conclusions:
* `f.eval x = x ^ n` for every integer `x` (i.e. `f = Xⁿ`); and
* for each prime `p`, every witnessing pair `(q, m)` with `q` prime and
  `f(p) = qᵐ` satisfies `q = p` and `m = n`. -/
theorem statement (f : Polynomial ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hdeg : f.natDegree = n)
    (hf : ∀ p : ℕ, p.Prime → ∃ q : ℕ, ∃ m : ℕ, q.Prime ∧
        f.eval (p : ℤ) = (q : ℤ) ^ m) :
    (∀ x : ℤ, f.eval x = x ^ n) ∧
      (∀ p : ℕ, p.Prime → ∀ q : ℕ, ∀ m : ℕ, q.Prime →
        f.eval (p : ℤ) = (q : ℤ) ^ m → q = p ∧ m = n) := by
  sorry

end Apostol_Ch7_Ex8
