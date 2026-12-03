/- @problem
id:          NT-0248
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.11
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_9_11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/258
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_11



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.11 -/
namespace ENT_9_ex11

/-- **J&J Exercise 9.11.** "Express $\sum_{n=1}^{\infty}\sigma_{k}(n)/n^{s}$ in
terms of the Riemann zeta function, where $\sigma_{k}(n)=\sum_{d\mid n}d^{k}$."

The exercise is open-ended ("express …"); the canonical answer is
$\sum_{n\ge 1}\sigma_{k}(n)/n^{s}=\zeta(s)\,\zeta(s-k)$, valid for real
`s > k + 1`, which is what we state as the formal content. -/
theorem statement (k : ℕ) (s : ℝ) (hs : (k : ℝ) + 1 < s) :
    LSeries (fun n => (ArithmeticFunction.sigma k n : ℂ)) s
      = riemannZeta s * riemannZeta ((s : ℂ) - (k : ℂ)) := by
  sorry

end ENT_9_ex11

end JonesJones_Ex_9_11
