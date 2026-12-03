/- @problem
id:          NT-0270
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_9_13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/280
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_13



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.13 -/
namespace ENT_9_ex13

/-- **J&J Exercise 9.13.** "Let `ν(n)` denote the number of distinct primes
dividing `n` (for instance `ν(60) = 3`).  Show that
$\sum_{n=1}^{\infty}\nu(n)/n^{s}=\zeta(s)\sum_{p}1/p^{s}$, where `p` ranges over
the set of primes.  For which real `s` is this valid?"

`ν` is `ArithmeticFunction.cardDistinctFactors` (ω) in Mathlib.  The trailing
open-ended question has canonical answer: the identity is valid exactly on the
common half-line of convergence, real `s > 1`; we state validity for `1 < s` as
the formal content. -/
theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.cardDistinctFactors n : ℂ)) s
      = riemannZeta s * ∑' p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) := by
  sorry

end ENT_9_ex13

end JonesJones_Ex_9_13
