/- @problem
id:          NT-0247
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_9_1.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/257
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_1



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.1 -/
namespace ENT_9_ex1

/-- **J&J Exercise 9.1(a).** "By a similar informal argument, outline a proof that
$\prod_{p}(1-p^{-s})=\sum_{n=1}^{\infty}\mu(n)/n^{s}$, where $\mu$ is the Möbius
function."

The product is over all primes `p`; `HasProd` records both convergence of the
(unconditional) product and the value.  The chapter works with real `s > 1`
(equation (9.1) defines `ζ(s) = ∑ 1/nˢ` there), so we state the identity for
real `s` with `1 < s`. -/
theorem statement_a (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-(s : ℂ)))
      (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s) := by
  sorry

/-- **J&J Exercise 9.1(b).** "… and hence show that
$\sum_{n=1}^{\infty}\mu(n)/n^{s}=1/\zeta(s)$."  Stated for real `s > 1`, the
range in which Chapter 9 works with `ζ`. -/
theorem statement_b (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s
      = (riemannZeta s)⁻¹ := by
  sorry

end ENT_9_ex1

end JonesJones_Ex_9_1
