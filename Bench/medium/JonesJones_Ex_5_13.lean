/- @problem
id:          NT-0257
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 5.13
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_5_13.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/267
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_5_13



open scoped BigOperators


/-! ### Exercise 5.13 -/
namespace ENT_5_ex13

/-- (J&J, Ex 5.13)
"What form does the equation $\sum_{d \mid n} \phi(d) = n$ take if $n$ is a
prime-power $p^e$?"

Canonical answer: the divisors of $p^e$ are $1, p, p^2, \ldots, p^e$ and
$\phi(p^i) = p^{i-1}(p-1)$ for $i \ge 1$, so the equation takes the form
$$1 + (p-1) + p(p-1) + p^2(p-1) + \cdots + p^{e-1}(p-1) = p^e ,$$
i.e. the geometric telescoping identity.  Both conjuncts are stated: the
divisor sum equals the expanded form, and the expanded form equals $p^e$. -/
theorem statement (p e : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ (p ^ e).divisors, Nat.totient d
        = 1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1)) ∧
      1 + ∑ i ∈ Finset.Icc 1 e, p ^ (i - 1) * (p - 1) = p ^ e := by
  sorry

end ENT_5_ex13

end JonesJones_Ex_5_13
