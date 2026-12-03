/- @problem
id:          NT-0234
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.20
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_4_20.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/244
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_4_20



open scoped BigOperators


/-! ### Exercise 4.20 -/
namespace ENT_4_ex20

/-- (J&J, Ex 4.20)
"Prove that if $p$ is prime then $(p-1)! \equiv -1$ mod $(p)$ (as in Wilson's
Theorem, Corollary 4.5) by pairing off non-zero classes $a, b \in \mathbb{Z}_p$
such that $ab = 1$ in $\mathbb{Z}_p$."

The pairing-off is the prescribed method of proof, not part of the statement;
the statement is Wilson's Theorem itself. -/
theorem statement (p : ℕ) (hp : Nat.Prime p) :
    ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := by
  sorry

end ENT_4_ex20

end JonesJones_Ex_4_20
