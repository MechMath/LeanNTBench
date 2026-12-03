/- @problem
id:          NT-0236
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 5.8
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_5_8.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/246
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_5_8



open scoped BigOperators


/-! ### Exercise 5.8 -/
namespace ENT_5_ex8

/-- (J&J, Ex 5.8)
"Show that for each integer $m$, there are only finitely many integers $n$
such that $\phi(n) = m$."  ($\phi$ is Euler's function, `Nat.totient`.) -/
theorem statement (m : ℕ) :
    {n : ℕ | Nat.totient n = m}.Finite := by
  sorry

end ENT_5_ex8

end JonesJones_Ex_5_8
