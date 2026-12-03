/- @problem
id:          NT-0256
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 4.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_4_3.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/266
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_4_3



open scoped BigOperators


/-! ### Exercise 4.3 -/
namespace ENT_4_ex3

/-- (J&J, Ex 4.3, first part)
"Prove that if $p$ is an odd prime then the numerator of the rational number
$r = 1 + \frac12 + \frac13 + \cdots + \frac{1}{p-1}$ (in reduced form) is
divisible by $p$."

`Rat.num` is the numerator of the reduced form. -/
theorem statement_a (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
    (p : ℤ) ∣ (∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k).num := by
  sorry

/-- (J&J, Ex 4.3, second part)
"…prove that if $p > 3$ then it is divisible by $p^2$ (Wolstenholme's
Theorem)." -/
theorem statement_b (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    (p : ℤ) ^ 2 ∣ (∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k).num := by
  sorry

end ENT_4_ex3

end JonesJones_Ex_4_3
