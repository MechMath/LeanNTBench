/- @problem
id:          NT-0227
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 1.25
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_1_25.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/237
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_1_25



open scoped BigOperators


/-! ### Exercise 1.25 -/
namespace ENT_1_ex25

/-- (J&J, Ex 1.25, first part)
"Show that if $a$ and $b$ are coprime positive integers, then every integer
$c \ge ab$ has the form $ax + by$ where $x$ and $y$ are non-negative integers." -/
theorem statement_a (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (c : ℕ) (hc : a * b ≤ c) :
    ∃ x y : ℕ, c = a * x + b * y := by
  sorry

/-- (J&J, Ex 1.25, second part)
"Show that the integer $ab - a - b$ does not have this form."

Stated over `ℤ` (with the representing coefficients still non-negative
integers) because `ab - a - b` can be negative — e.g. for `a = b = 1` — and
`ℕ`-truncated subtraction would falsify the statement there. -/
theorem statement_b (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, (a : ℤ) * b - a - b = a * x + b * y := by
  sorry

end ENT_1_ex25

end JonesJones_Ex_1_25
