/- @problem
id:          NT-0246
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_23.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/256
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_23



open scoped BigOperators


/-! ### Exercise 8.23 -/
namespace ENT_8_ex23

open ArithmeticFunction

/-- `f(n) = ∑_{d² ∣ n} g(d²)` as an arithmetic function (for `n ≥ 1` the
index `d` runs over the positive integers with `d² ∣ n`, all of which
divide `n`). -/
noncomputable def f (g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (d ^ 2), by simp⟩

/-- `h(n) = ∑_{d² ∣ n} g(n / d²)` as an arithmetic function. -/
noncomputable def h (g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (n / d ^ 2), by simp⟩

/-- (J&J Ex 8.23)
"Show that if $g$ is multiplicative, then the functions
$f(n) = \sum_{d^2 \mid n} g(d^2)$ and $h(n) = \sum_{d^2 \mid n} g(n/d^2)$
are both multiplicative." -/
theorem statement (g : ArithmeticFunction ℂ) (hg : g.IsMultiplicative) :
    (f g).IsMultiplicative ∧ (h g).IsMultiplicative := by
  sorry

end ENT_8_ex23

end JonesJones_Ex_8_23
