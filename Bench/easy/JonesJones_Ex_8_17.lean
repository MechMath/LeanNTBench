/- @problem
id:          NT-0244
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.17
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_17.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/254
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_17



open scoped BigOperators


/-! ### Exercise 8.17 -/
namespace ENT_8_ex17

/-- The Dirichlet product of arithmetic functions (book definition, quoted
with Ex 8.17): `(f * g)(n) = ∑_{de = n} f(d) g(e)`. -/
noncomputable def dirichletMul (f g : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ∑ de ∈ n.divisorsAntidiagonal, f de.1 * g de.2

/-- The identity `I` for the Dirichlet product: `I(1) = 1` and `I(n) = 0`
for all `n > 1`. -/
noncomputable def I : ℕ → ℂ :=
  fun n => if n = 1 then 1 else 0

/-- (J&J Ex 8.17)
"Prove Lemma 8.10(c)": `f * I = I * f = f` for all arithmetic functions `f`
(as functions on the positive integers). -/
theorem statement (f : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    dirichletMul f I n = f n ∧ dirichletMul I f n = f n := by
  sorry

end ENT_8_ex17

end JonesJones_Ex_8_17
