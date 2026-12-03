/- @problem
id:          NT-0242
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 7.27
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_7_27.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/252
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_7_27



open scoped BigOperators


/-! ### Exercise 7.27 -/
namespace ENT_7_ex27

/-- (J&J Ex 7.27, first claim)
"Show that $\sum_{a=1}^{p-1} \left(\frac{a}{p}\right) = 0$ for each odd
prime $p$." -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p (a : ℤ) = 0 := by
  sorry

/-- (J&J Ex 7.27, second claim)
"Show that $\sum_{a \in Q_p} a \equiv 0 \bmod (p)$ for each prime $p > 3$."
(The classes in `Q_p` are represented by exactly the `a ∈ {1, …, p-1}` with
Legendre symbol `(a/p) = 1`.) -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (∑ a ∈ (Finset.Icc 1 (p - 1)).filter (fun a : ℕ => legendreSym p (a : ℤ) = 1), a)
      ≡ 0 [MOD p] := by
  sorry

end ENT_7_ex27

end JonesJones_Ex_7_27
