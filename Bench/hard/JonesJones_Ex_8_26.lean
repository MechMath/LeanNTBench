/- @problem
id:          NT-0269
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.26
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_8_26.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/279
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_8_26



open scoped BigOperators


/-! ### Exercise 8.26 -/
namespace ENT_8_ex26

/-- (J&J Ex 8.26, first claim)
"Show that the number of subgroups of finite index $n$ in the group
$\mathbb{Z}^2$ is equal to $\sigma(n)$." -/
theorem statement_a (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {H : AddSubgroup (Fin 2 → ℤ) // H.index = n}
      = ArithmeticFunction.sigma 1 n := by
  sorry

/-- (J&J Ex 8.26, second claim)
"How many subgroups of index $n$ are there in the group $\mathbb{Z}^k$?"
Answer: $\sum_{d_0 d_1 \cdots d_{k-1} = n} d_0^0 d_1^1 \cdots d_{k-1}^{k-1}$,
i.e. the value at `n` of the Dirichlet product (= product in the
`ArithmeticFunction` ring) `∏_{j < k} pow j`, where `pow j m = m^j`.
(For `k = 2` this is `ζ * pow 1 = σ`, matching the first claim.) -/
theorem statement_b (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nat.card {H : AddSubgroup (Fin k → ℤ) // H.index = n}
      = (∏ j ∈ Finset.range k, ArithmeticFunction.pow j) n := by
  sorry

end ENT_8_ex26

end JonesJones_Ex_8_26
