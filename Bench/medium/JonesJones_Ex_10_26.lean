/- @problem
id:          NT-0252
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.26
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_10_26.lean
status:      in-review
targets:     statement, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/262
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_10_26



open scoped BigOperators

open Filter Topology


/-! ### Exercise 10.26 -/
namespace ENT_10_ex26

/-- `r(n)`: the number of representations of `n` as a sum of two squares, i.e.
the number of pairs `(x, y) ∈ ℤ²` with `x² + y² = n` (order and signs both
counted; thus `r(2) = 4` and `r(p) = 8` for primes `p ≡ 1 mod 4`). -/
noncomputable def r (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ // q.1 ^ 2 + q.2 ^ 2 = (n : ℤ)}

/-- `r_k(n)`: the number of representations of `n` as a sum of `k` squares, i.e.
the number of `(x₁, …, x_k) ∈ ℤᵏ` with `x₁² + ⋯ + x_k² = n`. -/
noncomputable def rk (k n : ℕ) : ℕ :=
  Nat.card {v : Fin k → ℤ // ∑ i, (v i) ^ 2 = (n : ℤ)}

/-- **J&J Exercise 10.26 (main part).** "Show that `r(n)` has average value `π`,
that is, $\frac{1}{n}\sum_{m=1}^{n} r(m) \to \pi$ as `n → ∞`.  (Hint:
representations `m = x² + y²` of integers `m ≤ n` correspond to integer lattice
points `(x, y)` within distance `√n` of the origin.)"  The hint is not formal
content. -/
theorem statement :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (r m : ℝ)) / (n : ℝ))
      atTop (𝓝 Real.pi) := by
  sorry

/-- **J&J Exercise 10.26 (trailing question).** "What can be said about the
average number of representations of `n` as a sum of `k` squares?"

This is open-ended; the canonical answer (counting lattice points in the
`k`-ball of radius `√n`) is
$\sum_{m\le n} r_k(m) \sim v_k\, n^{k/2}$ where
$v_k = \pi^{k/2}/\Gamma(k/2+1)$ is the volume of the unit ball in `ℝᵏ`; i.e.
$n^{-k/2}\sum_{m=1}^{n} r_k(m) \to \pi^{k/2}/\Gamma(k/2+1)$, which for `k = 2`
recovers the average value `π`.  We state that as the formal content, for
`k ≥ 1`. -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ m ∈ Finset.Icc 1 n, (rk k m : ℝ)) / (n : ℝ) ^ ((k : ℝ) / 2))
      atTop
      (𝓝 (Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1))) := by
  sorry

end ENT_10_ex26

end JonesJones_Ex_10_26
