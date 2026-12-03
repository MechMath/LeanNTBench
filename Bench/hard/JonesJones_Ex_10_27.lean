/- @problem
id:          NT-0263
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.27
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_10_27.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/273
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_10_27



open scoped BigOperators

open Filter Topology


/-! ### Exercise 10.27 -/
namespace ENT_10_ex27

/-- `r(n)`: the number of pairs `(x, y) ∈ ℤ²` with `x² + y² = n`, as in
Exercise 10.26. -/
noncomputable def r (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ // q.1 ^ 2 + q.2 ^ 2 = (n : ℤ)}

/-- `L(s) = 1⁻ˢ - 3⁻ˢ + 5⁻ˢ - ⋯ = ∑_{j≥0} (-1)ʲ (2j+1)⁻ˢ` (the Dirichlet
`L`-series of the nontrivial character mod 4, encoded directly as the book's
alternating series). -/
noncomputable def L (s : ℝ) : ℝ := ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * j + 1 : ℝ) ^ s

/-- **J&J Exercise 10.27.** "[With `r(n)` the number of pairs `(x,y) ∈ ℤ²` such
that `x² + y² = n`, as in Ex 10.26.]  Show that
$\sum_{n=1}^{\infty} r(n)/n^{s} = 4\,L(s)\,\zeta(s)$ for all `s > 1`, where
$L(s)=1^{-s}-3^{-s}+5^{-s}-\cdots$." -/
theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (r n : ℂ)) s
      = 4 * (L s : ℂ) * riemannZeta s := by
  sorry

end ENT_10_ex27

end JonesJones_Ex_10_27
