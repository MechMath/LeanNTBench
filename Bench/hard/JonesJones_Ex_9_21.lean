/- @problem
id:          NT-0271
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 9.21
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_9_21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/281
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_9_21



open scoped BigOperators

open Filter Topology


/-! ### Exercise 9.21 -/
namespace ENT_9_ex21

/-- `f_k(n)`: the number of subgroups of (finite) index `n` in the group `ℤᵏ`.
(For `n ≥ 1`, `H.index = n` says exactly that `H` has finite index `n`; there
are finitely many such subgroups, so `Nat.card` is the honest count.  Exercise
8.26 shows `f₂(n) = σ(n)`.) -/
noncomputable def f (k n : ℕ) : ℕ :=
  Nat.card {H : AddSubgroup (Fin k → ℤ) // H.index = n}

/-- **J&J Exercise 9.21.** "Let `f_k(n)` denote the number of subgroups of finite
index `n` in the group `ℤᵏ` [see Exercise 8.26 …].  Express the Dirichlet series
$F_{k}(s)=\sum_{n=1}^{\infty}f_{k}(n)/n^{s}$ of `f_k` in terms of the Riemann
zeta function.  For which `s ∈ ℂ` is your expression valid?"

The exercise is open-ended ("express …; for which `s`?"); the canonical answer
is $F_{k}(s)=\zeta(s)\,\zeta(s-1)\cdots\zeta(s-k+1)=\prod_{j=0}^{k-1}\zeta(s-j)$,
valid for complex `s` with `Re s > k`, which is what we state as the formal
content. -/
theorem statement (k : ℕ) (s : ℂ) (hs : (k : ℝ) < s.re) :
    LSeries (fun n => (f k n : ℂ)) s
      = ∏ j ∈ Finset.range k, riemannZeta (s - (j : ℂ)) := by
  sorry

end ENT_9_ex21

end JonesJones_Ex_9_21
