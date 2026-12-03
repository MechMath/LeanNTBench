/- @problem
id:          NT-0279
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/289
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_2_Ex3




namespace Sec2

open Filter Topology

namespace IV_2_ex3

/-- **Neukirch IV.§2, Exercise 3** (definition). "A *pro-`p`-group* is a profinite group `G`
whose quotients `G/N`, modulo all open normal subgroups `N`, are finite `p`-groups."
(For the ambient profinite `G` the finiteness of `G/N` is automatic; we state it verbatim.) -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal],
    IsOpen (N : Set G) → Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 3.** "A pro-`p`-group is a profinite group `G` whose
quotients `G/N`, modulo all open normal subgroups `N`, are finite `p`-groups. Imitating
exercise 1, make sense of the powers `σᵃ`, for all `σ ∈ G` and `a ∈ ℤ_p`."

As in Exercise 1, "making sense of `σᵃ`" is rendered as the existence and uniqueness of a
continuous extension `G × ℤ_p → G` of the power map `G × ℤ → G`. -/
theorem statement (p : ℕ) [Fact p.Prime] (hG : IsProPGroup p G) :
    ∃! f : G × ℤ_[p] → G,
      Continuous f ∧ ∀ (σ : G) (n : ℤ), f (σ, (n : ℤ_[p])) = σ ^ n := by
  sorry

end IV_2_ex3

end Sec2

end Neukirch_ANT_IV_2_Ex3
