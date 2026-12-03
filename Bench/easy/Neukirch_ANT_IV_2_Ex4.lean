/- @problem
id:          NT-0280
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex4.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/290
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_2_Ex4




namespace Sec2

open Filter Topology

namespace IV_2_ex4

/-- `K` is a `p`-Sylow subgroup of the (finite) group `Q`: a `p`-subgroup that is maximal
among `p`-subgroups. (For finite `Q` this is the classical notion; it matches the fields of
Mathlib's `Sylow p Q`. It is applied below only to the finite quotients `G/N`.) -/
def IsSylowOf (p : ℕ) {Q : Type*} [Group Q] (K : Subgroup Q) : Prop :=
  IsPGroup p K ∧ ∀ L : Subgroup Q, IsPGroup p L → K ≤ L → K = L

variable (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Neukirch IV.§2, Exercise 4** (definition). "A closed subgroup `H` of a profinite
group `G` is called a *`p`-Sylow subgroup* of `G` if, for every open normal subgroup `N`
of `G`, the group `HN/N` is a `p`-Sylow subgroup of `G/N`."

`HN/N` is realized as the image `H.map (QuotientGroup.mk' N)` of `H` in `G/N`. -/
def IsPSylowSubgroup (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ (N : Subgroup G) [N.Normal],
      IsOpen (N : Set G) → IsSylowOf p (H.map (QuotientGroup.mk' N))

/-- A pro-`p`-subgroup of `G`: a closed subgroup that, as a profinite group with the
subspace topology, is a pro-`p`-group in the sense of Exercise 3 (all its quotients modulo
open normal subgroups are finite `p`-groups). -/
def IsProPSubgroup (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧
    ∀ (M : Subgroup H) [M.Normal],
      IsOpen (M : Set H) → Finite (H ⧸ M) ∧ IsPGroup p (H ⧸ M)

/-- **Neukirch IV.§2, Exercise 4 (a).** "For every prime number `p`, there exists a
`p`-Sylow subgroup of `G`." -/
theorem statement_a (hp : p.Prime) :
    ∃ H : Subgroup G, IsPSylowSubgroup p G H := by
  sorry

/-- **Neukirch IV.§2, Exercise 4 (b).** "Every pro-`p`-subgroup of `G` is contained in a
`p`-Sylow subgroup." -/
theorem statement_b (hp : p.Prime) (H : Subgroup G) (hH : IsProPSubgroup p G H) :
    ∃ S : Subgroup G, IsPSylowSubgroup p G S ∧ H ≤ S := by
  sorry

/-- **Neukirch IV.§2, Exercise 4 (c).** "Every two `p`-Sylow subgroups of `G` are
conjugate." -/
theorem statement_c (hp : p.Prime) (H₁ H₂ : Subgroup G)
    (h₁ : IsPSylowSubgroup p G H₁) (h₂ : IsPSylowSubgroup p G H₂) :
    ∃ g : G, H₂ = Subgroup.map (MulAut.conj g).toMonoidHom H₁ := by
  sorry

/-- **Neukirch IV.§2, Exercise 4** (all parts). "A closed subgroup `H` of a profinite group
`G` is called a `p`-Sylow subgroup of `G` if, for every open normal subgroup `N` of `G`,
the group `HN/N` is a `p`-Sylow subgroup of `G/N`. Show: (a) For every prime number `p`,
there exists a `p`-Sylow subgroup of `G`. (b) Every pro-`p`-subgroup of `G` is contained in
a `p`-Sylow subgroup. (c) Every two `p`-Sylow subgroups of `G` are conjugate." -/
theorem statement (hp : p.Prime) :
    (∃ H : Subgroup G, IsPSylowSubgroup p G H) ∧
    (∀ H : Subgroup G, IsProPSubgroup p G H →
      ∃ S : Subgroup G, IsPSylowSubgroup p G S ∧ H ≤ S) ∧
    (∀ H₁ H₂ : Subgroup G, IsPSylowSubgroup p G H₁ → IsPSylowSubgroup p G H₂ →
      ∃ g : G, H₂ = Subgroup.map (MulAut.conj g).toMonoidHom H₁) := by
  sorry

end IV_2_ex4

end Sec2

end Neukirch_ANT_IV_2_Ex4
