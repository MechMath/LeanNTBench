/- @problem
id:          NT-0276
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 1.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_1_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/286
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_1_Ex5




namespace Sec1

namespace IV_1_ex5

/-- **Neukirch IV.§1, Exercise 5** (p. 265).

"Let `G'` be the closure of the commutator subgroup of a profinite group, and
`G^{ab} = G/G'`. Show that every continuous homomorphism `G → A` into an abelian
profinite group factorizes through `G^{ab}`."

Here `G'` is `(commutator G).topologicalClosure` and `G^{ab}` is Mathlib's
`TopologicalAbelianization G = G ⧸ (commutator G).topologicalClosure`.
"Profinite" is rendered as compact + Hausdorff + totally disconnected topological
group (see Ex 4). "Factorizes through `G^{ab}`" means: there is a continuous
homomorphism `g : G^{ab} → A` with `g ∘ π = f`, where `π : G → G^{ab}` is the
canonical projection. -/
theorem statement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (f : G →* A) (hf : Continuous f) :
    ∃ g : TopologicalAbelianization G →* A, Continuous g ∧
      g.comp (QuotientGroup.mk' ((commutator G).topologicalClosure)) = f := by
  sorry

end IV_1_ex5

end Sec1

end Neukirch_ANT_IV_1_Ex5
