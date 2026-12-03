/- @problem
id:          NT-0320
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex7.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/330
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex7



namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 7 — connected finite G-sets are the G/G_K with G_K open ═══════════════ -/

namespace IV_6_ex7

/-- **Neukirch IV.§6, Exercise 7, first direction** (book p. 306).

"Let `G` be a profinite group and `B(G)` the category of finite `G`-sets,
i.e., of finite sets `X` with a continuous `G`-operation.  Show that the
*connected*, i.e., transitive `G`-sets in `B(G)` are, up to isomorphism, the
sets `G/G_K`, where `G_K` is an open subgroup of `G`, and `G` operates via
multiplication on the left."

This direction: every connected (nonempty transitive) finite `G`-set with
continuous action (all stabilizers open) is `G`-equivariantly isomorphic to
some `G/U` with `U` open. -/
theorem statement_a
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X : Type v) [Finite X] [MulAction G X]
    (hcont : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (htrans : ∀ x y : X, ∃ σ : G, σ • x = y)
    (hne : Nonempty X) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∃ e : X ≃ (G ⧸ U), ∀ (σ : G) (x : X), e (σ • x) = σ • e x := by
  sorry

/-- **Neukirch IV.§6, Exercise 7, converse direction** (book p. 306).

Conversely, for every open subgroup `U ≤ G` the left coset space `G/U`
with the left-multiplication action is a finite `G`-set (finiteness uses
compactness of `G`) with continuous action (open stabilizers), and it is
connected (transitive). -/
theorem statement_b
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) ∧
    (∀ c : G ⧸ U, IsOpen {σ : G | σ • c = c}) ∧
    (∀ c c' : G ⧸ U, ∃ σ : G, σ • c = c') := by
  sorry

end IV_6_ex7

end Sec6A

end Neukirch_ANT_IV_6_Ex7
