/- @problem
id:          NT-0099
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/108
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch10_Ex6



open scoped Topology TensorProduct

universe u


/- ═══════════════ AM 10.6 — 𝔞 ⊆ Jacobson radical ⟺ maximal ideals closed (Zariski rings) ═══════════════ -/

namespace AM_10_ex6

/-- **A&M, Chapter 10, Exercise 6.** "Let `A` be a Noetherian ring and `𝔞` an
ideal in `A`. Prove that `𝔞` is contained in the Jacobson radical of `A` if
and only if every maximal ideal of `A` is closed for the `𝔞`-topology [the
`𝔞`-adic topology on `A`, in which the sets `x + 𝔞ⁿ` form a base of
neighbourhoods of `x`]. (A Noetherian topological ring in which the topology
is defined by an ideal contained in the Jacobson radical is called a *Zariski
ring*.)"

The Jacobson radical of `A` is `Ideal.jacobson (⊥ : Ideal A)`; the
`𝔞`-topology is Mathlib's `Ideal.adicTopology a` (neighbourhoods of `0` have
the powers of `𝔞` as a basis). -/
theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A) :
    a ≤ (⊥ : Ideal A).jacobson ↔
      ∀ m : Ideal A, m.IsMaximal → IsClosed[a.adicTopology] (m : Set A) := by
  sorry

end AM_10_ex6

end AtiyahMacdonald_Ch10_Ex6
