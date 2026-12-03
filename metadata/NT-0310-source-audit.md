# NT-0310: orbit double functor statement repair

Source: Neukirch, Algebraic Number Theory, IV.6 Exercise 11, printed
pp. 307–308, checked against the scanned English edition (PDF indices
317–318). Prior PR757 head: 2dc3a4c60af9eed4cb2546f61aa0b62da97ce972.

The prior B0Data supplied unrelated subgroup-indexed induction,
restriction and conjugation operators. Tower laws and an inverse for
each conjugation operator do not enforce the composition identities of
a functor on the source category. In particular different descriptions
of one equivariant orbit map could receive different operators.

Common/ClassField/OrbitDoubleFunctor.lean now defines actual finite
coset G-sets, their projections, and gU ↦ gs⁻¹(sUs⁻¹). A DoubleFunctor
assigns push and pull to every actual equivariant orbit map, with all
identity and composition laws. Equal maps therefore have equal operators.
The old interface's inverse compatibility is retained for orbit
isomorphisms. The source's short definition of double functor on p. 307
does not separately spell out this inverse compatibility; we retain
that existing interpretation rather than claiming it is explicitly
printed there.

For U,V ≤ W and representatives s of U\W/V, the induction formula uses
T = V ∩ s⁻¹Us, the actual map G/T → G/(sTs⁻¹), then the projection to G/U.
This is exactly the direction of c_s in the displayed source formula.
The input does not assume extension to all finite G-sets, additivity,
or the full Mackey axiom. Existence of a modulation and uniqueness up
to a compatible componentwise bijective modulation morphism are the
conclusion. Restriction compatibility covers all actual orbit maps.

Only objects, maps, their well-definedness and statement predicates were
added to Common. No extension theorem or proof-convenience lemma was
added. An independent source review found no mathematical defect in the
repaired statement. Lean 4.29.1 compilation and foundation axiom audit
use only propext, Classical.choice and Quot.sound. The exercise has one
intended proof hole; it is not proved. This is a review-branch repair,
not acceptance into main Bench.
