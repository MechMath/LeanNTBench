# Regular isogenies and degree

These definitions support Silverman III.3.15. A regular map is described locally by homogeneous polynomial triples over the base field, with a nonvanishing homogeneous basic-open neighborhood at every geometric point. A single global triple is not required. The map is a homomorphism of actual Weierstrass point groups, is nonconstant and has finite kernel.

One nonempty generic chart determines an actual map of affine coordinate rings and hence of function fields. Its finite extension degree defines the degree of the isogeny; geometric kernel cardinality is not used, since it loses inseparable degree. Duality means that both composites are multiplication by that degree.

The local polynomial presentation is a concrete description of regular maps between these projective cubics. An equivalence with Mathlib scheme morphisms has not been formalized. Review should check that the presentation covers the intended isogenies over arbitrary base fields. The additional chart conditions concern this map and its extension of function fields, not any property of a pairing.

The exercise statements retain bilinearity, nondegeneracy, Galois invariance and composition compatibility as conclusions. A single family is chosen for the composition statement; nondegeneracy is required only when the degree is prime to the characteristic. The second isogeny is unrestricted, as in the source exercise.
