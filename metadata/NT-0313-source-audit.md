# NT-0313: specify completion maps as well as objects

Source: Neukirch IV.6 Exercise 14, printed p. 308, in Chapter IV's profinite
ambient setting. Previous PR760 head: 544c3e125f91849b2f7b187535ee311c52adc6f8.

The old statement required only objectwise inverse-limit identifications;
its pull and push operations were not constrained to the completion maps.
The replacement uses the existing Common IsUniversalNormCompletion predicate:
connected values are the actual compatible families of Galois norm quotient
classes, the canonical map from A is the quotient-class map, and pull and push
agree with the actual maps of those families. Existence of the completion
modulation and its natural map are conclusions. The source's profinite
ambient G is now explicit, as in the adjacent NT-0312 repair.

Independent source/interface review passed. The proof uses the already tracked
regular norm completion construction and its connected inverse-limit equivalence.
It proves that maps of compatible families with the same underlying group map
agree, using common refinements, then establishes the required pull/push
naturality. All new helpers stay in solutions; Common gains no declarations.
The closure and solution compile, and the complete target depends only on
propext, Classical.choice and Quot.sound. The statement has one intended
exercise hole and is not accepted into main Bench.
