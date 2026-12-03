# NT-0114: concrete Fontaine objects and topologies

Source: Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*,
Proposition 4.4.2, printed p. 58, with constructions on pp. 51–57:
https://math.stanford.edu/~conrad/papers/notes.pdf .
Local PDF SHA256: `f27d508bc64b3c9e2e9de5041429b2cb6a909b2cd72ff8096c20493f27b5a187`.

## Replaced interface

The old PR561 head `c442f9655c33c064e91a90ad7244401bd77f1ff5` supplied unrelated
rings R and OCK, an arbitrary theta, and arbitrary Witt topologies. Neighborhood
bases were only specified at zero without requiring a topological additive group
on either Witt vectors or OCK. This did not pin the global topologies. It also
assumed sharp was surjective and open on ideals, effectively moving a substantial
part of the source's openness argument into input data. Its kbar lacked the
perfectness required for the inverse-Frobenius coefficient construction.

## Actual construction

`Common/LocalField/PrincipalAdicComplete.lean` establishes the construction
prerequisite: the valuation integer ring of a complete real-valued field is
complete for (a) whenever 0 < v(a) < 1. This applies to p in C_K although its
valuation is not discrete. This result is necessary to *define* mathlib's theta;
it is not a proof helper for the exercise conclusion.

`Common/PAdicHodge/ValuedFontaineObjects.lean` then uses:

- the actual valuation subring O_C;
- mathlib `PreTilt O_C p`, the inverse Frobenius limit of O_C/p;
- mathlib `PreTilt.val` for its valuation topology;
- actual Witt vectors, with the topology induced from their coefficient product;
- mathlib `PreTilt.untilt` and `WittVector.fontaineTheta`;
- an independent coefficient ring map h: W(k) -> O_C, reduced modulo p, then
  lifted through `Perfection.lift` to define the constants map j: k -> R;
- W(j), constructed by `WittVector.map`, as the coefficient map into W(R).

The residue-field isomorphism rho and h's residue equation bind k and h to the
book's coefficient field. They do not assert compatibility with theta or sharp.
The equation theta ∘ W(j) = h remains entirely in the conclusion.
`FontaineObjects.lean` supplies an explicit instance at mathlib's actual C_p.
No foreign Lean project or new axiom is needed for these constructions.

## Scope and validation

The source's C_K is generalized explicitly to a complete algebraically closed
real-valued field C with 0 < v(p) < 1. The source C_K satisfies these conditions.
This keeps both requested conclusions and all actual mathematical objects; it
removes dependence on K that is not used in either assertion. No arbitrary
surjectivity, continuity, openness, or theta-compatibility hypothesis remains.
Galois equivariance is not a target of Proposition 4.4.2 and is not added.

Independent source/interface review found no target hidden in the hypotheses.
The three Common modules compile warning-free on Lean 4.29.1. The theta,
valuation, and completeness construction axiom checks use only `propext`,
`Classical.choice`, and `Quot.sound`. The repaired benchmark file compiles with
exactly one intended exercise `sorry`. This is a statement repair, not a proof;
no `proved` label is justified yet. Main Bench is not changed or accepted.
