# Coordinate formulation of NT-0355

Source: Neukirch, *Algebraic Number Theory*, VI.2 Exercise 3, printed page 373;
NTbenchmark's corresponding TeX also states the ideal-norm compatibility.

For every finite prime v of K, the statement compares the order of
`product_{w|v} Norm(L_w/K_v)(alpha_w)` with the v-adic prime count of the
relative ideal norm of the ideal attached to alpha. Completions, their field
embeddings, local field norms, idele coordinates, inertia degrees and the
fractional ideal norm are all concrete definitions.

Equality of nonzero fractional ideals is equivalent to equality of all prime
counts. Thus this coordinate formulation expresses the source ideal equality
without first packaging the local norm components into a global idèle.
The latter restricted-product construction is still work in progress for
NT-0354. No finite-support assumption on the local norm tuple is added to
NT-0355: the asserted equality itself implies finite support, since its right
side is an actual nonzero fractional ideal. The two finprod definitions used
for existing ideals have their finite-support proofs in Common.

This branch supplies statement vocabulary and multiplicativity needed to use
it. It does not supply the norm compatibility proof.
