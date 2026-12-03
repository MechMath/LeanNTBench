# NT-0190: multiplication degree without answer-bearing hypotheses

Source: Silverman, The Arithmetic of Elliptic Curves, second edition,
Exercise III.3.8, printed p.106 (PDF index 126 in
`silverman-aec-nt0195.pdf`). The original was checked directly.
The NTbenchmark transcription is at
[`NTbenchmark_easy.tex`, Exercise 3.8](https://github.com/EonMath/NTbenchmark/blob/21f1a31e601ef3ded4956a91de3e1d775d387461/NTbenchmark_easy.tex#L686-L692).

The old `Isog` stored arbitrary degree, separable degree, and inseparable
degree numbers. Part (b) assumed `sepDegree = m^2` and inseparable degree 1,
so the requested degree formula was reduced to multiplication by 1. Part
(a) also used a bare additive subgroup L without the actual lattice or
analytic uniformization conditions.

The replacement uses the existing `FiniteRegularIsogeny`: a locally
polynomial projective morphism, an actual nonempty generic chart, and its
induced function-field embedding. Degree is the finrank of this embedding,
not a supplied number. The multiplication-by-m map is identified on every
geometric point. Its construction and degree m^2 are both conclusions,
so no existence, torsion cardinality, separability, or m^2 fact is hidden in
an input object. The existing positive-natural-m scope is retained; the
zero map convention is not part of this target.

Part (a) accepts the complex analytic uniformization expressly allowed by
the book. `ComplexUniformization` uses a discrete full Z-lattice in C over
R, a bijective additive map of its quotient to actual complex curve points,
and holomorphicity of the lifted map in the standard projective affine
charts. These are actual analytic functions, not unspecified topology or
an axiom about torsion. A bijective holomorphic map of these Riemann
surfaces is an analytic isomorphism. The equivalence of this coordinate
presentation with a bundled analytic-manifold isomorphism is a mathematical
source comparison, not an additional formal theorem claimed here.

Part (b) uses the actual algebraic closure of an arbitrary characteristic-
zero field, without a supplied complex embedding or geometric torsion count.
The source's reduction to a finitely generated subfield remains proof work.

Validation: independent Common build (8252 jobs), strict standalone statement
compilation with exactly two target holes, and standard-axiom checks on the
new uniformization definitions. No completed source proof is claimed.
