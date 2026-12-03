# Concrete Weil pairing for NT-0195

Source: Silverman, *The Arithmetic of Elliptic Curves*, second edition,
III.8 Proposition 8.1 and XI.8 Remark 8.2 (printed page 396):
https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/silverman.pdf

The pairing is the four-evaluation formula
`f_S(T+R) / f_S(R) * f_T(-R) / f_T(S-R)`.
The functions are chosen generators of the actual affine point ideals raised
to m; principality follows from m-torsion and Mathlib's point-to-class-group
map. On the smooth projective curve these generators have divisor m[S]-m[O].
That identification with projective divisors is not yet a separate Lean lemma.
The construction uses the actual coordinate ring, rather than an arbitrary
function carrying desired pairing laws.

The auxiliary R is chosen after proving that the four bad evaluation sets are
finite and that the geometric point group is infinite. All four evaluations
are therefore defined and nonzero. Scalar changes of the generators cancel
in this formula. Independence from R and the pairing properties are not
assumed in Common. The theorem targets include the m-th-root-of-unity value,
bilinearity, alternation, nondegeneracy, Galois equivariance and compatibility
between levels. The value is expressed in the algebraic closure rather than
in a pre-packaged roots-of-unity subtype.

Only prerequisites actually imported by this statement are shipped here.
This is a statement repair, not a completed proof of Proposition 8.1.
