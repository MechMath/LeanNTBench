# Lubin–Tate objects for NT-0350

Source: Neukirch V.5 Exercise 1, as transcribed in NTbenchmark_hard.tex at commit 21f1a31. The two target conclusions are divisibility by [π] and unique descent through [π].

The valuation ring is the closed norm unit ball of the actual nonarchimedean local field K. It is required to be a discrete valuation ring with finite residue field; π is an irreducible element of that ring. The complete algebraically closed normed extension C is connected to K by an isometric field embedding.

`GroupData` contains the actual formal series F and e=[π]. F satisfies the formal group identities, while e has zero constant coefficient, linear coefficient π, residue X^q (q the actual residue-field size), and the formal endomorphism identity. These specify a Lubin–Tate series and its formal group via the usual prior uniqueness theorem. A separate full scalar-action construction is unnecessary for this exercise, which only uses [π].

Evaluation is actual coefficient summation, with convergence proved on the open unit disc / bidisc. The formal group maps that bidisc to the open unit disc, also proved, so the translated evaluations cannot use a nonsummable default. Division points are the actual zeros of e in that disc.

Part (ii) expresses translation invariance by equality at every point in the disc. Its equivalence to the book's formal translated-series identity follows from analytic uniqueness; this equivalence has not been formalized here and is an explicit review point. Neither divisibility, descent, torsion cardinality nor existence of the target h is assumed in Common.

Validation: `lake build Common` and standalone Lean 4.29.1 compilation of the statement with `autoImplicit=false` passed. Common contains no proof holes; the exercise retains its intended target hole.
