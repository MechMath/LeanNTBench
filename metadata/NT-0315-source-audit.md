# NT-0315: the character induced by the degree and its Frobenius

Source: Neukirch, Algebraic Number Theory, IV.6 Exercise 16, printed
p. 309 (PDF index 319). Prior PR762 head 4741d1909a4e91aef2c6368976e3b50c145031ef.

The source asks for the isomorphism induced by d and defines Frobenius
as the element sent to 1. The old conclusion allowed an arbitrary
isomorphism e and only required a lift of Frobenius whose degree generates
the quotient. Any generator could satisfy this by changing e; it did not
select the canonical generator prescribed by d.

The new Common/ClassField/FrobeniusCharacter.lean predicate requires,
for every deck transformation epsilon and every sigma in G_y carrying x
to epsilon(x),

    d(sigma) mod d(G_x) = f_y * val(e(epsilon)) mod d(G_x).

Here f_y = [ZHat : d(G_y)] and val is the natural representative in
Z/fZ, f = [d(G_y) : d(G_x)]. This is the normalized degree d_y=d/f_y,
as in the triangle immediately above Exercise 16. Different natural
representatives give the same quotient class. Connectedness guarantees
that every deck transformation has a lift of the specified kind, so the
condition is not vacuous. The conclusion still proves Galoisness and
existence of the isomorphism, and now fixes Frobenius by e(phi)=1 for
this actual character. No new input hypothesis was added.

Independent source review confirmed the normalization and direction.
Lean 4.29.1: new Common module warning-free, standard-three foundation
axiom audit; statement compiles with its one intended target hole.
Only definitions/predicates needed to state the canonical character
were added. This is not a completed proof or main Bench acceptance.
