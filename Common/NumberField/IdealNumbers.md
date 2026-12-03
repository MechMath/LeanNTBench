# Ideal-number construction for NT-0366 and NT-0367

Source: Neukirch, *Algebraic Number Theory*, Chapter VII, Section 7,
Proposition 7.1, printed pages 485-486. A searchable copy is available at
https://djvu.online/file/K5bwk36WUzYnx . The NTbenchmark TeX transcriptions
are in `https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_medium.tex`, exercises 2 and 4.

Neukirch chooses generators of the ideal class group, ideals representing
those classes, and roots of their principal powers in each complex embedding.
The ideal-number group is generated inside the product of complex multiplicative
groups by those roots and the diagonal image of nonzero field elements.
He explicitly states: "the ideal numbers are not defined in a canonical way."

`IdealNumbers.lean` implements the complex tuple group, the genuine diagonal
ring embedding used for addition, the diagonal unit embedding, the corresponding
principal fractional ideal, and the joint generated subgroup. Its selected
roots must satisfy the book's matching power relations with positive order.
The value map of this paired presentation is its second projection, an actual
invertible fractional ideal of the number field.

The chosen classes must span the actual class group, and their only relations
must be divisibility by their declared orders. This is a finite cyclic basis
condition, not an assumption of either exercise. The root and ideal power
relations identify matching generators. At nonreal embeddings, chosen roots
respect complex conjugation as on p. 485. The coordinate projection is proved
injective, using torsion-freeness of the fractional-ideal group; the value
projection is proved surjective from class-group spanning.

The module defines ideal integrality, similarity, gcd and coprimality through
the projected fractional ideals. It defines zero separately from the nonzero
ideal-number group, so additions and congruences use actual complex tuples.
No Bezout or Chinese remainder assertion appears in the shared module.

For Exercise 4, the book's hypothesis (p. 493) is that individual solutions
are "equivalent (with respect to ~)". It does not assert that all simultaneous
solutions are mutually equivalent.
