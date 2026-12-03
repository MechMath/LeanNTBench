# NT-0314: normalized degree morphism of modulations

Source: Neukirch, Algebraic Number Theory, IV.6 Exercise 15, printed
p. 309 (PDF index 319). Prior PR761 head a04165be56aa3cad6a0f4da29a47a44433004126.

The first assertion defines the profinite-integer modulation with pull
multiplication by ramification index and push multiplication by residue
degree. It is preserved, using the shared definitions in Common.

The second assertion had two defects:

1. Its Pmod was an arbitrary modulation with unrelated objectwise
   isomorphisms to stabilizer abelianizations. It did not require that
   its maps be transfer and inclusion, nor impose conjugation compatibility.
2. It required the degree component to send the class of sigma to d(sigma).
   The triangle printed under Exercise 15 says d_K = f_K^(-1) d. The
   normalization was missing. Even for G = ZHat with d = identity, the
   subgroup 2 ZHat exposes the problem: push in pi-ab is inclusion,
   whereas push in the ZHat modulation multiplies by 2. Unnormalized
   components cannot commute with these maps.

The new statement uses IsPiAbModulation: actual point-stabilizer
abelianizations on all connected finite G-sets, with transfer, inclusion
and change-of-point conjugation. These are source objects and maps, not
a hypothesis that the desired degree morphism already exists.

Common/ClassField/DegreeModulation.lean defines the absolute degree as
[ZHat : d(G_x)] and the normalization predicate

    [ZHat : d(G_x)] * delta_X([sigma]) = d(sigma).

This avoids a chosen division on ZHat. The index is finite and positive
because G_x has finite index and d is surjective. Multiplication by a
positive integer on the product of p-adic integer rings is injective, so
the equation specifies exactly the normalized component from the book.
The existence of delta as a morphism of modulations remains the target.

Validation: Lean 4.29.1 with pinned Mathlib; new Common module compiles
warning-free, foundation axiom audit has only propext, Classical.choice,
Quot.sound. The statement compiles with exactly its two intended target
holes. It is not a completed reference proof. Only the review branch is
updated; main Bench acceptance remains for review.

Independent source review confirmed the printed denominator f_K and the
direction of the normalization. The IsPiAbModulation input contains no
degree-morphism compatibility and therefore does not assume the target.
