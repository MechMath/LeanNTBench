# NT-0142: compatible valued scalar extension

Source: Brinon–Conrad, *p-adic Hodge Theory*, Exercise 8.4.1, printed p.126
(PDF page index 125). The exercise allows every perfect characteristic-p residue
field k, with coefficient field W(k)[1/p], and identifies Frobenius slopes with
p-adic valuations of the eigenvalues, including multiplicities. The separate
power-boundedness assertion is retained.

## Why the previous generalized signature was false

The source and splitting DVRs were independent places. In Q(t), let T multiply
by t and let the element called p be t(t-1). At the t-1 place the slope is zero,
whereas at the t place the eigenvalue valuation is one. Both places normalize
p to valuation one. The tensor scalar extension alone does not identify them.

## Repair

The corrected signature retains the original objects and conclusion and adds:

* Frobenius fixes the base field and restricts to an automorphism of the source DVR.
* A common valued field C contains both coefficient fields, with local maps from
  both DVRs into its single DVR OC and commuting fraction-field squares.
* A positive integer m and valuation-preserving automorphism tau of C extend
  sigma^m and fix the splitting field L; tau restricts to an automorphism of OC.

The positive iterate is necessary: a finite unramified intersection of K0 and L
can carry nontrivial sigma, so an extension of sigma fixing L need not exist.
The final argument compares m times the slopes with valuations of lambda^m
and cancels m>0. These are compatible scalar-extension data, rather than an
assumption that slope and eigenvalue multiplicities agree.

The formulation keeps the arbitrary perfect-residue-field setting. It does not
add finite residue field, algebraicity of K0 over Qp, or a finite p-adic base-field
restriction. It states a generalized valued-field version with explicit common
extension data. Constructing that data in every literal Witt-field instance is
a separate instantiation task; this benchmark proves the slope comparison for
the displayed compatible data, as with its already explicit slope realization.

## Proof and verification

All proof-only auxiliary definitions and lemmas are inline in
solutions/BrinonConrad_Exer_8_4_1.lean; sole import Mathlib. Both public targets
are proved: exer_8_4_1 and exer_8_4_1_pb. The second target's signature and all
three public structures remain unchanged. Root compilation exited 0 in
93.374 seconds. Both final targets use only propext, Classical.choice and
Quot.sound; no sorry, admit or declared axiom occurs in the proof file.
