# NT-0358 statement objects

Source: Neukirch, Algebraic Number Theory, VI.1 Exercises 3–6, printed page 367;
NTbenchmark_hard.tex, item P367 (NTbenchmark revision 21f1a31).

The exponent group is the actual profinite completion of the integer group.
A global unit maps to a unit in each finite valuation ring. These local groups
are proved compact and totally disconnected, using the actual residue-field
identification with the finite global residue field. The universal property
of profinite completion then supplies the local powers; all components are
units, so they assemble into an actual finite idele.

At real places the real exponent uses exp(r log u); at complex places it uses
exp(r log u) with the principal complex logarithm. An integer exponent recovers
the usual power. Complex phase factors use exp(2 pi i y). Fixing this logarithm
chooses an extension of the kind requested in Exercise 5; changing it alters
the parametrization by complex phase factors.

`PositiveUnitBasis` means exactly an additive equivalence from Z^t to the
whole totally positive unit group, as stated in the printed exercise. It does
not assert that such a basis exists for every number field. In particular,
for totally imaginary fields the whole group contains nontrivial torsion and
has no such basis. Replacing it by a basis modulo torsion would change the
source and would also require reconsidering the claimed integer kernel; that
change has not been made here. This source convention remains explicit for
semantic review.

The printed Exercise 6 begins with the conditional choice of such a basis.
Thus the absence of a basis for a totally imaginary field does not refute
the exercise or this Lean theorem. For a field with a real embedding, its
totally positive unit group has no nontrivial torsion: a root of unity has
real image ±1, and positivity forces +1. Dirichlet's unit theorem then gives
a free group, so this parameter is meaningful beyond the totally real case,
including mixed-signature fields. Neukirch I.7 Theorem (7.4) uses the
different term "fundamental units" for a basis modulo roots of unity. A
generalization to totally imaginary fields would need to say explicitly
which torsion quotient or free complement is chosen; it is not required by
the conditional Exercise 6 statement.

The theorem asks that the actual parametrized image is a subgroup of norm one
and that its principal ideles correspond exactly to the diagonal integer
parameters and integer phase parameters. None of these conclusions is a
structure field or a hypothesis. The theorem itself is not proved.

The residue-field bridge is adapted from EonMath/lean-iwasawa,
Iwasawalib/NumberTheory/LocalCFT/AdicResidueField.lean, under Apache 2.0.
The idele carrier also retains its upstream attribution. All dependency
sources are included; Lean 4.29.1 `lake build Common` and standalone statement
compilation pass. Common has no proof holes or added axioms.
