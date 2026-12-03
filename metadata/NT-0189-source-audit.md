# NT-0189 source audit

Source: Silverman, *The Arithmetic of Elliptic Curves*, Chapter III,
Corollary 4.9, printed page 72 (PDF page index 92). The pinned transcription is
`NTbenchmark@21f1a31:NTbenchmark_easy.tex`, line 683. It says that for a
nonzero isogeny `φ : E₁ → E₂`, `ker φ = φ⁻¹(O)` is a finite group of order at
most `deg φ`. The bound also follows in Silverman's proof from the degree of
the induced function-field extension.

The former PR statement used an `Isog` structure with an arbitrary point
homomorphism and independent numerical degree fields. Its additional premise
`Nat.card φ.ker = φ.sepDegree` supplied a stronger kernel-cardinality theorem
instead of asking for the source corollary.

The repaired statement quantifies over a locally polynomial `RegularCurveMap`
on geometric points. The hypotheses say that it sends `O` to `O` and is
nonzero. The conclusion constructs a nonempty generic chart tied to this map,
an injective pullback of the target function field with a finite extension,
and a subgroup whose members are exactly the points mapped to `O`. It asks
for that subgroup to be finite with cardinality at most the actual field
extension degree. In particular, no finite-kernel premise, kernel-cardinality
identity, or independent degree number is supplied.

`CurveMorphismDegreeData` only packages the generic map/extension data needed
to *state* the source degree. Its existence is part of the target; its fields
do not assert a fiber bound or group-law preservation.
