# NT-0112 source audit

Source: Brinon and Conrad, *CMI Summer School Notes on p-adic Hodge Theory*,
Lemma 4.3.7 and proof, printed page 56 (PDF page 55):
https://math.stanford.edu/~conrad/papers/notes.pdf

The source constructs a valuation ring `R`, its fraction field, the canonical
subfield `E`, and its separable closure `E_s` inside the fraction field. It states
that the induced map `G_{K_infty} -> Gal(E_s/E)` is continuous. Its proof uses the
continuous action on the Hausdorff topological ring `R` to separate the finitely
many translates of an integral primitive element.

The previous benchmark binder required only a Hausdorff topology on `R` and a
continuous group action. The proof for a general fraction `a/b` compares
`(g a)d - (g b)c` in `R`, whose continuity requires continuous multiplication
on `R`. The source's valuation topology has this property. The statement now
includes `[IsTopologicalRing R]` explicitly; the theorem does not assume its
conclusion or continuity of the action on the fraction field.

The benchmark permits any intermediate field `E_s` of the fraction field. This
is a valid generalization of the source instance: Krull neighborhoods only use
finite subextensions, so their elements are algebraic over `E` and have finite
orbits under `Gal(E_s/E)`, even when the ambient intermediate field is not a
separable closure. The existing `hfin` records finite orbits for elements of
`R` lying in `E_s`; it is source-true but redundant for the general proof. It
has been retained to keep the remaining interface unchanged.
