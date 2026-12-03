# NT-0133 proof audit

Source: Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*,
Proposition 6.3.7, printed pp. 79–80 (PDF pp. 78–79); Proposition 6.3.2,
printed p. 76 (PDF p. 75). The benchmark retains the original general
complete discretely valued base field with perfect residue field.

## Established in proof support

- The actual rational theta-adic completion has residue field `C`, a
  nonzero nonunit theta generator, principal projection kernels, and an
  adic-complete discrete valuation ring structure. Its localization at
  theta generators is a field and is the fraction field of the completion.
  See `NT0133CompletedLocal.lean`.
- The filtration defined using all theta generators agrees with the one
  from any chosen generator in every integer degree. In nonnegative
  degree it also agrees with the image of the actual projection kernel.
  See `NT0133SingleGeneratorFiltration.lean`.
- The canonical comparison map preserves the source and ambient
  filtrations. See `NT0133ForwardFiltration.lean`.
- For a period field, injectivity plus the de Rham dimension equality
  makes comparison bijective. See `NT0133DimensionComparison.lean`.

## Still required for the full proposition

1. Prove that the fixed field of the **actual** Galois action on the
   period field is exactly the embedded base field `K`. Algebraic
   descent then proves injectivity of the canonical comparison by the
   shortest-relation argument (`NT0133InvariantIndependence.lean`). This
   fixed-field result is a theorem to establish, not a benchmark
   hypothesis. The source proves it in Theorem 4.4.13 (printed p. 64,
   PDF p. 63) by injecting its associated graded into
   `B_HT^{G_K}=K`. Thus the Tate–Sen input includes the completed
   closure fixed field in degree zero **and** vanishing of invariants in
   every nonzero Tate twist. The algebraic fixed-field layer and
   topological closedness are proved in `NT0133CompletedFixedScalars.lean`;
   they do not settle fixed points arising in the completion.
2. For inverse filtration preservation, the source identifies
   `gr(B_dR)` with `B_HT`, invokes Proposition 6.3.2 to identify
   `gr(D_dR(V))` with `D_HT(V)` when the de Rham dimension criterion
   holds, and then applies the Hodge–Tate comparison isomorphism.
   The graded ring identification, the Hodge–Tate comparison, and the
   associated-graded tensor/filtration argument have not been formalized
   for these concrete objects. None is an assumption in NT-0133.

The source first gets forward filtration preservation by construction;
the inverse direction is equivalent to the associated-graded comparison
being an isomorphism. Fieldhood and the forward direction alone do not
imply strictness.


## Uniform estimate to completed fixed scalars

`NT0133AxCompletion.lean` proves, for the actual `GeneralBase.Completed K`,
that a uniform algebraic estimate with a constant C independent of the
algebraic element identifies its fixed locus with the embedded K. The proof
uses the existing isometric Galois action, algebraic density, and closedness
of K. Both directions compile and pass the standard-three axiom audit.

This is a conditional proof-support lemma: its estimate must still be proved
from the base-field hypotheses. No `hAx`, fixed-field equality, or Tate–Sen
vanishing assumption has been added to the benchmark statement.


## Primary source for the uniform estimate

Ax, *Zeros of Polynomials over Local Fields: The Galois Action*, Journal of
Algebra 15 (1970), pp. 417–428, treats henselian valued base fields. Copies
of this paper and Fontaine's general complete-DVR treatment are saved under
`.workspace/references/source-cache/`. Ax Proposition 1, p. 422, bounds
valuation loss independently of algebraic degree. Its proof uses the
derivative-root reductions of Lemmas 1–3 followed by Lemma 4's degree
induction. `NT0133AxRootCoefficient.lean` formalizes the initial
nonarchimedean root-to-coefficient estimate. The derivative reduction and
uniform induction remain pending.
