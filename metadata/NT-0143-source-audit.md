# NT-0143 source and proof audit

Source: Brinon and Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, Exercise 8.4.3, printed p. 127: https://math.stanford.edu/~conrad/papers/notes.pdf.

The preexisting formal model treated the source DVR and the coefficient-field DVR separately. Normalizing both valuations on `p` did not ensure they defined compatible places; `Q(t)` with the places at `t=0` and `t=1` yields an explicit mathematical countermodel.

PR590 now carries `sourceToCoeff : R →+* RFK` with a commuting embedding square into `FK0`, and requires the coefficient Frobenius to preserve its valuation. These identify the structural relationships used in the book. The eigenvalue-to-slope conclusion is proved from finite generation of the realized lattices; it is not carried as a premise.

The repair preserves the preexisting formal model, including its documented rational-field stand-in and its supplied filtration and slope realization data. This audit does not assert a new concrete construction of all period-field objects.

Statement commit: `028de3fa6689e7c201f0205e962d1e1a9c2db1aa`. All four target signatures and public definitions were compared with this PR head. The complete Mathlib-only proof is in `solutions/BrinonConrad_Exer_8_4_3.lean`. Root compilation exits successfully; all four targets depend only on `propext`, `Classical.choice`, and `Quot.sound`. Audit logs are retained under `.workspace/tmp/NT0143-root-final.log` and `.workspace/tmp/NT0143-signature-audit.json`.
