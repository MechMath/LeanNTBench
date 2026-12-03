# NT-0119: concrete theta-kernel statement

Source: Brinon–Conrad, Corollary 4.4.5, printed p. 59 (PDF page index 58):
https://math.stanford.edu/~conrad/papers/notes.pdf .
PDF SHA256: f27d508bc64b3c9e2e9de5041429b2cb6a909b2cd72ff8096c20493f27b5a187.

Replaces PR566 head `5add1de8f050304134adf1660fb0eb978705c3e8`.
The old statement supplied arbitrary tilt, Witt/localized rings and theta maps,
plus separation and principal-kernel hypotheses. The replacement uses the
actual inverse Frobenius limit of the valuation integers modulo p, its Witt
vectors, Fontaine theta, localization at p, and the induced thetaQ map into C.
These constructions come from the shared Common modules already introduced
for NT-0114 and NT-0148; this repair adds no foundation lemmas.

The conclusion is exactly the contraction identity for every positive power
of the rational theta kernel and the vanishing of both intersections of
positive kernel powers. No generator, kernel separation or surjectivity is
assumed. As explicitly documented for NT-0114, the ambient C_K is generalized
to a complete algebraically closed real-valued field C with 0<v(p)<1.

An independent source/interface review confirmed the contraction map,
positive-power indexing and concrete objects. The Common dependency closure
builds; the statement compiles with one intended exercise hole. This is a
statement repair for review, not a completed proof or main Bench acceptance.
