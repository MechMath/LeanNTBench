# NT-0213 statement audit

The [pinned source](https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_easy.tex#L842),
item 2.5, specifies a finite extension `K_v/ℚ_l`, `l ≠ p`, an elliptic curve
with good reduction, and vanishing of two first cohomology groups for the
maximal unramified extension and every unramified subextension.

The previous `GoodRedUnramifiedData` supplied arbitrary coefficient and
cohomology groups together with fixed-point, coinvariant, and inflation facts.
Those inputs could not certify the source statement.

The revised theorem uses a finite intermediate field of `PadicAlgCl l`, the
valuation inherited from its canonical spectral norm, good reduction of
Mathlib's minimal model of `E`, the actual `E[p^∞]` and `E(L)_p` subgroups, and continuous cocycle
quotients. The predicate on `L` says precisely that inertia fixes its elements.
The proof that inertia fixes `E[p^∞]` is part of the conclusion; the descended
action and its cohomology depend on that proof.

The canonical integer ring's DVR instance is now constructed from finite
dimensionality: the inherited norm makes K proper, its closed unit ball is
compact, and Mathlib's compact valuation-ring theorem supplies the DVR.
The theorem no longer assumes this property separately. Intrinsic good
reduction is expressed on E's canonical minimal model, so the presented
Weierstrass equation need not itself be minimal.

The Common dependency closure is `GaloisTorsion`, `PPowerTorsion`,
`PPrimaryDual`, `DiscreteDual`, `ContinuousH1`, `UnramifiedGalois`,
and `PadicUnramifiedElliptic`. The last file proves that the canonical
valuation's decomposition subgroup is the entire absolute Galois group.
No Common declaration states either vanishing conclusion.
