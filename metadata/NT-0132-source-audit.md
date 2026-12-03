# NT-0132 structural repair and proof scope

Primary source: Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, Proposition 6.3.3, printed pp. 77–78. The actual period ring is discussed in §4.4; Theorem 4.4.13, p. 64, identifies its fixed field with K.

The preexisting PR #579 abstracts the period ring and assumes three explicit Hodge–Tate dimension inputs (`hgr_add`, `hgr_tensor`, `hgr_dual`). This repair preserves that scope and all conclusions. It does not claim to formalize the construction of B_dR or derive those dimension inputs from the actual period ring.

Added structural hypotheses:

1. `hFixed`: every invariant scalar in the abstract period field comes from K. The original action already fixes K; this supplies the reverse inclusion of the fixed-field equality, matching source Theorem 4.4.13.
2. For the dual target, multiplicativity of the filtration. The tensor target already had this hypothesis. The source proof on p. 78 explicitly uses the filtered-ring multiplication.
3. For the dual target, `FilB 1` intersects embedded K trivially. This is the actual t-adic filtration restricted to constants: D_dR(Q_p) is K concentrated in degree zero, used in the dual evaluation pairing on p. 77.

These are properties of the period object, not assumptions that the comparison maps are bijective or strict. The completed standalone proof establishes invariant scalar-extension injectivity, dimension bounds, exactness, tensor comparison, adapted bases for arbitrary finite exhaustive separated filtrations, graded tensor dimension convolution, and dual compatibility. Every proof-only helper is inline in the solution, with no additions to Common.

The original abstract dual target was too general: an arbitrary decreasing stable filtration need not be multiplicative or have zero intersection of Fil¹ with constants. Such a filtration need not induce the asserted dual filtration. The repair aligns the abstract object with the source's filtered period field.

Verification: corrected statement elaborates under Lean 4.29.1 (target holes retained in the benchmark); complete proof and all three target axiom audits pass using only propext, Classical.choice and Quot.sound. Proof scope remains the explicit abstract filtered comparison theorem described above.

PR statement correction commit: `7f7614c6c85b0efcf5f91c8c492b658141941585`.
