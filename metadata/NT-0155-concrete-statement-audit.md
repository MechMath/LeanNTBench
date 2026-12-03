# NT-0155 concrete statement audit (2026-10-10)

Reviewed statement: PR #602, commit 3bd7ad38f1170ae38b2ef8e02e05d16a35f37aa0.
Source: Brinon–Conrad, *p-adic Hodge Theory*, Definition 3.2.2 and
Theorem 3.2.5, printed pp.33–35,
https://math.uchicago.edu/~drinfeld/p-adic_periods/Brinon%2BBrian_Conrad.pdf.

The former abstract equivalence interface is no longer an input.
`CohenData` specifies a characteristic-zero complete DVR, residue field,
uniformizer p and a Frobenius lift. The maximal unramified field is the
supremum of finite extensions with finite étale integral closure; its
integral closure and p-adic completion are the period-ring carriers.
The residue/Galois identification and extended Frobenius are constructed.

The categories use finite modules with actual continuous Galois actions or
semilinear Frobenius. The span criterion for étaleness agrees with the
source's discussion after Definition 3.2.2: over this Cohen DVR,
surjectivity of linearization is equivalent to bijectivity. Continuity uses
open stabilizers modulo p powers, allowing both torsion and free objects.
No perfectness assumption on the residue field has been added.

The target quantifies formation of the two specified invariant functors in
its conclusion, followed by their equivalence, literal elementary-divisor
preservation, canonical tensor/unit comparison isomorphisms, and natural
Hom duality for free and torsion objects. These assertions are not supplied
as fields of the input. Abelian structure is also a conclusion. The
reference proof remains open.

Independent validation of this head: standalone Lean 4.29.1 compilation
with autoImplicit=false passes with the sole intended theorem-hole warning.
Kernel dependency checks for constructedCohenFrobeniusPresentation,
constructedCohenResiduePresentation, etalePhiFreeDualFunctor and
etalePhiTorsionDualFunctor report only propext, Classical.choice and
Quot.sound. No added axiom or proof hole was found in the PAdicHodge common
source modules. Compilation is separate from the source comparison above.

This review finds the previously identified interface defect repaired.
Removing has-defect does not constitute external review, acceptance into
the benchmark, or a completed proof; the PR remains in review.
