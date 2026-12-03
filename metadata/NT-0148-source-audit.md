# NT-0148: actual de Rham period-ring statement

Source: Brinon–Conrad, Proposition 4.4.6, printed p. 60 (PDF page index 59):
https://math.stanford.edu/~conrad/papers/notes.pdf .
See NT-0114-source-audit.md for the source hash and the preceding theta construction.

The old PR595 head `377022e8e30e925415a89e79377869daa5fe41cd` supplied arbitrary
WRQ, thetaQ, and BdRplus, including domain/local-ring instances and a nonzero
principal-kernel generator. Although an inverse-limit property constrained the
completion, it did not specify the source's actual Fontaine objects; substantial
properties of those objects had been supplied instead of established.

The new Common/FontainePeriodObjects module uses the already constructed W(R),
localizes at p, extends its actual theta map into C, and takes the completion at
that map's actual kernel. Its projections and reduction into C are actual maps
from the completion, not parameters satisfying a universal property.

The conclusion constructs domain and local-ring instances, then asserts the
complete DVR property. It specifies every projection kernel as the corresponding
power of the maximal ideal, sends each generator of the original kernel to a
uniformizer, and identifies the residue field with C **through the actual
reduction map**. No arbitrary abstract residue-field isomorphism suffices.
The j=0 identity is included as the trivial zeroth-power case in addition to the
source's j>=1 range. The ambient field generalization is the same explicit one
as NT-0114: complete algebraically closed real-valued C with 0<v(p)<1.

Common contains only objects and construction support, with no DVR, principal
kernel, residue identification or completeness-of-period-ring proof. The new
Common module builds warning-free. Its maps use only the standard three axioms.
The statement compiles with one intended exercise hole. This repair does not
claim a reference proof or acceptance into main Bench.
