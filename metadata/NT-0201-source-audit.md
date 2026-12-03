# NT-0201 source and isogeny presentation review

Reviewed PR #648 head ddee00ac9f9996a90ac49e6c8f85db7e2a1f51fa.
Source: Silverman, The Arithmetic of Elliptic Curves, second edition,
Exercise III.3.15, printed p.108 (local original PDF
silverman-aec-nt0195.pdf, page index128).

The source asks to construct a pairing for a degree-m isogeny defined over K,
with m prime to positive characteristic, and prove bilinearity,
nondegeneracy, Galois invariance and compatibility with another isogeny.
The second isogeny has no prime-to-characteristic restriction. The current
first target asserts existence with these properties. The second chooses
one family for all isogenies, requires the properties (nondegeneracy when
the degree is prime to characteristic), and states the composition formula
with the actual maps on the two kernels. It does not separately choose
unrelated pairings for each occurrence of the formula.

The input isogenies are homomorphisms of actual geometric Weierstrass point
groups, with finite kernel and nonconstant image. Regularity is imposed
by homogeneous polynomial formulas over K on a basic-open neighborhood of
every geometric point. A single global polynomial triple is not required.
This local presentation describes regular projective-curve maps; agreement
on overlaps is forced by the same point map. A nonempty generic chart is
required to agree with that map. Its dehomogenized rational functions
define the actual embedding of function fields. The degree is the finrank
for that embedding and retains inseparable degree. Thus neither degree nor
the pairing is an arbitrary numeric/interface field. Duality specifies the
standard multiplication-by-degree identities of the two regular maps.

The representation-equivalence theorem between these local polynomial
presentations and Mathlib scheme morphisms has not been formalized. The
source comparison here is a mathematical review of the explicit
coordinate definition, not a claim to possess that Lean equivalence. No
pairing property is required to construct an input isogeny.

Independent Lean 4.29.1 compilation with autoImplicit=false passes with
the two intended target holes. The earlier arbitrary-isogeny/degree/pairing
interface defect is repaired in this concrete formulation. Reference
proofs and external acceptance remain pending.
