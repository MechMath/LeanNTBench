# NT-0339: inseparable source counterexample

Original PR785 head: 630ffc7d7778b2757d18745b4d918ed5d5dc748f.
Source: Neukirch, Algebraic Number Theory, II.4 Exercise 1, printed p. 134
(PDF index 145 in the cached scan; SHA256 3f1516369f11c5786275d60b9130ee29b9bb0199fb345062055d60b50a715245).
The printed exercise and the Lean target both lack a separability hypothesis.

## Mathematical counterexample

Fix a prime p. Let k = F_p(s_1,s_2,...) be the rational function field in
countably many algebraically independent variables, and put
k0 = k^p = F_p(s_1^p,s_2^p,...). Take L = k((t)) and its subfield
K = k0((t^p)). Give L its t-adic multiplicative real norm, and K the
restricted norm. Both are complete nontrivially normed ultrametric fields;
K's nonzero value group consists of the p-th powers of L's values.

Frobenius on Laurent series acts coefficientwise in characteristic p.
Consequently L^p = K: every p-th power has coefficients in k0 and exponents
in pZ, and every such series has coefficientwise p-th roots in k.
Thus L/K is algebraic, purely inseparable of exponent one.

For every m, the p^m monomials s_1^{e_1}...s_m^{e_m}, 0 <= e_i < p,
are linearly independent over K. Indeed, compare Laurent coefficients
in any finite K-linear relation; each coefficient gives a k0-linear
relation between these p-independent monomials. Hence [L:K] >= p^m
for every m and L/K has infinite degree, although L is complete.
These are precisely the norm compatibility and field hypotheses of the
current Lean target, so its conclusion is false.

## Verification and disposition

The counterexample was independently checked mathematically. It is NOT
claimed as a Lean-compiled countermodel. No reference proof is supplied.
This is a source-level missing hypothesis, not a missing Common construction.
The printed statement remains visible for review and the PR is marked
has-defect; do not treat it as benchmark-ready or mark it proved.

An official course solution explicitly proves the exercise only after adding
separability: https://webhomes.maths.ed.ac.uk/cheltsov/gnt/hw4.pdf
(Exercise 1, pp. 1-2). The benchmark theorem now states that correction
explicitly as `Algebra.IsSeparable K L`; this is an editorial amendment to the
printed source, not an author erratum. The target still requires proving that
every infinite separable algebraic extension with the specified compatible
nontrivial norm is incomplete. Its `sorry` is not a proof.

## Revised benchmark status (2026-10-11)

The user has now explicitly authorized source repairs. The separability
amendment above supersedes the earlier hold on editorial changes. Independent
root review and standalone Lean 4.29.1 elaboration passed (only the target
proof hole remains). Remove `has-defect`; do not mark `proved`.
