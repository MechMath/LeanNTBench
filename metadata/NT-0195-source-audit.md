# NT-0195 concrete pairing source review

Reviewed head: ddf51538afefbee783b2652d54aa1aaeb0a99b15 (PR #642).
Source: Silverman, The Arithmetic of Elliptic Curves, second edition,
III.8 (printed pp.92–94), Proposition 8.1 and XI.8 Remark 8.2 (p.396).
Local original PDF: silverman-aec-nt0195.pdf, page indices 112–114,410.

The source fixes m >= 2 prime to the field characteristic. The three targets
use the actual m-torsion of geometric Weierstrass points and assert all
parts (a)–(e), including skew symmetry, roots-of-unity values, coordinate
Galois equivariance and compatibility with the actual inclusion and
multiplication maps between torsion levels.

The former structure containing the desired pairing laws has been removed.
The new definition is literally the four-evaluation quotient on p.396:
f_S(T+R)/f_S(R) times f_T(-R)/f_T(S-R). Its auxiliary point is constructed
by avoiding finite bad evaluation sets. No pairing property is assumed
when selecting that point. The signs and order of the four arguments
agree with this formula.

The Miller function is a generator of the m-th power of the actual affine
point ideal, not an unconstrained function. On the smooth projective cubic,
this prescribes the finite zero divisor m[S]; the only omitted point of
the affine chart is O, and the degree-zero condition for a principal
divisor prescribes the pole m[O]. For S=O the ideal is the unit ideal;
its generator is constant, since a unit on this affine curve has divisor
supported at the single missing point and total degree zero. Thus this
is a valid algebraic presentation of the source's Miller function.
This paragraph is a mathematical source comparison, not a claim that the
projective-divisor comparison has been kernel-formalized. That bridge and
independence of the auxiliary point remain useful proof work; neither is
an extra hypothesis of the benchmark theorem.

Independent Lean 4.29.1 elaboration of all three targets passes, with the
three intended proof holes. The definition weilPairingViaMiller and the
identity integralMillerGenerator_ideal depend only on propext,
Classical.choice and Quot.sound. This review finds the previously
identified assumed-pairing-laws defect repaired. It does not establish
the three target proofs, external approval or benchmark acceptance.
