# NT-0338: completeness for the actual nonarchimedean norm

Source: Neukirch, Algebraic Number Theory, II.4 (4.6), printed p.129
(PDF index 140 of the cached scan).
PDF SHA256: 3f1516369f11c5786275d60b9130ee29b9bb0199fb345062055d60b50a715245.
Previous PR784 head: 56ff0b439f08f17d5b74279d50376d6e19023e9a.

The source assumes a field complete for its nonarchimedean absolute value;
it does not require a discrete valuation. The old statement replaced this
with maximal-ideal adic completeness of an abstract valuation ring. These
are not equivalent for nondiscrete valuations: a nonzero idempotent maximal
ideal cannot satisfy the separatedness required by that adic completeness.

The repaired statement takes an actual complete ultrametric normed field K,
and uses Common.LocalField.NormedIntegers.normedIntegers K for its valuation
ring. The residue field and reduction are Mathlib's actual local-ring
quotient. Nonzero reduction expresses the source's primitive polynomial.
The relatively-prime reduction factors, exact lifted factorization,
individual reductions and first-factor degree are retained.

No additional Common declarations are needed: the existing unit-ball ring
and its local-ring instance are copied verbatim into the PR dependency
closure. No Henselianity, factor-lifting theorem, or discrete valuation is
assumed. Independent source/interface review passed. The Common dependency
build and standalone statement compilation passed on Lean 4.29.1; the only
statement warning is the intended exercise proof hole. Not proved, and not
accepted into main Bench.
