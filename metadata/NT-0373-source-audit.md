# NT-0373: correction of part (e)

Source: EonMath/NTbenchmark, commit `21f1a31e601ef3ded4956a91de3e1d775d387461`, `NTbenchmark_hard.tex`, lines 1039–1048. The source TeX itself omits a factor 1/2 in part (e); this is not a faithful-transcription issue alone.

For an even real primitive character, pair n and q−n in part (a). For 0 < n < q, the two principal complex logarithms add to the real logarithm of `4 sin²(πn/q)`. The character values of the pair agree. Summing over the entire range 1,…,q−1 counts each pair twice. Consequently the correct identity is

`τ(χ)L(1,χ) = −(1/2) ∑_{n=1}^{q−1} χ(n) log(4 sin²(πn/q))`.

For the quadratic character modulo 5, the corrected value is `log((3+√5)/2)`, whereas the original right side is twice this nonzero number. A grouped Dirichlet-series numerical cross-check gave 0.962423650116 for τL, versus 1.924847300238 for the original RHS; these numbers are diagnostic, not a Lean certificate.

Repair: retain all hypotheses, all four targets, and the original lower bounds; insert the missing factor 1/2 only in part (e), and document the source erratum in its docstring. Part (i) remains a meaningful bound; its sharp modulo-5 value agrees with this correction.

The corrected statement is checked for Lean elaboration with theorem proof holes, as appropriate to a benchmark statement. No completed proof or `proved` claim is made by this correction.

PR #819 correction commit: `b80227e5936f6c92f96a33dc1b1c73e89e2e1a80`.
