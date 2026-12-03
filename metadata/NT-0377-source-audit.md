# NT-0377: restore the omitted P3 and P4 statements

Source: EonMath/NTbenchmark, `NTbenchmark_hard.tex`, item p437.2(c),
https://github.com/EonMath/NTbenchmark/blob/main/NTbenchmark_hard.tex.
Verified source blob: `7adc45b3c6cc3ffb2693232f2fa994084230c76d`;
SHA256: `12f24681560aa503bb3ea8c615adc124c9e086499aae05843580414842004b8d`.
This is the user's designated transcription, not an independently checked
scan of Pan–Pan p.437. The transcription explicitly requests the degree-two
and degree-three main polynomials in Stieltjes constants but does not print
their coefficients. The old PR823 b4115f4 explicitly omitted those cases.

The repair adds their explicit formulas and requires each remainder to be
o(x), identifying them with the main polynomial in (b). It retains the old
(a), (b) and k=2 target verbatim. In particular, this change does not claim a
new audit of the modified range of b in (a).

The Stieltjes convention is fixed by NIST DLMF 25.2.4:
https://dlmf.nist.gov/25.2.E4. New Common/AnalyticNumberTheory/Stieltjes.lean
uses the actual Mathlib zeta function, fills its regular part at 1 with the
proved Euler-constant limit, and proves analyticity by removal of the
singularity. Constants are signed derivatives of the real restriction;
there are no arbitrary coefficient parameters or assumed asymptotics.
The zero-th constant equals the existing Euler constant. All object audits
use only propext, Classical.choice and Quot.sound.

The explicit coefficients were independently checked by extracting the
z^(k-1) coefficient of
`(1 + gamma*z - gamma1*z^2 + gamma2*z^3/2 + ...)^k * exp(y*z)/(1+z)`.
This yields

- P3 = y^2/2 + (3 gamma-1)y + 3 gamma^2-3 gamma-3 gamma1+1.
- P4 = y^3/6 + (4 gamma-1)y^2/2
  + (6 gamma^2-4 gamma-4 gamma1+1)y
  + 4 gamma^3-6 gamma^2+4 gamma-1-12 gamma gamma1+4 gamma1+2 gamma2.

Only the constant objects and analyticity/well-definedness belong to Common.
The polynomials and the two unproved asymptotic targets belong to the problem.
Common builds and the repaired statement compiles with five intended proof
holes. This is a statement repair, not a proof or acceptance into main Bench.
