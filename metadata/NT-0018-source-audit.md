# NT-0018 source audit: Apostol Chapter 14, Exercise 4

## Printed source and benchmark transcription

Apostol, *Introduction to Analytic Number Theory* (Springer, 1976), Chapter
14, Exercise 4, printed page 326, states

```text
∏_{m=1}^∞ (1 - x^m z)⁻¹ = ∑_{n=0}^∞ z^n / P_n(x),
P_n(x) = ∏_{r=1}^n (1 - x^r).
```

The primary scan inspected for this audit is PDF page 338 of:

<https://github.com/isislovecruft/library--/blob/master/cryptography%20%26%20mathematics/number%20theory/Introduction%20to%20Analytic%20Number%20Theory%20%281976%29%20-%20Apostol.pdf>

Thus `NTbenchmark_medium.tex`, line 1127, and the current Lean encoding are
faithful to the printed exercise. In particular, the Lean index `m + 1` for
`m : ℕ` correctly represents the printed lower bound `m = 1`. This is not a
Lean off-by-one transcription error.

## Concrete counterexample

The printed statement and the current theorem are false. Take `x = 0` and
`z = 1/2`, regarded as complex numbers. These values satisfy both strict norm
hypotheses. Every factor on the left is

```text
(1 - 0^(m+1) / 2)⁻¹ = 1,
```

so the infinite product is `1`. On the right, every `P_n(0)` is `1`, hence

```text
∑_{n=0}^∞ (1/2)^n / P_n(0) = ∑_{n=0}^∞ (1/2)^n = 2.
```

This computation is independently checked by
`metadata/NT-0018-counterexample.lean` under Lean 4.29.1 with Mathlib commit
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The file proves the left side
equals `1`, the right side equals `2` using `tsum_geometric_of_norm_lt_one`,
and therefore the two sides are unequal. It is audit evidence under
`metadata/`, not a solution file.

## Erratum evidence and possible corrections

Greg Hurst's independent solution manual explicitly labels Exercise 14.4 a
typo and records the same two corrections:

<https://pdfcoffee.com/apostol-analytic-number-theory-solutions-pdf-free.html>

This is secondary evidence for the erratum; the primary scan above establishes
what the book actually printed.

Either of the following gives the standard q-binomial identity:

1. start the product at `m = 0`, keeping the series coefficient
   `z^n / P_n(x)`;
2. keep the product at `m = 1`, and replace the series coefficient by
   `x^n z^n / P_n(x)`.

They are equivalent after replacing `z` by `x z`. This audit does not choose
between them and does not change the theorem. PR #465 should retain the
`has-defect` label until an editorial correction is selected and recorded.

## Authorized benchmark revision (2026-10-11)

The user authorized repairs to false printed exercises. We select correction 1:
start the product at m = 0, leaving the entire series and the two analytic
norm hypotheses unchanged. This is explicitly marked as an editorial correction
in the statement docstring. The historical audit above describes the original
version; its instruction to retain `has-defect` is superseded by this revision.

The repaired problem is the full analytic q-binomial identity for arbitrary
complex x and z in the open unit disc, not the elementary counterexample.
Its proof still requires the infinite product/series identity and analytic
justification. No part of that conclusion is assumed.

Validation: the standalone statement compiles under Lean 4.29.1, with exactly
the intended theorem `sorry`. The original counterexample remains audit
evidence only and does not earn a `proved` label.
