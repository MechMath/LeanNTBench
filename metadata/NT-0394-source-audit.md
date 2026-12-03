# NT-0394: source-level fourth-power typo

Not benchmark-ready. PR840 at `67acd9077509e78a1c6be772502a13b2c8fbaa57`
faithfully repeats a false printed branch; this is not missing mathlib infrastructure.

## Source checked

Silverman–Tate, *Rational Points on Elliptic Curves*, second edition, printed
page 113, Exercise 3.7(c), PDF page index 134, has `D = -d^4` in the
`Z/2 × Z/2` branch. The NTbenchmark source at
`21f1a31e601ef3ded4956a91de3e1d775d387461`,
`NTbenchmark_medium.tex`, line 893, agrees.

Scan: https://ndl.ethernet.edu.et/bitstream/123456789/53787/1/Joseph%20H.%20Silverman.pdf
SHA256: `e71ccdeef0332ee9842177dd7462c50c8dce53368c0c4bb84d9d283744850d15`.
Local cache: `.workspace/references/source-cache/silverman-tate.pdf`.

The author's first-edition errata correct the *first* branch to `D = 4d^4`;
that entry does not correct the second branch. No matching correction was found
in the second-edition errata dated 13 June 2024:
https://www.math.brown.edu/johsilve/RPEC/RPEC2ndEdErrata13June2024.pdf .
The mathematically expected second condition is a negative square, consistent
with the book's Exercise 4.9 for fourth-power-free coefficients. It is not
silently substituted into this exercise without explicitly recording the source discrepancy.

## Counterexample and Lean verification

Set `D = -4`. This is neither `4*d^4` nor `-d^4` for integer `d`, so the
printed statement asserts that the rational torsion group is cyclic of order two.
But `y^2 = x^3 - 4x` has the three distinct nonzero points `(0,0)`, `(2,0)`,
and `(-2,0)`, each of order two.

`metadata/NT-0394-counterexample.lean` proves, using actual mathlib
Weierstrass points and their actual torsion subgroup, that the torsion subgroup
cannot be additively isomorphic to `ZMod 2`. The Lean argument only needs three
distinct torsion points including infinity. It also proves both branch exclusions.
It imports no exercise theorem. Lean 4.29.1 compilation succeeds and both exported
theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
An independent mathematical/source review agreed with the counterexample.

Keep the original statement visible for review, mark `has-defect`, and exclude
it from the proof queue. This counterexample is not a reference solution and does
not earn `proved`.

## Authorized benchmark revision (2026-10-11)

The user authorized mathematical repairs of false source statements. Replace
`D = -d^4` by `D = -d^2` in both affected branches, retaining every other
hypothesis and all three torsion classifications. This is an editorial repair,
not a claim that the original printing or published errata say this.

Primary corroboration: the same second-edition book, Exercise 4.9(b), printed
pp. 160–161 (PDF pages 180–181, zero-based), gives the negative-square branch
for fourth-power-free coefficients. For a general nonzero integer coefficient,
write D = a^4 b with b fourth-power-free; the rational change of coordinates
x = a^2 X, y = a^3 Y preserves the group and yields precisely the revised
three cases. Negative squares remain negative squares under this reduction.

This retains a substantial benchmark: the solver must classify the full
rational torsion subgroup for arbitrary nonzero D, including exclusion of
further torsion; constructing three two-torsion points alone does not solve it.
The old counterexample is retained as regression evidence for the printed
version. It is not a proof of the corrected classification.

Validation: the revised standalone statement compiles under Lean 4.29.1, with
exactly its intended theorem `sorry`. No reference proof is claimed.
