# NT-0301 interface audit

Source: Neukirch, *Algebraic Number Theory*, IV.5 Exercise 2, printed page
298 (PDF page index 308 in the local scan), and
`NTbenchmark_medium.tex`, lines 298-318. The source asks for reciprocity
from a pro-`P` group with a surjective degree map, a Henselian `P`-valuation,
and vanishing unit cohomology over unramified extensions.

The current PR binds the terms that were previously free parameters:

* `Fixed H` is the actual fixed subgroup of the supplied action.
* `openNorm L H` is the product over finite cosets, not a caller-supplied
  function. The finiteness follows from openness and compactness.
* `residueDegree d H` is the index of the image of `H` under `d`.
* `PValuation.norm_image` is the source's image identity, while
  `PValuation.normalized` ties each indexed valuation to the base valuation
  through the actual norm.
* `UnitCohomologyVanishes` states norm surjectivity on units and the
  norm-one/coboundary condition for unramified cyclic extensions.
* The conclusion constructs the reciprocity map with its Frobenius-norm
  values. No reciprocity map or equivalent desired factorization occurs in
  the hypotheses.

The old counterexample using arbitrary maps `vv H` and `Nm` is excluded:
`Nm` is no longer a parameter, and `vv H` is forced by `normalized` because
`ZP P` has no nonzero finite-order additive elements. A zero coefficient
module cannot meet `integers` when `P` is nonempty. For `P` empty, the
pro-`P` hypothesis makes every finite quotient trivial, as expected.

The remaining review issue is mathematical fidelity of the Frobenius
characterization in the pro-`P` setting, especially the prime-to-`P`
factor in a positive Frobenius degree. The current `n * residueDegree`
condition and the valuation of `π` by `d st` explicitly preserve that
factor. This audit finds no concrete remaining countermodel; it is not a
proof of the reciprocity theorem or an independent construction of the
unit-cohomology hypotheses.

## Constructed relative valuations (2026-10-10)

The theorem now accepts `BasePValuation`, containing exactly the one base
valuation and the integer/quotient/norm-image conditions of printed p.298.
Common.ClassField.BasePValuation constructs the indexed relative valuation:
its value is the unique solution of f_H * v_H(a) = v_k(N_H(a)). Existence
follows from the source norm-image identity; uniqueness follows from
torsion-freeness of the product of p-adic integer groups and positivity
of the actual residue index. Multiplicativity and agreement with the base
valuation are proved. No family of relative valuations is an additional
theorem input. Unit cohomology is stated using this constructed family.

Independent Lean 4.29.1 compilation of the common constructor and the
revised statement passes (only the target theorem has a hole). The
constructor's kernel dependencies are the standard axioms, without
sorryAx. The old arbitrary-norm/valuation defect is repaired. The source
reciprocity theorem itself remains the benchmark conclusion, unproved.
