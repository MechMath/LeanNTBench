# NT-0345 (Neukirch V.3 Ex7) — convention repair audit (2026-10-22)

## Defect (machine-verified)

Under the pre-repair Common definitions the exact Bench statement
`exercise_3_7 : scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a`
was FALSE: the R7 standalone counterexample
(`.workspace/tmp/NT0345R7StandaloneCounterexample.lean`, gate exit 0, std-3
axioms) evaluated the two sides at `κ = 𝔽₃, x = 1, a = T` to `-1` vs `+1`.

Root cause (`.workspace/tmp/NT0345Laplace_ConventionDefect.lean`, gate exit 0,
std-3): Common's `concreteValuationMap` assigns the Laurent parameter `T` the
value `-1` (= minus the Laurent order), so the class-formation Artin map — and
hence the length-one symbol — was geometrically normalized, while Neukirch's
`Tr(Res(x·da/a))` formula is arithmetically normalized.

## Repair (definition-level, statement text untouched)

`Common/LocalField/ScalarArtinSchreierSymbol.lean`: `scalarLocalArtinHom` now
precomposes the shared length-n `wittLocalArtinHom` with unit inversion
(`MulEquiv.inv`), flipping ONLY the length-one layer to the arithmetic
convention (uniformizer ↦ arithmetic Frobenius). The Bench statement of
NT-0345 is unchanged and now true on all machine-verified evaluations
(new symbol = old symbol at `a⁻¹` = `traceResidue`).

## Blast radius (checked 2026-10-22)

- The flipped module is a leaf: no Common module imports it; the only
  dependent anywhere is the NT-0345 Bench statement (still compiles).
- `wittLocalArtinHom`/`wittNormResidueSymbol` (length n) untouched;
  NT-0349's accepted proof re-verified after the flip: gate exit 0,
  `exercise_3_5` still `[propext, Classical.choice, Quot.sound]`
  (log: `.workspace/tmp/nt0349_reverify_after_flip.log`).
- NT-0347's solution closure does not include the flipped module.

## Remaining proof work

The general identity `scalarArtinSchreierSymbol p κ x a = traceResidue κ p x a`
under the repaired convention still needs the norm-annihilation/Cartier gap
documented in `.workspace/tmp/NT0345Status-20261021.md` (rounds 5–7). The
constant-family evaluations (`S(c, ϖ₀) = c`) match the repaired convention.
