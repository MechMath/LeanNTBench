# Shared statement foundations

This directory contains only definitions and interfaces needed to state
benchmark problems.  It must not contain a theorem whose conclusion is one of
the benchmark targets, or a proof-specific lemma added only to make a target
shorter.

Each domain is split into:

- `Definitions.lean`: concrete mathematical objects and canonical maps;
- `Interfaces.lean`: minimal structures used by statements;
- `BasicProperties.lean`: properties needed to make those interfaces mean the
  objects described in the source text.

The first planned domains are `NumberField`, `LocalField`, `ClassField`, and
`EllipticCurve`.  A proposed interface must cite the source statement and the
existing Mathlib or external implementation it reuses.  Assumptions may not
include the target conclusion itself.

## Implemented modules

Run `lake build Common` with the repository's Lean 4.29.1 toolchain.

* `NumberField/Idele.lean`: adele-ring units, the diagonal principal embedding,
  and its quotient group. Local extension norm components are described below.
* `NumberField/IdealNumbers.lean`: the book’s chosen ideal-class generators
  and complex roots, actual coordinate and fractional-ideal projections,
  their well-definedness, and integrality/gcd/congruence predicates for
  NT-0366/NT-0367. Neither exercise conclusion is assumed.
* `NumberField/HilbertClassFields.lean`: composita of finite abelian unramified
  intermediate fields, real-place conditions, totally positive units and the
  relative automorphism group for NT-0361.
* `LocalField/LaurentDifferential.lean`: coordinate continuous differentials,
  logarithmic differentials, coefficient residue and residue-field trace, for
  NT-0345. `ScalarArtinSchreierSymbol.lean` defines the separate actual
  reciprocity symbol using `LocalClassField/ConcreteLocalArtin.lean`.
* `LocalField/ArtinSchreier.lean`: actual Frobenius minus identity, the root
  equation, actual splitting field and automorphisms, prime-field-valued root
  displacement, and the range of the field norm on units, for NT-0345/NT-0349.
  `WittNormResidueSymbol.lean` now defines the general truncated-Witt symbol
  through the actual root-field character and local Artin map.
* `ClassField/Norm.lean`: finite coset-product norms between actual fixed
  subgroups, adapted from the cited ClassFieldTheory construction; no
  reciprocity theorem is imported.
* `LocalField/NormCompletion.lean`: the compatible-family subgroup of a product
  of quotients, with its canonical map, projections and induced maps of quotient systems,
  for NT-0319.
* `EllipticCurve/GaloisTorsion.lean`: actual geometric points and torsion,
  coordinatewise Galois action, compatible torsion sequences (Tate module
  carrier) and triviality of the actual inertia action, for NT-0187.
* `EllipticCurve/PointReduction.lean`: reduced cubic points including singular
  points, coordinate reduction for minimal models, its infinity fiber and the
  smooth locus, for NT-0183/NT-0184.

PR #766 now uses the concrete modulation and transfer constructions described
below. Coefficient residue by itself does not prove coordinate independence or
the Artin–Schreier formula.

`EllipticCurve/PointTopology.lean` additionally supplies homogeneous-coordinate
quotient topology and the Weierstrass embedding for NT-0174.

Further statement objects (2026-10-09):
- `EllipticCurve/IsogenyDegree.lean`: local polynomial isogenies and their actual function-field degrees; see its adjacent review note.
- `ClassField/PValuation.lean`: actual open-subgroup norms, normalized pro-P valuations and the source unit-cohomology condition.
- `ClassField/Modulation.lean`: finite continuous G-sets, concrete transfer/conjugation maps and compatible norm-quotient families used by NT-0319.

- `LocalField/LubinTate.lean`: actual LT formal series and convergent open-disc evaluation, with only convergence/domain proofs.
- `NumberField/QuadraticUnits.lean`: fundamental units modulo sign and actual relative Hilbert-field degree. The adjacent note retains the unresolved source wording issue.

See `REPAIR_PROGRESS.md` for pushed review heads versus unfinished object definitions; compiling a statement is not proving its exercise.

- `PAdicHodge/CohenPeriodRing.lean` and `EtalePhiModule.lean`: concrete completed unramified ring, its field-induced Galois action and the two categories for NT-0155. The residue, Frobenius and functor bridges are constructed; the representation equivalence remains an exercise conclusion. See `PAdicHodge/README.md`.

- `EllipticCurve/WeilPairingMiller.lean`: Silverman’s actual Miller formula,
  using torsion point ideals and a proved choice of admissible auxiliary point.
- `NumberField/IdeleIdeal.lean`, `IdealNorm.lean`, and
  `IdeleNormComponents.lean`: actual ideal map, relative ideal norm and finite
  products of local completion norms. Their completion embeddings are supplied
  by `LocalValuationBaseChange`, `AdicCompletionBaseChange` and
  `FiniteAdeleBaseChange`. `IdeleNorm.lean` assembles the full norm, including
  the infinite places, on the actual idèle units.
- `PAdicHodge/CohenResiduePresentation.lean`, `CohenTensorInvariants.lean`, and
  `CohenTensorMaps.lean`: concrete residue/Frobenius presentation conditions,
  tensor-invariant modules, their actual underlying-module functors and
  induced operators. `CohenConstructedResidue.lean` and
  `CohenConstructedPresentation.lean` construct the presentations; the source
  equivalence remains an exercise conclusion, not an assumed comparison property.

### Concrete statement objects added on 2026-10-10

- `Iwasawa/DiscreteDual.lean`, `ContinuousH1.lean`,
  `CyclotomicCohomology.lean`, `FiniteCharacterCohomology.lean`:
  actual discrete coefficient modules, continuous cocycle quotients, and
  Tate-dual invariant modules for NT0210–NT0212.
- `EllipticCurve/PPowerTorsion.lean`, `Iwasawa/UnramifiedGalois.lean`,
  `PadicUnramifiedElliptic.lean`: actual geometric torsion, inertia quotient,
  unramified subextensions, and canonical finite p-adic integer-ring DVR
  instances for NT0213. No vanishing theorem is included.
- `EllipticCurve/ComplexUniformization.lean`: genuine discrete full complex
  lattices and holomorphic projective-coordinate uniformizations for NT0190.
- `EllipticCurve/RegularCurveMap.lean`, `CurveMorphismDegree.lean`:
  locally polynomial maps before proving additivity, and their actual
  function-field extension degrees, for NT0189/NT0197.
- `EllipticCurve/ProjectiveChartRing.lean`, `CurveFiberIdeal.lean`, and
  `CurveMorphismDegrees.lean`: actual point localizations, fiber ideals,
  m-adic ramification indices, pullback subfields and separable/inseparable
  degrees for NT0196. Its translation maps and Galois identification are
  conclusions to prove, not assumed structure fields.

See `metadata/NT-0189-source-audit.md`, `NT-0190-source-audit.md`,
`NT-0196-source-audit.md`, `NT-0197-source-audit.md`, and
`NT-0213-source-audit.md` for the source mapping and remaining obligations.

### Current review status (2026-10-10)

The latest counts are recorded in `reports/2026-10-10-progress.md`. Six problems currently retain `has-defect`. Five concern source issues:
NT-0018, NT-0302, NT-0305, NT-0339 and NT-0394; these cannot be repaired solely
by adding objects. NT-0133 was returned to `has-defect` after a new source
audit found its arbitrary period-ring interface still unbound to the actual
objects. Its concrete completion/filtration construction is in progress. Repaired statements remain on their review branches
until accepted; removing `has-defect` does not constitute reviewer approval.

`REPAIR_PROGRESS.md` is chronological history. Earlier references there to
missing constructions or pending labels can be superseded by later entries.
The current proof queue is `reports/proof-queue-2026-10-10.csv`.

### Dwork statement objects (NT-0300)

`ClassField/UnramifiedExtension.lean` defines the units in a maximal
unramified extension as the union of finite-level unit groups, and its
relative norm as a finite coset product. It proves only the finiteness
needed to construct that map. The corrected statement also uses
`BasePValuation` and pins the reciprocity fixed field inside the maximal
unramified extension. See `metadata/NT-0300-source-audit.md`.

- `ClassField/Microprime.lean`: actual Frobenius conjugacy classes, absolute
  norm intersections, finite norm quotient projections and the finite-level
  defining predicate for NT-0302. The existence of reciprocity maps, their
  functoriality and isomorphism properties remain exercise conclusions.

- `PAdicHodge/UnramifiedCompletion.lean`: actual inertia, its algebraic fixed
  field and its closed image in C_p, with completeness, for NT-0118. The
  statement now pins the completed unramified scalar field and requires the
  continuous representation specified in the source.

- `AnalyticNumberTheory/Stieltjes.lean`: actual zeta regular part and its
  signed real derivatives, with analyticity and gamma-zero identification,
  to restore the omitted P3/P4 cases of NT-0377. The divisor asymptotics
  remain exercise targets; see `metadata/NT-0377-source-audit.md`.

- `PAdicHodge/DeRhamFractionCandidate.lean`: actual reduction and projection
  kernel filtrations, surjective projections, separatedness and theta
  compatibility, plus a total quotient candidate. No field/DVR identification
  or complete NT-0133 statement repair is claimed; see its source audit.

- `PAdicHodge/CompletedClosureAction.lean`: the actual absolute Galois action
  on C_p, extended isometrically from its algebraic closure, with joint
  continuity, fixed-base-field and valuation compatibility. Composition
  with the Fontaine functors defines the actions on integer, tilt, Witt,
  and rational Witt rings. Completion at the theta kernel and the
  cyclotomic period remain separate construction steps.
