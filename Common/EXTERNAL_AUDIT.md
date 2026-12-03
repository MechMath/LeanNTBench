# External library audit

This file records candidates for definitions used by the defect repair work.
It is an audit, not a dependency declaration.

## `EonMath/lean-iwasawa`

- audited commit: `f92099b8f14b356190c5152705c820033b0b459f`
- toolchain: Lean 4.33.0
- relevant areas: `Iwasawalib/NumberTheory/LocalCFT`, `GlobalCFT`, `CFT`,
  `NumberField/HilbertClassField`, and idele/class-group files
- possible statement reuse: local and global class-field objects, idele groups,
  Hilbert class field interfaces
- restriction: the project is newer than this repository's Lean 4.29.1 toolchain;
  definitions must be ported or checked at a compatible revision before import.
  Its README also isolates some class-field results behind explicit hypotheses.

## `ImperialCollegeLondon/FLT`

- audited commit: `f6c6a2fe9796d6d89cd2a0d24e8a453729d881ff`
- toolchain: Lean 4.35.0-rc3
- relevant areas: `Mathlib/AlgebraicGeometry/EllipticCurve`,
  `KnownIn1980s/EllipticCurves`, reduction, torsion, and Weil pairing
- possible statement reuse: concrete Weierstrass curves, point groups,
  base change, good reduction, and canonical Galois actions
- restriction: the repository contains `knownin1980s` axioms and many `sorry`s;
  those declarations cannot be imported as foundational facts. Only definitions
  and independently checked basic properties may be ported.

## Porting rule

External code is copied only after checking its license, Lean version, imports,
and proof status. A copied definition must not carry a proof-specific theorem or
an axiom that asserts a benchmark target.

## `n-yamaguchi-0729/ClassFieldTheory` (2026-10-09 source inspection)

- Source: https://github.com/n-yamaguchi-0729/ClassFieldTheory
- Audited checkout: `7713795234690681b4406ae198b07aa95e82716a`
- Toolchain: Lean 4.35.0-rc2; Apache-2.0.
- `LocalClassFieldTheory/Finite/LocalReciprocity/ConcreteReciprocityTransport.lean`
  constructs a norm-residue symbol from abstract reciprocity and actual field norms.
  `TopologicalReciprocity.lean` supplies a local Artin map with concrete local-field
  assumptions. This is more than an unconstrained Artin-map parameter.
- The import closure of `NormResidueNaturality` contains 261 project modules,
  about 115,759 source lines, before Mathlib. Direct inclusion is not a small
  definition-only backport to Lean 4.29.1.
- The small coset-norm construction in `AbstractClassFieldTheory/Degree/Norm.lean`
  has been adapted to multiplicative fixed subgroups in `Common/ClassField/Norm.lean`
  and independently compiled with Lean 4.29.1. Its only external dependency is
  this project’s pinned Mathlib; attribution is preserved in the file header.
- The rest of the reference project remains source-inspected only, not compiled
  here or imported. No claim of full kernel validation or semantic audit is made.
  Benchmark target theorems must not enter the shared library.
