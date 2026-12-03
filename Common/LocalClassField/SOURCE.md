Upstream: https://github.com/n-yamaguchi-0729/lean-class-field-theory
Revision: 7713795234690681b4406ae198b07aa95e82716a
Toolchain: leanprover/lean4:v4.35.0-rc2
License: Apache-2.0; see UPSTREAM_LICENSE.

The `FieldNormHom`, `FieldNormSubgroup`, and `FieldNormQuotient` files are
adapted from `Lean4/ClassFieldTheory/Definitions/LocalClassFieldTheory/`.
Their imports were changed to the `Common.LocalClassField` module path for
the LeanNTBench 4.29.1 build.

`NormClass` is a minimal adaptation of
`Lean4/ValuedFieldTheory/LocalField/NonarchimedeanLocalField/NormQuotient.lean`.
It retains the class map and quotient universal property, with finite extension
required so the determinant norm has its intended meaning.

`TopologicalProfiniteCompletion.lean` is copied from
`Lean4/ClassFieldTheory/Definitions/LocalClassFieldTheory/` without code changes.
`OpenFiniteIndexSubgroup.lean` is copied from the same directory unchanged.
`NormUnits.lean` is copied unchanged from
`Lean4/ValuedFieldTheory/LocalField/NormUnits.lean`.
`QuotientTower.lean` and `IntegralRepUniverse.lean` are copied unchanged from
`Lean4/GaloisCohomology/GroupTheory/` and `Lean4/GaloisCohomology/Cyclic/`.
`SeparableClosureEmbedding.lean` is adapted from
`Lean4/ClassFieldTheory/AlgebraicNumberTheory/`; its field-range
finite-dimensional proof uses the Lean 4.29 linear-map API.
`TopologicalGeneration`, `ProfiniteIntegerCore`, and `ProfiniteInteger`
are adapted from `Lean4/GaloisCohomology/ProfiniteIntegers/`; only import
paths changed initially.
`Indices.lean` is adapted from
`Lean4/ClassFieldTheory/AbstractClassFieldTheory/Degree/Indices.lean`;
only its quotient-tower import path changed.
`TateBoundary.lean` adapts the boundary-degree comparison to Mathlib 4.29's
existing finite-cyclic short complexes. It does not assert their cardinality.
`NormKernelVanishing.lean` adapts the concrete norm-kernel lemma using this
boundary object and the Lean 4.29 finite-cyclic cohomology isomorphism.
`InvariantUnits.lean` is copied from
`Lean4/GaloisCohomology/Cyclic/TateH0/Invariants.lean`; it gives the actual
fixed units and their equivalence with base-field units.
`TateNormImage.lean` adapts the actual unit norm-image definitions and their
equality with the field norm from `Lean4/GaloisCohomology/Cyclic/TateH0/NormImage.lean`.
`TateNormQuotient.lean` isolates the quotient equivalence from
`Lean4/GaloisCohomology/Cyclic/TateH0/Main.lean` for Lean 4.29 elaboration.
`AdditiveQuotient.lean` is a generic group-theoretic bridge proved locally to
avoid unfolding field norms inside Mathlib's quotient isomorphism theorem.
`HerbrandLowDegreeBasic.lean` is copied unchanged from
`Lean4/GaloisCohomology/Cyclic/Herbrand/HerbrandLowDegree/Basic.lean`; its
finite cyclic norm and fixed-point lemmas feed the local class-field axiom.
`HerbrandRepresentation.lean` extracts the equivariant short-exact-sequence
bridge from `Lean4/GaloisCohomology/Cyclic/Herbrand/HerbrandLowDegree/TateComparison.lean`.
`HerbrandFinite.lean` extracts the finite-module quotient computation from
`Lean4/GaloisCohomology/Cyclic/Herbrand/HerbrandLowDegree/Core.lean`.
`HerbrandBoundaryComparison.lean` and `HerbrandHZeroBoundaryComparison.lean`
adapt the negative-one and zero boundary quotient comparisons from upstream
`HerbrandLowDegree/TateComparison.lean` directly to Mathlib 4.29's cyclic
short complexes. `HerbrandCardinality.lean` adapts upstream
`HerbrandLowDegree/Cardinality.lean`; it establishes the exact cardinality
identity used by `HerbrandFinite.lean` for quotient multiplicativity.
`HerbrandFiniteness.lean` adapts only the middle-term finiteness transfer and
two specializations needed for the local integer-unit calculation from the
upstream `GaloisCohomology/Cyclic/Herbrand/HerbrandFiniteness.lean`.
`ValuedBasic.lean`, `ValuativeExtension.lean`, `ValuedNorm.lean`,
`PrincipalUnits.lean`, and `PrincipalUnitQuotients.lean` adapt the matching
files under `Lean4/ValuedFieldTheory/LocalField/NonarchimedeanLocalField/`.
The Lean 4.29 adaptations replace renamed valuation lemmas and rewrite the
integer-unit valuation proof via the nonzero value-group equivalence.
`PrincipalUnitActions.lean`, `AdditiveEquiv.lean`, `ResidueUnits.lean`,
`ResidueExtension.lean`, `GaloisIntegerRing.lean`, `IdealQuotients.lean`, and
`ValuationExactSequence.lean` adapt the matching upstream files under
`Lean4/ValuedFieldTheory/LocalField/NonarchimedeanLocalField/`.
On Lean 4.29 the residue-degree/ramification identity uses the older ideal
API, and the uniformizer clause is stated using irreducibility in the DVR.
`ClassFormationValuation.lean` and `ValueGroupCohomology.lean` adapt their
matching files under `Lean4/ClassFieldTheory/LocalClassFieldTheory/ClassFormation/`.
`ValuationHerbrand.lean` extracts the concrete exact sequence and value-group
finiteness from the upstream file while the long exact Tate bridge is ported.
`NormalBasisLattice.lean`, `NormalBasisGaloisAction.lean`, and
`NormalBasisFiniteQuotient.lean` adapt their namesake upstream files under
`Lean4/ClassFieldTheory/LocalClassFieldTheory/ClassFormation/`.
`PrincipalUnitQuotientReps.lean` and `PrincipalUnitQuotientTower.lean` adapt
`Lean4/GaloisCohomology/Cyclic/Herbrand/PrincipalUnits/QuotientReps.lean` and
`QuotientTower.lean`. The latter now includes its full levelwise Herbrand
multiplicativity specialization, using the adapted cardinality identity.
`IntegerUnitsHerbrand.lean` adapts upstream
`Lean4/ClassFieldTheory/LocalClassFieldTheory/ClassFormation/IntegerUnitsHerbrand.lean`.
`ValuationHerbrand.lean` now includes the upstream exact-sequence
multiplicativity conclusion using the adapted finiteness transfer.
`FieldUnitsHerbrand.lean` adapts the conditional field-unit cardinality
calculation from its matching upstream ClassFormation module using the actual
norm quotient and Lean 4.29 cyclic boundary complexes; the normal-basis
cohomology witness remains a separate dependency.
`PrincipalUnitGraded.lean`, `NormalBasis.lean`,
`NormalBasisGradedLifting.lean`, `NormalBasisInfiniteProduct.lean`,
`FilteredLiftingSequence.lean`, `NormalBasisRecursiveLifting.lean`, and
`NormalBasisCohomology.lean` adapt their matching upstream ClassFormation
modules. The only API change in the infinite-product layer imports the
Lean 4.29 topology product limit lemma under `tendsto_finset_prod`.
`LocalClassFormation.lean` adapts the normal-basis witness from upstream
ClassFormation/Main.lean and concludes the actual field-norm quotient has
cardinality equal to the cyclic extension degree.
`AbstractExtensionSubgroup.lean` and `AbstractFixedAddSubgroup.lean` extract the
canonical closed-subgroup restriction and actual representation fixed points
from upstream `GaloisCohomology/Cyclic/NormKernelVanishing.lean` and
`GaloisCohomology/Kummer/Abstract/KummerDelta.lean` respectively.
`AbstractDegreeFields.lean`, `AbstractDegreeFrobenius.lean`,
`AbstractDegreeFrobeniusLift.lean`, `AbstractDegreeFrobeniusFixedField.lean`,
`AbstractDegreeNorm.lean`, `AbstractDegreeValuation.lean`,
`AbstractDegreeNormLaws.lean`, `AbstractDegreeValuationLaws.lean`, and
`AbstractDegreePrimeElements.lean` adapt the corresponding upstream modules
under `Lean4/ClassFieldTheory/AbstractClassFieldTheory/Degree/`.
`TotallyDisconnectedQuotients.lean` adapts upstream
`Lean4/GaloisCohomology/Topology/TotallyDisconnectedQuotients.lean` for
Mathlib 4.29's quotient-map and commutativity APIs.
`AbstractDegreeNormConjugation.lean` adapts the upstream Degree module of
the same name. `AbstractReciprocityPrimeChoice.lean`,
`AbstractReciprocityFrobeniusField.lean`,
`AbstractReciprocityFrobeniusSemigroup.lean`,
`AbstractReciprocityNormSubgroup.lean`, and
`AbstractReciprocityDefinition.lean` adapt their matching upstream
`AbstractClassFieldTheory/Reciprocity/Construction/` modules. The local
extension-subgroup membership lemma replaces a helper omitted from the
earlier reduced dependency module.
`GeneralTateBoundary.lean` replaces unavailable Mathlib 4.35 Tate-cohomology
objects with actual norm/difference short complexes for finite groups on
Mathlib 4.29. `AbstractUnitCohomology.lean` and
`AbstractReciprocityIndependence.lean` adapt the matching upstream
`Reciprocity/Construction/` modules, retaining the same concrete unit
representation and norm equations. Their degree-zero and degree-minus-one
vanishing hypotheses refer to these short-complex homology objects.
`AbstractFiniteNormQuotient.lean`, `AbstractUnramifiedNormQuotient.lean`,
and `AbstractCanonicalUnramifiedNormQuotient.lean` adapt the corresponding
finite-stage, unramified, and canonical unramified norm-quotient
constructions from the upstream reciprocity construction. They use the
actual norm subgroup and the short-complex unit-cohomology conditions above.
`AbstractFiniteIntermediateCompositum.lean`,
`AbstractCoreFrobeniusNorm.lean`,
`AbstractFiniteIntermediateFieldCompositum.lean`,
`AbstractFrobeniusPowerFixedField.lean`,
`AbstractFrobeniusClosureCommutation.lean`,
`AbstractUniversalNormDescent.lean`,
`AbstractFrobeniusQuotientDescent.lean`, and
`AbstractFrobeniusFixedFieldAction.lean` adapt their matching upstream
reciprocity-construction modules. The universal norm-descent proof uses the
actual finite-group short complexes, and the Birkhoff sum proof uses the
Lean 4.29 `birkhoffSum_add` name.
`AbstractFiniteGaloisSubextension.lean` adapts the upstream
`AbstractClassFieldTheory/Reciprocity/FiniteGaloisSubextension.lean`.
`AbstractFrobeniusFixedFieldTower.lean`, `AbstractFiniteFieldUnitMaps.lean`,
`AbstractFixedTowerUnitCorrection.lean`, `AbstractFixedTowerUnitDescent.lean`,
`AbstractInfiniteUnitDescent.lean`, `AbstractInfiniteUnitNormSubgroup.lean`,
and `AbstractReciprocityUniversal.lean` adapt their upstream namesakes under
`Reciprocity/Construction/`. The fixed-tower unit step uses the explicit
short-complex homology of the actual unit representation.
`AbstractChosenDegreeOneFrobenius.lean`, `AbstractFrobeniusDescent.lean`,
`AbstractTransferOrbitClosure.lean`, `AbstractRelativeNormDoubleCoset.lean`,
`AbstractFrobeniusActionRemainder.lean`, `AbstractConjugatePrimeNorm.lean`,
`AbstractFrobeniusPowerSumRelation.lean`, `AbstractNormClassRelation.lean`,
`AbstractPrimeUnitDifferences.lean`, `AbstractFiniteStageCorrections.lean`,
`AbstractCorrectionSum.lean`, `AbstractReciprocityMapMul.lean`, and
`AbstractMainFiniteReciprocity.lean` adapt their upstream namesakes from the
reciprocity construction and its `MainMultiplicativity/` directory. These
prove the finite abstract reciprocity map is multiplicative under the
construction's unit-cohomology hypotheses.
`AbstractMainNaturality.lean`, `AbstractDoubleCosetOrbitGeometry.lean`,
`AbstractMainTransferFrobeniusGeometry.lean`,
`AbstractMainTransferFrobenius.lean`, `AbstractTransferNaturality.lean`, and
`AbstractMainTransfer.lean` adapt the upstream transfer-construction modules.
The Lean 4.29 double-coset equality API takes explicit subgroup arguments.
`AbstractFieldRepresentation.lean`, `AbstractClassFieldAxiom.lean`,
`AbstractCyclicNormQuotient.lean`, and `AbstractReciprocityCore.lean` adapt
the upstream `Reciprocity/` modules of the corresponding names. The
class-field axiom is a predicate on the actual fixed-point representation,
and its Tate cardinalities are expressed using Mathlib 4.29's norm and
difference short-complex homology objects.
`AbstractKummerAbelianCyclicFactors.lean` adapts the finite-abelian cyclic
factor decomposition from upstream `GaloisCohomology/Kummer/Abstract/`.
`AbstractIntermediateExtension.lean`, `AbstractReciprocityReduction.lean`,
`AbstractReciprocitySylow.lean`, `AbstractTotallyRamified.lean`,
`AbstractTotallyRamifiedFrobeniusLift.lean`,
`AbstractTotallyRamifiedRestrictionCosets.lean`,
`AbstractTotallyRamifiedRestrictionEquiv.lean`,
`AbstractTotallyRamifiedFrobeniusNorms.lean`,
`AbstractTotallyRamifiedFixedSource.lean`,
`AbstractTotallyRamifiedConclusion.lean`, and
`AbstractReciprocityMain.lean` adapt the upstream finite-reciprocity main
dependency closure. The Mathlib 4.29 solvable and quotient-commutativity
APIs have different names or wrapper types.
