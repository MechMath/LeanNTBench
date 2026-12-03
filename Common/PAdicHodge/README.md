# Integral Fontaine statement objects

Source: Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*,
§3.2, especially Theorem 3.2.5:
https://math.stanford.edu/~conrad/papers/notes.pdf

These modules construct the mathematical objects needed to state NT-0155.
They do not assume or prove Fontaine's equivalence, tensor comparison
isomorphisms, invariant-factor preservation, or duality compatibility.

## Concrete rings and actions

`CohenPeriodRing.lean` describes a Cohen ring by its actual residue field,
p-adic completeness, maximal ideal (p), and chosen Frobenius lift. Its maximal
unramified fraction field is the compositum of the finite extensions whose
actual integral closures are finite étale. The period ring is the p-adic
completion of the integral closure in this field.

`EtaleDomainImage.lean`, `EtaleCompositum.lean`,
`SubalgebraFractionField.lean`, `EtaleSubalgebraUnramified.lean`, and
`CohenFiniteCompositum.lean` establish finite étale composita and finite
support. `CohenIntegerUnion.lean` identifies the actual integer ring as the
directed union of finite integer rings.

`AdicEtaleLift.lean`, `FiniteAdicComplete.lean`, and `FiniteCohenLift.lean`
construct unique residue lifts and Frobenius on finite levels.
`CohenUnionFrobenius.lean`, `CohenUnionResidue.lean`,
`CohenUnionSeparated.lean`, and `SeparatedEtaleUnique.lean` glue these maps,
prove their residue characterization and uniqueness, and extend them to the
period ring. `CohenConstructedPresentation.lean` constructs the Frobenius
presentation without assuming a lift on the unramified ring.

`FiniteCohenResidue.lean` and `FiniteCohenLocalRing.lean` construct the finite
residue fields and local DVR structures. `CohenFiniteResidueEmbedding.lean`
proves the union residue is a separable algebraic field extension of the base
residue field. `CohenResidueRootLift.lean` lifts separable polynomials through
actual finite étale integer rings and constructs an equivalence of the union
residue with the base residue separable closure.

`CohenInfiniteGalois.lean` constructs the actual infinite Galois/residue
automorphism equivalence by finite étale lifts and gluing.
`CohenInfiniteGaloisTopology.lean` proves Krull continuity in both directions.
`CohenResidueIdentification.lean`, `CohenResidueAutEquiv.lean`, and
`CohenGaloisIdentification.lean` identify these objects over the specified E.
`CohenConstructedResidue.lean` assembles the presentation from the Cohen-ring
input; no extra presentation hypothesis is needed in the final exercise.

## Categories, invariants and duality objects

`EtalePhiModule.lean` defines finite étale semilinear modules and finite
continuous integral representations, with actual commuting linear maps as
morphisms. Continuity uses the submodules p^n M. `CohenTensorInvariants.lean`,
`CohenTensorMaps.lean`, `CohenInvariantAction.lean`, and
`CohenFunctorCompatibility.lean` construct the literal tensor invariants,
induced maps, Frobenius and Galois operators. Their finiteness, étaleness,
continuity and equivalence remain exercise conclusions where appropriate.

`EtalePhiTensor.lean` and `IntegralRepresentationTensor.lean` construct the
actual tensor objects. `CohenPadicScalars.lean` identifies the scalar towers.
`CohenTensorComparison.lean` constructs the two canonical comparison maps
from period-ring multiplication. `CohenTensorMorphisms.lean` and
`CohenTensorNaturality.lean` establish operator compatibility and naturality,
and `CohenTensorUnit.lean` constructs the unit objects and scalar comparisons.
Invertibility of the actual comparison morphisms remains an exercise conclusion.

`IntegralFreeDual.lean`, `EtalePhiFreeDual.lean`, and `FreeDualFunctors.lean`
construct the actual free Hom duals and functional pullback. The dual
Frobenius is uniquely determined by its pairing rule.

`CohenFractionFrobenius.lean`, `FractionModuleTorsion.lean`, and
`CohenTorsionCoefficient.lean` construct Frac(O)/O, its Frobenius and its finite
annihilated coefficient pieces. `IntegralTorsionDualFinite.lean` proves
finiteness of the literal torsion Hom and continuity of its contragredient
action. The cyclic-coordinate modules and `EtalePhiTorsionDual.lean`
construct its étale dual Frobenius, prove uniqueness by the pairing rule,
and construct actual dual morphisms. `TorsionDualFunctors.lean` packages
both contravariant functors on the torsion full subcategories.

The compiled specifications in `Staging/NT0155/` assemble the prescribed D/V functors
and the equivalence, abelian-category, elementary-decomposition, tensor,
and natural free/torsion duality conclusions. The assembled replacement was
pushed to PR602 at `3bd7ad3`, with the exact 57-module dependency closure.
An isolated `lake build Common Bench` and standalone statement compilation
with `autoImplicit=false` pass. The statement's intended proof hole remains;
no solution to Fontaine's theorem is claimed. The replacement is awaiting mathematical review and proof; the current PR
no longer has `has-defect`. Removing that label does not imply reviewer acceptance.
