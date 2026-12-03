/- @problem
id:          NT-0155
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.3.2.5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Thm_3_2_5.lean
status:      in-review
targets:     thm_3_2_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/165
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.CohenConstructedPresentation
import Common.PAdicHodge.CohenConstructedResidue
import Common.PAdicHodge.CohenFunctorCompatibility
import Common.PAdicHodge.CohenInvariantAction
import Common.PAdicHodge.CohenTensorInvariants
import Common.PAdicHodge.CohenTensorNaturality
import Common.PAdicHodge.CohenTensorUnit
import Common.PAdicHodge.FreeDualFunctors
import Common.PAdicHodge.TorsionDualFunctors

/-! Brinon--Conrad, Theorem 3.2.5, printed p.35.

The coefficient ring is an actual complete Cohen DVR. Its maximal unramified
extension, completion, residue identification, Galois action and Frobenius
are constructed in Common. The definitions below merely spell out the
exercise's conclusion. Formation, equivalence, invariant factors and duality
are not assumptions of the theorem.

Source: https://math.uchicago.edu/~drinfeld/p-adic_periods/Brinon%2BBrian_Conrad.pdf
-/
namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- These are part of the theorem's conclusion: the actual tensor invariants
land in the finite étale and continuous representation categories. -/
structure FontaineFormation : Prop where
  d_finite : ∀ V : IntegralRepresentation p (SeparableGaloisGroup E),
    Module.Finite O (representationInvariants p E O D P V)
  d_etale : ∀ V : IntegralRepresentation p (SeparableGaloisGroup E),
    Submodule.span O (Set.range (representationInvariantsFrobenius p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) V)) = ⊤
  v_finite : ∀ M : EtalePhiModule O D.frobeniusLift,
    Module.Finite ℤ_[p] (phiModuleInvariants p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M)
  v_continuous : ∀ (M : EtalePhiModule O D.frobeniusLift)
    (x : phiModuleInvariants p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M) (n : ℕ),
    IsOpen {g : SeparableGaloisGroup E |
      phiModuleInvariantsRepresentation p E O D P
        (constructedCohenFrobeniusPresentation p E O D P) M g x - x ∈
      ((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ : Submodule ℤ_[p]
        (phiModuleInvariants p E O D P
          (constructedCohenFrobeniusPresentation p E O D P) M))}

variable (h : FontaineFormation p E O D P)

/-- The prescribed D functor, after proving the formation conclusions. -/
def fontaineDFunctor :
    IntegralRepresentation p (SeparableGaloisGroup E) ⥤ EtalePhiModule O D.frobeniusLift where
  obj V := {
    carrier := ModuleCat.of O (representationInvariants p E O D P V)
    finite := h.d_finite V
    frobenius := representationInvariantsFrobenius p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) V
    etale := h.d_etale V }
  map f := ⟨representationInvariantsMap p E O D P f,
    representationInvariantsMap_frobenius p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) f⟩
  map_id V := Subtype.ext (congrArg ModuleCat.Hom.hom
    ((representationInvariantsFunctor p E O D P).map_id V))
  map_comp f g := Subtype.ext (congrArg ModuleCat.Hom.hom
    ((representationInvariantsFunctor p E O D P).map_comp f g))

/-- The prescribed V functor, after proving its formation conclusions. -/
def fontaineVFunctor :
    EtalePhiModule O D.frobeniusLift ⥤ IntegralRepresentation p (SeparableGaloisGroup E) where
  obj M := {
    carrier := ModuleCat.of ℤ_[p] (phiModuleInvariants p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M)
    finite := h.v_finite M
    action := phiModuleInvariantsRepresentation p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M
    continuous := h.v_continuous M }
  map f := ⟨phiModuleInvariantsMap p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) f,
    phiModuleInvariantsMap_galois p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) f⟩
  map_id M := Subtype.ext (congrArg ModuleCat.Hom.hom
    ((phiModuleInvariantsFunctor p E O D P
      (constructedCohenFrobeniusPresentation p E O D P)).map_id M))
  map_comp f g := Subtype.ext (congrArg ModuleCat.Hom.hom
    ((phiModuleInvariantsFunctor p E O D P
      (constructedCohenFrobeniusPresentation p E O D P)).map_comp f g))

/-- A component of the final target, not the full source theorem. Formation
and equivalence are required as conclusions on the actual prescribed functors. -/
def FontaineEquivalenceConclusion : Prop :=
  ∃ h : FontaineFormation p E O D P,
    ∃ e : IntegralRepresentation p (SeparableGaloisGroup E) ≌ EtalePhiModule O D.frobeniusLift,
      e.functor = fontaineDFunctor p E O D P h ∧
      e.inverse = fontaineVFunctor p E O D P h

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section

/-- A literal finite module with free rank r and p-power cyclic summands.
Allowing zero exponents adds only zero summands. -/
abbrev ElementaryModule (R : Type*) [CommRing R] (p r s : ℕ) (e : Fin s → ℕ) :=
  (Fin r → R) × ((i : Fin s) → R ⧸ Ideal.span {(p : R) ^ e i})

/-- A concrete decomposition, recording rank and every elementary divisor. -/
def HasElementaryDecomposition (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M]
    (p r s : ℕ) (e : Fin s → ℕ) : Prop :=
  Nonempty (M ≃ₗ[R] ElementaryModule R p r s e)

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The D invariant-factor clause compares all actual module decompositions,
not arbitrary rank or length functions supplied to the problem. -/
def FontaineDInvariantFactorsConclusion : Prop :=
  ∀ (V : IntegralRepresentation p (SeparableGaloisGroup E)) (r s : ℕ) (e : Fin s → ℕ),
    HasElementaryDecomposition ℤ_[p] V.carrier p r s e ↔
      HasElementaryDecomposition O (representationInvariants p E O D P V) p r s e

/-- The corresponding literal statement for V. -/
def FontaineVInvariantFactorsConclusion
    (F : CohenFrobeniusPresentation p E O D P) : Prop :=
  ∀ (M : EtalePhiModule O D.frobeniusLift) (r s : ℕ) (e : Fin s → ℕ),
    HasElementaryDecomposition O M.carrier p r s e ↔
      HasElementaryDecomposition ℤ_[p] (phiModuleInvariants p E O D P F M) p r s e

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u

variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The canonical coefficient map for the tensor unit of D. -/
def fontaineDUnitMorphism (h : FontaineFormation p E O D P) :
    etalePhiUnit O D.frobeniusLift ⟶
      (fontaineDFunctor p E O D P h).obj
        (integralRepresentationUnit p (SeparableGaloisGroup E)) :=
  ⟨representationInvariantsUnitComparison p E O D P, fun a =>
    (representationInvariantsUnitComparison_frobenius p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) a).symm⟩

/-- The canonical p-adic coefficient map for the tensor unit of V. -/
def fontaineVUnitMorphism (h : FontaineFormation p E O D P) :
    integralRepresentationUnit p (SeparableGaloisGroup E) ⟶
      (fontaineVFunctor p E O D P h).obj (etalePhiUnit O D.frobeniusLift) :=
  ⟨phiModuleInvariantsUnitComparison p E O D P
    (constructedCohenFrobeniusPresentation p E O D P), fun σ a =>
    (phiModuleInvariantsUnitComparison_galois p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) σ a).symm⟩

/-- The canonical D tensor comparison as a morphism of étale Frobenius modules. -/
def fontaineDTensorMorphism (h : FontaineFormation p E O D P)
    (V W : IntegralRepresentation p (SeparableGaloisGroup E)) :
    etalePhiTensor O D.frobeniusLift
      ((fontaineDFunctor p E O D P h).obj V)
      ((fontaineDFunctor p E O D P h).obj W) ⟶
    (fontaineDFunctor p E O D P h).obj
      (integralRepresentationTensor p (SeparableGaloisGroup E) V W) :=
  ⟨representationInvariantsTensorComparison p E O D P V W, fun x =>
    (representationInvariantsTensorComparison_frobenius p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) V W x).symm⟩

/-- The canonical V tensor comparison as a morphism of continuous representations. -/
def fontaineVTensorMorphism (h : FontaineFormation p E O D P)
    (M N : EtalePhiModule O D.frobeniusLift) :
    integralRepresentationTensor p (SeparableGaloisGroup E)
      ((fontaineVFunctor p E O D P h).obj M)
      ((fontaineVFunctor p E O D P h).obj N) ⟶
    (fontaineVFunctor p E O D P h).obj
      (etalePhiTensor O D.frobeniusLift M N) :=
  ⟨phiModuleInvariantsTensorComparison p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M N, fun σ x =>
    (phiModuleInvariantsTensorComparison_galois p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) M N σ x).symm⟩

/-- The D tensor comparison is natural in both representations. -/
theorem fontaineDTensorMorphism_natural (h : FontaineFormation p E O D P)
    {V V' W W' : IntegralRepresentation p (SeparableGaloisGroup E)}
    (f : V ⟶ V') (g : W ⟶ W') :
    etalePhiTensorMap p E O D
      ((fontaineDFunctor p E O D P h).map f)
      ((fontaineDFunctor p E O D P h).map g) ≫
      fontaineDTensorMorphism p E O D P h V' W' =
    fontaineDTensorMorphism p E O D P h V W ≫
      (fontaineDFunctor p E O D P h).map
        (integralRepresentationTensorMap p E f g) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (representationInvariantsTensorComparison_natural p E O D P f g x).symm

/-- The V tensor comparison is natural in both Frobenius modules. -/
theorem fontaineVTensorMorphism_natural (h : FontaineFormation p E O D P)
    {M M' N N' : EtalePhiModule O D.frobeniusLift}
    (f : M ⟶ M') (g : N ⟶ N') :
    integralRepresentationTensorMap p E
      ((fontaineVFunctor p E O D P h).map f)
      ((fontaineVFunctor p E O D P h).map g) ≫
      fontaineVTensorMorphism p E O D P h M' N' =
    fontaineVTensorMorphism p E O D P h M N ≫
      (fontaineVFunctor p E O D P h).map (etalePhiTensorMap p E O D f g) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (phiModuleInvariantsTensorComparison_natural p E O D P
    (constructedCohenFrobeniusPresentation p E O D P) f g x).symm

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The canonical tensor comparison maps are isomorphisms on the actual
invariant modules. Their definitions use multiplication in the period ring. -/
def FontaineTensorConclusion (h : FontaineFormation p E O D P) : Prop :=
  IsIso (fontaineDUnitMorphism p E O D P h) ∧
  IsIso (fontaineVUnitMorphism p E O D P h) ∧
  (∀ V W : IntegralRepresentation p (SeparableGaloisGroup E),
    IsIso (fontaineDTensorMorphism p E O D P h V W)) ∧
  (∀ M N : EtalePhiModule O D.frobeniusLift,
    IsIso (fontaineVTensorMorphism p E O D P h M N))

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)
variable (h : FontaineFormation p E O D P)

/-- Preservation of freeness, required as part of the source conclusion. -/
structure FontaineFreePreservation : Prop where
  d_free : ∀ (V : IntegralRepresentation p (SeparableGaloisGroup E)),
    Module.Free ℤ_[p] V.carrier →
      Module.Free O ((fontaineDFunctor p E O D P h).obj V).carrier
  v_free : ∀ (M : EtalePhiModule O D.frobeniusLift),
    Module.Free O M.carrier →
      Module.Free ℤ_[p] ((fontaineVFunctor p E O D P h).obj M).carrier

variable (hf : FontaineFreePreservation p E O D P h)

def fontaineDFreeFunctor :
    (freeRepresentationProperty p (SeparableGaloisGroup E)).FullSubcategory ⥤
      (freePhiProperty O D.frobeniusLift).FullSubcategory :=
  (freePhiProperty O D.frobeniusLift).lift
    ((freeRepresentationProperty p (SeparableGaloisGroup E)).ι ⋙
      fontaineDFunctor p E O D P h)
    (fun V => hf.d_free V.obj V.property)

def fontaineVFreeFunctor :
    (freePhiProperty O D.frobeniusLift).FullSubcategory ⥤
      (freeRepresentationProperty p (SeparableGaloisGroup E)).FullSubcategory :=
  (freeRepresentationProperty p (SeparableGaloisGroup E)).lift
    ((freePhiProperty O D.frobeniusLift).ι ⋙ fontaineVFunctor p E O D P h)
    (fun M => hf.v_free M.obj M.property)

/-- Both functors naturally commute with the actual free-dual operations. -/
def FontaineFreeDualityConclusion : Prop :=
  ∃ hf : FontaineFreePreservation p E O D P h,
    Nonempty
      ((integralRepresentationFreeDualFunctor p (SeparableGaloisGroup E) ⋙
          fontaineDFunctor p E O D P h) ≅
        ((fontaineDFreeFunctor p E O D P h hf).op ⋙
          etalePhiFreeDualFunctor O D.frobeniusLift)) ∧
    Nonempty
      ((etalePhiFreeDualFunctor O D.frobeniusLift ⋙
          fontaineVFunctor p E O D P h) ≅
        ((fontaineVFreeFunctor p E O D P h hf).op ⋙
          integralRepresentationFreeDualFunctor p (SeparableGaloisGroup E)))

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)
variable (h : FontaineFormation p E O D P)

/-- Preservation of torsion, required as part of the source conclusion. -/
structure FontaineTorsionPreservation : Prop where
  d_torsion : ∀ (V : IntegralRepresentation p (SeparableGaloisGroup E)),
    Module.IsTorsion ℤ_[p] V.carrier →
      Module.IsTorsion O ((fontaineDFunctor p E O D P h).obj V).carrier
  v_torsion : ∀ (M : EtalePhiModule O D.frobeniusLift),
    Module.IsTorsion O M.carrier →
      Module.IsTorsion ℤ_[p] ((fontaineVFunctor p E O D P h).obj M).carrier

variable (hf : FontaineTorsionPreservation p E O D P h)

def fontaineDTorsionFunctor :
    (torsionRepresentationProperty p (SeparableGaloisGroup E)).FullSubcategory ⥤
      (torsionPhiProperty p E O D).FullSubcategory :=
  (torsionPhiProperty p E O D).lift
    ((torsionRepresentationProperty p (SeparableGaloisGroup E)).ι ⋙
      fontaineDFunctor p E O D P h)
    (fun V => hf.d_torsion V.obj V.property)

def fontaineVTorsionFunctor :
    (torsionPhiProperty p E O D).FullSubcategory ⥤
      (torsionRepresentationProperty p (SeparableGaloisGroup E)).FullSubcategory :=
  (torsionRepresentationProperty p (SeparableGaloisGroup E)).lift
    ((torsionPhiProperty p E O D).ι ⋙ fontaineVFunctor p E O D P h)
    (fun M => hf.v_torsion M.obj M.property)

/-- Both functors naturally commute with the actual torsion-dual operations. -/
def FontaineTorsionDualityConclusion : Prop :=
  ∃ hf : FontaineTorsionPreservation p E O D P h,
    Nonempty
      ((integralRepresentationTorsionDualFunctor p (SeparableGaloisGroup E) ⋙
          fontaineDFunctor p E O D P h) ≅
        ((fontaineDTorsionFunctor p E O D P h hf).op ⋙
          etalePhiTorsionDualFunctor p E O D)) ∧
    Nonempty
      ((etalePhiTorsionDualFunctor p E O D ⋙
          fontaineVFunctor p E O D P h) ≅
        ((fontaineVTorsionFunctor p E O D P h hf).op ⋙
          integralRepresentationTorsionDualFunctor p (SeparableGaloisGroup E)))

end
end LeanNTBench.PAdicHodge

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
universe u
variable (p : ℕ) [Fact p.Prime]
variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- Formation, equivalence, invariant factors, tensor products and both
natural dualities are conclusions about the specified actual functors.
None is included in the hypotheses or in the Cohen-ring input data. -/
def FontaineConclusion : Prop :=
  Nonempty (Abelian (IntegralRepresentation p (SeparableGaloisGroup E))) ∧
  Nonempty (Abelian (EtalePhiModule O D.frobeniusLift)) ∧
  ∃ h : FontaineFormation p E O D P,
    (∃ e : IntegralRepresentation p (SeparableGaloisGroup E) ≌
        EtalePhiModule O D.frobeniusLift,
      e.functor = fontaineDFunctor p E O D P h ∧
      e.inverse = fontaineVFunctor p E O D P h) ∧
    FontaineDInvariantFactorsConclusion p E O D P ∧
    FontaineVInvariantFactorsConclusion p E O D P
      (constructedCohenFrobeniusPresentation p E O D P) ∧
    FontaineTensorConclusion p E O D P h ∧
    FontaineFreeDualityConclusion p E O D P h ∧
    FontaineTorsionDualityConclusion p E O D P h

end
end LeanNTBench.PAdicHodge

namespace BrinonConrad_Thm_3_2_5.PAdicHodge.Section03
open LeanNTBench.PAdicHodge
universe u

/-- Fontaine's equivalence for an actual Cohen ring with Frobenius lift,
including the prescribed functors, invariant factors, tensor comparisons
and natural dualities on finite free and torsion objects. -/
theorem thm_3_2_5
    (p : ℕ) [Fact p.Prime]
    (E : Type u) [Field E] [CharP E p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (D : CohenData p E O) :
    FontaineConclusion p E O D (constructedCohenResiduePresentation p E O D) := by
  sorry

end BrinonConrad_Thm_3_2_5.PAdicHodge.Section03
