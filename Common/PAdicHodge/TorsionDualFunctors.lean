import Common.PAdicHodge.IntegralTorsionDualFinite
import Common.PAdicHodge.FreeDualFunctors
import Common.PAdicHodge.EtalePhiTorsionDual

/-! The actual contravariant torsion dual on continuous integral
representations. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory Opposite
universe u

variable (p : ℕ) [Fact p.Prime]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The full subcategory of finite continuous integral representations whose
underlying `ℤₚ`-module is torsion. -/
def torsionRepresentationProperty :
    ObjectProperty (IntegralRepresentation p G) :=
  fun V => Module.IsTorsion ℤ_[p] V.carrier

/-- The literal torsion Hom dual is itself torsion. -/
theorem integralRepresentationTorsionDual_torsion
    (V : IntegralRepresentation p G)
    (hV : Module.IsTorsion ℤ_[p] V.carrier) :
    Module.IsTorsion ℤ_[p]
      (integralRepresentationTorsionDual p G V hV).carrier := by
  obtain ⟨a, ha, hkill⟩ :=
    finiteTorsion_exists_annihilator ℤ_[p] V.carrier hV
  intro f
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
  apply LinearMap.ext
  intro x
  let f' : V.carrier →ₗ[ℤ_[p]] FractionModule ℤ_[p] := f
  change a • f' x = 0
  rw [← f'.map_smul, hkill x, map_zero]

/-- The torsion dual sends maps to pullbacks and uses the actual inverse
Galois action. -/
def integralRepresentationTorsionDualFunctor :
    (torsionRepresentationProperty p G).FullSubcategoryᵒᵖ ⥤
      IntegralRepresentation p G where
  obj V := integralRepresentationTorsionDual p G V.unop.obj V.unop.property
  map := fun {X Y} f => integralRepresentationTorsionDualMap p G
    Y.unop.property X.unop.property f.unop.hom
  map_id _ := by apply Subtype.ext; rfl
  map_comp _ _ := by apply Subtype.ext; rfl

/-- The same dual lands in the torsion full subcategory. -/
def integralRepresentationTorsionDualEndofunctor :
    (torsionRepresentationProperty p G).FullSubcategoryᵒᵖ ⥤
      (torsionRepresentationProperty p G).FullSubcategory where
  obj V := ⟨integralRepresentationTorsionDual p G V.unop.obj V.unop.property,
    integralRepresentationTorsionDual_torsion p G V.unop.obj V.unop.property⟩
  map := fun {X Y} f => ⟨integralRepresentationTorsionDualMap p G
    Y.unop.property X.unop.property f.unop.hom⟩
  map_id _ := by rfl
  map_comp _ _ := by rfl

variable (E : Type u) [Field E] [CharP E p]
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O)

/-- The full subcategory of finite étale φ-modules with torsion underlying
module. -/
def torsionPhiProperty : ObjectProperty (EtalePhiModule O D.frobeniusLift) :=
  fun M => Module.IsTorsion O M.carrier

/-- The literal torsion φ-dual is torsion. -/
theorem etalePhiTorsionDual_torsion
    (M : EtalePhiModule O D.frobeniusLift)
    (hM : Module.IsTorsion O M.carrier) :
    Module.IsTorsion O (etalePhiTorsionDual p E O D M hM).carrier := by
  obtain ⟨a, ha, hkill⟩ := finiteTorsion_exists_annihilator O M.carrier hM
  intro f
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
  apply LinearMap.ext
  intro x
  let f' : M.carrier →ₗ[O] FractionModule O := f
  change a • f' x = 0
  rw [← f'.map_smul, hkill x, map_zero]

/-- Contravariant torsion duality on actual étale φ-modules. -/
def etalePhiTorsionDualFunctor :
    (torsionPhiProperty p E O D).FullSubcategoryᵒᵖ ⥤
      EtalePhiModule O D.frobeniusLift where
  obj M := etalePhiTorsionDual p E O D M.unop.obj M.unop.property
  map := fun {X Y} f => etalePhiTorsionDualMap p E O D
    Y.unop.property X.unop.property f.unop.hom
  map_id _ := by apply Subtype.ext; rfl
  map_comp _ _ := by apply Subtype.ext; rfl

/-- The torsion φ-dual also restricts to the torsion full subcategory. -/
def etalePhiTorsionDualEndofunctor :
    (torsionPhiProperty p E O D).FullSubcategoryᵒᵖ ⥤
      (torsionPhiProperty p E O D).FullSubcategory where
  obj M := ⟨etalePhiTorsionDual p E O D M.unop.obj M.unop.property,
    etalePhiTorsionDual_torsion p E O D M.unop.obj M.unop.property⟩
  map := fun {X Y} f => ⟨etalePhiTorsionDualMap p E O D
    Y.unop.property X.unop.property f.unop.hom⟩
  map_id _ := by rfl
  map_comp _ _ := by rfl

end
end LeanNTBench.PAdicHodge
