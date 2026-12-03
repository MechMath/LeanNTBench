import Common.PAdicHodge.EtalePhiFreeDual
import Common.PAdicHodge.IntegralFreeDual

/-! Literal free-dual functors on the full subcategories of free objects.
These allow natural duality compatibility to be stated without arbitrary
abstract duality operations. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory Opposite
universe u
set_option maxHeartbeats 1000000

def freePhiProperty (R : Type u) [CommRing R] (φ : R →+* R) :
    ObjectProperty (EtalePhiModule R φ) := fun M => Module.Free R M.carrier

def freeRepresentationProperty (p : ℕ) [Fact p.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] :
    ObjectProperty (IntegralRepresentation p G) := fun V => Module.Free ℤ_[p] V.carrier

instance freePhiObject_moduleFree (R : Type u) [CommRing R] (φ : R →+* R)
    (M : (freePhiProperty R φ).FullSubcategory) : Module.Free R M.obj.carrier := M.property

instance freeRepresentationObject_moduleFree (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G]
    (V : (freeRepresentationProperty p G).FullSubcategory) :
    Module.Free ℤ_[p] V.obj.carrier := V.property

/-- The free φ-dual, with actual functional pullback on arrows. -/
def etalePhiFreeDualFunctor (R : Type u) [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) :
    (freePhiProperty R φ).FullSubcategoryᵒᵖ ⥤ EtalePhiModule R φ where
  obj M := etalePhiFreeDual M.unop.obj
  map f := etalePhiFreeDualMap f.unop.hom
  map_id _ := by apply Subtype.ext; rfl
  map_comp _ _ := by apply Subtype.ext; rfl

/-- The free representation dual with its actual inverse Galois action. -/
def integralRepresentationFreeDualFunctor (p : ℕ) [Fact p.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (freeRepresentationProperty p G).FullSubcategoryᵒᵖ ⥤ IntegralRepresentation p G where
  obj V := integralRepresentationFreeDual p G V.unop.obj
  map f := integralRepresentationFreeDualMap p G f.unop.hom
  map_id _ := by apply Subtype.ext; rfl
  map_comp _ _ := by apply Subtype.ext; rfl

end
end LeanNTBench.PAdicHodge
