import Mathlib

/-! Actual categories needed to state the integral Fontaine equivalence.
Morphisms are linear maps commuting with the specified operators; no
comparison isomorphisms or equivalence properties are fields of these objects. -/

namespace LeanNTBench.PAdicHodge

noncomputable section

universe u

open CategoryTheory

variable (O : Type u) [CommRing O] (φ : O →+* O)

/-- A finite étale φ-module. Over a Cohen ring with its Frobenius lift,
spanning of the semilinear image is the equivalent étaleness criterion in
Brinon–Conrad §3.2.2. -/
structure EtalePhiModule where
  carrier : ModuleCat.{u} O
  finite : Module.Finite O carrier
  frobenius : carrier →ₛₗ[φ] carrier
  etale : Submodule.span O (Set.range frobenius) = ⊤

instance (M : EtalePhiModule O φ) : Module.Finite O M.carrier := M.finite

instance : Category (EtalePhiModule O φ) where
  Hom M N := {f : M.carrier →ₗ[O] N.carrier //
    ∀ x, f (M.frobenius x) = N.frobenius (f x)}
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, fun x => by
    simp only [LinearMap.comp_apply, f.2, g.2]⟩
  id_comp _ := by apply Subtype.ext; rfl
  comp_id _ := by apply Subtype.ext; rfl
  assoc _ _ _ := by apply Subtype.ext; rfl

/-- Forgetting Frobenius preserves the actual module and the actual map. -/
def etalePhiForget : EtalePhiModule O φ ⥤ ModuleCat O where
  obj M := M.carrier
  map f := ModuleCat.ofHom f.1

variable (p : ℕ) [Fact p.Prime]
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A finite Z_p-module with continuous linear G-action. Continuity is
expressed using the genuine p-adic neighborhoods p^n M, without supplying an
unrelated topology on the module. -/
structure IntegralRepresentation where
  carrier : ModuleCat.{u} ℤ_[p]
  finite : Module.Finite ℤ_[p] carrier
  action : G →* (carrier ≃ₗ[ℤ_[p]] carrier)
  continuous : ∀ (x : carrier) (n : ℕ),
    IsOpen {g : G | action g x - x ∈
      ((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ : Submodule ℤ_[p] carrier)}

instance (V : IntegralRepresentation p G) : Module.Finite ℤ_[p] V.carrier := V.finite

instance : Category (IntegralRepresentation p G) where
  Hom V W := {f : V.carrier →ₗ[ℤ_[p]] W.carrier //
    ∀ (g : G) x, f (V.action g x) = W.action g (f x)}
  id V := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, fun σ x => by
    simp only [LinearMap.comp_apply, f.2, g.2]⟩
  id_comp _ := by apply Subtype.ext; rfl
  comp_id _ := by apply Subtype.ext; rfl
  assoc _ _ _ := by apply Subtype.ext; rfl

def integralRepresentationForget : IntegralRepresentation p G ⥤ ModuleCat ℤ_[p] where
  obj V := V.carrier
  map f := ModuleCat.ofHom f.1

end
end LeanNTBench.PAdicHodge
