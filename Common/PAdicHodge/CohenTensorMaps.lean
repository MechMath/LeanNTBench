import Common.PAdicHodge.CohenTensorInvariants

/-! Actual maps on the tensor invariants; no finiteness or descent claims. -/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge
noncomputable section
open CategoryTheory
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The actual base extension of a representation morphism. -/
def representationTensorMap
    {V W : IntegralRepresentation p (SeparableGaloisGroup E)} (f : V ⟶ W) :
    cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier →ₗ[O]
      cohenPeriodRing p O ⊗[ℤ_[p]] W.carrier :=
  tensorMapRight f.1

/-- Base extension of an equivariant map remains equivariant. -/
theorem representationTensorMap_galois
    {V W : IntegralRepresentation p (SeparableGaloisGroup E)} (f : V ⟶ W)
    (σ : SeparableGaloisGroup E)
    (x : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier) :
    representationTensorAction p E O D P W σ (representationTensorMap p E O f x) =
      representationTensorMap p E O f (representationTensorAction p E O D P V σ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
      change (residueGaloisMap p E O D P σ b) ⊗ₜ[ℤ_[p]] (W.action σ (f.1 v)) =
        (residueGaloisMap p E O D P σ b) ⊗ₜ[ℤ_[p]] (f.1 (V.action σ v))
      rw [f.2]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The induced O-linear map on D-invariants is the actual tensor map. -/
def representationInvariantsMap
    {V W : IntegralRepresentation p (SeparableGaloisGroup E)} (f : V ⟶ W) :
    representationInvariants p E O D P V →ₗ[O]
      representationInvariants p E O D P W where
  toFun x := ⟨representationTensorMap p E O f x, fun σ => by
    rw [representationTensorMap_galois, x.property σ]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)

/-- Galois action on the actual period ring is O-linear. -/
def residueGaloisCohenLinear (σ : SeparableGaloisGroup E) :
    cohenPeriodRing p O →ₗ[O] cohenPeriodRing p O :=
  ({ toRingHom := residueGaloisMap p E O D P σ
     commutes' := periodGaloisMap_cohenScalar p O (P.galois σ) } :
    cohenPeriodRing p O →ₐ[O] cohenPeriodRing p O).toLinearMap

/-- Galois acts on the first factor of the tensor product defining V(M). -/
def phiModuleTensorAction (M : EtalePhiModule O D.frobeniusLift)
    (σ : SeparableGaloisGroup E) :
    cohenPeriodRing p O ⊗[O] M.carrier →ₗ[O]
      cohenPeriodRing p O ⊗[O] M.carrier :=
  TensorProduct.map (residueGaloisCohenLinear p E O D P σ) LinearMap.id

/-- The actual action commutes with tensor Frobenius, so preserves V(M). -/
theorem phiModuleTensorAction_frobenius
    (F : CohenFrobeniusPresentation p E O D P)
    (M : EtalePhiModule O D.frobeniusLift) (σ : SeparableGaloisGroup E)
    (x : cohenPeriodRing p O ⊗[O] M.carrier) :
    phiModuleTensorFrobenius p E O D P F M (phiModuleTensorAction p E O D P M σ x) =
      phiModuleTensorAction p E O D P M σ (phiModuleTensorFrobenius p E O D P F M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b m =>
      change (completedFrobenius p E O D P F (residueGaloisMap p E O D P σ b)) ⊗ₜ[O]
          (M.frobenius m) =
        (residueGaloisMap p E O D P σ (completedFrobenius p E O D P F b)) ⊗ₜ[O]
          (M.frobenius m)
      exact congrArg (fun z => z ⊗ₜ[O] (M.frobenius m))
        (RingHom.congr_fun (completedFrobenius_galois D P F σ) b)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Galois tensor action respects the p-adic scalars. -/
theorem phiModuleTensorAction_smul
    (M : EtalePhiModule O D.frobeniusLift) (σ : SeparableGaloisGroup E)
    (a : ℤ_[p]) (x : cohenPeriodRing p O ⊗[O] M.carrier) :
    phiModuleTensorAction p E O D P M σ (a • x) =
      a • phiModuleTensorAction p E O D P M σ x := by
  apply tensorMap_commutesScalar
  intro c b
  change residueGaloisMap p E O D P σ (c • b) =
    c • residueGaloisMap p E O D P σ b
  simp only [Algebra.smul_def, map_mul, residueGaloisMap, periodGaloisMap_padicScalar]

/-- The actual p-adic linear Galois operator on V(M). -/
def phiModuleInvariantsAction (F : CohenFrobeniusPresentation p E O D P)
    (M : EtalePhiModule O D.frobeniusLift) (σ : SeparableGaloisGroup E) :
    phiModuleInvariants p E O D P F M →ₗ[ℤ_[p]]
      phiModuleInvariants p E O D P F M where
  toFun x := ⟨phiModuleTensorAction p E O D P M σ x, by
    change phiModuleTensorFrobenius p E O D P F M
      (phiModuleTensorAction p E O D P M σ x) = _
    rw [phiModuleTensorAction_frobenius, x.property]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (phiModuleTensorAction_smul p E O D P M σ a x)

/-- A phi-module morphism acts on the second tensor factor. -/
def phiModuleTensorMap
    {M N : EtalePhiModule O D.frobeniusLift} (f : M ⟶ N) :
    cohenPeriodRing p O ⊗[O] M.carrier →ₗ[ℤ_[p]]
      cohenPeriodRing p O ⊗[O] N.carrier :=
  tensorMapRight f.1

/-- Base extension of a Frobenius-compatible map remains compatible. -/
theorem phiModuleTensorMap_frobenius
    (F : CohenFrobeniusPresentation p E O D P)
    {M N : EtalePhiModule O D.frobeniusLift} (f : M ⟶ N)
    (x : cohenPeriodRing p O ⊗[O] M.carrier) :
    phiModuleTensorFrobenius p E O D P F N (phiModuleTensorMap p E O D f x) =
      phiModuleTensorMap p E O D f (phiModuleTensorFrobenius p E O D P F M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b m =>
      change (completedFrobenius p E O D P F b) ⊗ₜ[O] (N.frobenius (f.1 m)) =
        (completedFrobenius p E O D P F b) ⊗ₜ[O] (f.1 (M.frobenius m))
      rw [f.2]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The actual map induced on V-invariants. -/
def phiModuleInvariantsMap
    (F : CohenFrobeniusPresentation p E O D P)
    {M N : EtalePhiModule O D.frobeniusLift} (f : M ⟶ N) :
    phiModuleInvariants p E O D P F M →ₗ[ℤ_[p]]
      phiModuleInvariants p E O D P F N where
  toFun x := ⟨phiModuleTensorMap p E O D f x, by
    change phiModuleTensorFrobenius p E O D P F N
      (phiModuleTensorMap p E O D f x) = _
    rw [phiModuleTensorMap_frobenius, x.property]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)

/-- D on the underlying modules and maps. Finiteness and étaleness are separate
conclusions in Fontaine's theorem, so this functor lands in all O-modules. -/
def representationInvariantsFunctor :
    IntegralRepresentation p (SeparableGaloisGroup E) ⥤ ModuleCat O where
  obj V := ModuleCat.of O (representationInvariants p E O D P V)
  map f := ModuleCat.ofHom (representationInvariantsMap p E O D P f)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[ℤ_[p]] _)
      (LinearMap.id : V.carrier →ₗ[ℤ_[p]] V.carrier) x.val = x.val
    rw [TensorProduct.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[ℤ_[p]] _)
      (g.1.comp f.1) x.val =
      TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[ℤ_[p]] _) g.1
        (TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[ℤ_[p]] _) f.1 x.val)
    rw [TensorProduct.map_map, LinearMap.id_comp]

/-- V on the underlying modules and maps, without assuming finiteness. -/
def phiModuleInvariantsFunctor (F : CohenFrobeniusPresentation p E O D P) :
    EtalePhiModule O D.frobeniusLift ⥤ ModuleCat ℤ_[p] where
  obj M := ModuleCat.of ℤ_[p] (phiModuleInvariants p E O D P F M)
  map f := ModuleCat.ofHom (phiModuleInvariantsMap p E O D P F f)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[O] _)
      (LinearMap.id : M.carrier →ₗ[O] M.carrier) x.val = x.val
    rw [TensorProduct.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[O] _)
      (g.1.comp f.1) x.val =
      TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[O] _) g.1
        (TensorProduct.map (LinearMap.id : cohenPeriodRing p O →ₗ[O] _) f.1 x.val)
    rw [TensorProduct.map_map, LinearMap.id_comp]

end
end LeanNTBench.PAdicHodge
