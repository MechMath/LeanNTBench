import Common.PAdicHodge.CohenResiduePresentation
import Common.PAdicHodge.EtalePhiModule
import Common.PAdicHodge.TensorOperators

/-! Actual tensor invariants used in the integral Fontaine functors.
Finiteness, étaleness and comparison isomorphisms are not assumed here. -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge
noncomputable section
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (D : CohenData p E O) (P : CohenResiduePresentation p E O D)

/-- The two coefficient actions on the commutative period ring commute. -/
instance periodCohenPadicScalarComm :
    SMulCommClass O ℤ_[p] (cohenPeriodRing p O) where
  smul_comm a b x := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

instance periodPadicCohenScalarComm :
    SMulCommClass ℤ_[p] O (cohenPeriodRing p O) where
  smul_comm a b x := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

/-- The actual Galois map, viewed as a Z_p-linear map on the period ring. -/
def residueGaloisPadicLinear (σ : SeparableGaloisGroup E) :
    cohenPeriodRing p O →ₗ[ℤ_[p]] cohenPeriodRing p O :=
  ({ toRingHom := residueGaloisMap p E O D P σ
     commutes' := periodGaloisMap_padicScalar p O (P.galois σ) } :
    cohenPeriodRing p O →ₐ[ℤ_[p]] cohenPeriodRing p O).toLinearMap

/-- Diagonal action on the tensor product defining D(V). -/
def representationTensorAction (V : IntegralRepresentation p (SeparableGaloisGroup E))
    (σ : SeparableGaloisGroup E) :
    cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier →ₗ[ℤ_[p]]
      cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier :=
  TensorProduct.map (residueGaloisPadicLinear p E O D P σ) (V.action σ).toLinearMap

/-- The diagonal action fixes Cohen scalars; hence its invariants are O-modules. -/
theorem representationTensorAction_smul
    (V : IntegralRepresentation p (SeparableGaloisGroup E))
    (σ : SeparableGaloisGroup E) (a : O)
    (x : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier) :
    representationTensorAction p E O D P V σ (a • x) =
      a • representationTensorAction p E O D P V σ x := by
  apply tensorMap_commutesScalar
  intro c b
  change residueGaloisMap p E O D P σ (c • b) =
    c • residueGaloisMap p E O D P σ b
  simp only [Algebra.smul_def, map_mul, residueGaloisMap,
    periodGaloisMap_cohenScalar]

/-- The literal tensor-invariant module D(V) from the source. -/
def representationInvariants (V : IntegralRepresentation p (SeparableGaloisGroup E)) :
    Submodule O (cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier) where
  carrier := {x | ∀ σ, representationTensorAction p E O D P V σ x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' hx hy σ := by rw [map_add, hx σ, hy σ]
  smul_mem' a x hx σ := by rw [representationTensorAction_smul, hx σ]

/-- The completed Frobenius is semilinear for the chosen Cohen Frobenius. -/
def completedFrobeniusCohenLinear (F : CohenFrobeniusPresentation p E O D P) :
    cohenPeriodRing p O →ₛₗ[D.frobeniusLift] cohenPeriodRing p O where
  toFun := completedFrobenius p E O D P F
  map_add' := map_add _
  map_smul' a b := by
    simp only [Algebra.smul_def, map_mul, completedFrobenius_cohenScalar]

/-- The same completed Frobenius is linear for the canonical p-adic scalars. -/
def completedFrobeniusPadicLinear (F : CohenFrobeniusPresentation p E O D P) :
    cohenPeriodRing p O →ₗ[ℤ_[p]] cohenPeriodRing p O :=
  ({ toRingHom := completedFrobenius p E O D P F
     commutes' := completedFrobenius_padicScalar D P F } :
    cohenPeriodRing p O →ₐ[ℤ_[p]] cohenPeriodRing p O).toLinearMap

/-- The literal diagonal Frobenius on the tensor product defining V(M). -/
def phiModuleTensorFrobenius (F : CohenFrobeniusPresentation p E O D P)
    (M : EtalePhiModule O D.frobeniusLift) :
    cohenPeriodRing p O ⊗[O] M.carrier →ₛₗ[D.frobeniusLift]
      cohenPeriodRing p O ⊗[O] M.carrier :=
  TensorProduct.map (completedFrobeniusCohenLinear p E O D P F) M.frobenius

/-- The diagonal Frobenius fixes p-adic scalars. -/
theorem phiModuleTensorFrobenius_smul
    (F : CohenFrobeniusPresentation p E O D P)
    (M : EtalePhiModule O D.frobeniusLift) (a : ℤ_[p])
    (x : cohenPeriodRing p O ⊗[O] M.carrier) :
    phiModuleTensorFrobenius p E O D P F M (a • x) =
      a • phiModuleTensorFrobenius p E O D P F M x := by
  apply tensorMap_commutesScalar
  intro c b
  change completedFrobenius p E O D P F (c • b) =
    c • completedFrobenius p E O D P F b
  simp only [Algebra.smul_def, map_mul, completedFrobenius_padicScalar]

/-- The literal Frobenius-fixed module V(M) from the source. -/
def phiModuleInvariants (F : CohenFrobeniusPresentation p E O D P)
    (M : EtalePhiModule O D.frobeniusLift) :
    Submodule ℤ_[p] (cohenPeriodRing p O ⊗[O] M.carrier) where
  carrier := {x | phiModuleTensorFrobenius p E O D P F M x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change phiModuleTensorFrobenius p E O D P F M (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' a x hx := by
    change phiModuleTensorFrobenius p E O D P F M (a • x) = a • x
    rw [phiModuleTensorFrobenius_smul, hx]

/-- Frobenius acts on the period-ring factor of the tensor defining D(V). -/
def representationTensorFrobenius (F : CohenFrobeniusPresentation p E O D P)
    (V : IntegralRepresentation p (SeparableGaloisGroup E)) :
    cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier →ₗ[ℤ_[p]]
      cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier :=
  TensorProduct.map (completedFrobeniusPadicLinear p E O D P F) LinearMap.id

/-- The two concrete tensor operators commute. -/
theorem representationTensorFrobenius_galois
    (F : CohenFrobeniusPresentation p E O D P)
    (V : IntegralRepresentation p (SeparableGaloisGroup E))
    (σ : SeparableGaloisGroup E) :
    (representationTensorFrobenius p E O D P F V).comp
      (representationTensorAction p E O D P V σ) =
    (representationTensorAction p E O D P V σ).comp
      (representationTensorFrobenius p E O D P F V) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro v
  change (completedFrobenius p E O D P F (residueGaloisMap p E O D P σ b)) ⊗ₜ[ℤ_[p]]
      (V.action σ v) =
    (residueGaloisMap p E O D P σ (completedFrobenius p E O D P F b)) ⊗ₜ[ℤ_[p]]
      (V.action σ v)
  exact congrArg (fun z => z ⊗ₜ[ℤ_[p]] (V.action σ v))
    (RingHom.congr_fun (completedFrobenius_galois D P F σ) b)

/-- The induced tensor Frobenius is semilinear over the original Cohen ring. -/
theorem representationTensorFrobenius_smul
    (F : CohenFrobeniusPresentation p E O D P)
    (V : IntegralRepresentation p (SeparableGaloisGroup E)) (a : O)
    (x : cohenPeriodRing p O ⊗[ℤ_[p]] V.carrier) :
    representationTensorFrobenius p E O D P F V (a • x) =
      D.frobeniusLift a • representationTensorFrobenius p E O D P F V x := by
  apply tensorMap_semilinearScalar
  intro c b
  change completedFrobenius p E O D P F (c • b) =
    D.frobeniusLift c • completedFrobenius p E O D P F b
  simp only [Algebra.smul_def, map_mul, completedFrobenius_cohenScalar]

/-- The actual Frobenius induced on D(V), without assuming its étaleness. -/
def representationInvariantsFrobenius (F : CohenFrobeniusPresentation p E O D P)
    (V : IntegralRepresentation p (SeparableGaloisGroup E)) :
    representationInvariants p E O D P V →ₛₗ[D.frobeniusLift]
      representationInvariants p E O D P V where
  toFun x := ⟨representationTensorFrobenius p E O D P F V x, by
    intro σ
    have h := LinearMap.congr_fun (representationTensorFrobenius_galois p E O D P F V σ) x
    change representationTensorFrobenius p E O D P F V
      (representationTensorAction p E O D P V σ x) = _ at h
    rw [x.property σ] at h
    exact h.symm⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (representationTensorFrobenius_smul p E O D P F V a x)

end
end LeanNTBench.PAdicHodge
