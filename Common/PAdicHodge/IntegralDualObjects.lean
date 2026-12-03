import Common.PAdicHodge.EtalePhiModule

/-! Literal coefficient modules and contragredient actions for the free and
torsion dualities in Brinon--Conrad 3.2.5. No duality comparison is assumed. -/
namespace LeanNTBench.PAdicHodge
noncomputable section

/-- The actual fraction field modulo the embedded base ring. -/
abbrev FractionModule (R : Type*) [CommRing R] [IsDomain R] :=
  FractionRing R ⧸ LinearMap.range (Algebra.linearMap R (FractionRing R))

/-- The torsion dual is Hom into Frac(R)/R. -/
abbrev IntegralTorsionDual (R : Type*) [CommRing R] [IsDomain R]
    (M : Type*) [AddCommGroup M] [Module R M] := M →ₗ[R] FractionModule R

/-- The usual dual is Hom into R. Its use in the source is on finite free objects. -/
abbrev IntegralFreeDual (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] := M →ₗ[R] R

/-- Precomposition with the inverse action is the actual contragredient
representation on a Hom module with trivial coefficient action. -/
def contragredientAction
    {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : G →* (M ≃ₗ[R] M)) (C : Type*) [AddCommGroup C] [Module R C] :
    G →* ((M →ₗ[R] C) ≃ₗ[R] (M →ₗ[R] C)) where
  toFun g := LinearEquiv.arrowCongr (ρ g) (LinearEquiv.refl R C)
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro x
    simp
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro x
    simp
    rfl

@[simp] theorem contragredientAction_apply
    {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : G →* (M ≃ₗ[R] M)) (C : Type*) [AddCommGroup C] [Module R C]
    (g : G) (f : M →ₗ[R] C) (x : M) :
    contragredientAction ρ C g f x = f (ρ g⁻¹ x) := by
  simp [contragredientAction]

end
end LeanNTBench.PAdicHodge
