import Common.PAdicHodge.TorsionCyclicPresentation

/-! Construction of the actual contragredient operator using cyclic
coordinates, before proving the étaleness of the torsion dual. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable (R : Type*) [CommRing R] [IsNoetherianRing R]
variable (a : R) (φ : R →+* R) (ha : φ a = a)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
variable (T : PowerCoordinates R a e →ₛₗ[φ] PowerCoordinates R a e)

/-- The ordinary linear map with the same cyclic-generator images. -/
def cyclicSemilinearMatrix : PowerCoordinates R a e →ₗ[R] PowerCoordinates R a e :=
  powerCoordinatesLift R a e (fun i => T (powerCoordinateGenerator R a e i)) (by
    intro i
    have h := T.map_smulₛₗ (a ^ e i) (powerCoordinateGenerator R a e i)
    rw [powerCoordinateGenerator_annihilated, map_zero, map_pow, ha] at h
    exact h.symm)

theorem cyclicSemilinearMatrix_factor :
    (cyclicSemilinearMatrix R a φ ha e T).comp
      (powerCoordinatesFrobenius R a e φ ha) = T := by
  apply powerCoordinates_ext R a e
  intro i
  simp only [LinearMap.comp_apply, powerCoordinatesFrobenius_generator,
    cyclicSemilinearMatrix, powerCoordinatesLift_generator]

variable (hT : Submodule.span R (Set.range T) = ⊤)

include hT in
theorem cyclicSemilinearMatrix_surjective :
    Function.Surjective (cyclicSemilinearMatrix R a φ ha e T) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hT]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact ⟨powerCoordinatesFrobenius R a e φ ha x,
    LinearMap.congr_fun (cyclicSemilinearMatrix_factor R a φ ha e T) x⟩

def cyclicSemilinearEquiv : PowerCoordinates R a e ≃ₗ[R] PowerCoordinates R a e :=
  LinearEquiv.ofBijective (cyclicSemilinearMatrix R a φ ha e T)
    (IsNoetherian.bijective_of_surjective_endomorphism _
      (cyclicSemilinearMatrix_surjective R a φ ha e T hT))

variable {C : Type*} [AddCommGroup C] [Module R C] (ψ : C →ₛₗ[φ] C)

/-- Apply the coefficient Frobenius to a functional's cyclic values. -/
def cyclicCoordinateDual :
    (PowerCoordinates R a e →ₗ[R] C) →ₛₗ[φ] (PowerCoordinates R a e →ₗ[R] C) where
  toFun f := powerCoordinatesLift R a e
    (fun i => ψ (f (powerCoordinateGenerator R a e i))) (by
      intro i
      have h := ψ.map_smulₛₗ (a ^ e i) (f (powerCoordinateGenerator R a e i))
      rw [← f.map_smul, powerCoordinateGenerator_annihilated, map_zero, map_zero,
        map_pow, ha] at h
      exact h.symm)
  map_add' f g := by
    apply powerCoordinates_ext R a e
    intro i
    simp only [powerCoordinatesLift_generator, LinearMap.add_apply, map_add]
  map_smul' r f := by
    apply powerCoordinates_ext R a e
    intro i
    simp only [powerCoordinatesLift_generator, LinearMap.smul_apply, map_smulₛₗ]

@[simp] theorem cyclicCoordinateDual_generator (f : PowerCoordinates R a e →ₗ[R] C)
    (i : ι) : cyclicCoordinateDual R a φ ha e ψ f (powerCoordinateGenerator R a e i) =
      ψ (f (powerCoordinateGenerator R a e i)) :=
  powerCoordinatesLift_generator R a e _ _ i

theorem cyclicCoordinateDual_pairing (f : PowerCoordinates R a e →ₗ[R] C)
    (x : PowerCoordinates R a e) :
    cyclicCoordinateDual R a φ ha e ψ f (powerCoordinatesFrobenius R a e φ ha x) =
      ψ (f x) := by
  have h : (cyclicCoordinateDual R a φ ha e ψ f).comp
      (powerCoordinatesFrobenius R a e φ ha) = ψ.comp f := by
    apply powerCoordinates_ext R a e
    intro i
    simp only [LinearMap.comp_apply, powerCoordinatesFrobenius_generator,
      cyclicCoordinateDual_generator]
  exact LinearMap.congr_fun h x

/-- The actual contragredient semilinear operator in these coordinates. -/
def cyclicSemilinearDual :
    (PowerCoordinates R a e →ₗ[R] C) →ₛₗ[φ] (PowerCoordinates R a e →ₗ[R] C) where
  toFun f := (cyclicCoordinateDual R a φ ha e ψ f).comp
    (cyclicSemilinearEquiv R a φ ha e T hT).symm.toLinearMap
  map_add' f g := by ext x; simp
  map_smul' r f := by ext x; simp

theorem cyclicSemilinearDual_pairing (f : PowerCoordinates R a e →ₗ[R] C)
    (x : PowerCoordinates R a e) :
    cyclicSemilinearDual R a φ ha e T hT ψ f (T x) = ψ (f x) := by
  have hx : T x = cyclicSemilinearEquiv R a φ ha e T hT
      (powerCoordinatesFrobenius R a e φ ha x) :=
    (LinearMap.congr_fun (cyclicSemilinearMatrix_factor R a φ ha e T) x).symm
  change cyclicCoordinateDual R a φ ha e ψ f
    ((cyclicSemilinearEquiv R a φ ha e T hT).symm (T x)) = _
  rw [hx, LinearEquiv.symm_apply_apply]
  exact cyclicCoordinateDual_pairing R a φ ha e ψ f x

variable (c : ι → C) (hc : ∀ i, a ^ e i • c i = 0)
  (hcφ : ∀ i, ψ (c i) = c i)
  (hcg : ∀ i x, a ^ e i • x = 0 → ∃ r : R, r • c i = x)

/-- A dual cyclic generator with one nonzero coordinate value. -/
def cyclicDualGenerator (i : ι) : PowerCoordinates R a e →ₗ[R] C :=
  powerCoordinatesLift R a e (fun j => if j = i then c i else 0) (by
    intro j
    by_cases hji : j = i
    · subst j; simpa using hc i
    · simp [hji])

@[simp] theorem cyclicDualGenerator_value (i j : ι) :
    cyclicDualGenerator R a e c hc i (powerCoordinateGenerator R a e j) =
      if j = i then c i else 0 :=
  powerCoordinatesLift_generator R a e _ _ j

include hcφ in
theorem cyclicCoordinateDual_generator_fixed (i : ι) :
    cyclicCoordinateDual R a φ ha e ψ (cyclicDualGenerator R a e c hc i) =
      cyclicDualGenerator R a e c hc i := by
  apply powerCoordinates_ext R a e
  intro j
  simp only [cyclicCoordinateDual_generator, cyclicDualGenerator_value]
  by_cases hji : j = i
  · simp [hji, hcφ]
  · simp [hji]

include c hc hcφ hcg in
theorem cyclicCoordinateDual_etale :
    Submodule.span R (Set.range (cyclicCoordinateDual R a φ ha e ψ)) = ⊤ := by
  apply top_unique
  intro f _
  have hvals (i : ι) : ∃ r : R, r • c i = f (powerCoordinateGenerator R a e i) := by
    apply hcg i
    rw [← f.map_smul, powerCoordinateGenerator_annihilated, map_zero]
  choose r hr using hvals
  have hf : f = ∑ i, r i • cyclicDualGenerator R a e c hc i := by
    apply powerCoordinates_ext R a e
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, cyclicDualGenerator_value]
    rw [Finset.sum_eq_single j]
    · simpa using (hr j).symm
    · intro i _ hij; simp [Ne.symm hij]
    · simp
  rw [hf]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨cyclicDualGenerator R a e c hc i,
    cyclicCoordinateDual_generator_fixed R a φ ha e ψ c hc hcφ i⟩

include c hc hcφ hcg in
theorem cyclicSemilinearDual_etale :
    Submodule.span R (Set.range (cyclicSemilinearDual R a φ ha e T hT ψ)) = ⊤ := by
  let A := cyclicSemilinearEquiv R a φ ha e T hT
  let d : (PowerCoordinates R a e →ₗ[R] C) ≃ₗ[R]
      (PowerCoordinates R a e →ₗ[R] C) := LinearEquiv.arrowCongr A (LinearEquiv.refl R C)
  have hmap : Submodule.map d.toLinearMap
      (Submodule.span R (Set.range (cyclicCoordinateDual R a φ ha e ψ))) =
      Submodule.span R (Set.range (cyclicSemilinearDual R a φ ha e T hT ψ)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [cyclicCoordinateDual_etale R a φ ha e ψ c hc hcφ hcg, Submodule.map_top] at hmap
  rw [LinearEquiv.range] at hmap
  exact hmap.symm

end
end LeanNTBench.PAdicHodge
