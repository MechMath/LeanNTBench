import solutions.ProofSupport.NT0123Semilinear

namespace NT0123ProofSupport

universe u
variable {R M N P : Type u} [CommRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  (φ : R →+* R)

theorem baseChangeMap_comp (f : N →ₗ[R] P) (g : M →ₗ[R] N) :
    baseChangeMap φ (f.comp g) = (baseChangeMap φ f).comp (baseChangeMap φ g) := by
  simp only [baseChangeMap, ModuleCat.ofHom_comp,
    CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]

theorem baseChangeMap_id :
    baseChangeMap φ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  simp only [baseChangeMap, ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

theorem baseChangeMap_add (f g : M →ₗ[R] N) :
    baseChangeMap φ (f + g) = baseChangeMap φ f + baseChangeMap φ g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    change (baseChangeMap φ (f + g)) 0 =
      (baseChangeMap φ f) 0 + (baseChangeMap φ g) 0
    simp only [map_zero, add_zero]
  | tmul r x =>
    change R at r
    change M at x
    change (baseChangeMap φ (f + g))
      (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x) =
      (baseChangeMap φ f)
        (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x) +
      (baseChangeMap φ g)
        (@TensorProduct.tmul R _ R M _ _ (Module.compHom R φ) _ r x)
    rw [baseChangeMap_tmul, baseChangeMap_tmul, baseChangeMap_tmul,
      LinearMap.add_apply]
    letI : Module R R := Module.compHom R φ
    exact TensorProduct.tmul_add r (f x) (g x)
  | add x y hx hy =>
    change (baseChangeMap φ (f + g)) (x + y) =
      (baseChangeMap φ f) (x + y) + (baseChangeMap φ g) (x + y)
    have hmap₁ := (baseChangeMap φ (f + g)).map_add x y
    have hmap₂ := (baseChangeMap φ f).map_add x y
    have hmap₃ := (baseChangeMap φ g).map_add x y
    change (baseChangeMap φ (f + g)) (x + y) =
      (baseChangeMap φ (f + g)) x + (baseChangeMap φ (f + g)) y at hmap₁
    change (baseChangeMap φ f) (x + y) =
      (baseChangeMap φ f) x + (baseChangeMap φ f) y at hmap₂
    change (baseChangeMap φ g) (x + y) =
      (baseChangeMap φ g) x + (baseChangeMap φ g) y at hmap₃
    rw [hmap₁, hmap₂, hmap₃]
    simp only [LinearMap.add_apply] at hx hy
    rw [hx, hy]
    abel

theorem baseChangeMap_zero : baseChangeMap φ (0 : M →ₗ[R] N) = 0 := by
  have h := baseChangeMap_add (R := R) (M := M) (N := N) φ
    (0 : M →ₗ[R] N) 0
  simp only [zero_add] at h
  have h' : baseChangeMap φ (0 : M →ₗ[R] N) +
      baseChangeMap φ (0 : M →ₗ[R] N) = baseChangeMap φ (0 : M →ₗ[R] N) + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h'

end NT0123ProofSupport

namespace NT0123ProofSupport

universe u
variable (R : Type u) [CommRing R] (φ : R →+* R)

noncomputable def twistProd (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (M × N))) ≃ₗ[R]
      (((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) ×
        ((ModuleCat.extendScalars φ).obj (ModuleCat.of R N))) := by
  let F := baseChangeMap φ (LinearMap.fst R M N)
  let G := baseChangeMap φ (LinearMap.snd R M N)
  let L := baseChangeMap φ (LinearMap.inl R M N)
  let H := baseChangeMap φ (LinearMap.inr R M N)
  let toFun := LinearMap.prod F G
  let invFun := LinearMap.coprod L H
  refine LinearEquiv.ofLinear toFun invFun ?_ ?_
  swap
  · apply LinearMap.ext
    intro z
    change (L (F z) + H (G z)) = z
    have h : (L.comp F + H.comp G) = LinearMap.id := by
      rw [← baseChangeMap_comp, ← baseChangeMap_comp, ← baseChangeMap_add]
      convert baseChangeMap_id φ using 1
      congr 1
      apply LinearMap.ext
      intro x
      rcases x with ⟨a, b⟩
      simp [LinearMap.comp_apply, LinearMap.add_apply]
    exact LinearMap.congr_fun h z
  · apply LinearMap.ext
    intro z
    rcases z with ⟨x, y⟩
    change (F (L x + H y), G (L x + H y)) = (x, y)
    have hFL : F.comp L = LinearMap.id := by
      rw [← baseChangeMap_comp]
      convert baseChangeMap_id φ using 1
    have hGH : G.comp H = LinearMap.id := by
      rw [← baseChangeMap_comp]
      convert baseChangeMap_id φ using 1
    have hFH : F.comp H = 0 := by
      rw [← baseChangeMap_comp]
      have h : (LinearMap.fst R M N).comp (LinearMap.inr R M N) = 0 := by
        ext z
        simp
      rw [h, baseChangeMap_zero]
    have hGL : G.comp L = 0 := by
      rw [← baseChangeMap_comp]
      have h : (LinearMap.snd R M N).comp (LinearMap.inl R M N) = 0 := by
        ext z
        simp
      rw [h, baseChangeMap_zero]
    simp [map_add, ← LinearMap.comp_apply, hFL, hGH, hFH, hGL]

end NT0123ProofSupport
