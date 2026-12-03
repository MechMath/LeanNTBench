import solutions.ProofSupport.NT0123TwistProduct

open scoped DirectSum

namespace NT0123ProofSupport

universe u v w
variable (R : Type u) [CommRing R] (φ : R →+* R)

noncomputable def twistLinearEquiv {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R M)) ≃ₗ[R]
      ((ModuleCat.extendScalars φ).obj (ModuleCat.of R N)) := by
  letI : Algebra R R := φ.toAlgebra
  letI : Module R R := Module.compHom R φ
  exact e.baseChange R R

variable {ι : Type u} [Fintype ι] (M : ι → Type u)
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

noncomputable def twistDirectSum :
    ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (⨁ i, M i))) ≃ₗ[R]
      (⨁ i, (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i))) := by
  classical
  let e := DirectSum.linearEquivFunOnFintype R ι
    (fun i => (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i)))
  let f : ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (⨁ i, M i))) →ₗ[R]
      (∀ i, (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i))) :=
    LinearMap.pi fun i => baseChangeMap φ (DirectSum.component R ι M i)
  let g : (⨁ i, (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i))) →ₗ[R]
      ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (⨁ i, M i))) :=
    DirectSum.toModule R ι _ fun i => baseChangeMap φ (DirectSum.lof R ι M i)
  refine LinearEquiv.ofLinear (e.symm.toLinearMap.comp f) g ?_ ?_
  · apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro z
    apply e.injective
    apply funext
    intro j
    change (f (g (DirectSum.lof R ι
      (fun i => (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i))) i z))) j =
      (e (DirectSum.lof R ι
        (fun i => (ModuleCat.extendScalars φ).obj (ModuleCat.of R (M i))) i z)) j
    rw [DirectSum.toModule_lof, DirectSum.linearEquivFunOnFintype_lof]
    change (baseChangeMap φ (DirectSum.component R ι M j))
      (baseChangeMap φ (DirectSum.lof R ι M i) z) = _
    change ((baseChangeMap φ (DirectSum.component R ι M j)).comp
      (baseChangeMap φ (DirectSum.lof R ι M i))) z = _
    rw [← baseChangeMap_comp]
    by_cases hij : i = j
    · subst j
      have h : (DirectSum.component R ι M i).comp (DirectSum.lof R ι M i) =
          LinearMap.id := by ext x; simp
      rw [h, baseChangeMap_id]
      simp
    · have h : (DirectSum.component R ι M j).comp (DirectSum.lof R ι M i) = 0 := by
        ext x
        simp [DirectSum.component.of, hij]
      rw [h, baseChangeMap_zero]
      simp [hij]
  · apply LinearMap.ext
    intro z
    change g (e.symm (f z)) = z
    induction z using TensorProduct.induction_on with
    | zero =>
      change (g.comp (e.symm.toLinearMap.comp f)) 0 = 0
      exact (g.comp (e.symm.toLinearMap.comp f)).map_zero
    | tmul r m =>
      change R at r
      change (⨁ i, M i) at m
      induction m using DirectSum.induction_on with
      | zero =>
        letI : Module R R := Module.compHom R φ
        rw [TensorProduct.tmul_zero]
        change (g.comp (e.symm.toLinearMap.comp f)) 0 = 0
        exact (g.comp (e.symm.toLinearMap.comp f)).map_zero
      | of i x =>
        change g (e.symm (f
          (@TensorProduct.tmul R _ R (⨁ i, M i) _ _ (Module.compHom R φ) _ r
            (DirectSum.lof R ι M i x)))) =
          @TensorProduct.tmul R _ R (⨁ i, M i) _ _ (Module.compHom R φ) _ r
            (DirectSum.lof R ι M i x)
        have hf : f
            (@TensorProduct.tmul R _ R (⨁ i, M i) _ _ (Module.compHom R φ) _ r
              (DirectSum.lof R ι M i x)) =
            Pi.single i
              (@TensorProduct.tmul R _ R (M i) _ _ (Module.compHom R φ) _ r x) := by
          apply funext
          intro j
          change (baseChangeMap φ (DirectSum.component R ι M j))
            (@TensorProduct.tmul R _ R (⨁ i, M i) _ _ (Module.compHom R φ) _ r
              (DirectSum.lof R ι M i x)) = _
          rw [baseChangeMap_tmul]
          by_cases hij : i = j
          · subst j
            simp
          · simp [DirectSum.component.of, hij]
            rfl
        rw [hf, DirectSum.linearEquivFunOnFintype_symm_single,
          DirectSum.toModule_lof, baseChangeMap_tmul]
      | add x y hx hy =>
        letI : Module R R := Module.compHom R φ
        change (g.comp (e.symm.toLinearMap.comp f)) (r ⊗ₜ[R] (x + y)) =
          r ⊗ₜ[R] (x + y)
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        have hmap := (g.comp (e.symm.toLinearMap.comp f)).map_add
          (r ⊗ₜ[R] x) (r ⊗ₜ[R] y)
        change (g.comp (e.symm.toLinearMap.comp f))
            (r ⊗ₜ[R] x + r ⊗ₜ[R] y) =
          (g.comp (e.symm.toLinearMap.comp f)) (r ⊗ₜ[R] x) +
            (g.comp (e.symm.toLinearMap.comp f)) (r ⊗ₜ[R] y) at hmap
        exact hmap.trans (congrArg₂ (· + ·) hx hy)
    | add x y hx hy =>
      change (g.comp (e.symm.toLinearMap.comp f)) (x + y) = x + y
      have hmap := (g.comp (e.symm.toLinearMap.comp f)).map_add x y
      change (g.comp (e.symm.toLinearMap.comp f)) (x + y) =
        (g.comp (e.symm.toLinearMap.comp f)) x +
          (g.comp (e.symm.toLinearMap.comp f)) y at hmap
      exact hmap.trans (congrArg₂ (· + ·) hx hy)

end NT0123ProofSupport
