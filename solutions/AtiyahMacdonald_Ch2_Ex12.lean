import Mathlib

/- ═══════════════ [AM 2.12] kernel of a surjection M ↠ Aⁿ is f.g. ═══════════════ -/

namespace AM_2_ex12

/-- **A&M Ch 2, Ex 12.** "Let `M` be a finitely generated `A`-module and `φ : M → Aⁿ` a
surjective homomorphism.  Show that `Ker(φ)` is finitely generated." -/
theorem statement {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] {n : ℕ} (φ : M →ₗ[A] (Fin n → A))
    (hφ : Function.Surjective φ) :
    (LinearMap.ker φ).FG := by
  classical
  obtain ⟨s, hs⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  let p : M →ₗ[A] M := LinearMap.id - s.comp φ
  have hp : LinearMap.ker φ = LinearMap.range p := by
    ext x
    constructor
    · intro hx
      have hx' : φ x = 0 := LinearMap.mem_ker.mp hx
      refine ⟨x, ?_⟩
      simp [p, hx']
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have hy := congrArg (fun f : (Fin n → A) →ₗ[A] (Fin n → A) => f (φ y)) hs
      exact sub_eq_zero.mpr (by simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hy.symm)
  rw [hp]
  exact Submodule.fg_range p

end AM_2_ex12
