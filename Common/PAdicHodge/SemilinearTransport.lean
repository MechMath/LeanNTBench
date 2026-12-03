import Common.PAdicHodge.EtalePhiModule

/-! Transport of semilinear operators along the concrete cyclic
presentations used to construct torsion duals. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {φ : R →+* R}

def semilinearTransport (c : M ≃ₗ[R] N) (T : M →ₛₗ[φ] M) : N →ₛₗ[φ] N :=
  c.toLinearMap.comp (T.comp c.symm.toLinearMap)

@[simp] theorem semilinearTransport_apply (c : M ≃ₗ[R] N) (T : M →ₛₗ[φ] M) (x : N) :
    semilinearTransport c T x = c (T (c.symm x)) := rfl

theorem semilinearTransport_etale (c : M ≃ₗ[R] N) (T : M →ₛₗ[φ] M)
    (hT : Submodule.span R (Set.range T) = ⊤) :
    Submodule.span R (Set.range (semilinearTransport c T)) = ⊤ := by
  have hr : Set.range (semilinearTransport c T) = c '' Set.range T := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨T (c.symm x), ⟨c.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨c x, by simp⟩
  rw [hr]
  change Submodule.span R (c.toLinearMap '' Set.range T) = ⊤
  rw [← Submodule.map_span, hT, Submodule.map_top, LinearEquiv.range]

end
end LeanNTBench.PAdicHodge
