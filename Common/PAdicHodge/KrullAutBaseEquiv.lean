import Common.PAdicHodge.KrullAutContinuity

/-! Change of base and conjugation on the actual Krull automorphism groups.
This is used for the specified Cohen residue-field identification. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
set_option maxHeartbeats 1000000
variable {k E U V : Type*} [Field k] [Field E] [Field U] [Field V]
  [Algebra k U] [Algebra E V]
variable (e : k ≃+* E) (q : U ≃+* V)
  (hq : ∀ x : k, q (algebraMap k U x) = algebraMap E V (e x))

def algAutAcrossEquiv (σ : U ≃ₐ[k] U) : V ≃ₐ[E] V :=
  { q.symm.trans (σ.toRingEquiv.trans q) with
    commutes' := by
      intro x
      have hx : q (algebraMap k U (e.symm x)) = algebraMap E V x := by
        rw [hq, e.apply_symm_apply]
      change q (σ (q.symm (algebraMap E V x))) = _
      rw [← hx, q.symm_apply_apply, σ.commutes]
      }

include hq in
theorem baseEquiv_symm_compatible (x : E) :
    q.symm (algebraMap E V x) = algebraMap k U (e.symm x) := by
  apply q.injective
  rw [q.apply_symm_apply, hq, e.apply_symm_apply]

def krullAutBaseEquiv : (U ≃ₐ[k] U) ≃* (V ≃ₐ[E] V) where
  toFun := algAutAcrossEquiv e q hq
  invFun := algAutAcrossEquiv e.symm q.symm (baseEquiv_symm_compatible e q hq)
  left_inv σ := by
    ext x
    change q.symm (q (σ (q.symm (q x)))) = σ x
    simp
  right_inv σ := by
    ext x
    change q (q.symm (σ (q (q.symm x)))) = σ x
    simp
  map_mul' σ τ := by
    ext x
    change q (σ (τ (q.symm x))) = q (σ (q.symm (q (τ (q.symm x)))))
    rw [q.symm_apply_apply]

@[simp] theorem krullAutBaseEquiv_apply (σ : U ≃ₐ[k] U) (x : V) :
    krullAutBaseEquiv e q hq σ x = q (σ (q.symm x)) := rfl

theorem krullAutBaseEquiv_continuous [Algebra.IsIntegral k U] :
    Continuous (krullAutBaseEquiv e q hq) := by
  apply continuous_galoisHom_of_open_fixed_sets (krullAutBaseEquiv e q hq).toMonoidHom
  intro x
  have hs : {σ : U ≃ₐ[k] U | krullAutBaseEquiv e q hq σ x = x} =
      {σ : U ≃ₐ[k] U | σ (q.symm x) = q.symm x} := by
    ext σ
    change q (σ (q.symm x)) = x ↔ σ (q.symm x) = q.symm x
    exact q.eq_symm_apply.symm
  change IsOpen {σ : U ≃ₐ[k] U | krullAutBaseEquiv e q hq σ x = x}
  rw [hs]
  exact stabilizer_isOpen_of_isIntegral (q.symm x)

theorem krullAutBaseEquiv_symm_continuous [Algebra.IsIntegral E V] :
    Continuous (krullAutBaseEquiv e q hq).symm := by
  exact krullAutBaseEquiv_continuous e.symm q.symm
    (baseEquiv_symm_compatible e q hq)

end
end LeanNTBench.PAdicHodge
