import Common.PAdicHodge.KrullAutBaseEquiv

/-! Minimal Krull maps required by the finite-residue degree construction. -/
namespace RamificationTheory.Field.absoluteGaloisGroup
noncomputable section

theorem semilinear_conjugation_continuous
    {k k' Ω Ω' : Type*} [Field k] [Field k'] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k' Ω'] [Algebra.IsIntegral k Ω]
    (τ : k ≃+* k') (e : Ω ≃+* Ω')
    (he : ∀ x : k, e (algebraMap k Ω x) = algebraMap k' Ω' (τ x))
    (φ : (Ω ≃ₐ[k] Ω) →* (Ω' ≃ₐ[k'] Ω'))
    (hφ : ∀ g, (φ g).toRingEquiv = e.symm.trans (g.toRingEquiv.trans e)) :
    Continuous φ := by
  have hf : (φ : (Ω ≃ₐ[k] Ω) → (Ω' ≃ₐ[k'] Ω')) =
      LeanNTBench.PAdicHodge.krullAutBaseEquiv τ e he := by
    funext g
    apply AlgEquiv.ext
    intro x
    exact RingEquiv.congr_fun (hφ g) x
  rw [hf]
  exact LeanNTBench.PAdicHodge.krullAutBaseEquiv_continuous τ e he

def ofIntermediateFieldInExtension {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (E : IntermediateField k Ω) : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[k] Ω) where
  toFun σ := σ.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ofIntermediateFieldInExtension_continuous
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (E : IntermediateField k Ω) : Continuous (ofIntermediateFieldInExtension E) := by
  apply LeanNTBench.PAdicHodge.continuous_galoisHom_of_open_fixed_sets
  intro x
  exact stabilizer_isOpen_of_isIntegral (K := E) x

end
end RamificationTheory.Field.absoluteGaloisGroup
