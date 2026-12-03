import Common.LocalField.KummerCharacters
import Common.LocalClassField.ConcreteLocalArtin

namespace LeanNTBench.LocalField

noncomputable section

/-- The finite-level local pairing is evaluation of a Galois character on
the actual local Artin hom, descended to the Kummer quotient. -/
def finiteLocalTatePairing
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsMulCommutative (L ≃ₐ[K] L)]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (i : L →ₐ[K] SeparableClosure K) (n : ℕ)
    (χ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n)) :
    H1Kummer K n →* Multiplicative (ZMod n) := by
  let f : Kˣ →* Multiplicative (ZMod n) :=
    χ.comp (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i)
  refine QuotientGroup.lift (nthPowers K n) f ?_
  intro a ha
  obtain ⟨b, rfl⟩ := ha
  change f (b ^ n) = 1
  rw [map_pow]
  change n • (Multiplicative.toAdd (f b)) = 0
  exact ZModModule.char_nsmul_eq_zero (n := n) (G := ZMod n) _

/-- Evaluating an abelian local Artin map gives the same finite pairing for
every embedding of the extension into the separable closure. -/
theorem finiteLocalTatePairing_embedding_independent
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsMulCommutative (L ≃ₐ[K] L)]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (i j : L →ₐ[K] SeparableClosure K) (n : ℕ)
    (χ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n)) :
    finiteLocalTatePairing K L i n χ = finiteLocalTatePairing K L j n χ := by
  apply MonoidHom.ext
  intro a
  refine QuotientGroup.induction_on a ?_
  intro x
  change χ (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L i x) =
    χ (LocalClassFieldTheory.concreteLocalAbelianArtinHom K L j x)
  rw [LocalClassFieldTheory.concreteLocalAbelianArtinHom_embedding_independent K L i j]

end

end LeanNTBench.LocalField
