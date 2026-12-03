import Common.LocalField.FiniteLocalTatePairing
import Mathlib.FieldTheory.Galois.Infinite

namespace LeanNTBench.LocalField

noncomputable section

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (n : ℕ)

private abbrev G := Ω ≃ₐ[K] Ω

private def cyclicCharacterKernelOver (χ : H1CyclicCharactersOver K Ω n) :
    ClosedSubgroup (G K Ω) :=
  ⟨χ.toMonoidHom.ker, by
    change IsClosed (χ ⁻¹' {1})
    exact IsClosed.preimage χ.continuous isClosed_singleton⟩

/-- The field cut out by an actual continuous cyclic Galois character. -/
def cyclicCharacterFieldOver (χ : H1CyclicCharactersOver K Ω n) :
    IntermediateField K (Ω) :=
  IntermediateField.fixedField χ.toMonoidHom.ker

theorem cyclicCharacterFieldOver_finite (χ : H1CyclicCharactersOver K Ω n) :
    FiniteDimensional K (cyclicCharacterFieldOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  have hopen : IsOpen (H : Set (G K Ω)) := by
    change IsOpen (χ ⁻¹' {1})
    exact χ.continuous.isOpen_preimage _ (isOpen_discrete _)
  have hfix : (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup = H.1 := by
    exact InfiniteGalois.fixingSubgroup_fixedField H
  apply (InfiniteGalois.isOpen_iff_finite
    (cyclicCharacterFieldOver K Ω n χ)).mp
  rw [hfix]
  exact hopen

theorem cyclicCharacterFieldOver_isGalois (χ : H1CyclicCharactersOver K Ω n) :
    IsGalois K (cyclicCharacterFieldOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  have hfix : (cyclicCharacterFieldOver K Ω n χ).fixingSubgroup = H.1 :=
    InfiniteGalois.fixingSubgroup_fixedField H
  apply (InfiniteGalois.normal_iff_isGalois
    (cyclicCharacterFieldOver K Ω n χ)).mp
  rw [hfix]
  exact χ.toMonoidHom.normal_ker

/-- The finite Galois character induced by a continuous absolute character. -/
def cyclicCharacterFiniteOver (χ : H1CyclicCharactersOver K Ω n) :
    (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K] cyclicCharacterFieldOver K Ω n χ) →*
      Multiplicative (ZMod n) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  letI : H.Normal := χ.toMonoidHom.normal_ker
  let e := InfiniteGalois.normalAutEquivQuotient H
  let q := QuotientGroup.quotientKerEquivRange χ.toMonoidHom
  exact χ.toMonoidHom.range.subtype.comp (q.toMonoidHom.comp e.symm.toMonoidHom)

theorem cyclicCharacterFiniteOver_injective (χ : H1CyclicCharactersOver K Ω n) :
    Function.Injective (cyclicCharacterFiniteOver K Ω n χ) := by
  let H := cyclicCharacterKernelOver K Ω n χ
  letI : H.Normal := χ.toMonoidHom.normal_ker
  let e := InfiniteGalois.normalAutEquivQuotient H
  let q := QuotientGroup.quotientKerEquivRange χ.toMonoidHom
  exact Subtype.val_injective.comp (q.injective.comp e.symm.injective)

/-- Evaluate on the finite field cut out by a character, after identifying
the ambient separable closure with Mathlib's chosen one. -/
def absoluteLocalTatePairingOverWithEquiv
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : Ω ≃ₐ[K] SeparableClosure K)
    (χ : H1CyclicCharactersOver K Ω n) :
    H1Kummer K n →* Multiplicative (ZMod n) := by
  letI := cyclicCharacterFieldOver_finite K Ω n χ
  letI := cyclicCharacterFieldOver_isGalois K Ω n χ
  letI : IsMulCommutative
      (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K] cyclicCharacterFieldOver K Ω n χ) := by
    refine ⟨⟨fun σ τ => ?_⟩⟩
    apply cyclicCharacterFiniteOver_injective K Ω n χ
    rw [map_mul, map_mul, mul_comm]
  exact finiteLocalTatePairing K (cyclicCharacterFieldOver K Ω n χ)
    (e.toAlgHom.comp (cyclicCharacterFieldOver K Ω n χ).val) n
    (cyclicCharacterFiniteOver K Ω n χ)

/-- Changing the equivalence of separable closures does not change the
Artin evaluation on the finite abelian extension cut out by `χ`. -/
theorem absoluteLocalTatePairingOverWithEquiv_independent
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e e' : Ω ≃ₐ[K] SeparableClosure K)
    (χ : H1CyclicCharactersOver K Ω n) :
    absoluteLocalTatePairingOverWithEquiv K Ω n e χ =
      absoluteLocalTatePairingOverWithEquiv K Ω n e' χ := by
  letI := cyclicCharacterFieldOver_finite K Ω n χ
  letI := cyclicCharacterFieldOver_isGalois K Ω n χ
  letI : IsMulCommutative
      (cyclicCharacterFieldOver K Ω n χ ≃ₐ[K] cyclicCharacterFieldOver K Ω n χ) := by
    refine ⟨⟨fun σ τ => ?_⟩⟩
    apply cyclicCharacterFiniteOver_injective K Ω n χ
    rw [map_mul, map_mul, mul_comm]
  unfold absoluteLocalTatePairingOverWithEquiv
  exact finiteLocalTatePairing_embedding_independent K
    (cyclicCharacterFieldOver K Ω n χ)
    (e.toAlgHom.comp (cyclicCharacterFieldOver K Ω n χ).val)
    (e'.toAlgHom.comp (cyclicCharacterFieldOver K Ω n χ).val) n
    (cyclicCharacterFiniteOver K Ω n χ)

/-- The local Tate evaluation on an absolute cyclic character and a Kummer
class, computed on the finite Galois extension cut out by that character. -/
def absoluteLocalTatePairingOver
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (χ : H1CyclicCharactersOver K Ω n) :
    H1Kummer K n →* Multiplicative (ZMod n) :=
  absoluteLocalTatePairingOverWithEquiv K Ω n
    (IsSepClosure.equiv K Ω (SeparableClosure K)) χ

/-- The absolute pairing using Mathlib's chosen separable closure. -/
def absoluteLocalTatePairing
    (k : Type) [Field k] (m : ℕ)
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ : H1CyclicCharacters k m) :
    H1Kummer k m →* Multiplicative (ZMod m) :=
  absoluteLocalTatePairingOver k (SeparableClosure k) m χ

/-- The chosen absolute separable closure of `K` is also a separable closure
of every intermediate finite extension `L`. -/
instance finiteIntermediate_isSepClosure
    (L : IntermediateField K (SeparableClosure K)) :
    IsSepClosure L (SeparableClosure K) := by
  letI : Algebra.IsSeparable L (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K L (SeparableClosure K)
  exact ⟨IsSepClosure.sep_closed K, inferInstance⟩

end

end LeanNTBench.LocalField
