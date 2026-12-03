import Common.LocalClassField.ConcreteCyclicTransport
import Common.LocalClassField.LocalClassFormation
import Common.LocalClassField.TateNormQuotient
import Common.LocalClassField.NormKernelVanishing

set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation LeanNTBench.LocalClassField CyclicCohomology
open CategoryTheory
open scoped ValuativeRel

noncomputable section

structure ConcreteUnitsCohomologyCardinality
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) where
  finiteHZero : Finite
    (generalNormHomCompSub (Rep.ofAlgebraAutOnUnits K L) g).homology
  finiteHMinusOne : Finite
    (generalSubCompNormHom (Rep.ofAlgebraAutOnUnits K L) g).homology
  cardHZero :
    Nat.card (generalNormHomCompSub (Rep.ofAlgebraAutOnUnits K L) g).homology =
      Module.finrank K L
  cardHMinusOne :
    Nat.card (generalSubCompNormHom (Rep.ofAlgebraAutOnUnits K L) g).homology = 1

attribute [local instance] IsCyclic.commGroup in
theorem concreteFiniteUnitsCohomologyCardinality
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [IsCyclic (L ≃ₐ[K] L)]
    (g : L ≃ₐ[K] L) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ConcreteUnitsCohomologyCardinality K L g := by
  let I := tateHZeroIsoFieldNormQuotient K L g hg
  have hcard : Nat.card (tateHZero (Rep.ofAlgebraAutOnUnits K L) g) =
      Module.finrank K L := by
    calc
      Nat.card (tateHZero (Rep.ofAlgebraAutOnUnits K L) g) =
          Nat.card (ClassFieldTheory.FieldNormQuotient K L) :=
        Nat.card_congr I.toLinearEquiv.toEquiv
      _ = Module.finrank K L :=
        localFieldNormQuotient_card_of_generator K L g hg
  have hfinite : Finite
      (tateHZero (Rep.ofAlgebraAutOnUnits K L) g) := by
    have hfinNorm : Finite (ClassFieldTheory.FieldNormQuotient K L) :=
      Nat.finite_of_card_ne_zero (by
        rw [localFieldNormQuotient_card_of_generator K L g hg]
        exact (Module.finrank_pos (R := K) (M := L)).ne')
    exact Finite.of_equiv _ I.symm.toLinearEquiv.toEquiv
  let : IsCyclic (L ≃ₐ[K] L) := inferInstance
  have hmzero := fieldUnitsTateHMinusOne_isZero K L g hg
  let : Subsingleton (tateHMinusOne (Rep.ofAlgebraAutOnUnits K L) g) :=
    ModuleCat.subsingleton_of_isZero hmzero
  have hminusEq :
      generalSubCompNormHom (Rep.ofAlgebraAutOnUnits K L) g =
        Rep.FiniteCyclicGroup.subCompNormHom
          (Rep.ofAlgebraAutOnUnits K L) g := by
    rfl
  have hzeroEq :
      generalNormHomCompSub (Rep.ofAlgebraAutOnUnits K L) g =
        Rep.FiniteCyclicGroup.normHomCompSub
          (Rep.ofAlgebraAutOnUnits K L) g := by
    rfl
  exact
    { finiteHZero := by rw [hzeroEq]; exact hfinite
      finiteHMinusOne := by rw [hminusEq]; infer_instance
      cardHZero := by rw [hzeroEq]; exact hcard
      cardHMinusOne := by rw [hminusEq]; exact Nat.card_unique }

end

end LocalClassFieldTheory
