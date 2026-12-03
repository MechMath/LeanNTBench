/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in UPSTREAM_LICENSE.
Adapted from ClassFieldTheory/LocalClassFieldTheory/ClassFormation/FieldUnitsHerbrand.lean.
-/
import Common.LocalClassField.IntegerUnitsHerbrand
import Common.LocalClassField.ValuationHerbrand
import Common.LocalClassField.NormKernelVanishing
import Common.LocalClassField.TateNormQuotient

set_option autoImplicit false

namespace LocalClassFieldTheory

open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand
open LeanNTBench.LocalClassField
open LocalFieldTheory
open scoped ValuativeRel

noncomputable section

variable (K L : Type) [Field K] [ValuativeRel K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure (ValuativeRel.valuation L).integer
    (ValuativeRel.valuation K).integer L]

/-- Hilbert 90 expressed in the Herbrand presentation of the actual field
units, with the Galois action induced by field automorphisms. -/
theorem fieldUnitsHerbrandHMinusOne_card_eq_one
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    Nat.card (HerbrandHMinusOne (Gal(L / K)) Lˣ g) = 1 := by
  letI := galoisGroupFieldUnitsMulDistribMulAction K L
  letI : IsCyclic (Gal(L / K)) := ⟨⟨g, hg⟩⟩
  letI : CommGroup (Gal(L / K)) := IsCyclic.commGroup
  have hcard := fieldUnitsTateHMinusOne_card_eq_one K L g hg
  have hiso := finiteCyclicHMinusOneIsoHerbrandHMinusOne
    (G := Gal(L / K)) (A := Lˣ) g
  change Nat.card (tateHMinusOne (Rep.ofMulDistribMulAction (Gal(L / K)) Lˣ) g) = 1 at hcard
  exact (Nat.card_congr hiso.toLinearEquiv.toEquiv).symm.trans hcard

/-- The actual norm quotient of a finite cyclic local extension has cardinality
equal to its field degree, once the integer-unit Herbrand quotient is known. -/
theorem fieldNormQuotient_card_of_integerUnits_herbrand_eq_one
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g)
    (hU :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      HerbrandQuotientDefined (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g)
    (hU_one :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      @herbrandQuotient (Gal(L / K))
          (ValuativeRel.valuation L).integerˣ _ _ _
          (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
          g hU.1 hU.2 = 1) :
    Nat.card (ClassFieldTheory.FieldNormQuotient K L) = Module.finrank K L := by
  letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  letI := galoisGroupFieldUnitsMulDistribMulAction K L
  letI := galoisGroupValueGroupMulDistribMulAction K L
  letI : IsCyclic (Gal(L / K)) := ⟨⟨g, hg⟩⟩
  letI : CommGroup (Gal(L / K)) := IsCyclic.commGroup
  let hZ : HerbrandQuotientDefined
      (Gal(L / K)) (Multiplicative Int) g :=
    galoisGroupValueGroup_herbrandQuotientDefined K L g
  rcases valuationHerbrand_multiplicativity_of_integerUnits_defined
      K L g hg hU with ⟨hField, hmult⟩
  letI : Finite (HerbrandH0 (Gal(L / K)) Lˣ) := hField.1
  letI : Finite (HerbrandHMinusOne (Gal(L / K)) Lˣ g) := hField.2
  letI : Finite (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := hZ.1
  letI : Finite (HerbrandHMinusOne
      (Gal(L / K)) (Multiplicative Int) g) := hZ.2
  have hZ0 :
      Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
        Module.finrank K L :=
    galoisGroupValueGroup_herbrandH0_card_eq_finrank K L
  have hZm1 :
      Nat.card (HerbrandHMinusOne
        (Gal(L / K)) (Multiplicative Int) g) = 1 :=
    galoisGroupValueGroup_herbrandHMinusOne_card_eq_one K L g
  have hZ_one :
      @herbrandQuotient (Gal(L / K)) (Multiplicative Int) _ _ _
          (galoisGroupValueGroupMulDistribMulAction K L) g hZ.1 hZ.2 =
        (Module.finrank K L : ℚ) := by
    rw [herbrandQuotient_eq_card_ratio, hZ0, hZm1]
    simp
  have hm1_field :
      Nat.card (HerbrandHMinusOne (Gal(L / K)) Lˣ g) = 1 :=
    fieldUnitsHerbrandHMinusOne_card_eq_one K L g hg
  have hField_quotient :
      @herbrandQuotient (Gal(L / K)) Lˣ _ _ _
          (galoisGroupFieldUnitsMulDistribMulAction K L)
          g hField.1 hField.2 = (Module.finrank K L : ℚ) := by
    rw [hmult, hU_one, hZ_one]
    simp
  have h0_field_rat :
      (Nat.card (HerbrandH0 (Gal(L / K)) Lˣ) : ℚ) =
        (Module.finrank K L : ℚ) := by
    rw [← hField_quotient, herbrandQuotient_eq_card_ratio, hm1_field]
    simp
  have h0_field :
      Nat.card (HerbrandH0 (Gal(L / K)) Lˣ) = Module.finrank K L := by
    exact_mod_cast h0_field_rat
  have h0_iso := finiteCyclicHZeroIsoHerbrandHZero
    (G := Gal(L / K)) (A := Lˣ) g hg
  have hnorm_iso := tateHZeroIsoFieldNormQuotient K L g hg
  have hcards := Nat.card_congr (h0_iso.symm.trans hnorm_iso).toLinearEquiv.toEquiv
  exact hcards.symm.trans h0_field

end
end LocalClassFieldTheory
