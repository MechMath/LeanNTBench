/-
Copyright (c) 2026 The Iwasawalib contributors. All rights reserved.
Released under the Apache 2.0 license in the upstream lean-iwasawa repository.
Adapted from Iwasawalib/NumberTheory/LocalCFT/AdicResidueField.lean,
https://github.com/EonMath/lean-iwasawa.
-/
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! The local residue field at a finite place is the global residue field. -/

noncomputable section

open IsLocalRing WithZero
open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem exists_algebraMap_sub_lt (x : v.adicCompletion K) {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    ∃ k : K, Valued.v (algebraMap K (v.adicCompletion K) k - x) < γ := by
  obtain ⟨a, ha⟩ := valuedAdicCompletion_surjective (K := K) v γ
  have ha0 : Valued.v.restrict a ≠ (0 : MonoidWithZeroHom.ValueGroup₀ _) := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, ha]; exact hγ
  have hnhd : {y : v.adicCompletion K | Valued.v (y - x) < γ} ∈ nhds x := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 _ ha0, fun y hy ↦ ?_⟩
    simp only [Set.mem_setOf_eq, Units.val_mk0] at hy ⊢
    rw [Valuation.restrict_lt_iff, ha] at hy
    exact hy
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := Dense.inter_nhds_nonempty (denseRange_algebraMap K v) hnhd
  exact ⟨k, hz⟩

theorem exists_valuation_sub_lt_of_integer (k : K) (hk : v.valuation K k ≤ 1) :
    ∃ a : R, v.valuation K (algebraMap R K a - k) < 1 := by
  classical
  obtain ⟨n, d, hd⟩ := exists_primeCompl_mul_eq_of_integer v k hk
  letI : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hdq : (Ideal.Quotient.mk v.asIdeal d : R ⧸ v.asIdeal) ≠ 0 := by
    intro h
    exact d.2 ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk v.asIdeal n) / (Ideal.Quotient.mk v.asIdeal d))
  refine ⟨a, ?_⟩
  have hmem : a * d.1 - n ∈ v.asIdeal := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, map_mul, ha, div_mul_cancel₀ _ hdq, sub_self]
  have hval : v.valuation K (algebraMap R K (a * d.1 - n)) < 1 := by
    exact (v.valuation_lt_one_iff_mem (K := K) _).mpr hmem
  have hdval : v.valuation K (algebraMap R K (d : R)) = 1 := by
    rw [v.valuation_of_algebraMap (K := K)]
    exact (v.intValuation_eq_one_iff_mem_primeCompl d.1).mpr d.2
  have heq : (algebraMap R K a - k) * algebraMap R K (d : R) =
      algebraMap R K (a * d.1 - n) := by
    rw [sub_mul, map_sub, map_mul]
    rw [hd]
  rw [← heq, map_mul, hdval, mul_one] at hval
  exact hval

theorem exists_algebraMap_integer_sub_lt_one {x : v.adicCompletion K}
    (hx : Valued.v x ≤ (1 : ℤᵐ⁰)) :
    ∃ a : R, Valued.v (algebraMap R (v.adicCompletion K) a - x) < 1 := by
  obtain ⟨k, hk⟩ := exists_algebraMap_sub_lt v x (γ := 1) one_ne_zero
  have hkle : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation' (v := v) k]
    calc Valued.v (algebraMap K (v.adicCompletion K) k)
        = Valued.v ((algebraMap K (v.adicCompletion K) k - x) + x) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) k - x)) (Valued.v x) :=
          Valuation.map_add _ _ _
      _ ≤ 1 := max_le hk.le hx
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v k hkle
  refine ⟨a, ?_⟩
  have h1 : Valued.v (algebraMap R (v.adicCompletion K) a
      - algebraMap K (v.adicCompletion K) k) < 1 := by
    have : algebraMap R (v.adicCompletion K) a - algebraMap K (v.adicCompletion K) k
        = algebraMap K (v.adicCompletion K) (algebraMap R K a - k) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply]
    rw [this, show Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - k))
        = v.valuation K (algebraMap R K a - k) from
      valuedAdicCompletion_eq_valuation' (v := v) _]
    simpa using ha
  calc Valued.v (algebraMap R (v.adicCompletion K) a - x)
      = Valued.v ((algebraMap R (v.adicCompletion K) a
          - algebraMap K (v.adicCompletion K) k)
        + (algebraMap K (v.adicCompletion K) k - x)) := by ring_nf
    _ ≤ max (Valued.v (algebraMap R (v.adicCompletion K) a
          - algebraMap K (v.adicCompletion K) k))
        (Valued.v (algebraMap K (v.adicCompletion K) k - x)) := Valuation.map_add _ _ _
    _ < 1 := max_lt h1 hk

section ResidueField

variable (K)

theorem residue_eq_zero_iff_lt_one (a : v.adicCompletionIntegers K) :
    residue (v.adicCompletionIntegers K) a = 0 ↔
      Valued.v ((a : v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

def residueFieldHom : R →+* ResidueField (v.adicCompletionIntegers K) :=
  (residue (v.adicCompletionIntegers K)).comp (algebraMap R (v.adicCompletionIntegers K))

theorem residueFieldHom_surjective : Function.Surjective (residueFieldHom K v) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := exists_algebraMap_integer_sub_lt_one v (x := (x : v.adicCompletion K)) x.2
  refine ⟨a, ?_⟩
  have hz : residue (v.adicCompletionIntegers K)
      (algebraMap R (v.adicCompletionIntegers K) a - x) = 0 := by
    rw [residue_eq_zero_iff_lt_one]
    exact ha
  rw [RingHom.map_sub (residue (v.adicCompletionIntegers K)), sub_eq_zero] at hz
  exact hz

theorem ker_residueFieldHom : RingHom.ker (residueFieldHom K v) = v.asIdeal := by
  ext a
  rw [RingHom.mem_ker, residueFieldHom, RingHom.comp_apply, residue_eq_zero_iff_lt_one,
    algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation' (v := v)]
  exact v.valuation_lt_one_iff_mem (K := K) a

def quotientEquivResidueField :
    (R ⧸ v.asIdeal) ≃+* ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_residueFieldHom K v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residueFieldHom_surjective K v))

instance finite_residueField {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    Finite (ResidueField (w.adicCompletionIntegers F)) :=
  Finite.of_equiv _ (quotientEquivResidueField F w).toEquiv

end ResidueField

end IsDedekindDomain.HeightOneSpectrum
