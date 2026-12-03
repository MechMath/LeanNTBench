/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE file.
Adapted from Mathlib.NumberTheory.RamificationInertia.Valuation at commit 6f1ef4e
for the Lean 4.29.1 toolchain.
-/
import Mathlib

/-!
Valuation comparison for a prime of a Dedekind extension and a prime above
it. This backports only the local relation needed to construct the finite
adele base-change map on Lean 4.29.1.
-/

namespace LeanNTBench.NumberField

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum UniqueFactorizationMonoid WithZero
open scoped WithZero

noncomputable section

set_option maxHeartbeats 1000000

variable {A K : Type*} (L : Type*) {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [FaithfulSMul A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

private theorem count_eq_emultiplicity (u : HeightOneSpectrum A) (I : Ideal A)
    (hI : I ≠ ⊥) :
    (Associates.mk u.asIdeal).count (Associates.mk I).factors =
      Multiset.count u.asIdeal (normalizedFactors I) := by
  classical
  rw [Associates.factors_mk _ hI,
    Associates.count_some (Associates.irreducible_mk.mpr u.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,
    Associates.map_subtype_coe_factors', factors_eq_normalizedFactors,
    ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal A))]

/-- Restricting the `w`-valuation to `A` multiplies the `v`-order by the
ramification index. -/
theorem intValuation_liesOver (x : A) :
    v.intValuation x ^ (v.asIdeal.ramificationIdx w.asIdeal) =
      w.intValuation (algebraMap A B x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot]
  rw [v.intValuation_if_neg hx,
    w.intValuation_if_neg (by simp [hx]),
    count_eq_emultiplicity v _ (by simp [hx]),
    count_eq_emultiplicity w _ (by simp [hx]),
    ← Set.image_singleton, ← Ideal.map_span, exp_neg, exp_neg, inv_pow,
    ← exp_nsmul, Int.nsmul_eq_mul, inv_inj, exp_inj, ← Nat.cast_mul, Nat.cast_inj]
  replace hx : Ideal.span {x} ≠ ⊥ := by simp [hx]
  have h : (v.asIdeal.ramificationIdx w.asIdeal : ENat) *
      (Multiset.count v.asIdeal (normalizedFactors (Ideal.span {x})) : ENat) =
      (Multiset.count w.asIdeal
        (normalizedFactors (Ideal.map (algebraMap A B) (Ideal.span {x}))) : ENat) := by
    simpa only [emultiplicity_eq_count_normalizedFactors w.irreducible
      (Ideal.map_ne_bot_of_ne_bot hx), normalize_eq,
      emultiplicity_eq_count_normalizedFactors v.irreducible hx] using
      (Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx_mul
        hx v.irreducible w.irreducible w.ne_bot).symm
  exact_mod_cast h

theorem valuation_liesOver (x : K) :
    v.valuation K x ^ v.asIdeal.ramificationIdx w.asIdeal =
      w.valuation L (algebraMap K L x) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  simp [valuation_of_algebraMap, div_pow, ← IsScalarTower.algebraMap_apply A K L,
    IsScalarTower.algebraMap_apply A B L, intValuation_liesOver v w]

theorem uniformContinuous_algebraMap_liesOver :
    UniformContinuous (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))) := by
  set_option synthInstance.maxHeartbeats 100000 in
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro γL _
  let e := v.asIdeal.ramificationIdx w.asIdeal
  let σL := WithVal.valueGroupOrderIso₀ (w.valuation L)
  let σw := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt (w.valuation L)
  let m : ℤᵐ⁰ := σw (σL γL)
  let σv := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt (v.valuation K)
  let σK := WithVal.valueGroupOrderIso₀ (v.valuation K)
  let γK := σK.symm (σv.symm (exp (m.log / e)))
  have hγK : γK ≠ 0 := by simp [γK, EmbeddingLike.map_eq_zero_iff (f := σK.symm)]
  use .mk0 _ hγK
  simp only [Units.val_mk0, Set.mem_setOf_eq, true_and]
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx₀; · simp
  dsimp [γK] at hx
  have hx' := σK.strictMono hx
  have hx'' := (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono
    (v.valuation K)) hx'
  rw [σK.apply_symm_apply] at hx''
  simp only [σv, MulEquiv.apply_symm_apply] at hx''
  rw [
    WithVal.valueGroupOrderIso₀_restrict,
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (v.valuation_surjective K),
    ← log_lt_log (by simp_all) (by simp)] at hx''
  apply (σL.strictMono.lt_iff_lt).mp
  apply (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono
    (w.valuation L)).lt_iff_lt.mp
  rw [WithVal.valueGroupOrderIso₀_restrict,
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (w.valuation_surjective L),
    WithVal.algebraMap_left_apply, WithVal.algebraMap_right_apply, ← valuation_liesOver L v,
    ← log_lt_log (by simp_all) (by simp), log_pow,
    nsmul_eq_mul, mul_comm]
  exact Int.mul_lt_of_lt_ediv
    (mod_cast pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver
      w.asIdeal v.ne_bot)) hx''

end

end LeanNTBench.NumberField
