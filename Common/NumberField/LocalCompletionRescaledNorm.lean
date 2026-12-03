import Common.NumberField.AdicCompletionBaseChange
import Common.NumberField.SpectralIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace LeanNTBench.NumberField

open Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.NumberField
open Valuation.IsRankOneDiscrete
open scoped WithZero NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

private theorem toNNReal_scaled_pow (q : ℝ≥0) (hq : 1 < q)
    (e : ℕ) (he : 0 < e) (z : ℤᵐ⁰) :
    WithZeroMulInt.toNNReal
      (ne_zero_of_lt (NNReal.one_lt_rpow hq
        (one_div_pos.mpr (Nat.cast_pos.mpr he)))) (z ^ e) =
      WithZeroMulInt.toNNReal (ne_zero_of_lt hq) z := by
  by_cases hz : z = 0
  · subst z
    simp [he.ne']
  · rw [map_pow]
    rw [WithZeroMulInt.toNNReal_neg_apply _ hz]
    rw [WithZeroMulInt.toNNReal_neg_apply _ hz]
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_intCast, ← NNReal.rpow_intCast,
      ← NNReal.rpow_mul, ← NNReal.rpow_mul]
    congr 1
    have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
    field_simp

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

omit [NumberField K] in
private theorem ramificationIdx_pos :
    0 < v.asIdeal.ramificationIdx w.asIdeal := by
  exact Nat.pos_iff_ne_zero.mpr
    (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot)

/-- A rank-one normalization of `L_w` with the same absolute value on `K_v`.
The unit ball is independent of this normalization. -/
@[implicit_reducible] private def compatibleRankOne :
    (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).RankOne := by
  let e : ℕ := v.asIdeal.ramificationIdx w.asIdeal
  let b : ℝ≥0 := (absNorm v.asIdeal : ℝ≥0) ^ ((1 : ℝ) / e)
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr (ramificationIdx_pos K L v w)
  have hb : 1 < b := NNReal.one_lt_rpow
    (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
    (one_div_pos.mpr he)
  exact Valuation.IsRankOneDiscrete.rankOne _ hb

@[implicit_reducible] private def compatibleNormedField : NormedField (w.adicCompletion L) := by
  letI : (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).RankOne :=
    compatibleRankOne K L v w
  exact Valued.toNormedField (w.adicCompletion L) ℤᵐ⁰

private theorem compatible_norm_def (x : w.adicCompletion L) :
    (compatibleNormedField K L v w).toNorm.norm x =
      WithZeroMulInt.toNNReal
        (ne_zero_of_lt (NNReal.one_lt_rpow
          (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
          (one_div_pos.mpr (Nat.cast_pos.mpr (ramificationIdx_pos K L v w)))))
        (Valued.v x : ℤᵐ⁰) := by
  letI : (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).RankOne :=
    compatibleRankOne K L v w
  change (((compatibleRankOne K L v w).hom'
    ((Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).restrict x) : ℝ≥0) : ℝ) = _
  rw [show (compatibleRankOne K L v w).hom' =
    (WithZeroMulInt.toNNReal
      (ne_zero_of_lt (NNReal.one_lt_rpow
        (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
        (one_div_pos.mpr (Nat.cast_pos.mpr (ramificationIdx_pos K L v w)))))).comp
      (valueGroup₀_equiv_withZeroMulInt Valued.v).toMonoidWithZeroHom from rfl]
  simp only [MonoidWithZeroHom.comp_apply]
  change (((WithZeroMulInt.toNNReal _) ((valueGroup₀_equiv_withZeroMulInt Valued.v)
    ((Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).restrict x)) : ℝ≥0) : ℝ) = _
  rw [valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (valuedAdicCompletion_surjective L w) x]

private theorem compatible_norm_map (x : v.adicCompletion K) :
    (compatibleNormedField K L v w).toNorm.norm
      (adicCompletionComap (K := K) (L := L) v w x) = ‖x‖ := by
  rw [compatible_norm_def, valued_adicCompletionComap,
    _root_.NumberField.FinitePlace.norm_def]
  exact congrArg (fun t : ℝ≥0 => (t : ℝ))
    (toNNReal_scaled_pow (absNorm v.asIdeal : ℝ≥0)
      (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
      (v.asIdeal.ramificationIdx w.asIdeal) (ramificationIdx_pos K L v w)
      (Valued.v x : ℤᵐ⁰))

@[implicit_reducible] private def compatibleNormedAlgebra :
    letI : NormedField (w.adicCompletion L) := compatibleNormedField K L v w
    NormedAlgebra (v.adicCompletion K) (w.adicCompletion L) := by
  letI : NormedField (w.adicCompletion L) := compatibleNormedField K L v w
  let A : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
    (adicCompletionComap (K := K) (L := L) v w).toAlgebra
  refine { A with norm_smul_le := ?_ }
  intro r x
  change (compatibleNormedField K L v w).toNorm.norm
    (adicCompletionComap (K := K) (L := L) v w r * x) ≤
    ‖r‖ * (compatibleNormedField K L v w).toNorm.norm x
  rw [show (compatibleNormedField K L v w).toNorm.norm
    (adicCompletionComap (K := K) (L := L) v w r * x) =
    (compatibleNormedField K L v w).toNorm.norm
      (adicCompletionComap (K := K) (L := L) v w r) *
    (compatibleNormedField K L v w).toNorm.norm x from
      (compatibleNormedField K L v w).norm_mul _ _]
  rw [compatible_norm_map]

private theorem compatible_norm_le_one_iff (x : w.adicCompletion L) :
    letI := compatibleNormedField K L v w
    letI : Norm (w.adicCompletion L) := (compatibleNormedField K L v w).toNorm
    ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers L := by
  letI : (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).RankOne :=
    compatibleRankOne K L v w
  letI : NormedField (w.adicCompletion L) := compatibleNormedField K L v w
  letI : Norm (w.adicCompletion L) := (compatibleNormedField K L v w).toNorm
  change (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).norm x ≤ 1 ↔ _
  rw [Valuation.norm_def]
  simp only [mem_adicCompletionIntegers]
  rw [← NNReal.coe_one, NNReal.coe_le_coe,
    ← map_one (Valuation.RankOne.hom (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰))]
  rw [(compatibleRankOne K L v w).strictMono.le_iff_le]
  simpa only [map_one] using
    ((Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).restrict_le_iff
      (x := x) (y := (1 : w.adicCompletion L)))

private theorem base_norm_le_one_iff (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  rw [_root_.NumberField.FinitePlace.norm_def]
  simp only [mem_adicCompletionIntegers, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm

private instance localIntegersAlgebra :
    Algebra (v.adicCompletionIntegers K) (w.adicCompletion L) :=
  ((adicCompletionComap (K := K) (L := L) v w).comp
    (ValuationSubring.subtype (v.adicCompletionIntegers K) :
      (v.adicCompletionIntegers K) →+* (v.adicCompletion K))).toAlgebra

/-- Every `L_w` integer is integral over the `K_v` integer ring. -/
theorem adicCompletionIntegers_isIntegral (x : w.adicCompletion L)
    (hx : x ∈ w.adicCompletionIntegers L) :
    IsIntegral (v.adicCompletionIntegers K) x := by
  letI : NormedField (w.adicCompletion L) := compatibleNormedField K L v w
  letI : Norm (w.adicCompletion L) := (compatibleNormedField K L v w).toNorm
  letI : NormedAlgebra (v.adicCompletion K) (w.adicCompletion L) :=
    compatibleNormedAlgebra K L v w
  letI : Algebra.IsAlgebraic (v.adicCompletion K) (w.adicCompletion L) := by
    letI : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
      continuousSMul_of_algebraMap _ _ UniformSpace.Completion.continuous_map
    letI : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
      apply IsScalarTower.of_algebraMap_eq'
      ext z
      exact (adicCompletionComap_algebraMap (K := K) (L := L) v w z).symm
    infer_instance
  have htower : IsScalarTower (v.adicCompletionIntegers K)
      (v.adicCompletion K) (w.adicCompletion L) := by
    apply IsScalarTower.of_algebraMap_eq'
    ext z
    rfl
  letI := htower
  letI : NontriviallyNormedField (v.adicCompletion K) := by
    letI : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
      _root_.NumberField.HeightOneSpectrum.instRankOneAdicCompletion K v
    exact Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  have hnorm : ‖x‖ ≤ 1 := (compatible_norm_le_one_iff K L v w x).2 hx
  letI : IsScalarTower (v.adicCompletionIntegers K).toSubring
      (v.adicCompletion K) (w.adicCompletion L) := htower
  exact isIntegral_of_norm_le_one (v.adicCompletion K) (w.adicCompletion L)
    (v.adicCompletionIntegers K).toSubring (base_norm_le_one_iff K v) x hnorm

end

end LeanNTBench.NumberField
