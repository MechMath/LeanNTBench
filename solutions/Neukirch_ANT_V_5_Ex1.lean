/- @problem
id:          NT-0350
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 5.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_5_Ex1.lean
status:      in-review
targets:     exercise_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/359
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.LubinTate

/- Adic completeness proof inlined from this project Common/LocalField/PrincipalAdicComplete.lean. -/

/-! Construction support for Fontaine's actual theta map: the valuation integer
ring of a complete real-valued field is complete for every nonzero topologically
nilpotent principal ideal. Discreteness of the valuation is not required. -/
namespace NT0350InlineAdicComplete
open Topology
open scoped NNReal
noncomputable section
variable {K : Type*} [Field K] [Valued K ℝ≥0]

private theorem mem_principal_pow_iff
    (a x : (Valued.v : Valuation K ℝ≥0).valuationSubring) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      Valued.v (x : K) ≤ Valued.v (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (Valued.v : Valuation K ℝ≥0)
      (Valued.v : Valuation K ℝ≥0).valuationSubring := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

/-- The subspace topology on the valuation integer ring is the `(a)`-adic topology. -/
theorem valuationSubring_isAdic
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdic (Ideal.span {a}) := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : val.restrict ((a : K) ^ n) ≠ 0 := by
      have h : val ((a : K) ^ n) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero n ha0
      exact fun hz => h ((Valuation.restrict_eq_zero_iff val).mp hz)
    have hopen := Valued.isOpen_closedBall K hn
    have hpre := hopen.preimage
      (continuous_subtype_val : Continuous (fun x : val.valuationSubring => (x : K)))
    convert hpre using 1
    ext x
    change x ∈ Ideal.span {a} ^ n ↔ val.restrict (x : K) ≤ val.restrict ((a : K) ^ n)
    rw [Valuation.restrict_le_iff, map_pow]
    exact mem_principal_pow_iff a x n
  · intro s hs
    obtain ⟨t, ht, hts⟩ :=
      (mem_nhds_subtype (val.valuationSubring : Set K) (0 : val.valuationSubring) s).mp hs
    obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero K ℝ≥0).mem_iff.mp ht
    have hγpos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (val : K →*₀ ℝ≥0)) γ.1 := by
      apply pos_iff_ne_zero.mpr
      exact (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff a x n).mp hx) hn

/-- This supplies the completeness instance required to construct Fontaine theta. -/
theorem valuationSubring_isAdicComplete [CompleteSpace K]
    (a : (Valued.v : Valuation K ℝ≥0).valuationSubring)
    (ha0 : Valued.v (a : K) ≠ 0) (ha1 : Valued.v (a : K) < 1) :
    IsAdicComplete (Ideal.span {a})
      (Valued.v : Valuation K ℝ≥0).valuationSubring := by
  let val := (Valued.v : Valuation K ℝ≥0)
  letI : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact (valuationSubring_isAdic a ha0 ha1).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩
end
end NT0350InlineAdicComplete

namespace Neukirch_ANT_V_5_Ex1

open LeanNTBench.LocalField.LubinTate
open Polynomial
open scoped NormedField
open scoped Topology

noncomputable section

private theorem residue_card_sub_one_isUnit
    {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    IsUnit ((Nat.card (IsLocalRing.ResidueField R) - 1 : ℕ) : R) := by
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have hcard : 1 ≤ Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_pos
  rw [map_natCast, Nat.cast_sub hcard]
  rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, zero_sub]
  simpa using (neg_ne_zero.mpr (one_ne_zero : (1 : IsLocalRing.ResidueField R) ≠ 0))

private theorem monic_separable_fraction
    {R K : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)]
    {Q : Polynomial R} (hm : Q.Monic) (hi : Irreducible Q)
    (hd : Q.natDegree + 1 = Nat.card (IsLocalRing.ResidueField R)) :
    (Q.map (algebraMap R K)).Separable := by
  have hqi : Irreducible (Q.map (algebraMap R K)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map).mp hi
  apply (separable_iff_derivative_ne_zero hqi).mpr
  have hunit : IsUnit (Q.natDegree : R) := by
    convert residue_card_sub_one_isUnit (R := R) using 1
    congr 1
    omega
  have hnonzero : (Q.natDegree : K) ≠ 0 := by
    have h := hunit.map (algebraMap R K)
    simpa only [map_natCast, isUnit_iff_ne_zero] using h
  intro hder
  have htop := congrArg (fun p : Polynomial K => p.coeff (Q.natDegree - 1)) hder
  have hpos : 0 < Q.natDegree := by
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField R)
    omega
  have hcoeff : Q.coeff Q.natDegree = 1 := hm.coeff_natDegree
  simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel hpos, coeff_map,
    hcoeff, map_one, one_mul] at htop
  apply hnonzero
  simpa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos.ne')] using htop

private theorem integers_eq (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] : integers K = Valued.integer K := by
  ext x
  exact (Valued.integer.mem_iff (K := K)).symm

private theorem prepared_divX_separable
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [Finite (IsLocalRing.ResidueField (integers K))]
    {Q : Polynomial (integers K)} (hm : Q.Monic) (hi : Irreducible Q)
    (hd : Q.natDegree + 1 = Nat.card (IsLocalRing.ResidueField (integers K))) :
    (Q.map (algebraMap (integers K) K)).Separable := by
  letI : IsIntegrallyClosed (integers K) := by
    rw [integers_eq K]
    infer_instance
  letI : IsFractionRing (integers K) K := by
    rw [integers_eq K]
    infer_instance
  exact monic_separable_fraction hm hi hd

private theorem prepared_divX_roots_card
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedField C] [IsAlgClosed C] [DecidableEq C]
    [Finite (IsLocalRing.ResidueField (integers K))]
    {Q : Polynomial (integers K)} (hm : Q.Monic) (hi : Irreducible Q)
    (hd : Q.natDegree + 1 = Nat.card (IsLocalRing.ResidueField (integers K)))
    (ι : K →+* C) :
    (Q.map (coefficientMap ι)).roots.toFinset.card + 1 =
      Nat.card (IsLocalRing.ResidueField (integers K)) := by
  classical
  have hsep : (Q.map (coefficientMap ι)).Separable := by
    have h := (prepared_divX_separable hm hi hd).map (f := ι)
    simpa [coefficientMap, Polynomial.map_map] using h
  have hmonic : (Q.map (coefficientMap ι)).Monic := hm.map _
  have hcard : (Q.map (coefficientMap ι)).roots.toFinset.card = Q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hm.natDegree_map]
  omega

private theorem monic_root_norm_lt_one
    {R C : Type*} [CommRing R] [NormedField C] [IsUltrametricDist C]
    (f : R →+* C) {Q : Polynomial R} (hm : Q.Monic)
    (hc : ∀ n < Q.natDegree, ‖f (Q.coeff n)‖ < 1)
    {x : C} (hx : Q.eval₂ f x = 0) : ‖x‖ < 1 := by
  by_contra h
  have hxone : 1 ≤ ‖x‖ := le_of_not_gt h
  have htoppos : 0 < ‖x ^ Q.natDegree‖ := by
    rw [norm_pow]
    exact pow_pos (zero_lt_one.trans_le hxone) _
  have hterm (n : ℕ) (hn : n < Q.natDegree) :
      ‖f (Q.coeff n) * x ^ n‖ < ‖x ^ Q.natDegree‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ < 1 * ‖x‖ ^ n :=
        mul_lt_mul_of_pos_right (hc n hn) (pow_pos (zero_lt_one.trans_le hxone) _)
      _ ≤ ‖x‖ ^ Q.natDegree := by
        simpa using pow_le_pow_right₀ hxone (le_of_lt hn)
  have hsum (s : Finset ℕ) (hs : ∀ n ∈ s, n < Q.natDegree) :
      ‖∑ n ∈ s, f (Q.coeff n) * x ^ n‖ < ‖x ^ Q.natDegree‖ := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using htoppos
    | @insert n s hns ih =>
      have hn : n < Q.natDegree := hs n (Finset.mem_insert_self _ _)
      have hs' : ∀ j ∈ s, j < Q.natDegree := by
        intro j hj
        exact hs j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hns]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (hterm n hn) (ih hs'))
  have hsplit : Q.eval₂ f x =
      (∑ n ∈ Finset.range Q.natDegree, f (Q.coeff n) * x ^ n) + x ^ Q.natDegree := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
    simp [hm.coeff_natDegree]
  have hsumlt := hsum (Finset.range Q.natDegree) (by simpa)
  rw [hsplit] at hx
  have heq : x ^ Q.natDegree = -∑ n ∈ Finset.range Q.natDegree,
      f (Q.coeff n) * x ^ n := by
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hx)
  rw [heq, norm_neg] at hsumlt
  exact (lt_irrefl _ hsumlt)

private theorem prepared_divX_root_norm_lt_one
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C]
    {Q : Polynomial (integers K)} (hm : Q.Monic)
    (he : Q.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)))
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {x : C} (hx : (Q.map (coefficientMap ι)).eval x = 0) : ‖x‖ < 1 := by
  apply monic_root_norm_lt_one (coefficientMap ι) hm ?_ (by simpa [Polynomial.eval_map] using hx)
  intro n hn
  have hnotunit : ¬ IsUnit (Q.coeff n) := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using he.mem hn
  have hle : ‖((Q.coeff n : integers K) : K)‖ ≤ 1 := (Q.coeff n).property
  have hne : ‖((Q.coeff n : integers K) : K)‖ ≠ 1 := by
    intro hh
    exact hnotunit ((LeanNTBench.LocalField.normedIntegers_isUnit_iff _).mpr hh)
  change ‖ι ((Q.coeff n : integers K) : K)‖ < 1
  rw [hι]
  exact lt_of_le_of_ne hle hne

private theorem coefficientMap_continuous
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    Continuous (coefficientMap ι) := by
  have hisom : Isometry ι := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hι]
  exact hisom.continuous.comp continuous_subtype_val

private theorem hasEval_of_norm_lt_one
    {C : Type*} [NormedField C] {x : C} (hx : ‖x‖ < 1) :
    PowerSeries.HasEval x := by
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx

private theorem evaluate_coe
    {K C : Type*} [NormedField K] [IsUltrametricDist K] [NormedField C]
    (ι : K →+* C) (P : Polynomial (integers K)) (x : C) :
    evaluate ι (P : PowerSeries (integers K)) x = P.eval₂ (coefficientMap ι) x := by
  classical
  unfold evaluate
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  simp only [Polynomial.coeff_coe]
  exact tsum_eq_sum (s := P.support) (by
    intro n hn
    have hzero : P.coeff n = 0 := by simpa [Polynomial.mem_support_iff] using hn
    simp [hzero])

private theorem evaluate_mul
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g h : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (g * h) x = evaluate ι g x * evaluate ι h x := by
  let f := fun a : PowerSeries (integers K) =>
    fun n : ℕ => coefficientMap ι (PowerSeries.coeff n a) * x ^ n
  have hnorm (a : PowerSeries (integers K)) : Summable (fun n => ‖f a n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (norm_nonneg x) hx)
    intro n
    have hc : ‖coefficientMap ι (PowerSeries.coeff n a)‖ ≤ 1 := by
      rw [coefficientMap, RingHom.comp_apply, hι]
      exact (PowerSeries.coeff n a).property
    simpa [f, norm_mul, norm_pow] using
      mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) n)
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hnorm g) (hnorm h)
  unfold evaluate
  change (∑' n, f (g * h) n) = (∑' n, f g n) * ∑' n, f h n
  rw [hm]
  congr 1
  funext n
  simp only [f, PowerSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

private theorem evaluate_unit_ne_zero
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {u : PowerSeries (integers K)} (hu : IsUnit u)
    {x : C} (hx : ‖x‖ < 1) : evaluate ι u x ≠ 0 := by
  have hu0 : IsUnit (PowerSeries.constantCoeff u) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hu
  have hnorm0 : ‖coefficientMap ι (PowerSeries.coeff 0 u)‖ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, coefficientMap,
      RingHom.comp_apply, hι]
    exact LeanNTBench.LocalField.normedIntegers_isUnit_iff _ |>.mp hu0
  let f := fun n : ℕ => coefficientMap ι (PowerSeries.coeff n u) * x ^ n
  have hs : Summable f := evaluation_summable ι hι u hx
  have htail : ‖∑' n, f (n + 1)‖ ≤ ‖x‖ := by
    apply le_of_tendsto' ((summable_nat_add_iff 1).mpr hs).hasSum.norm
    intro s
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
    intro n _
    have hc : ‖coefficientMap ι (PowerSeries.coeff (n + 1) u)‖ ≤ 1 := by
      rw [coefficientMap, RingHom.comp_apply, hι]
      exact (PowerSeries.coeff (n + 1) u).property
    change ‖coefficientMap ι (PowerSeries.coeff (n + 1) u) * x ^ (n + 1)‖ ≤ ‖x‖
    rw [norm_mul, norm_pow]
    calc
      _ ≤ 1 * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)
      _ ≤ ‖x‖ := by
        simp only [one_mul, pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg x)
          (pow_le_one₀ (norm_nonneg x) hx.le)
  intro hzero
  have hsplit := hs.tsum_eq_zero_add
  change evaluate ι u x = f 0 + ∑' n, f (n + 1) at hsplit
  rw [hzero] at hsplit
  have heq : f 0 = -(∑' n, f (n + 1)) := eq_neg_of_add_eq_zero_left hsplit.symm
  have hnorm : ‖f 0‖ = 1 := by simpa [f] using hnorm0
  rw [heq, norm_neg] at hnorm
  linarith

private theorem evaluate_prepared_factor
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (e : PowerSeries (integers K)) {P : Polynomial (integers K)}
    {u : PowerSeries (integers K)}
    (hprep : e.IsWeierstrassFactorization P u)
    {x : C} (hx : ‖x‖ < 1) :
    evaluate ι e x = P.eval₂ (coefficientMap ι) x * evaluate ι u x := by
  calc
    evaluate ι e x = evaluate ι ((P : PowerSeries (integers K)) * u) x :=
      congrArg (fun a => evaluate ι a x) hprep.eq_mul
    _ = evaluate ι (P : PowerSeries (integers K)) x * evaluate ι u x :=
      evaluate_mul ι hι _ _ hx
    _ = _ := by rw [evaluate_coe]

private theorem prepared_division_iff_polyroot
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (e : PowerSeries (integers K)) {P : Polynomial (integers K)}
    {u : PowerSeries (integers K)}
    (hprep : e.IsWeierstrassFactorization P u)
    {x : C} (hx : ‖x‖ < 1) :
    evaluate ι e x = 0 ↔ (P.map (coefficientMap ι)).eval x = 0 := by
  rw [evaluate_prepared_factor ι hι e hprep hx, Polynomial.eval_map]
  exact mul_eq_zero.trans (or_iff_left (evaluate_unit_ne_zero ι hι hprep.isUnit hx))

private theorem prepared_division_iff_zero_or_divX_root
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (e : PowerSeries (integers K)) {P : Polynomial (integers K)}
    {u : PowerSeries (integers K)}
    (hprep : e.IsWeierstrassFactorization P u)
    (hfac : P = Polynomial.X * P.divX)
    {x : C} (hx : ‖x‖ < 1) :
    evaluate ι e x = 0 ↔ x = 0 ∨ (P.divX.map (coefficientMap ι)).eval x = 0 := by
  rw [prepared_division_iff_polyroot ι hι e hprep hx]
  conv_lhs => rw [hfac]
  rw [Polynomial.map_mul,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero]

private theorem divX_root_ne_zero
    {R C : Type*} [CommRing R] [Nontrivial R] [IsDomain R]
    [Field C] (f : R →+* C) (hf : Function.Injective f)
    {Q : Polynomial R} (hconst : Irreducible (Q.coeff 0))
    {x : C} (hx : (Q.map f).eval x = 0) : x ≠ 0 := by
  intro hzero
  have hroot0 : f (Q.coeff 0) = 0 := by
    simpa [hzero, Polynomial.eval_zero, ← Polynomial.coeff_zero_eq_eval_zero] using hx
  exact hconst.ne_zero (hf (by simpa using hroot0))

private theorem prepared_division_points_eq_roots
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    {P : Polynomial (integers K)} {u : PowerSeries (integers K)}
    (hprep : L.e.IsWeierstrassFactorization P u)
    (hfac : P = Polynomial.X * P.divX)
    (hm : P.divX.Monic)
    (he : P.divX.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K))) :
    divisionPoints L ι = {0} ∪ {x : C | (P.divX.map (coefficientMap ι)).eval x = 0} := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hn, hz⟩
    rcases (prepared_division_iff_zero_or_divX_root ι hι L.e hprep hfac hn).mp hz with h0 | hr
    · exact Or.inl h0
    · exact Or.inr hr
  · intro hx
    rcases hx with h0 | hr
    · subst x
      refine ⟨by simp, ?_⟩
      exact (prepared_division_iff_zero_or_divX_root ι hι L.e hprep hfac (by simp)).mpr (Or.inl rfl)
    · have hn : ‖x‖ < 1 := prepared_divX_root_norm_lt_one hm he ι hι hr
      exact ⟨hn, (prepared_division_iff_zero_or_divX_root ι hι L.e hprep hfac hn).mpr
        (Or.inr hr)⟩

private theorem prepared_division_points_card
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [Finite (IsLocalRing.ResidueField (integers K))]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    {P : Polynomial (integers K)} {u : PowerSeries (integers K)}
    (hprep : L.e.IsWeierstrassFactorization P u)
    (hfac : P = Polynomial.X * P.divX)
    (hm : P.divX.Monic)
    (he : P.divX.IsEisensteinAt (IsLocalRing.maximalIdeal (integers K)))
    (hconst : Irreducible (P.divX.coeff 0))
    (hi : Irreducible P.divX)
    (hd : P.divX.natDegree + 1 = Nat.card (IsLocalRing.ResidueField (integers K))) :
    Set.ncard (divisionPoints L ι) = Nat.card (IsLocalRing.ResidueField (integers K)) := by
  classical
  let Q : Polynomial C := P.divX.map (coefficientMap ι)
  have hrfin : ({x : C | Q.eval x = 0} : Set C).Finite := by
    convert Q.roots.toFinset.finite_toSet using 1
    ext x
    simp [Polynomial.mem_roots (hm.map (coefficientMap ι)).ne_zero, Q]
  have hzero : (0 : C) ∉ {x : C | Q.eval x = 0} := by
    intro hz
    exact divX_root_ne_zero (coefficientMap ι)
      (fun a b hab => Subtype.ext (by
        have hisom : Function.Injective ι := by
          intro v w hvw
          apply sub_eq_zero.mp
          apply norm_eq_zero.mp
          rw [← hι, map_sub, hvw, sub_self, norm_zero]
        exact hisom hab)) hconst hz rfl
  rw [prepared_division_points_eq_roots ι hι L hprep hfac hm he]
  change (Set.insert 0 {x : C | Q.eval x = 0}).ncard = _
  have hroots : ({x : C | Q.eval x = 0} : Set C).ncard = Q.roots.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ hrfin]
    congr 1
    ext x
    simp [Polynomial.mem_roots (hm.map (coefficientMap ι)).ne_zero]
    intro hx
    exact (hm.map (coefficientMap ι)).ne_zero
  calc
    (Set.insert 0 {x : C | Q.eval x = 0}).ncard =
        ({x : C | Q.eval x = 0} : Set C).ncard + 1 :=
      Set.ncard_insert_of_notMem hzero hrfin
    _ = Q.roots.toFinset.card + 1 := by rw [hroots]
    _ = _ := by simpa [Q] using prepared_divX_roots_card hm hi hd ι

#print axioms monic_separable_fraction
#print axioms prepared_divX_separable
#print axioms prepared_divX_roots_card
#print axioms monic_root_norm_lt_one
#print axioms prepared_divX_root_norm_lt_one

private theorem evaluate_add
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g h : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (g + h) x = evaluate ι g x + evaluate ι h x := by
  unfold evaluate
  simp only [map_add, map_add, add_mul]
  exact Summable.tsum_add (evaluation_summable ι hι g hx)
    (evaluation_summable ι hι h hx)

private theorem actual_adic_complete
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    (π : integers K) (hπ : Irreducible π) :
    IsAdicComplete (IsLocalRing.maximalIdeal (integers K)) (integers K) := by
  have h := integers_eq K
  cases h
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact NT0350InlineAdicComplete.valuationSubring_isAdicComplete π
    (by
      change ‖(π : K)‖₊ ≠ 0
      rw [← NNReal.coe_ne_zero]
      exact (Valued.integer.norm_irreducible_pos hπ).ne')
    (by
      change ‖(π : K)‖₊ < 1
      exact_mod_cast Valued.integer.norm_irreducible_lt_one hπ)

private theorem residue_e_ne_zero
    {R : Type*} [CommRing R] [IsLocalRing R]
    {π : R} (L : GroupData R π) :
    PowerSeries.map (IsLocalRing.residue R) L.e ≠ 0 := by
  rw [L.residue]
  exact pow_ne_zero _ PowerSeries.X_ne_zero

private theorem remainder_zero_of_many_roots
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C]
    (ι : K →+* C) (hι : Function.Injective ι)
    (r : Polynomial (integers K))
    {T : Type*} [Fintype T] (f : T → C) (hf : Function.Injective f)
    (hroot : ∀ t, r.eval₂ (coefficientMap ι) (f t) = 0)
    (hcard : r.natDegree < Fintype.card T) : r = 0 := by
  have hmapzero : r.map (coefficientMap ι) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (r.map (coefficientMap ι)) hf
    · intro t
      simpa only [Polynomial.eval_map] using hroot t
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le hcard
  exact (Polynomial.map_eq_zero_iff (show Function.Injective (coefficientMap ι) from
    fun a b hab => Subtype.ext (hι hab))).mp hmapzero

private theorem injective_of_norm_preserving
    {K C : Type*} [NormedField K] [NormedField C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖) : Function.Injective ι := by
  intro a b hab
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hι, map_sub, hab, sub_self, norm_zero]

private theorem prepared_constant_and_linear
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    {π : R} (hπ : π ≠ 0) (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    P.coeff 0 = 0 ∧ P.coeff 1 ≠ 0 := by
  have hu : IsUnit (PowerSeries.constantCoeff u) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hprep.isUnit
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := hu.ne_zero
  have hzero : P.coeff 0 * PowerSeries.constantCoeff u = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, L.constant_zero] using
      congrArg PowerSeries.constantCoeff hprep.eq_mul.symm
  have hp0 : P.coeff 0 = 0 := (mul_eq_zero.mp hzero).resolve_right hu0
  have hlinear : π = P.coeff 1 * PowerSeries.constantCoeff u := by
    have he := congrArg (PowerSeries.coeff 1) hprep.eq_mul
    simpa [PowerSeries.coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hp0, L.linear] using he
  exact ⟨hp0, fun hp1 => hπ (by simpa [hp1] using hlinear)⟩

private theorem prepared_degree
    {R : Type*} [CommRing R] [IsLocalRing R]
    {π : R} (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    P.natDegree = Nat.card (IsLocalRing.ResidueField R) := by
  rw [hprep.natDegree_eq_toNat_order_map, L.residue,
    PowerSeries.order_X_pow]
  simp

private theorem prepared_linear_irreducible
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    {π : R} (hπ : Irreducible π) (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    Irreducible (P.coeff 1) := by
  have hu : IsUnit (PowerSeries.constantCoeff u) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hprep.isUnit
  have hp0 := (prepared_constant_and_linear hπ.ne_zero L hprep).1
  have hlinear : π = P.coeff 1 * PowerSeries.constantCoeff u := by
    have he := congrArg (PowerSeries.coeff 1) hprep.eq_mul
    simpa [PowerSeries.coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hp0, L.linear] using he
  obtain ⟨v, hv⟩ := hu
  rw [← hv] at hlinear
  exact (irreducible_mul_units v).mp (hlinear ▸ hπ)

private theorem prepared_factor_X
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    {π : R} (hπ : Irreducible π) (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    P = Polynomial.X * P.divX ∧ Irreducible (P.divX.coeff 0) := by
  have hp0 := (prepared_constant_and_linear hπ.ne_zero L hprep).1
  constructor
  · simpa [hp0] using (Polynomial.X_mul_divX_add P).symm
  · simpa [Polynomial.coeff_divX] using prepared_linear_irreducible hπ L hprep

private theorem prepared_divX_eisenstein
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    P.divX.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
  let Q := P.divX
  have hfac := prepared_factor_X hπ L hprep
  have hqirr : Irreducible (Q.coeff 0) := hfac.2
  have hq0 : Q ≠ 0 := by
    intro h
    apply hqirr.ne_zero
    simpa [Q, h] using congrArg (fun f : Polynomial R => f.coeff 0) h
  have hdegree : P.natDegree = Q.natDegree + 1 := by
    rw [hfac.1, Polynomial.natDegree_X_mul hq0]
  have hqmonic : Q.Monic := by
    have h := hprep.isDistinguishedAt.monic
    rw [hfac.1] at h
    change (Polynomial.X * Q).leadingCoeff = 1 at h
    change Q.leadingCoeff = 1
    simpa only [Polynomial.leadingCoeff_monic_mul Polynomial.monic_X] using h
  refine hqmonic.isEisensteinAt_of_mem_of_notMem
    (Ideal.IsMaximal.ne_top inferInstance) ?_ ?_
  · intro n hn
    have hn' : n + 1 < P.natDegree := by omega
    simpa [Q, Polynomial.coeff_divX] using hprep.isDistinguishedAt.mem hn'
  · rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hqirr,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have hle : (2 : ℕ) ≤ 1 :=
      (pow_dvd_pow_iff hqirr.ne_zero hqirr.not_isUnit).mp (by simpa using h)
    omega

private theorem prepared_divX_irreducible
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {π : R} (hπ : Irreducible π) (L : GroupData R π)
    {P : Polynomial R} {u : PowerSeries R}
    (hprep : L.e.IsWeierstrassFactorization P u) :
    Irreducible P.divX ∧
      P.divX.natDegree + 1 = Nat.card (IsLocalRing.ResidueField R) := by
  have heis := prepared_divX_eisenstein hπ L hprep
  have hdegree : P.divX.natDegree + 1 = Nat.card (IsLocalRing.ResidueField R) := by
    have hq0 : P.divX ≠ 0 := by
      have hqirr := (prepared_factor_X hπ L hprep).2
      intro h
      apply hqirr.ne_zero
      simpa [h] using congrArg (fun f : Polynomial R => f.coeff 0) h
    have hPdegree : P.natDegree = P.divX.natDegree + 1 := by
      conv_lhs => rw [(prepared_factor_X hπ L hprep).1]
      exact Polynomial.natDegree_X_mul hq0
    rw [← prepared_degree L hprep]
    exact hPdegree.symm
  have hpositive : 0 < P.divX.natDegree := by
    have hcard : 1 < Nat.card (IsLocalRing.ResidueField R) := Finite.one_lt_card
    omega
  have hmonic : P.divX.Monic := by
    have h := hprep.isDistinguishedAt.monic
    rw [(prepared_factor_X hπ L hprep).1] at h
    change (Polynomial.X * P.divX).leadingCoeff = 1 at h
    change P.divX.leadingCoeff = 1
    simpa only [Polynomial.leadingCoeff_monic_mul Polynomial.monic_X] using h
  exact ⟨heis.irreducible (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime)
    hmonic.isPrimitive hpositive, hdegree⟩


private theorem actual_remainder_zero
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (g : PowerSeries (integers K))
    (hzero : ∀ lam ∈ divisionPoints L ι, evaluate ι g lam = 0) :
    L.e ∣ g := by
  letI := actual_adic_complete π hπ
  obtain ⟨q, r, hr⟩ := PowerSeries.exists_isWeierstrassDivision
    (f := g) (g := L.e) (residue_e_ne_zero L)
  obtain ⟨P, u, hprep⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := L.e) (residue_e_ne_zero L)
  have hfac := prepared_factor_X hπ L hprep
  have he := prepared_divX_eisenstein hπ L hprep
  have ⟨hi, hd⟩ := prepared_divX_irreducible hπ L hprep
  have hm : P.divX.Monic := by
    have h := hprep.isDistinguishedAt.monic
    rw [hfac.1] at h
    change (Polynomial.X * P.divX).leadingCoeff = 1 at h
    change P.divX.leadingCoeff = 1
    simpa only [Polynomial.leadingCoeff_monic_mul Polynomial.monic_X] using h
  have hcard := prepared_division_points_card ι hι L hprep hfac.1 hm he
    hfac.2 hi hd
  classical
  let T := {x : C // x ∈ divisionPoints L ι}
  have hfin : Finite T := by
    have hf : (divisionPoints L ι).Finite := by
      rw [prepared_division_points_eq_roots ι hι L hprep hfac.1 hm he]
      have hfr : ({x : C | (P.divX.map (coefficientMap ι)).eval x = 0} : Set C).Finite := by
        convert (P.divX.map (coefficientMap ι)).roots.toFinset.finite_toSet using 1
        ext x
        simp [Polynomial.mem_roots (hm.map (coefficientMap ι)).ne_zero]
      exact (Set.finite_singleton 0).union hfr
    exact hf.to_subtype
  letI := Fintype.ofFinite T
  have htcard : Fintype.card T = Nat.card (IsLocalRing.ResidueField (integers K)) := by
    simpa only [T, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hcard
  have hdegree : r.natDegree < Fintype.card T := by
    rw [htcard]
    by_cases hz : r = 0
    · simpa [hz] using (show 0 < Nat.card (IsLocalRing.ResidueField (integers K)) from Nat.card_pos)
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (by
        have hd' : r.degree < (P.natDegree : WithBot ℕ) := by
          convert hr.degree_lt using 1
          exact congrArg (fun n : ℕ => (n : WithBot ℕ)) hprep.natDegree_eq_toNat_order_map
        simpa [prepared_degree L hprep] using hd')
  have hroot : ∀ t : T, r.eval₂ (coefficientMap ι) t.1 = 0 := by
    intro ⟨x, hx⟩
    have hge : evaluate ι L.e x = 0 := hx.2
    have hrge := congrArg (fun s : PowerSeries (integers K) => evaluate ι s x)
      hr.eq_mul_add
    change evaluate ι g x = evaluate ι (L.e * q + (r : PowerSeries (integers K))) x at hrge
    rw [evaluate_add ι hι _ _ hx.1, evaluate_mul ι hι _ _ hx.1,
      evaluate_coe, hge, zero_mul, zero_add] at hrge
    exact hrge.symm.trans (hzero x hx)
  have hrzero : r = 0 := remainder_zero_of_many_roots ι
    (injective_of_norm_preserving ι hι) r
    (fun t : T => t.1) (fun a b hab => Subtype.ext hab) hroot hdegree
  refine ⟨q, ?_⟩
  simpa [hrzero] using hr.eq_mul_add

#print axioms actual_remainder_zero

private theorem evaluate_constant
    {K C : Type*} [NormedField K] [IsUltrametricDist K] [NormedField C]
    (ι : K →+* C) (c : integers K) (x : C) :
    evaluate ι (PowerSeries.C c) x = coefficientMap ι c := by
  rw [← Polynomial.coe_C, evaluate_coe, Polynomial.eval₂_C]

private theorem evaluate_sub
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g h : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate ι (g - h) x = evaluate ι g x - evaluate ι h x := by
  unfold evaluate
  simp only [map_sub, sub_mul]
  exact Summable.tsum_sub (evaluation_summable ι hι g hx)
    (evaluation_summable ι hι h hx)

private theorem equal_division_values_implies_divisibility
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) (g : PowerSeries (integers K))
    (hvalue : ∀ lam ∈ divisionPoints L ι, evaluate ι g lam =
      coefficientMap ι (PowerSeries.constantCoeff g)) :
    L.e ∣ g - PowerSeries.C (PowerSeries.constantCoeff g) := by
  apply actual_remainder_zero ι hι π hπ L
  intro lam hlam
  rw [evaluate_sub ι hι _ _ hlam.1, evaluate_constant]
  exact sub_eq_zero.mpr (hvalue lam hlam)

#print axioms equal_division_values_implies_divisibility

private theorem divisionPoints_finite
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) : (divisionPoints L ι).Finite := by
  classical
  letI := actual_adic_complete π hπ
  obtain ⟨P, u, hprep⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := L.e) (residue_e_ne_zero L)
  have hfac := prepared_factor_X hπ L hprep
  have he := prepared_divX_eisenstein hπ L hprep
  have hm : P.divX.Monic := by
    have h := hprep.isDistinguishedAt.monic
    rw [hfac.1] at h
    change (Polynomial.X * P.divX).leadingCoeff = 1 at h
    change P.divX.leadingCoeff = 1
    simpa only [Polynomial.leadingCoeff_monic_mul Polynomial.monic_X] using h
  rw [prepared_division_points_eq_roots ι hι L hprep hfac.1 hm he]
  have hfr : ({x : C | (P.divX.map (coefficientMap ι)).eval x = 0} : Set C).Finite := by
    convert (P.divX.map (coefficientMap ι)).roots.toFinset.finite_toSet using 1
    ext x
    simp [Polynomial.mem_roots (hm.map (coefficientMap ι)).ne_zero]
  exact (Set.finite_singleton 0).union hfr

private theorem invariant_quotient
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (g q : PowerSeries (integers K))
    (hfactor : g = PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q)
    (hinv : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x)
    (heinv : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι L.e (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι L.e x)
    (hcontq : ∀ x : C, ‖x‖ < 1 → ContinuousAt (evaluate ι q) x)
    (hcontF : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      ContinuousAt (fun z => evaluate₂ ι L.formalGroup.series z lam) x) :
    ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι q (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι q x := by
  let D : Set C := Metric.ball 0 1
  let Z : Set C := divisionPoints L ι
  have hdense : D ⊆ closure (D \ Z) := by
    letI : ∀ x : C, Filter.NeBot (𝓝[≠] x) := fun _ => inferInstance
    have hd : Dense (Zᶜ) := by
      simpa [Set.diff_eq] using
        (dense_univ.diff_finite (divisionPoints_finite ι hι π hπ L))
    exact hd.open_subset_closure_inter Metric.isOpen_ball
  intro x lam hx hlam
  let T : C → C := fun z => evaluate₂ ι L.formalGroup.series z lam
  have hEq : Set.EqOn (fun z => evaluate ι q (T z)) (evaluate ι q) (D \ Z) := by
    intro z hz
    have hzD : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_eq_norm] using hz.1
    have hzE : evaluate ι L.e z ≠ 0 := by
      intro he
      exact hz.2 ⟨hzD, he⟩
    have hzT := evaluate₂_norm_lt_one ι hι L.formalGroup hzD hlam.1
    have hgT := congrArg (fun s : PowerSeries (integers K) => evaluate ι s (T z)) hfactor
    have hgz := congrArg (fun s : PowerSeries (integers K) => evaluate ι s z) hfactor
    change evaluate ι g (T z) =
      evaluate ι (PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q) (T z) at hgT
    change evaluate ι g z =
      evaluate ι (PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q) z at hgz
    rw [evaluate_add ι hι _ _ hzT, evaluate_mul ι hι _ _ hzT,
      evaluate_constant] at hgT
    rw [evaluate_add ι hι _ _ hzD, evaluate_mul ι hι _ _ hzD,
      evaluate_constant] at hgz
    rw [heinv z lam hzD hlam] at hgT
    have hprod : evaluate ι L.e z * evaluate ι q (T z) =
        evaluate ι L.e z * evaluate ι q z := by
      calc
        _ = evaluate ι g (T z) - coefficientMap ι (PowerSeries.constantCoeff g) := by
          rw [hgT]; ring
        _ = evaluate ι g z - coefficientMap ι (PowerSeries.constantCoeff g) := by
          rw [hinv z lam hzD hlam]
        _ = _ := by rw [hgz]; ring
    exact mul_left_cancel₀ hzE hprod
  have hcontT : ContinuousOn (fun z => evaluate ι q (T z)) D := by
    intro z hz
    have hzD : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_eq_norm] using hz
    have hzT := evaluate₂_norm_lt_one ι hι L.formalGroup hzD hlam.1
    exact ((hcontq (T z) hzT).comp (hcontF z lam hzD hlam)).continuousWithinAt
  have hcontQ : ContinuousOn (evaluate ι q) D := by
    intro z hz
    have hzD : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_eq_norm] using hz
    exact (hcontq z hzD).continuousWithinAt
  have hxD : x ∈ D := by simpa [D, Metric.mem_ball, dist_eq_norm] using hx
  exact (Set.EqOn.of_subset_closure hEq hcontT hcontQ (fun _ h => h.1) hdense) hxD


private theorem evaluate_continuousAt
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    ContinuousAt (evaluate ι g) x := by
  let r : ℝ := (‖x‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hs : ContinuousOn (evaluate ι g) (Metric.ball 0 r) := by
    unfold evaluate
    apply continuousOn_tsum (u := fun n : ℕ => r ^ n)
    · intro n
      exact ((continuous_const.mul (continuous_id.pow n))).continuousOn
    · exact summable_geometric_of_lt_one hr0 hr1
    · intro n z hz
      have hc : ‖coefficientMap ι (PowerSeries.coeff n g)‖ ≤ 1 := by
        rw [coefficientMap, RingHom.comp_apply, hι]
        exact (PowerSeries.coeff n g).property
      have hzr : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      calc
        ‖coefficientMap ι (PowerSeries.coeff n g) * z ^ n‖ =
            ‖coefficientMap ι (PowerSeries.coeff n g)‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
        _ ≤ 1 * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) _)
        _ ≤ r ^ n := by simpa using pow_le_pow_left₀ (norm_nonneg z) hzr n
  exact hs.continuousAt (Metric.isOpen_ball.mem_nhds (by
    simpa [Metric.mem_ball, dist_eq_norm] using hxr))

#print axioms evaluate_continuousAt

private theorem evaluate₂_continuousAt_left
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    {x y : C} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ContinuousAt (fun z => evaluate₂ ι F z y) x := by
  let r : ℝ := (‖x‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hgeom : Summable (fun ij : ℕ × ℕ => r ^ ij.1 * ‖y‖ ^ ij.2) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg y) hy)
      (fun i => pow_nonneg hr0 i) (fun j => pow_nonneg (norm_nonneg y) j)
  have hs : ContinuousOn (fun z => evaluate₂ ι F z y) (Metric.ball 0 r) := by
    unfold evaluate₂
    apply continuousOn_tsum (u := fun ij : ℕ × ℕ => r ^ ij.1 * ‖y‖ ^ ij.2)
    · intro ij
      exact ((continuous_const.mul (continuous_id.pow ij.1)).mul continuous_const).continuousOn
    · exact hgeom
    · intro ij z hz
      have hc : ‖coefficientMap ι
          (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F)‖ ≤ 1 := by
        rw [coefficientMap, RingHom.comp_apply, hι]
        exact (MvPowerSeries.coeff _ F).property
      have hzr : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      simp only [norm_mul, norm_pow]
      calc
        (‖coefficientMap ι
            (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F)‖ *
            ‖z‖ ^ ij.1) * ‖y‖ ^ ij.2 ≤
            (1 * ‖z‖ ^ ij.1) * ‖y‖ ^ ij.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) _))
            (pow_nonneg (norm_nonneg y) _)
        _ ≤ r ^ ij.1 * ‖y‖ ^ ij.2 := by
          simpa using mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg z) hzr _)
            (pow_nonneg (norm_nonneg y) _)
  exact hs.continuousAt (Metric.isOpen_ball.mem_nhds (by
    simpa [Metric.mem_ball, dist_eq_norm] using hxr))

#print axioms evaluate₂_continuousAt_left

private theorem dense_open_disc_away_from_finite
    {C : Type*} [NontriviallyNormedField C]
    (s : Set C) (hs : s.Finite) :
    Metric.ball (0 : C) 1 ⊆
      closure (Metric.ball (0 : C) 1 \ s) := by
  letI : ∀ x : C, Filter.NeBot (𝓝[≠] x) := fun _ => inferInstance
  have hd : Dense (sᶜ) := by
    simpa [Set.diff_eq] using (dense_univ.diff_finite hs)
  exact hd.open_subset_closure_inter Metric.isOpen_ball

#print axioms dense_open_disc_away_from_finite

private theorem left_unit_coeff
    {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 0 + Finsupp.single 1 n) F.series =
      if n = 1 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) F.left_unit
  simp only [PowerSeries.coeff_X] at h
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X] F.series) = _ at h
  have hs : MvPowerSeries.HasSubst ![(0 : PowerSeries R), PowerSeries.X] := by
    constructor
    · intro i
      fin_cases i
      · simp
      · change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries R))
        simp
    · intro d
      exact Set.toFinite _
  rw [MvPowerSeries.coeff_subst hs] at h
  have hp (d : Fin 2 →₀ ℕ) :
      d.prod (fun s k => ![(0 : PowerSeries R), PowerSeries.X] s ^ k) =
        (0 : PowerSeries R) ^ (d 0) * PowerSeries.X ^ (d 1) := by
    rw [Finsupp.prod_fintype]
    · simp [Fin.prod_univ_two]
    · intro i
      simp
  simp_rw [hp] at h
  have hc (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff (Finsupp.single () n)
        ((0 : PowerSeries R) ^ d 0 * PowerSeries.X ^ d 1) =
        if d 0 = 0 ∧ d 1 = n then 1 else 0 := by
    change PowerSeries.coeff n _ = _
    by_cases hd0 : d 0 = 0
    · simp [hd0, PowerSeries.coeff_X_pow, eq_comm]
    · simp [hd0]
  simp_rw [hc] at h
  have hd (d : Fin 2 →₀ ℕ) :
      d 0 = 0 ∧ d 1 = n ↔
        d = Finsupp.single 0 0 + Finsupp.single 1 n := by
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;> simp [h0, h1]
    · intro heq
      rw [heq]
      simp
  simp_rw [hd] at h
  rw [finsum_eq_single _ (Finsupp.single 0 0 + Finsupp.single 1 n)] at h
  · simpa using h
  · intro d hne
    have hne' : d ≠ Finsupp.single 1 n := by simpa using hne
    simp [hne']

private theorem evaluate₂_zero_left
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : FormalGroup (integers K)) {y : C} (hy : ‖y‖ < 1) :
    evaluate₂ ι F.series 0 y = y := by
  have hs := evaluation₂_summable ι hι F.series (x := (0 : C)) (y := y)
    (by norm_num) hy
  unfold evaluate₂
  rw [hs.tsum_prod]
  rw [tsum_eq_single 0]
  · simp_rw [left_unit_coeff F]
    simp
  · intro i hi
    simp [hi]

private theorem right_unit_coeff
    {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 0) F.series =
      if n = 1 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) F.right_unit
  simp only [PowerSeries.coeff_X] at h
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.subst ![PowerSeries.X, (0 : PowerSeries R)] F.series) = _ at h
  have hs : MvPowerSeries.HasSubst ![PowerSeries.X, (0 : PowerSeries R)] := by
    constructor
    · intro i
      fin_cases i
      · change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries R))
        simp
      · simp
    · intro d
      exact Set.toFinite _
  rw [MvPowerSeries.coeff_subst hs] at h
  have hp (d : Fin 2 →₀ ℕ) :
      d.prod (fun s k => ![PowerSeries.X, (0 : PowerSeries R)] s ^ k) =
        PowerSeries.X ^ d 0 * (0 : PowerSeries R) ^ d 1 := by
    rw [Finsupp.prod_fintype]
    · simp [Fin.prod_univ_two]
    · intro i
      simp
  simp_rw [hp] at h
  have hc (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff (Finsupp.single () n)
        (PowerSeries.X ^ d 0 * (0 : PowerSeries R) ^ d 1) =
        if d 0 = n ∧ d 1 = 0 then 1 else 0 := by
    change PowerSeries.coeff n _ = _
    by_cases hd1 : d 1 = 0
    · simp [hd1, PowerSeries.coeff_X_pow, eq_comm]
    · simp [hd1]
  simp_rw [hc] at h
  have hd (d : Fin 2 →₀ ℕ) :
      d 0 = n ∧ d 1 = 0 ↔
        d = Finsupp.single 0 n + Finsupp.single 1 0 := by
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;> simp [h0, h1]
    · intro heq
      rw [heq]
      simp
  simp_rw [hd] at h
  rw [finsum_eq_single _ (Finsupp.single 0 n + Finsupp.single 1 0)] at h
  · simpa using h
  · intro d hne
    have hne' : d ≠ Finsupp.single 0 n := by simpa using hne
    simp [hne']

private theorem evaluate₂_zero_right
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : FormalGroup (integers K)) {x : C} (hx : ‖x‖ < 1) :
    evaluate₂ ι F.series x 0 = x := by
  have hs := evaluation₂_summable ι hι F.series (x := x) (y := (0 : C))
    hx (by norm_num)
  unfold evaluate₂
  rw [hs.tsum_prod]
  have hinner (i : ℕ) :
      (∑' j : ℕ, coefficientMap ι
        (MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) F.series) *
          x ^ i * (0 : C) ^ j) =
      coefficientMap ι
        (MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 0) F.series) *
          x ^ i := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]
  simp_rw [hinner, right_unit_coeff F]
  simp

#print axioms right_unit_coeff
#print axioms evaluate₂_zero_right

#print axioms evaluate₂_zero_left

private theorem invariant_value_at_division_point
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (g : PowerSeries (integers K))
    (hinv : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x)
    {lam : C} (hlam : lam ∈ divisionPoints L ι) :
    evaluate ι g lam = evaluate ι g 0 := by
  simpa [evaluate₂_zero_left ι hι L.formalGroup hlam.1] using
    hinv 0 lam (by norm_num) hlam

#print axioms invariant_value_at_division_point

private theorem evaluate_zero_eq_constantCoeff
    {K C : Type*} [NormedField K] [IsUltrametricDist K] [NormedField C]
    (ι : K →+* C) (g : PowerSeries (integers K)) :
    evaluate ι g 0 = coefficientMap ι (PowerSeries.constantCoeff g) := by
  rw [evaluate, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

private theorem invariant_value_eq_constantCoeff
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (g : PowerSeries (integers K))
    (hinv : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x)
    {lam : C} (hlam : lam ∈ divisionPoints L ι) :
    evaluate ι g lam = coefficientMap ι (PowerSeries.constantCoeff g) := by
  rw [invariant_value_at_division_point ι hι L g hinv hlam,
    evaluate_zero_eq_constantCoeff]

#print axioms invariant_value_eq_constantCoeff

private theorem evaluate_norm_le
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K))
    (hg0 : PowerSeries.constantCoeff g = 0)
    {x : C} (hx : ‖x‖ < 1) : ‖evaluate ι g x‖ ≤ ‖x‖ := by
  let f := fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * x ^ n
  have hs : Summable f := evaluation_summable ι hι g hx
  have hbound (n : ℕ) : ‖f n‖ ≤ ‖x‖ := by
    cases n with
    | zero => simp [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
    | succ n =>
      have hc : ‖coefficientMap ι (PowerSeries.coeff (n + 1) g)‖ ≤ 1 := by
        rw [coefficientMap, RingHom.comp_apply, hι]
        exact (PowerSeries.coeff (n + 1) g).property
      change ‖coefficientMap ι (PowerSeries.coeff (n + 1) g) * x ^ (n + 1)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)
        _ ≤ ‖x‖ := by
          simp only [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg x)
            (pow_le_one₀ (norm_nonneg x) hx.le)
  exact le_of_tendsto' hs.hasSum.norm (fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
      (fun n _ => hbound n))

private theorem evaluate_endomorphism_norm_lt_one
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    {x : C} (hx : ‖x‖ < 1) : ‖evaluate ι L.e x‖ < 1 :=
  (evaluate_norm_le ι hι L.e L.constant_zero hx).trans_lt hx

#print axioms evaluate_endomorphism_norm_lt_one

private theorem coeff_mul_pow_eq_zero_of_lt
    {R : Type*} [CommRing R] (e t : PowerSeries R)
    (he0 : PowerSeries.constantCoeff e = 0)
    {k n : ℕ} (hkn : k < n) :
    PowerSeries.coeff k (e ^ n * t) = 0 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr he0)
  rw [hu, mul_pow]
  calc
    PowerSeries.coeff k ((PowerSeries.X ^ n * u ^ n) * t) =
        PowerSeries.coeff k (PowerSeries.X ^ n * (u ^ n * t)) := by ring
    _ = 0 := by
      simpa [hkn.not_ge] using PowerSeries.coeff_X_pow_mul' (u ^ n * t) n k

private theorem subst_of_iterated_constant_division
    {R : Type*} [CommRing R]
    (e : PowerSeries R) (he0 : PowerSeries.constantCoeff e = 0)
    (Inv : PowerSeries R → Prop)
    (hdivide : ∀ g, Inv g → ∃ q, Inv q ∧
      g = PowerSeries.C (PowerSeries.constantCoeff g) + e * q)
    (g : PowerSeries R) (hg : Inv g) :
    ∃ h : PowerSeries R, g = PowerSeries.subst e h := by
  let S := {g : PowerSeries R // Inv g}
  let step : S → S := fun s =>
    ⟨(hdivide s.1 s.2).choose, (hdivide s.1 s.2).choose_spec.1⟩
  let f : ℕ → S := fun n => step^[n] ⟨g, hg⟩
  have hf (n : ℕ) :
      (f n).1 = PowerSeries.C (PowerSeries.constantCoeff (f n).1) +
        e * (f (n + 1)).1 := by
    have hs := (hdivide (f n).1 (f n).2).choose_spec.2
    simpa [f, Function.iterate_succ_apply', step] using hs
  let c : ℕ → R := fun n => PowerSeries.constantCoeff (f n).1
  let H : ℕ → PowerSeries R :=
    fun n => PowerSeries.mk (fun k => c (n + k))
  have hshift (n : ℕ) :
      H n = PowerSeries.C (c n) + PowerSeries.X * H (n + 1) := by
    ext k
    cases k with
    | zero => simp [H, c]
    | succ k =>
      simp only [H, c, PowerSeries.coeff_mk, map_add,
        PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        PowerSeries.coeff_succ_X_mul]
      rw [show n + (k + 1) = n + 1 + k by omega]
  have hsubst (n : ℕ) :
      PowerSeries.subst e (H n) =
        PowerSeries.C (c n) + e * PowerSeries.subst e (H (n + 1)) := by
    rw [hshift, PowerSeries.subst_add
      (PowerSeries.HasSubst.of_constantCoeff_zero he0),
      PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero he0)]
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero he0)]
    change PowerSeries.subst e (PowerSeries.C (c n)) +
      e * PowerSeries.subst e (H (n + 1)) = _
    rw [PowerSeries.subst_C]
    rfl
  let δ : ℕ → PowerSeries R := fun n => (f n).1 - PowerSeries.subst e (H n)
  have hδ (n : ℕ) : δ n = e * δ (n + 1) := by
    dsimp [δ]
    rw [hf n, hsubst n]
    ring
  have hpow (n : ℕ) : δ 0 = e ^ n * δ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hδ n, pow_succ]
      ring
  have hzero : δ 0 = 0 := by
    apply PowerSeries.ext
    intro k
    rw [hpow (k + 1)]
    exact coeff_mul_pow_eq_zero_of_lt e (δ (k + 1)) he0 (Nat.lt_succ_self k)
  refine ⟨H 0, ?_⟩
  have hfirst : (f 0).1 = g := by simp [f]
  simpa [δ, hfirst] using sub_eq_zero.mp hzero

#print axioms subst_of_iterated_constant_division

private theorem coeff_pow_of_zero_constant
    {R : Type*} [CommRing R] (e : PowerSeries R)
    (he0 : PowerSeries.constantCoeff e = 0) (n : ℕ) :
    PowerSeries.coeff n (e ^ n) = (PowerSeries.coeff 1 e) ^ n := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr he0)
  have huc : PowerSeries.constantCoeff u = PowerSeries.coeff 1 e := by
    rw [hu, PowerSeries.coeff_one_mul]
    simp
  have hc : PowerSeries.coeff n (u ^ n * PowerSeries.X ^ n) =
      PowerSeries.constantCoeff (u ^ n) := by
    simpa using PowerSeries.coeff_mul_X_pow (u ^ n) n 0
  calc
    PowerSeries.coeff n (e ^ n) = PowerSeries.coeff n (u ^ n * PowerSeries.X ^ n) := by
      rw [hu, mul_pow, mul_comm (PowerSeries.X ^ n)]
    _ = PowerSeries.constantCoeff (u ^ n) := hc
    _ = (PowerSeries.coeff 1 e) ^ n := by rw [map_pow, huc]

private theorem coeff_pow_eq_zero_of_lt
    {R : Type*} [CommRing R] (e : PowerSeries R)
    (he0 : PowerSeries.constantCoeff e = 0)
    {n d : ℕ} (hnd : n < d) : PowerSeries.coeff n (e ^ d) = 0 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr he0)
  rw [hu, mul_pow, mul_comm (PowerSeries.X ^ d)]
  simpa [hnd.not_ge] using PowerSeries.coeff_mul_X_pow' (u ^ d) d n

private theorem subst_eq_zero_implies_zero
    {R : Type*} [CommRing R] [IsDomain R]
    (e h : PowerSeries R) (he0 : PowerSeries.constantCoeff e = 0)
    (he1 : PowerSeries.coeff 1 e ≠ 0)
    (hh : PowerSeries.subst e h = 0) : h = 0 := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hh
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero he0)] at hcoeff
    rw [finsum_eq_single _ n] at hcoeff
    · simp only [map_zero, coeff_pow_of_zero_constant e he0 n] at hcoeff
      have hpow : (PowerSeries.coeff 1 e) ^ n ≠ 0 := pow_ne_zero _ he1
      exact (mul_eq_zero.mp (by simpa only [smul_eq_mul] using hcoeff)).resolve_right hpow
    · intro d hd
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · simp [ih d hlt]
      · simp [coeff_pow_eq_zero_of_lt e he0 hgt]

private theorem subst_injective
    {R : Type*} [CommRing R] [IsDomain R]
    (e : PowerSeries R) (he0 : PowerSeries.constantCoeff e = 0)
    (he1 : PowerSeries.coeff 1 e ≠ 0) :
    Function.Injective (fun h : PowerSeries R => PowerSeries.subst e h) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply subst_eq_zero_implies_zero e (a - b) he0 he1
  rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero he0)]
  exact sub_eq_zero.mpr hab

private theorem lubinTate_subst_injective
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (π : LeanNTBench.LocalField.LubinTate.integers K) (hπ : Irreducible π)
    (L : LeanNTBench.LocalField.LubinTate.GroupData
      (LeanNTBench.LocalField.LubinTate.integers K) π) :
    Function.Injective (fun h : PowerSeries (LeanNTBench.LocalField.LubinTate.integers K) =>
      PowerSeries.subst L.e h) := by
  exact subst_injective L.e L.constant_zero (by simpa [L.linear] using hπ.ne_zero)

#print axioms subst_injective
#print axioms lubinTate_subst_injective

variable {C : Type*} [NormedField C] [IsUltrametricDist C]

private noncomputable def normBallIdeal (r : ℝ) : Ideal (integers C) :=
  if hr : 0 < r then
    { carrier := {x | ‖x‖ < r}
      zero_mem' := by simpa using hr
      add_mem' := by
        intro x y hx hy
        change ‖(x : C) + (y : C)‖ < r
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change ‖a * x‖ < r
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) a.property) hx }
  else ⊥

private theorem normBallIdeal_basis :
    (𝓝 (0 : integers C)).HasBasis (0 < ·)
      (fun r : ℝ => ((normBallIdeal (C := C) r : Ideal (integers C)) : Set (integers C))) := by
  refine (Metric.nhds_basis_ball (x := (0 : integers C))).congr
    (fun _ => Iff.rfl) ?_
  intro r hr
  ext x
  simp only [normBallIdeal, dif_pos hr, SetLike.mem_coe, Set.mem_setOf_eq,
    Metric.mem_ball]
  change dist (x : C) (0 : C) < r ↔ ‖(x : C)‖ < r
  simp [dist_eq_norm]

private noncomputable instance : IsLinearTopology (integers C) (integers C) :=
  IsLinearTopology.mk_of_hasBasis (integers C)
    (S := Ideal (integers C)) normBallIdeal_basis

private instance : IsUniformAddGroup (integers C) :=
  IsUniformAddGroup.comap (integers C).subtype.toAddMonoidHom

private instance [CompleteSpace C] : CompleteSpace (integers C) := by
  have hc : IsClosed ((integers C : Subring C) : Set C) := by
    change IsClosed {x : C | ‖x‖ ≤ 1}
    exact isClosed_le continuous_norm continuous_const
  exact hc.completeSpace_coe

private theorem coefficient_ring_map_continuous
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    Continuous (LeanNTBench.LocalField.normedIntegersMap ι hι) := by
  have hi : Isometry (LeanNTBench.LocalField.normedIntegersMap ι hι) := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (ι a.1) (ι b.1) = dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hι]
  exact hi.continuous

private theorem integer_algebra_continuous_smul
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [IsUltrametricDist C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    letI : Algebra (integers K) (integers C) :=
      (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
    ContinuousSMul (integers K) (integers C) := by
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  constructor
  have hc := coefficient_ring_map_continuous ι hι
  convert continuous_mul.comp (hc.fst'.prodMk continuous_snd) using 1

private theorem hasEval_integer_of_norm_lt_one
    {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    (x : integers C) (hx : ‖(x : C)‖ < 1) : PowerSeries.HasEval x := by
  change Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0)
  rw [tendsto_subtype_rng]
  convert tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx using 1

private theorem evaluate_eq_integer_eval₂
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K)) (x : integers C)
    (hx : ‖(x : C)‖ < 1) :
    evaluate ι g x =
      ((PowerSeries.eval₂
        (LeanNTBench.LocalField.normedIntegersMap ι hι) x g : integers C) : C) := by
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := coefficient_ring_map_continuous ι hι
  have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one x hx) g
  have he' := he.map (integers C).subtype
    (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
  have ht : HasSum
      (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * (x : C) ^ n)
      (((PowerSeries.eval₂ φ x g : integers C) : C)) := by
    convert he' using 1 <;> simp [φ, coefficientMap, LeanNTBench.LocalField.normedIntegersMap]
  unfold evaluate
  exact (evaluation_summable ι hι g hx).hasSum.unique ht

private theorem evaluate₂_eq_integer_eval₂
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    (x y : integers C) (hx : ‖(x : C)‖ < 1) (hy : ‖(y : C)‖ < 1) :
    evaluate₂ ι F x y =
      ((MvPowerSeries.eval₂
        (LeanNTBench.LocalField.normedIntegersMap ι hι) ![x, y] F : integers C) : C) := by
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := coefficient_ring_map_continuous ι hι
  have ha : MvPowerSeries.HasEval ![x, y] := by
    constructor
    · intro i
      fin_cases i
      · exact hasEval_integer_of_norm_lt_one x hx
      · exact hasEval_integer_of_norm_lt_one y hy
    · simp [Filter.cofinite_eq_bot]
  have he := MvPowerSeries.hasSum_eval₂ hφ ha F
  have he' := he.map (integers C).subtype
    (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
  have ht : HasSum
      (fun ij : ℕ × ℕ => coefficientMap ι
        (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F) *
          (x : C) ^ ij.1 * (y : C) ^ ij.2)
      (((MvPowerSeries.eval₂ φ ![x, y] F : integers C) : C)) := by
    have hs : HasSum
        ((fun d : Fin 2 →₀ ℕ => ((φ (MvPowerSeries.coeff d F) *
          d.prod (fun s e => ![x, y] s ^ e) : integers C) : C)) ∘
          (finTwoArrowEquiv' ℕ).symm)
        (((MvPowerSeries.eval₂ φ ![x, y] F : integers C) : C)) :=
      (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr he'
    convert hs using 1
    ext ij
    simp only [Function.comp_apply]
    rcases ij with ⟨i, j⟩
    have hindex : (finTwoArrowEquiv' ℕ).symm (i, j) =
        Finsupp.single 0 i + Finsupp.single 1 j := by
      ext k
      fin_cases k <;> simp [finTwoArrowEquiv'_symm_apply]
    rw [hindex]
    simp [finTwoArrowEquiv'_symm_apply, Finsupp.prod_fintype, Fin.prod_univ_two,
      coefficientMap, φ, LeanNTBench.LocalField.normedIntegersMap, mul_assoc]
  unfold evaluate₂
  exact (evaluation₂_summable ι hι F hx hy).hasSum.unique ht

private noncomputable def integerAeval
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (x : integers C) (hx : ‖(x : C)‖ < 1) :
    PowerSeries (integers K) →+* integers C := by
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  haveI : ContinuousSMul (integers K) (integers C) :=
    integer_algebra_continuous_smul ι hι
  exact (PowerSeries.aeval (hasEval_integer_of_norm_lt_one x hx)).toRingHom

private theorem evaluate_eq_integerAeval
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K)) (x : integers C)
    (hx : ‖(x : C)‖ < 1) :
    evaluate ι g x = ((integerAeval ι hι x hx g : integers C) : C) := by
  simpa [integerAeval, PowerSeries.coe_aeval] using
    evaluate_eq_integer_eval₂ ι hι g x hx

private noncomputable def integerMvAeval
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (x y : integers C) (hx : ‖(x : C)‖ < 1) (hy : ‖(y : C)‖ < 1) :
    MvPowerSeries (Fin 2) (integers K) →+* integers C := by
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  haveI : ContinuousSMul (integers K) (integers C) :=
    integer_algebra_continuous_smul ι hι
  have ha : MvPowerSeries.HasEval ![x, y] := by
    constructor
    · intro i
      fin_cases i
      · exact hasEval_integer_of_norm_lt_one x hx
      · exact hasEval_integer_of_norm_lt_one y hy
    · simp [Filter.cofinite_eq_bot]
  exact (MvPowerSeries.aeval ha).toRingHom

private theorem evaluate₂_eq_integerMvAeval
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K))
    (x y : integers C) (hx : ‖(x : C)‖ < 1) (hy : ‖(y : C)‖ < 1) :
    evaluate₂ ι F x y = ((integerMvAeval ι hι x y hx hy F : integers C) : C) := by
  simpa [integerMvAeval, MvPowerSeries.coe_aeval] using
    evaluate₂_eq_integer_eval₂ ι hι F x y hx hy

private theorem evaluate_zero_constant_norm_le
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K))
    (hg : PowerSeries.constantCoeff g = 0)
    {x : C} (hx : ‖x‖ < 1) : ‖evaluate ι g x‖ ≤ ‖x‖ := by
  let f := fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * x ^ n
  have hs : Summable f := evaluation_summable ι hι g hx
  have hbound (n : ℕ) : ‖f n‖ ≤ ‖x‖ := by
    cases n with
    | zero => simp [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
    | succ n =>
      have hc : ‖coefficientMap ι (PowerSeries.coeff (n + 1) g)‖ ≤ 1 := by
        rw [coefficientMap, RingHom.comp_apply, hι]
        exact (PowerSeries.coeff (n + 1) g).property
      change ‖coefficientMap ι (PowerSeries.coeff (n + 1) g) * x ^ (n + 1)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)
        _ ≤ ‖x‖ := by
          simp only [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg x)
            (pow_le_one₀ (norm_nonneg x) hx.le)
  exact le_of_tendsto' hs.hasSum.norm (fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
      (fun n _ => hbound n))

private theorem eval_subst_probe
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (f g : PowerSeries (integers K)) (hg : PowerSeries.constantCoeff g = 0)
    (x : integers C) (hx : ‖(x : C)‖ < 1) :
    evaluate ι (PowerSeries.subst g f) x = evaluate ι f (evaluate ι g x) := by
  letI : UniformSpace (integers K) := ⊥
  letI : TopologicalSpace (integers K) := ⊥
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := continuous_of_discreteTopology
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hlink (p : PowerSeries (integers K)) (z : integers C)
      (hz : ‖(z : C)‖ < 1) :
      ((PowerSeries.eval₂ φ z p : integers C) : C) = evaluate ι p z := by
    have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one z hz) p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n p) * (z : C) ^ n)
        ((PowerSeries.eval₂ φ z p : integers C) : C) := by
      convert he' using 1
    exact (evaluation_summable ι hι p hz).hasSum.unique ht |>.symm
  have hxnil : PowerSeries.HasEval x := hasEval_integer_of_norm_lt_one x hx
  have hs := MvPowerSeries.eval₂_subst
    (R := integers K) (S := integers K) (T := integers C)
    (a := fun _ : Unit => (g : MvPowerSeries Unit (integers K)))
    hsub.const (PowerSeries.hasEval hxnil) f
  change PowerSeries.eval₂ φ x (PowerSeries.subst g f) =
    PowerSeries.eval₂ φ (PowerSeries.eval₂ φ x g) f at hs
  have hy : ‖((PowerSeries.eval₂ φ x g : integers C) : C)‖ < 1 := by
    rw [hlink g x hx]
    exact (evaluate_zero_constant_norm_le ι hι g hg hx).trans_lt hx
  rw [← hlink (PowerSeries.subst g f) x hx,
    ← hlink g x hx,
    ← hlink f (PowerSeries.eval₂ φ x g) hy]
  exact congrArg (fun a : integers C => (a : C)) hs

private theorem formal_endomorphism_eval_probe
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (x y : integers C) (hx : ‖(x : C)‖ < 1) (hy : ‖(y : C)‖ < 1) :
    evaluate ι L.e (evaluate₂ ι L.formalGroup.series x y) =
      evaluate₂ ι L.formalGroup.series (evaluate ι L.e x) (evaluate ι L.e y) := by
  letI : UniformSpace (integers K) := ⊥
  letI : TopologicalSpace (integers K) := ⊥
  letI : Algebra (integers K) (integers C) :=
    (LeanNTBench.LocalField.normedIntegersMap ι hι).toAlgebra
  let φ := LeanNTBench.LocalField.normedIntegersMap ι hι
  have hφ : Continuous φ := continuous_of_discreteTopology
  have hxy : MvPowerSeries.HasEval ![x, y] := by
    constructor
    · intro i
      fin_cases i
      · exact hasEval_integer_of_norm_lt_one x hx
      · exact hasEval_integer_of_norm_lt_one y hy
    · simp [Filter.cofinite_eq_bot]
  have hlink1 (p : PowerSeries (integers K)) (z : integers C)
      (hz : ‖(z : C)‖ < 1) :
      ((PowerSeries.eval₂ φ z p : integers C) : C) = evaluate ι p z := by
    have he := PowerSeries.hasSum_eval₂ hφ (hasEval_integer_of_norm_lt_one z hz) p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n p) * (z : C) ^ n)
        ((PowerSeries.eval₂ φ z p : integers C) : C) := by
      convert he' using 1
    exact (evaluation_summable ι hι p hz).hasSum.unique ht |>.symm
  have hlink2 (p : MvPowerSeries (Fin 2) (integers K))
      (z w : integers C) (hz : ‖(z : C)‖ < 1) (hw : ‖(w : C)‖ < 1) :
      ((MvPowerSeries.eval₂ φ ![z, w] p : integers C) : C) = evaluate₂ ι p z w := by
    have ha : MvPowerSeries.HasEval ![z, w] := by
      constructor
      · intro i
        fin_cases i
        · exact hasEval_integer_of_norm_lt_one z hz
        · exact hasEval_integer_of_norm_lt_one w hw
      · simp [Filter.cofinite_eq_bot]
    have he := MvPowerSeries.hasSum_eval₂ hφ ha p
    have he' := he.map (integers C).subtype
      (continuous_subtype_val : Continuous (fun a : integers C => (a : C)))
    have ht : HasSum
        (fun ij : ℕ × ℕ => coefficientMap ι
          (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) p) *
            (z : C) ^ ij.1 * (w : C) ^ ij.2)
        ((MvPowerSeries.eval₂ φ ![z, w] p : integers C) : C) := by
      have hs : HasSum
          ((fun d : Fin 2 →₀ ℕ => ((φ (MvPowerSeries.coeff d p) *
            d.prod (fun s e => ![z, w] s ^ e) : integers C) : C)) ∘
            (finTwoArrowEquiv' ℕ).symm)
          (((MvPowerSeries.eval₂ φ ![z, w] p : integers C) : C)) :=
        (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr he'
      convert hs using 1
      ext ij
      simp only [Function.comp_apply]
      rcases ij with ⟨i, j⟩
      have hindex : (finTwoArrowEquiv' ℕ).symm (i, j) =
          Finsupp.single 0 i + Finsupp.single 1 j := by
        ext k
        fin_cases k <;> simp [finTwoArrowEquiv'_symm_apply]
      rw [hindex]
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, coefficientMap,
        φ, LeanNTBench.LocalField.normedIntegersMap, mul_assoc]
    exact (evaluation₂_summable ι hι p hz hw).hasSum.unique ht |>.symm
  have heq := congrArg (MvPowerSeries.eval₂ φ ![x, y]) L.endomorphism
  have hF : MvPowerSeries.HasSubst
      (fun _ : Unit => L.formalGroup.series) := by
    constructor
    · intro _
      rw [L.formalGroup.zero_constant]
      exact IsNilpotent.zero
    · intro _
      exact Set.toFinite _
  have hX (i : Fin 2) : MvPowerSeries.HasSubst
      (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin 2) (integers K))) := by
    constructor
    · intro _
      simp
    · intro _
      exact Set.toFinite _
  have hIn (i : Fin 2) : MvPowerSeries.constantCoeff (inVariable i L.e) = 0 := by
    exact MvPowerSeries.constantCoeff_subst_eq_zero (hX i)
      (by intro _; simp) L.constant_zero
  have hG : MvPowerSeries.HasSubst
      (![inVariable (0 : Fin 2) L.e, inVariable (1 : Fin 2) L.e] :
        Fin 2 → MvPowerSeries (Fin 2) (integers K)) := by
    constructor
    · intro i
      fin_cases i
      · change IsNilpotent (MvPowerSeries.constantCoeff (inVariable 0 L.e))
        refine ⟨1, ?_⟩
        simpa using hIn 0
      · change IsNilpotent (MvPowerSeries.constantCoeff (inVariable 1 L.e))
        refine ⟨1, ?_⟩
        simpa using hIn 1
    · intro _
      exact Set.toFinite _
  change MvPowerSeries.eval₂ (algebraMap (integers K) (integers C)) ![x, y]
      (MvPowerSeries.subst (fun _ : Unit => L.formalGroup.series) L.e) =
    MvPowerSeries.eval₂ (algebraMap (integers K) (integers C)) ![x, y]
      (MvPowerSeries.subst ![inVariable 0 L.e, inVariable 1 L.e]
        L.formalGroup.series) at heq
  have hleft := MvPowerSeries.eval₂_subst hF hxy L.e
  have hright := MvPowerSeries.eval₂_subst
    (a := ![inVariable 0 L.e, inVariable 1 L.e]) (b := ![x, y])
    hG hxy L.formalGroup.series
  rw [hleft, hright] at heq
  have hinEval (i : Fin 2) :
      MvPowerSeries.eval₂ φ ![x, y] (inVariable i L.e) =
        PowerSeries.eval₂ φ (![x, y] i) L.e := by
    have h := MvPowerSeries.eval₂_subst
      (a := fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin 2) (integers K)))
      (b := ![x, y]) (hX i) hxy L.e
    simpa [inVariable, MvPowerSeries.eval₂_X, PowerSeries.eval₂] using h
  have hmain :
      PowerSeries.eval₂ φ (MvPowerSeries.eval₂ φ ![x, y] L.formalGroup.series) L.e =
        MvPowerSeries.eval₂ φ
          ![PowerSeries.eval₂ φ x L.e, PowerSeries.eval₂ φ y L.e]
          L.formalGroup.series := by
    have hargs :
        (fun s : Fin 2 => MvPowerSeries.eval₂ φ ![x, y]
          (![inVariable 0 L.e, inVariable 1 L.e] s)) =
        ![PowerSeries.eval₂ φ x L.e, PowerSeries.eval₂ φ y L.e] := by
      funext i
      fin_cases i
      · simpa using hinEval 0
      · simpa using hinEval 1
    change MvPowerSeries.eval₂ φ
        (fun _ : Unit => MvPowerSeries.eval₂ φ ![x, y] L.formalGroup.series) L.e =
      MvPowerSeries.eval₂ φ
        (fun s : Fin 2 => MvPowerSeries.eval₂ φ ![x, y]
          (![inVariable 0 L.e, inVariable 1 L.e] s))
        L.formalGroup.series at heq
    rw [hargs] at heq
    exact heq
  let zF : integers C := MvPowerSeries.eval₂ φ ![x, y] L.formalGroup.series
  let zx : integers C := PowerSeries.eval₂ φ x L.e
  let zy : integers C := PowerSeries.eval₂ φ y L.e
  have hzF : ‖(zF : C)‖ < 1 := by
    rw [hlink2 L.formalGroup.series x y hx hy]
    exact evaluate₂_norm_lt_one ι hι L.formalGroup hx hy
  have hzx : ‖(zx : C)‖ < 1 := by
    rw [hlink1 L.e x hx]
    exact (evaluate_zero_constant_norm_le ι hι L.e L.constant_zero hx).trans_lt hx
  have hzy : ‖(zy : C)‖ < 1 := by
    rw [hlink1 L.e y hy]
    exact (evaluate_zero_constant_norm_le ι hι L.e L.constant_zero hy).trans_lt hy
  have hcast := congrArg (fun z : integers C => (z : C)) hmain
  change ((PowerSeries.eval₂ φ zF L.e : integers C) : C) =
    ((MvPowerSeries.eval₂ φ ![zx, zy] L.formalGroup.series : integers C) : C) at hcast
  rw [hlink1 L.e zF hzF, hlink2 L.formalGroup.series zx zy hzx hzy] at hcast
  rw [hlink2 L.formalGroup.series x y hx hy,
    hlink1 L.e x hx, hlink1 L.e y hy] at hcast
  exact hcast

private theorem formal_endomorphism_evaluate
    {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    {x y : C} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    evaluate ι L.e (evaluate₂ ι L.formalGroup.series x y) =
      evaluate₂ ι L.formalGroup.series (evaluate ι L.e x) (evaluate ι L.e y) := by
  let xx : integers C := ⟨x, hx.le⟩
  let yy : integers C := ⟨y, hy.le⟩
  exact formal_endomorphism_eval_probe ι hι L xx yy hx hy

#print axioms formal_endomorphism_eval_probe
#print axioms formal_endomorphism_evaluate

private theorem endomorphism_translation
    {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    {π : integers K} (L : GroupData (integers K) π)
    (x lam : C) (hx : ‖x‖ < 1) (hlam : lam ∈ divisionPoints L ι) :
    evaluate ι L.e (evaluate₂ ι L.formalGroup.series x lam) =
      evaluate ι L.e x := by
  rw [formal_endomorphism_evaluate ι hι L hx hlam.1, hlam.2]
  exact evaluate₂_zero_right ι hι L.formalGroup
    (evaluate_endomorphism_norm_lt_one ι hι L hx)

#print axioms endomorphism_translation

private theorem second_assertion_of_endomorphism_translation
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (htrans : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι L.e (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι L.e x) :
    ∀ g : PowerSeries (integers K),
      (∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
        evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x) →
      ∃! h : PowerSeries (integers K), g = PowerSeries.subst L.e h := by
  let Inv : PowerSeries (integers K) → Prop := fun g =>
    ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x
  have hdivide : ∀ g, Inv g → ∃ q, Inv q ∧
      g = PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q := by
    intro g hg
    have hvalue : ∀ lam ∈ divisionPoints L ι, evaluate ι g lam =
        coefficientMap ι (PowerSeries.constantCoeff g) := by
      intro lam hlam
      exact invariant_value_eq_constantCoeff ι hι L g hg hlam
    obtain ⟨q, hq⟩ :=
      equal_division_values_implies_divisibility ι hι π hπ L g hvalue
    have hfactor : g = PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q := by
      calc
        g = PowerSeries.C (PowerSeries.constantCoeff g) +
            (g - PowerSeries.C (PowerSeries.constantCoeff g)) := by ring
        _ = PowerSeries.C (PowerSeries.constantCoeff g) + L.e * q := by rw [hq]
    refine ⟨q, ?_, hfactor⟩
    exact invariant_quotient ι hι π hπ L g q hfactor hg htrans
      (fun x hx => evaluate_continuousAt ι hι q hx)
      (fun x lam hx hlam => evaluate₂_continuousAt_left ι hι L.formalGroup.series
        hx hlam.1)
  intro g hg
  obtain ⟨h, hh⟩ := subst_of_iterated_constant_division L.e L.constant_zero
    Inv hdivide g hg
  refine ⟨h, hh, ?_⟩
  intro h' hh'
  exact lubinTate_subst_injective π hπ L (hh'.symm.trans hh)

#print axioms second_assertion_of_endomorphism_translation

/-- Assemble both assertions using the proved analytic endomorphism identity. -/
private theorem exercise_5_1_of_endomorphism_translation
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π)
    (htrans : ∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
      evaluate ι L.e (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι L.e x) :
    (∀ g : PowerSeries (integers K),
      (∀ lam ∈ divisionPoints L ι, evaluate ι g lam = 0) → L.e ∣ g) ∧
    (∀ g : PowerSeries (integers K),
      (∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
        evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x) →
      ∃! h : PowerSeries (integers K), g = PowerSeries.subst L.e h) := by
  exact ⟨actual_remainder_zero ι hι π hπ L,
    second_assertion_of_endomorphism_translation K C ι hι π hπ L htrans⟩

#print axioms exercise_5_1_of_endomorphism_translation

/-- Neukirch V.5 Exercise 1. -/
theorem exercise_5_1
    (K C : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [LocallyCompactSpace K]
    [IsDiscreteValuationRing (integers K)]
    [Finite (IsLocalRing.ResidueField (integers K))]
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (π : integers K) (hπ : Irreducible π)
    (L : GroupData (integers K) π) :
    (∀ g : PowerSeries (integers K),
      (∀ lam ∈ divisionPoints L ι, evaluate ι g lam = 0) → L.e ∣ g) ∧
    (∀ g : PowerSeries (integers K),
      (∀ (x lam : C), ‖x‖ < 1 → lam ∈ divisionPoints L ι →
        evaluate ι g (evaluate₂ ι L.formalGroup.series x lam) = evaluate ι g x) →
      ∃! h : PowerSeries (integers K), g = PowerSeries.subst L.e h) := by
  exact exercise_5_1_of_endomorphism_translation K C ι hι π hπ L
    (endomorphism_translation ι hι L)

#print axioms exercise_5_1

end
end Neukirch_ANT_V_5_Ex1
