/- @problem
id:          NT-0354
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 2.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_2_Ex2.lean
status:      in-review
targets:     exercise_2_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/363
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.NumberField.AdeleBaseChange
import Common.NumberField.IdeleAbsNorm
import Common.LocalClassField.ConcreteSeparableNormValuation
import Common.NumberField.FiniteLocalUnits
import Common.NumberField.AdicCompletionBaseChange
import Common.NumberField.IdeleIdeal
import Common.NumberField.LocalCompletionNorm
import Common.NumberField.IdeleNorm
import Common.LocalClassField.ConcreteValuedAdicComplete
import Common.LocalClassField.ConcreteDVFFiniteExtensionUniqueness
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.Order.Hom.Units

namespace Neukirch_ANT_VI_2_Ex2
namespace Neukirch.Chapter6.Exercises

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.NumberField
open scoped WithZero

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

private instance : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
  (LeanNTBench.NumberField.adicCompletionComap (K := K) (L := L) v w).toAlgebra

private instance : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
  continuousSMul_of_algebraMap _ _ UniformSpace.Completion.continuous_map

private instance : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  exact (LeanNTBench.NumberField.adicCompletionComap_algebraMap
    (K := K) (L := L) v w x).symm

private theorem finprod_over_fibers {α β M : Type*} [DecidableEq β] [CommMonoid M]
    (f : α → β) (g : α → M) (hg : Function.HasFiniteMulSupport g) :
    (∏ᶠ b : β, ∏ᶠ a : {a : α // f a = b}, g a.1) = ∏ᶠ a : α, g a := by
  have hfiber (b : β) :
      (∏ᶠ a : {a : α // f a = b}, g a.1) =
        ∏ a ∈ hg.toFinset with f a = b, g a := by
    rw [finprod_subtype_eq_finprod_cond]
    exact finprod_mem_eq_prod_filter g {a | f a = b} hg
  simp_rw [hfiber]
  rw [finprod_prod_filter]
  exact (finprod_eq_finset_prod_of_mulSupport_subset g (by
    intro a ha
    exact hg.mem_toFinset.mpr ha)).symm

private theorem zpow_finset_sum {α M : Type*} [DecidableEq α] [CommGroup M]
    (s : Finset α) (a : M) (f : α → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih => simp [his, ih, zpow_add]

private theorem orderMonoidIso_mulInt_apply_one
    (e : Multiplicative ℤ ≃*o Multiplicative ℤ) :
    e (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
  have h := e.toOrderIso.map_succ (1 : Multiplicative ℤ)
  have hs : Order.succ (1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 := by
    change Order.succ (0 : ℤ) = 1
    norm_num
  change e (Order.succ 1) = Order.succ (e 1) at h
  rw [hs] at h
  have he : e (1 : Multiplicative ℤ) = 1 := e.map_one
  rw [he, hs] at h
  exact h

private theorem orderMonoidIso_mulInt_eq_id
    (e : Multiplicative ℤ ≃*o Multiplicative ℤ) (x : Multiplicative ℤ) : e x = x := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hg := orderMonoidIso_mulInt_apply_one e
  have hp : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
    rw [← Int.ofAdd_mul]
    simp
  rw [← hp, map_zpow, hg]

private theorem orderMonoidIso_mulIntZero_eq_id
    (e : ℤᵐ⁰ ≃*o ℤᵐ⁰) (x : ℤᵐ⁰) : e x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    let u : (ℤᵐ⁰)ˣ := (OrderMonoidIso.unitsWithZero (α := Multiplicative ℤ)).symm a
    have hu : (u : ℤᵐ⁰) = (a : ℤᵐ⁰) := by
      exact (WithZero.coe_unitsWithZeroEquiv_eq_units_val u).symm
    let em : Multiplicative ℤ ≃*o Multiplicative ℤ :=
      (OrderMonoidIso.unitsWithZero (α := Multiplicative ℤ)).symm.trans
        (OrderMonoidIso.unitsCongr e) |>.trans
          (OrderMonoidIso.unitsWithZero (α := Multiplicative ℤ))
    have hm := orderMonoidIso_mulInt_eq_id em a
    change (WithZero.unitsWithZeroEquiv ((OrderMonoidIso.unitsCongr e) u)) = a at hm
    have hv := WithZero.coe_unitsWithZeroEquiv_eq_units_val ((OrderMonoidIso.unitsCongr e) u)
    rw [hm, ← hu] at hv
    simpa [OrderMonoidIso.unitsCongr] using hv.symm

private theorem log_eq_unzero (y : ℤᵐ⁰) (hy : y ≠ 0) :
    WithZero.log y = (WithZero.unzero hy).toAdd := by
  lift y to Multiplicative ℤ using hy
  rfl

private def subringEquivOfEq {R : Type*} [CommRing R]
    (S T : Subring R) (h : S = T) : S ≃+* T :=
  RingEquiv.ofBijective (Subring.inclusion (le_of_eq h)) (by
    constructor
    · exact Subring.inclusion_injective _
    · intro x
      refine ⟨⟨x.1, ?_⟩, Subtype.ext rfl⟩
      rw [h]
      exact x.2)

private instance : ValuativeRel (v.adicCompletion K) :=
  ValuativeRel.ofValuation (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)

private instance : IsValuativeTopology (v.adicCompletion K) := by
  letI : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
    Valuation.Compatible.ofValuation _
  apply IsValuativeTopology.of_zero
  intro s
  simpa only [sub_zero] using
    (Valued.mem_nhds_zero (R := v.adicCompletion K) (Γ₀ := ℤᵐ⁰) (s := s)).trans
      (by simpa only [sub_zero] using
        (Valuation.exists_setOf_restrict_le_iff
          (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) 0 s))

private instance : LocallyCompactSpace (v.adicCompletion K) := by
  letI : NormedField (v.adicCompletion K) :=
    _root_.NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion K v
  haveI : CompactSpace (Valued.integer (v.adicCompletion K)) := by
    haveI : Finite (Valued.ResidueField (v.adicCompletion K)) := by
      change Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
      infer_instance
    haveI : CompleteSpace (Valued.integer (v.adicCompletion K)) :=
      (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
    haveI : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) := by
      change IsDiscreteValuationRing (v.adicCompletionIntegers K)
      infer_instance
    exact Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  haveI : ProperSpace (v.adicCompletion K) :=
    Valued.integer.properSpace_iff_compactSpace_integer.mpr inferInstance
  infer_instance

private instance : IsNonarchimedeanLocalField (v.adicCompletion K) := by
  letI : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
    Valuation.Compatible.ofValuation _
  haveI : ValuativeRel.IsNontrivial (v.adicCompletion K) :=
    (ValuativeRel.isNontrivial_iff_isNontrivial
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mpr inferInstance
  exact {}

private theorem local_v_eq_log (x : (v.adicCompletion K)ˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v (v.adicCompletion K) (Additive.ofMul x) =
      WithZero.log (Valued.v (x : v.adicCompletion K)) := by
  let ν : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation _
  let eVal : (MonoidWithZeroHom.ValueGroup₀ ν) ≃*o ℤᵐ⁰ :=
    { toMulEquiv := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt ν
      map_le_map_iff' := fun {_ _} =>
        (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono ν).le_iff_le }
  let e : ℤᵐ⁰ ≃*o ℤᵐ⁰ :=
    eVal.symm.trans ((ValuativeRel.ValueGroupWithZero.orderMonoidIso ν).symm.trans
      (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (v.adicCompletion K)))
  have he := orderMonoidIso_mulIntZero_eq_id e (Valued.v (x : v.adicCompletion K))
  have hval : eVal (ν.restrict (x : v.adicCompletion K)) = Valued.v (x : v.adicCompletion K) := by
    exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (valuedAdicCompletion_surjective K v) _
  have hab : (ValuativeRel.ValueGroupWithZero.orderMonoidIso ν)
      (ValuativeRel.valuation (v.adicCompletion K) (x : v.adicCompletion K)) =
        ν.restrict (x : v.adicCompletion K) := by
    exact ValuativeRel.ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀ ν _
  simp only [e, OrderMonoidIso.trans_apply, OrderMonoidIso.symm_apply_apply,
    ← hval, ← hab] at he
  rw [hab, hval] at he
  rw [← he]
  unfold LocalFieldTheory.IsNonarchimedeanLocalField.v
  exact (log_eq_unzero _ (by simp)).symm

private theorem abstractIntegers_eq :
    (ValuativeRel.valuation (v.adicCompletion K)).valuationSubring =
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).valuationSubring := by
  letI : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
    Valuation.Compatible.ofValuation _
  exact (Valuation.isEquiv_iff_valuationSubring
    (ValuativeRel.valuation (v.adicCompletion K))
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mp
    (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))

private instance abstractHasExtension :
    (ValuativeRel.valuation (v.adicCompletion K)).HasExtension
      (ValuativeRel.valuation (w.adicCompletion L)) := by
  apply Valuation.HasExtension.ofComapInteger
  change Subring.comap (algebraMap (v.adicCompletion K) (w.adicCompletion L))
      (ValuativeRel.valuation (w.adicCompletion L)).valuationSubring.toSubring =
    (ValuativeRel.valuation (v.adicCompletion K)).valuationSubring.toSubring
  rw [abstractIntegers_eq K v, abstractIntegers_eq L w]
  ext x
  change Valued.v (LeanNTBench.NumberField.adicCompletionComap
    (K := K) (L := L) v w x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [LeanNTBench.NumberField.valued_adicCompletionComap]
  exact pow_le_one_iff_of_nonneg (by simp : (0 : ℤᵐ⁰) ≤ Valued.v x)
    (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot)

private instance localHasExtension :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).HasExtension
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change Valued.v (LeanNTBench.NumberField.adicCompletionComap
    (K := K) (L := L) v w x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [LeanNTBench.NumberField.valued_adicCompletionComap]
  exact pow_le_one_iff_of_nonneg (by simp : (0 : ℤᵐ⁰) ≤ Valued.v x)
    (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot)

private instance abstractIntegralClosure :
    IsIntegralClosure
      (ValuativeRel.valuation (w.adicCompletion L)).integer
      (ValuativeRel.valuation (v.adicCompletion K)).integer
      (w.adicCompletion L) := by
  change IsIntegralClosure
    (ValuativeRel.valuation (w.adicCompletion L)).valuationSubring
    (ValuativeRel.valuation (v.adicCompletion K)).valuationSubring
    (w.adicCompletion L)
  rw [abstractIntegers_eq K v, abstractIntegers_eq L w]
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF (v.adicCompletion K) :=
    ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  let E : ValuationTheory.DiscreteValuationField.CompleteDVF (w.adicCompletion L) :=
    ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  letI : F.valuation.HasExtension E.valuation := localHasExtension K L v w
  letI : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  letI : PerfectField (v.adicCompletion K) := inferInstance
  letI : Algebra.IsSeparable (v.adicCompletion K) (w.adicCompletion L) := inferInstance
  exact ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable F E

private theorem local_residue_finrank_eq_inertia :
    Module.finrank
      (IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion K)).integer)
      (IsLocalRing.ResidueField (ValuativeRel.valuation (w.adicCompletion L)).integer) =
        v.asIdeal.inertiaDeg w.asIdeal := by
  have hiK : (ValuativeRel.valuation (v.adicCompletion K)).integer =
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).integer := by
    ext a
    exact (congrArg (fun s : ValuationSubring (v.adicCompletion K) => a ∈ s)
      (abstractIntegers_eq K v)).to_iff
  have hiL : (ValuativeRel.valuation (w.adicCompletion L)).integer =
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).integer := by
    ext a
    exact (congrArg (fun s : ValuationSubring (w.adicCompletion L) => a ∈ s)
      (abstractIntegers_eq L w)).to_iff
  rw [Ideal.inertiaDeg_algebraMap]
  let A := (𝓞 K) ⧸ v.asIdeal
  let B := (𝓞 L) ⧸ w.asIdeal
  let C := IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion K)).integer
  let D := IsLocalRing.ResidueField (ValuativeRel.valuation (w.adicCompletion L)).integer
  have hA : Nat.card A = Nat.card C := by
    let e := IsLocalRing.ResidueField.mapEquiv
      (subringEquivOfEq _ _ hiK)
    exact (Nat.card_congr (quotientEquivResidueField K v).toEquiv).trans
      (Nat.card_congr e.toEquiv).symm
  have hB : Nat.card B = Nat.card D := by
    let e := IsLocalRing.ResidueField.mapEquiv
      (subringEquivOfEq _ _ hiL)
    exact (Nat.card_congr (quotientEquivResidueField L w).toEquiv).trans
      (Nat.card_congr e.toEquiv).symm
  letI : Field A := Ideal.Quotient.field v.asIdeal
  have hglobal : Nat.card B = Nat.card A ^ Module.finrank A B :=
    Module.natCard_eq_pow_finrank (K := A) (V := B)
  have hlocal : Nat.card D = Nat.card C ^ Module.finrank C D :=
    Module.natCard_eq_pow_finrank (K := C) (V := D)
  apply Nat.pow_right_injective (show 2 ≤ Nat.card C from Finite.one_lt_card)
  calc
    Nat.card C ^ Module.finrank C D = Nat.card D := hlocal.symm
    _ = Nat.card B := hB.symm
    _ = Nat.card A ^ Module.finrank A B := hglobal
    _ = Nat.card C ^ Module.finrank A B := by rw [hA]

private theorem localCompletionNorm_order (x : (w.adicCompletion L)ˣ) :
    completionOrder (𝓞 K) K v
        (LeanNTBench.NumberField.localCompletionNorm K L v w x : v.adicCompletion K) =
      (v.asIdeal.inertiaDeg w.asIdeal : ℤ) *
        completionOrder (𝓞 L) L w (x : w.adicCompletion L) := by
  letI : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  letI : PerfectField (v.adicCompletion K) := inferInstance
  letI : Algebra.IsSeparable (v.adicCompletion K) (w.adicCompletion L) := inferInstance
  have h := LocalClassFieldTheory.v_normUnits_eq_residue_finrank_mul_of_isSeparable
    (v.adicCompletion K) (w.adicCompletion L) x
  rw [local_v_eq_log K v, local_v_eq_log L w,
    local_residue_finrank_eq_inertia K L v w] at h
  change - WithZero.log (Valued.v
      (LeanNTBench.NumberField.localCompletionNorm K L v w x : v.adicCompletion K)) =
    (v.asIdeal.inertiaDeg w.asIdeal : ℤ) *
      - WithZero.log (Valued.v (x : w.adicCompletion L))
  rw [mul_neg]
  exact congrArg Neg.neg h

private theorem finiteIdeleAt_coe
    (a : IdeleGroup (𝓞 L) L) :
    ((finiteIdeleAt L w a : (w.adicCompletion L)ˣ) : w.adicCompletion L) =
      (a : AdeleRing (𝓞 L) L).2 w := by
  rfl

private theorem ideleNorm_component
    (a : IdeleGroup (𝓞 L) L) :
    ((ideleNorm K L a : AdeleRing (𝓞 K) K).2 v) =
      (finiteIdeleNormAt K L v a : v.adicCompletion K) := by
  rfl

private theorem completionOrder_units_prod {ι : Type*} (s : Finset ι)
    (f : ι → (v.adicCompletion K)ˣ) :
    completionOrder (𝓞 K) K v ((∏ i ∈ s, f i : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      ∑ i ∈ s, completionOrder (𝓞 K) K v (f i : v.adicCompletion K) := by
  classical
  induction s using Finset.induction with
  | empty => simp [completionOrder]
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    have hn : Valued.v
        (((∏ j ∈ s, f j : (v.adicCompletion K)ˣ) : v.adicCompletion K)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    change - WithZero.log (Valued.v
        ((f i : v.adicCompletion K) * ((∏ j ∈ s, f j : (v.adicCompletion K)ˣ) : v.adicCompletion K))) = _
    rw [map_mul, WithZero.log_mul
      ((Valuation.ne_zero_iff _).2 (Units.ne_zero _)) hn, neg_add]
    exact congrArg (fun z : ℤ => - WithZero.log (Valued.v (f i : v.adicCompletion K)) + z) ih

private noncomputable instance fiberFintype :
    Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} :=
  (finite_under_fibre (A := 𝓞 K) (B := 𝓞 L) v).fintype

private theorem ideleNorm_order (a : IdeleGroup (𝓞 L) L) :
    ideleOrder (𝓞 K) K (ideleNorm K L a) v =
      ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
        (v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) * ideleOrder (𝓞 L) L a w.1 := by
  classical
  rw [ideleOrder, ideleNorm_component]
  unfold finiteIdeleNormAt
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [completionOrder_units_prod K v]
  apply Finset.sum_congr rfl
  intro w hw
  letI : w.1.asIdeal.LiesOver v.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
  simpa only [MonoidHom.comp_apply, finiteIdeleAt_coe, ideleOrder] using
    localCompletionNorm_order K L v w.1 (finiteIdeleAt L w.1 a)

namespace Probe354

private theorem zpow_mul_nat (a : ℝ) (ha : a ≠ 0) (m : ℤ) (n : ℕ) :
    a ^ (m * n) = (a ^ m) ^ n := by
  let u : ℝˣ := Units.mk0 a ha
  have h := zpow_mul u m (n : ℤ)
  have h' := congrArg (Units.coeHom ℝ) h
  change (Units.coeHom ℝ) (u ^ (m * n)) =
    (Units.coeHom ℝ) ((u ^ m) ^ (n : ℤ)) at h'
  rw [map_zpow, map_zpow, map_zpow, zpow_natCast] at h'
  simpa only [Units.coeHom_apply, Units.val_mk0] using h'

private theorem pow_zpow_comm (a : ℝ) (ha : a ≠ 0) (m : ℕ) (n : ℤ) :
    (a ^ m) ^ n = (a ^ n) ^ m := by
  let u : ℝˣ := Units.mk0 a ha
  have h := zpow_comm u (m : ℤ) n
  have h' := congrArg (Units.coeHom ℝ) h
  change (Units.coeHom ℝ) ((u ^ (m : ℤ)) ^ n) =
    (Units.coeHom ℝ) ((u ^ n) ^ (m : ℤ)) at h'
  rw [map_zpow, map_zpow, map_zpow, map_zpow, zpow_natCast, zpow_natCast] at h'
  simpa only [Units.coeHom_apply, Units.val_mk0] using h'

variable (K L : Type*) [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L]

private theorem baseChange_order (a : IdeleGroup (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 L)) :
    ideleOrder (𝓞 L) L
        (ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) a) w =
      (w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal *
        ideleOrder (𝓞 K) K a (w.under (𝓞 K)) := by
  change -WithZero.log (Valued.v
    (adicCompletionComap (K := K) (L := L) (w.under (𝓞 K)) w
      ((a : AdeleRing (𝓞 K) K).2 (w.under (𝓞 K))))) = _
  rw [valued_adicCompletionComap, WithZero.log_pow]
  change -(↑((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal) *
      WithZero.log (Valued.v ((a : AdeleRing (𝓞 K) K).2 (w.under (𝓞 K))))) =
    ↑((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal) *
      -WithZero.log (Valued.v ((a : AdeleRing (𝓞 K) K).2 (w.under (𝓞 K))))
  ring

private theorem baseChange_finite_factor (a : IdeleGroup (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : ℝ) ^
        (-ideleOrder (𝓞 L) L
          (ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) a) w) =
      ((Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℝ) ^
        (-ideleOrder (𝓞 K) K a (w.under (𝓞 K)))) ^
        ((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal *
          (w.under (𝓞 K)).asIdeal.inertiaDeg w.asIdeal) := by
  letI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := liesOver_under w
  have hnorm := Ideal.absNorm_eq_pow_inertiaDeg_of_liesOver
    w.asIdeal (w.under (𝓞 K)).asIdeal
    (w.under (𝓞 K)).isPrime (w.under (𝓞 K)).ne_bot
  rw [baseChange_order K L a w, hnorm]
  push_cast
  have ha : (Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm
        (w.under (𝓞 K)))))
  have he : -((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal : ℤ) *
      ideleOrder (𝓞 K) K a (w.under (𝓞 K)) =
      -ideleOrder (𝓞 K) K a (w.under (𝓞 K)) *
        ((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal : ℤ) := by ring
  rw [pow_zpow_comm _ ha, ← neg_mul, he, zpow_mul_nat _ ha, ← pow_mul]

private noncomputable def finitePrimeFiberEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (primesOverFinset v.asIdeal (𝓞 L)) ≃
      {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} := by
  classical
  let hp := v.ne_bot
  refine {
    toFun := fun P => ?_
    invFun := fun w => ?_
    left_inv := ?_
    right_inv := ?_
  }
  · have hP := (mem_primesOverFinset_iff hp (𝓞 L)).mp P.2
    letI : P.1.LiesOver v.asIdeal := hP.2
    let w : HeightOneSpectrum (𝓞 L) :=
      ⟨P.1, hP.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp P.1⟩
    exact ⟨w, HeightOneSpectrum.ext (Ideal.LiesOver.over (p := v.asIdeal) (P := P.1)).symm⟩
  · refine ⟨w.1.asIdeal, (mem_primesOverFinset_iff hp (𝓞 L)).mpr ⟨w.1.isPrime, ?_⟩⟩
    exact ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
  · intro P
    apply Subtype.ext
    rfl
  · intro w
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    rfl

private noncomputable instance finitePrimeFiberFintype (v : HeightOneSpectrum (𝓞 K)) :
    Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} :=
  (finite_under_fibre (A := 𝓞 K) (B := 𝓞 L) v).fintype

private theorem finitePrimeFiber_sum (v : HeightOneSpectrum (𝓞 K)) :
    ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
      v.asIdeal.ramificationIdx w.1.asIdeal *
        v.asIdeal.inertiaDeg w.1.asIdeal = Module.finrank K L := by
  classical
  let e := finitePrimeFiberEquiv K L v
  rw [← (Ideal.sum_ramification_inertia (𝓞 L) K L v.ne_bot)]
  have hsum := (Equiv.sum_comp e (fun w =>
    v.asIdeal.ramificationIdx w.1.asIdeal * v.asIdeal.inertiaDeg w.1.asIdeal)).symm
  conv_rhs => rw [← Finset.sum_attach]
  exact hsum

private theorem finprod_over_fibers {α β M : Type*} [DecidableEq β] [CommMonoid M]
    (f : α → β) (g : α → M) (hg : Function.HasFiniteMulSupport g) :
    (∏ᶠ b : β, ∏ᶠ a : {a : α // f a = b}, g a.1) = ∏ᶠ a : α, g a := by
  have hfiber (b : β) :
      (∏ᶠ a : {a : α // f a = b}, g a.1) =
        ∏ a ∈ hg.toFinset with f a = b, g a := by
    rw [finprod_subtype_eq_finprod_cond]
    exact finprod_mem_eq_prod_filter g {a | f a = b} hg
  simp_rw [hfiber]
  rw [finprod_prod_filter]
  exact (finprod_eq_finset_prod_of_mulSupport_subset g (by
    intro a ha
    exact hg.mem_toFinset.mpr ha)).symm

private theorem finiteFactorSupport (F : Type*) [Field F] [NumberField F]
    (a : IdeleGroup (𝓞 F) F) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-ideleOrder (𝓞 F) F a v)) := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [eventually_ideleOrder_zero (𝓞 F) F a] with v hv
  simp [hv]

private theorem finiteFactorSupportWeighted (a : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport (fun w : HeightOneSpectrum (𝓞 L) =>
      ((Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℝ) ^
          (-ideleOrder (𝓞 K) K a (w.under (𝓞 K)))) ^
        ((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal *
          (w.under (𝓞 K)).asIdeal.inertiaDeg w.asIdeal)) := by
  apply Filter.eventually_cofinite.mp
  have hbad : {v : HeightOneSpectrum (𝓞 K) |
      ideleOrder (𝓞 K) K a v ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (eventually_ideleOrder_zero (𝓞 K) K a)
  have hfinite : ((fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 K)) ⁻¹'
      {v : HeightOneSpectrum (𝓞 K) | ideleOrder (𝓞 K) K a v ≠ 0}).Finite := by
    have hmap : Filter.Tendsto
        (fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 K))
        Filter.cofinite Filter.cofinite :=
      Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v =>
        (finite_under_fibre (A := 𝓞 K) (B := 𝓞 L) v).to_subtype
    exact Filter.eventually_cofinite.mp
      (hmap.eventually (Filter.eventually_cofinite.mpr hbad))
  apply hfinite.subset
  intro w hw
  by_contra hzero
  have hord : ideleOrder (𝓞 K) K a (w.under (𝓞 K)) = 0 := by
    simpa using hzero
  simp [hord] at hw

private theorem finiteFactor_baseChange (a : IdeleGroup (𝓞 K) K) :
    (∏ᶠ w : HeightOneSpectrum (𝓞 L),
      (Ideal.absNorm w.asIdeal : ℝ) ^
        (-ideleOrder (𝓞 L) L
          (ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) a) w)) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm v.asIdeal : ℝ) ^
          (-ideleOrder (𝓞 K) K a v)) ^ Module.finrank K L := by
  classical
  let g (w : HeightOneSpectrum (𝓞 L)) : ℝ :=
    ((Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℝ) ^
      (-ideleOrder (𝓞 K) K a (w.under (𝓞 K)))) ^
      ((w.under (𝓞 K)).asIdeal.ramificationIdx w.asIdeal *
        (w.under (𝓞 K)).asIdeal.inertiaDeg w.asIdeal)
  have hg : Function.HasFiniteMulSupport g := finiteFactorSupportWeighted K L a
  calc
    _ = ∏ᶠ w : HeightOneSpectrum (𝓞 L), g w := by
      apply finprod_congr
      intro w
      exact baseChange_finite_factor K L a w
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}, g w.1 :=
      (finprod_over_fibers (fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 K)) g hg).symm
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (-ideleOrder (𝓞 K) K a v)) ^
          Module.finrank K L := by
      apply finprod_congr
      intro v
      rw [finprod_eq_prod_of_fintype]
      have hterm (w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}) :
          g w.1 = ((Ideal.absNorm v.asIdeal : ℝ) ^
            (-ideleOrder (𝓞 K) K a v)) ^
              (v.asIdeal.ramificationIdx w.1.asIdeal *
                v.asIdeal.inertiaDeg w.1.asIdeal) := by
        simp only [g, w.2]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum]
      rw [finitePrimeFiber_sum K L v]
    _ = _ := (finprod_pow (finiteFactorSupport K a) (Module.finrank K L)).symm

private theorem zpow_finset_sum_nonzero {ι : Type*} [DecidableEq ι]
    (a : ℝ) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih => simp [his, ih, zpow_add₀ ha]

private theorem finiteFactor_norm (a : IdeleGroup (𝓞 L) L) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : ℝ) ^
        (-ideleOrder (𝓞 K) K (ideleNorm K L a) v)) =
      ∏ᶠ w : HeightOneSpectrum (𝓞 L),
        (Ideal.absNorm w.asIdeal : ℝ) ^
          (-ideleOrder (𝓞 L) L a w) := by
  classical
  let g (w : HeightOneSpectrum (𝓞 L)) : ℝ :=
    (Ideal.absNorm w.asIdeal : ℝ) ^ (-ideleOrder (𝓞 L) L a w)
  have hg : Function.HasFiniteMulSupport g := finiteFactorSupport L a
  calc
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}, g w.1 := by
      apply finprod_congr
      intro v
      rw [ideleNorm_order K L v a, finprod_eq_prod_of_fintype]
      let b : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
      have hb : b ≠ 0 := by
        dsimp [b]
        exact ne_of_gt (by exact_mod_cast
          (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)))
      calc
        b ^ (-(∑ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
            (v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) * ideleOrder (𝓞 L) L a w.1)) =
            b ^ (∑ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
              -((v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) *
                ideleOrder (𝓞 L) L a w.1)) := by rw [Finset.sum_neg_distrib]
        _ = ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
              b ^ (-((v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) *
                ideleOrder (𝓞 L) L a w.1)) :=
          zpow_finset_sum_nonzero b hb _ _
        _ = ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}, g w.1 := by
          apply Finset.prod_congr rfl
          intro w hw
          letI : w.1.asIdeal.LiesOver v.asIdeal :=
            ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
          have hnorm := Ideal.absNorm_eq_pow_inertiaDeg_of_liesOver
            w.1.asIdeal v.asIdeal v.isPrime v.ne_bot
          simp only [g, hnorm, Nat.cast_pow]
          rw [pow_zpow_comm b hb]
          have he : -((v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) *
              ideleOrder (𝓞 L) L a w.1) =
              -ideleOrder (𝓞 L) L a w.1 *
                (v.asIdeal.inertiaDeg w.1.asIdeal : ℤ) := by ring
          rw [he, zpow_mul_nat b hb]
    _ = ∏ᶠ w : HeightOneSpectrum (𝓞 L), g w :=
      finprod_over_fibers (fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 K)) g hg
    _ = _ := rfl

end Probe354
namespace Arch354
open NumberField LeanNTBench.NumberField
open NumberField.InfinitePlace.Completion
open _root_.NumberField.InfinitePlace
open _root_.NumberField.InfinitePlace.Completion
open scoped Classical

private theorem infiniteCompletionMap_norm
    {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L)
    (hf : ∀ x : K, w (f x) = v x) (x : v.Completion) :
    ‖infiniteCompletionMap f v w hf x‖ = ‖x‖ := by
  have hi : Isometry (withAbsMap f v w) :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => hf ((WithAbs.equiv v.1) x))
  have hj : Isometry (infiniteCompletionMap f v w hf) := hi.completion_map
  exact hj.norm_map_of_map_zero (map_zero _) x
private theorem norm_transfer {A B S T : Type*}
    [NormedField A] [NormedField B] [NormedField S] [NormedField T]
    [Algebra A B] [Algebra S T]
    (e1 : A ≃+* S) (e2 : B ≃+* T)
    (he : (algebraMap S T).comp e1.toRingHom = e2.toRingHom.comp (algebraMap A B))
    (hne : ∀ a, ‖e1 a‖ = ‖a‖) (x : B) :
    ‖Algebra.norm A x‖ = ‖Algebra.norm S (e2 x)‖ := by
  rw [Algebra.norm_eq_of_equiv_equiv e1 e2 he]
  rw [← hne, e1.apply_symm_apply]

private theorem realEquiv_norm {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (x : v.Completion) :
    ‖ringEquivRealOfIsReal hv x‖ = ‖x‖ :=
  (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _) x

private theorem complexEquiv_norm {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (x : v.Completion) :
    ‖ringEquivComplexOfIsComplex hv x‖ = ‖x‖ :=
  (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) x

private theorem infiniteCompletionNorm_abs
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) (x : w.Completionˣ) :
    ‖(infiniteCompletionNorm K L v w hw x : v.Completion)‖ ^ v.mult =
      ‖(x : w.Completion)‖ ^ w.mult := by
  classical
  let j := infiniteCompletionMap (algebraMap K L) v w (fun a => by simp [← hw])
  letI : Algebra v.Completion w.Completion := j.toAlgebra
  have hj : Continuous j := UniformSpace.Completion.continuous_map
  change ‖Algebra.norm v.Completion (x : w.Completion)‖ ^ v.mult = _
  by_cases hv : v.IsReal
  · let e1 := ringEquivRealOfIsReal hv
    by_cases hwR : w.IsReal
    · let e2 := ringEquivRealOfIsReal hwR
      let f : ℝ →+* ℝ := e2.toRingHom.comp (j.comp e1.symm.toRingHom)
      have he : (algebraMap ℝ ℝ).comp e1.toRingHom = e2.toRingHom.comp (algebraMap v.Completion w.Completion) := by
        ext a
        have h := Real.ringHom_apply f (e1 a)
        change e1 a = e2 (j a)
        change e2 (j (e1.symm (e1 a))) = e1 a at h
        rw [e1.symm_apply_apply] at h
        exact h.symm
      have hn := norm_transfer e1 e2 he (realEquiv_norm hv) (x : w.Completion)
      rw [Algebra.norm_self] at hn
      change ‖Algebra.norm v.Completion (x : w.Completion)‖ = ‖ringEquivRealOfIsReal hwR (x : w.Completion)‖ at hn
      rw [realEquiv_norm hwR] at hn
      simpa only [InfinitePlace.mult, hv, hwR, if_true, pow_one] using hn
    · have hwC : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hwR
      let e2 := ringEquivComplexOfIsComplex hwC
      let f : ℝ →+* ℂ := e2.toRingHom.comp (j.comp e1.symm.toRingHom)
      have hf : Continuous f :=
        (isometryEquivComplexOfIsComplex hwC).continuous.comp
          (hj.comp (isometryEquivRealOfIsReal hv).symm.continuous)
      have he : (algebraMap ℝ ℂ).comp e1.toRingHom = e2.toRingHom.comp (algebraMap v.Completion w.Completion) := by
        ext a
        have h := RingHom.congr_fun (Complex.ringHom_eq_ofReal_of_continuous hf) (e1 a)
        change (e1 a : ℂ) = e2 (j a)
        change e2 (j (e1.symm (e1 a))) = (e1 a : ℂ) at h
        rw [e1.symm_apply_apply] at h
        exact h.symm
      have hn := norm_transfer e1 e2 he (realEquiv_norm hv) (x : w.Completion)
      have hn2 : ‖Algebra.norm ℝ (e2 (x : w.Completion))‖ = ‖(x : w.Completion)‖ ^ 2 := by
        change ‖_root_.Algebra.norm ℝ (e2 (x : w.Completion) : ℂ)‖ = _
        have hh := _root_.Algebra.norm_complex_apply (e2 (x : w.Completion))
        have hhn : ‖_root_.Algebra.norm ℝ (e2 (x : w.Completion) : ℂ)‖ =
            ‖Complex.normSq (e2 (x : w.Completion))‖ := congrArg norm hh
        rw [hhn]
        change |Complex.normSq (e2 (x : w.Completion))| = _
        rw [abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
        change ‖ringEquivComplexOfIsComplex hwC (x : w.Completion)‖ ^ 2 = _
        rw [complexEquiv_norm hwC]
      have hn3 := hn.trans hn2
      simpa only [InfinitePlace.mult, hv, hwR, if_true, if_false, pow_one] using hn3
  · have hvC : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have hwC : w.IsComplex := InfinitePlace.IsComplex.of_comap (algebraMap K L) (hw ▸ hvC)
    have hwR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hwC
    let e0 := ringEquivComplexOfIsComplex hvC
    let e2 := ringEquivComplexOfIsComplex hwC
    let f : ℂ →+* ℂ := e2.toRingHom.comp (j.comp e0.symm.toRingHom)
    have hf : Continuous f :=
      (isometryEquivComplexOfIsComplex hwC).continuous.comp
        (hj.comp (isometryEquivComplexOfIsComplex hvC).symm.continuous)
    have hfbij : Function.Bijective f := by
      rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h | h
      · rw [h]; exact Function.bijective_id
      · rw [h]; exact Complex.conjAe.bijective
    have hfnorm (z : ℂ) : ‖f z‖ = ‖z‖ := by
      rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h | h
      · rw [h]; rfl
      · rw [h]; exact norm_star z
    let e1 := e0.trans (RingEquiv.ofBijective f hfbij)
    have he : (algebraMap ℂ ℂ).comp e1.toRingHom = e2.toRingHom.comp (algebraMap v.Completion w.Completion) := by
      ext a
      change f (e0 a) = e2 (j a)
      change e2 (j (e0.symm (e0 a))) = e2 (j a)
      rw [e0.symm_apply_apply]
    have he1norm (a : v.Completion) : ‖e1 a‖ = ‖a‖ := by
      change ‖f (e0 a)‖ = _
      rw [hfnorm, complexEquiv_norm hvC]
    have hn := norm_transfer e1 e2 he he1norm (x : w.Completion)
    have hn' : ‖Algebra.norm v.Completion (x : w.Completion)‖ = ‖(x : w.Completion)‖ := by
      rw [Algebra.norm_self] at hn
      exact hn.trans (complexEquiv_norm hwC _)
    simp only [InfinitePlace.mult, hv, hwR, if_false, hn']

private theorem infinite_mult_fiber
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (v : InfinitePlace K) :
    ∑ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v}, w.1.mult =
      v.mult * Module.finrank K L := by
  classical
  have he (w : InfinitePlace L) : w.comap (algebraMap K L) = v ↔ w.1.LiesOver v.1 := by
    constructor
    · intro h
      constructor
      exact congrArg (fun z : InfinitePlace K => z.1) h
    · intro h
      letI := h
      exact LiesOver.comap_eq w v
  have hs : (Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v)) =
      (placesOver L v).toFinset := by
    ext w
    simp [placesOver, he]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v)) (by intro w; simp) InfinitePlace.mult, hs]
  have hu : (placesOver L v).toFinset =
      (unramifiedPlacesOver L v).toFinset ∪ (ramifiedPlacesOver L v).toFinset := by
    ext w
    simp only [Set.mem_toFinset, Finset.mem_union]
    rw [← Set.mem_union, Set.union_comm, union_ramifiedPlacesOver_unramifiedPlacesOver]
  rw [hu, Finset.sum_union]
  · have hun : ∑ w ∈ (unramifiedPlacesOver L v).toFinset, w.mult =
        (unramifiedPlacesOver L v).ncard * v.mult := by
      calc
        _ = ∑ _w ∈ (unramifiedPlacesOver L v).toFinset, v.mult := by
          apply Finset.sum_congr rfl
          intro w hw
          have hw' := Set.mem_toFinset.mp hw
          letI := hw'.1
          exact hw'.2.eq.symm.trans (congrArg InfinitePlace.mult (LiesOver.comap_eq w v))
        _ = _ := by simp [Set.ncard_eq_toFinset_card']
    have hra : ∑ w ∈ (ramifiedPlacesOver L v).toFinset, w.mult =
        (ramifiedPlacesOver L v).ncard * (2 * v.mult) := by
      calc
        _ = ∑ _w ∈ (ramifiedPlacesOver L v).toFinset, 2 * v.mult := by
          apply Finset.sum_congr rfl
          intro w hw
          have hw' := Set.mem_toFinset.mp hw
          letI := hw'.1
          have hv : v.IsReal := hw'.2.liesOver_isReal_under (v := v)
          have hwC : w.IsComplex := (isRamified_iff.mp hw'.2).1
          simp [InfinitePlace.mult, hv, not_isReal_iff_isComplex.mpr hwC]
        _ = _ := by simp [Set.ncard_eq_toFinset_card']
    rw [hun, hra, ← unramifedPlacesOver_ncard_add_eq_finrank L v]
    ring
  · exact Set.disjoint_toFinset.mpr (disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v).symm

end Arch354

namespace InfiniteGlobal354

open _root_.NumberField.InfinitePlace
open Arch354

variable (K L : Type*) [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L]

private theorem infiniteNorm_baseChange (a : IdeleGroup (𝓞 K) K) :
    ‖(ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) a :
      AdeleRing (𝓞 L) L).1‖ =
      ‖(a : AdeleRing (𝓞 K) K).1‖ ^ Module.finrank K L := by
  classical
  let f (v : InfinitePlace K) : ℝ :=
    ‖(a : AdeleRing (𝓞 K) K).1 v‖
  calc
    _ = ∏ w : InfinitePlace L,
        f (w.comap (algebraMap K L)) ^ w.mult := by
      change (∏ w : InfinitePlace L,
        ‖infiniteCompletionMap (algebraMap K L)
          (w.comap (algebraMap K L)) w (fun _ => rfl)
          ((a : AdeleRing (𝓞 K) K).1 (w.comap (algebraMap K L)))‖ ^ w.mult) = _
      apply Finset.prod_congr rfl
      intro w hw
      rw [infiniteCompletionMap_norm]
    _ = ∏ v : InfinitePlace K,
        ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v},
          f v ^ w.1.mult := by
      rw [← Fintype.prod_fiberwise
        (fun w : InfinitePlace L => w.comap (algebraMap K L))
        (fun w => f (w.comap (algebraMap K L)) ^ w.mult)]
      apply Finset.prod_congr rfl
      intro v hv
      apply Finset.prod_congr rfl
      intro w hw
      simp only [w.2]
    _ = ∏ v : InfinitePlace K,
        f v ^ (v.mult * Module.finrank K L) := by
      apply Finset.prod_congr rfl
      intro v hv
      rw [Finset.prod_pow_eq_pow_sum, infinite_mult_fiber K L v]
    _ = _ := by
      change (∏ v : InfinitePlace K,
        f v ^ (v.mult * Module.finrank K L)) =
        (∏ v : InfinitePlace K, f v ^ v.mult) ^ Module.finrank K L
      simp_rw [pow_mul]
      rw [Finset.prod_pow]

omit [NumberField K] in
private theorem norm_units_prod (v : InfinitePlace K) {ι : Type*}
    (s : Finset ι) (f : ι → v.Completionˣ) :
    ‖((∏ i ∈ s, f i : v.Completionˣ) : v.Completion)‖ =
      ∏ i ∈ s, ‖(f i : v.Completion)‖ := by
  classical
  letI : NormedField v.Completion :=
    _root_.NumberField.InfinitePlace.Completion.instNormedField v
  let E := _root_.NumberField.InfinitePlace.Completion.extensionEmbedding v
  have hn (x : v.Completion) : ‖E x‖ = ‖x‖ :=
    (_root_.NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero E) x
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Units.val_one] using
      (show ‖(1 : v.Completion)‖ = 1 by rw [← hn, map_one, norm_one])
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    change ‖(f i : v.Completion) * ((∏ j ∈ s, f j : v.Completionˣ) : v.Completion)‖ = _
    rw [← hn, map_mul, norm_mul, hn, hn, ih]

private theorem infiniteNorm_norm (a : IdeleGroup (𝓞 L) L) :
    ‖(ideleNorm K L a : AdeleRing (𝓞 K) K).1‖ =
      ‖(a : AdeleRing (𝓞 L) L).1‖ := by
  classical
  letI fiberInst (v : InfinitePlace K) :
      Fintype {w : InfinitePlace L // w.comap (algebraMap K L) = v} :=
    Fintype.ofFinite _
  let u : (InfiniteAdeleRing L)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)) a
  calc
    _ = ∏ v : InfinitePlace K,
        ‖(infiniteIdeleNormAt K L v u : v.Completion)‖ ^ v.mult := by
      rfl
    _ = ∏ v : InfinitePlace K,
        ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v},
          ‖((infiniteCompletionNorm K L v w.1 w.2)
            ((Units.map ((Pi.evalRingHom (fun w : InfinitePlace L => w.Completion) w.1).toMonoidHom)) u) :
              v.Completion)‖ ^ v.mult := by
      apply Finset.prod_congr rfl
      intro v hv
      unfold infiniteIdeleNormAt
      simp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [norm_units_prod K v, Finset.prod_pow]
      simp only [MonoidHom.comp_apply]
      rfl
    _ = ∏ v : InfinitePlace K,
        ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v},
          ‖(a : AdeleRing (𝓞 L) L).1 w.1‖ ^ w.1.mult := by
      apply Finset.prod_congr rfl
      intro v hv
      apply Finset.prod_congr rfl
      intro w hw
      simpa only [MonoidHom.comp_apply] using
        infiniteCompletionNorm_abs K L v w.1 w.2
          ((Units.map ((Pi.evalRingHom
            (fun w : InfinitePlace L => w.Completion) w.1).toMonoidHom)) u)
    _ = _ := by
      change (∏ v : InfinitePlace K,
        ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v},
          ‖(a : AdeleRing (𝓞 L) L).1 w.1‖ ^ w.1.mult) =
        ∏ w : InfinitePlace L, ‖(a : AdeleRing (𝓞 L) L).1 w‖ ^ w.mult
      convert Fintype.prod_fiberwise (fun w : InfinitePlace L =>
        w.comap (algebraMap K L)) (fun w => ‖(a : AdeleRing (𝓞 L) L).1 w‖ ^ w.mult) using 1
      apply Finset.prod_congr rfl
      intro v hv
      have hf : fiberInst v =
          (Subtype.fintype (fun w : InfinitePlace L => w.comap (algebraMap K L) = v)) :=
        Subsingleton.elim _ _
      exact congrArg (fun inst : Fintype
          {w : InfinitePlace L // w.comap (algebraMap K L) = v} =>
        letI := inst
        ∏ w : {w : InfinitePlace L // w.comap (algebraMap K L) = v},
          ‖(a : AdeleRing (𝓞 L) L).1 w.1‖ ^ w.1.mult) hf

end InfiniteGlobal354

/-- §2 Exercise 2: Let `L|K` be a finite extension. The absolute norm `𝔑` of
idèles behaves as follows under the inclusion `i_{L|K} : I_K → I_L` and the idèle
norm `N_{L|K} : I_L → I_K`:
`𝔑(i_{L|K}(α)) = 𝔑(α)^{[L:K]}` for `α ∈ I_K`, and `𝔑(N_{L|K}(α)) = 𝔑(α)` for
`α ∈ I_L`. Here the inclusion and norm are the maps on the actual idèle
groups of the number fields, and `𝔑` is the product of local absolute values. -/
theorem exercise_2_2 (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    (∀ α : IdeleGroup (𝓞 K) K,
      ideleAbsNormHom L
        (ideleBaseChange (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) α) =
        (ideleAbsNormHom K α) ^ Module.finrank K L) ∧
    (∀ α : IdeleGroup (𝓞 L) L,
      ideleAbsNormHom K (ideleNorm K L α) = ideleAbsNormHom L α) := by
  constructor
  · intro α
    change ‖(ideleBaseChange (A := 𝓞 K) (B := 𝓞 L)
        (K := K) (L := L) α : AdeleRing (𝓞 L) L).1‖ *
      (∏ᶠ w : HeightOneSpectrum (𝓞 L),
        (Ideal.absNorm w.asIdeal : ℝ) ^
          (-ideleOrder (𝓞 L) L (ideleBaseChange
            (A := 𝓞 K) (B := 𝓞 L) (K := K) (L := L) α) w)) =
      (‖(α : AdeleRing (𝓞 K) K).1‖ *
        (∏ᶠ v : HeightOneSpectrum (𝓞 K),
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-ideleOrder (𝓞 K) K α v))) ^
            Module.finrank K L
    rw [InfiniteGlobal354.infiniteNorm_baseChange K L α,
      Probe354.finiteFactor_baseChange K L α, mul_pow]
  · intro α
    change ‖(ideleNorm K L α : AdeleRing (𝓞 K) K).1‖ *
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm v.asIdeal : ℝ) ^
          (-ideleOrder (𝓞 K) K (ideleNorm K L α) v)) =
      ‖(α : AdeleRing (𝓞 L) L).1‖ *
        (∏ᶠ w : HeightOneSpectrum (𝓞 L),
          (Ideal.absNorm w.asIdeal : ℝ) ^ (-ideleOrder (𝓞 L) L α w))
    rw [InfiniteGlobal354.infiniteNorm_norm K L α,
      Probe354.finiteFactor_norm K L α]

end
end Neukirch.Chapter6.Exercises
end Neukirch_ANT_VI_2_Ex2

#print axioms Neukirch_ANT_VI_2_Ex2.Neukirch.Chapter6.Exercises.exercise_2_2
