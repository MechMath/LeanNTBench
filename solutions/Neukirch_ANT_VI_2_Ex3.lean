/- @problem
id:          NT-0355
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 2.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VI_2_Ex3.lean
status:      in-review
targets:     exercise_2_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/364
upstream:
reviewed_by:
defects:
-/
import Common.LocalClassField.ConcreteSeparableNormValuation
import Common.NumberField.FiniteLocalUnits
import Common.NumberField.AdicCompletionBaseChange
import Common.NumberField.IdeleIdeal
import Common.NumberField.LocalCompletionNorm
import Common.NumberField.IdeleNorm
import Common.NumberField.IdealNorm
import Common.LocalClassField.ConcreteValuedAdicComplete
import Common.LocalClassField.ConcreteDVFFiniteExtensionUniqueness
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.Order.Hom.Units

namespace Neukirch_ANT_VI_2_Ex3
namespace Neukirch.Chapter6.Exercises

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.NumberField
open scoped WithZero

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]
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

omit [IsGalois K L] in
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

omit [IsGalois K L] in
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

omit [IsGalois K L] in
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

omit [IsGalois K L] in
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

omit [IsGalois K L] in
private theorem ideal_norm_prod (a : IdeleGroup (𝓞 L) L) :
    (∏ᶠ u : HeightOneSpectrum (𝓞 K),
      (Units.mk0 (u.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)) ^
        ideleOrder (𝓞 K) K (ideleNorm K L a) u) =
    (∏ᶠ u : HeightOneSpectrum (𝓞 L),
      (Units.mk0 ((u.under (𝓞 K)).asIdeal :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr (u.under (𝓞 K)).ne_bot)) ^
        (((u.under (𝓞 K)).asIdeal.inertiaDeg u.asIdeal : ℤ) *
          ideleOrder (𝓞 L) L a u)) := by
  classical
  let g (u : HeightOneSpectrum (𝓞 L)) :
      (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    (Units.mk0 ((u.under (𝓞 K)).asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr (u.under (𝓞 K)).ne_bot)) ^
      (((u.under (𝓞 K)).asIdeal.inertiaDeg u.asIdeal : ℤ) *
        ideleOrder (𝓞 L) L a u)
  have hg : Function.HasFiniteMulSupport g := by
    apply Filter.eventually_cofinite.mp
    filter_upwards [eventually_ideleOrder_zero (𝓞 L) L a] with u hu
    simp [g, hu]
  change (∏ᶠ u : HeightOneSpectrum (𝓞 K), _) = ∏ᶠ u, g u
  calc
    (∏ᶠ u : HeightOneSpectrum (𝓞 K),
      (Units.mk0 (u.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)) ^
        ideleOrder (𝓞 K) K (ideleNorm K L a) u)
      = ∏ᶠ u : HeightOneSpectrum (𝓞 K),
          ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = u}, g w.1 := by
            apply finprod_congr
            intro u
            rw [ideleNorm_order K L u a]
            rw [zpow_finset_sum]
            rw [finprod_eq_prod_of_fintype]
            apply Finset.prod_congr rfl
            intro w hw
            simp only [g, w.2]
    _ = ∏ᶠ u : HeightOneSpectrum (𝓞 L), g u :=
      finprod_over_fibers (fun u : HeightOneSpectrum (𝓞 L) => u.under (𝓞 K)) g hg

private theorem ideleIdeal_count (F : Type*) [Field F] [NumberField F]
    (a : IdeleGroup (𝓞 F) F) (u : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F u
      ((ideleIdealHom (𝓞 F) F a :
        (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      ideleOrder (𝓞 F) F a u := by
  classical
  unfold ideleIdealHom ideleIdeal
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [show ((∏ᶠ u : HeightOneSpectrum (𝓞 F),
      (Units.mk0 (u.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
        (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)) ^
        ideleOrder (𝓞 F) F a u) :
        (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) =
      ∏ᶠ u : HeightOneSpectrum (𝓞 F),
        (u.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^
          ideleOrder (𝓞 F) F a u by
        simpa only [Units.coeHom_apply, map_zpow, Units.val_mk0] using
          (Units.coeHom (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)).map_finprod_of_injective
            Units.coeHom_injective
            (fun u : HeightOneSpectrum (𝓞 F) =>
              (Units.mk0 (u.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
                (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)) ^
                ideleOrder (𝓞 F) F a u)]
  exact FractionalIdeal.count_finprod F u
    (ideleOrder (𝓞 F) F a)
    (eventually_ideleOrder_zero (𝓞 F) F a)

/-- §2 Exercise 3: For a Galois extension `L|K`, the ideal of the idèle
norm equals the norm of the idèle's ideal. Both sides are actual fractional
ideals: the idèle norm uses local field norms, and the ideal norm uses
prime-ideal factorization weighted by residue degrees. -/
theorem exercise_2_3 (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (α : LeanNTBench.NumberField.IdeleGroup (𝓞 L) L) :
    LeanNTBench.NumberField.ideleIdealHom (𝓞 K) K
      (LeanNTBench.NumberField.ideleNorm K L α) =
      LeanNTBench.NumberField.relativeIdealNormHom K L
        (LeanNTBench.NumberField.ideleIdealHom (𝓞 L) L α) := by
  change ideleIdeal (𝓞 K) K (ideleNorm K L α) =
    relativeIdealNorm K L (ideleIdealHom (𝓞 L) L α)
  unfold ideleIdeal relativeIdealNorm
  simp only [ideleIdeal_count]
  exact ideal_norm_prod K L α

end
end Neukirch.Chapter6.Exercises
end Neukirch_ANT_VI_2_Ex3
