import solutions.ProofSupport.NT0133DeRhamNondegenerate
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Residue and local structure of the actual de Rham completion. -/
namespace LeanNTBench.PAdicHodge.ValuedFontaine
noncomputable section
open scoped NNReal
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000

variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
variable (p : ℕ) [Fact p.Prime]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]

theorem deRhamReduction_surjective :
    Function.Surjective (deRhamReduction C p) := by
  intro y
  obtain ⟨x, hx⟩ := thetaQ_surjective C p y
  exact ⟨toDeRhamPlus C p x,
    (deRhamReduction_toDeRhamPlus C p x).trans hx⟩

theorem deRhamReduction_ker_maximal :
    (RingHom.ker (deRhamReduction C p)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (deRhamReduction_surjective C p)

/-- The residue of the actual completed ring is the untilt field. -/
def deRhamResidueEquiv :
    deRhamPlus C p ⧸ RingHom.ker (deRhamReduction C p) ≃+* C :=
  (deRhamReduction C p).quotientKerEquivOfSurjective
    (deRhamReduction_surjective C p)

private theorem ker_evalOne_eq_mapped_ideal
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom =
      I.map (algebraMap R (AdicCompletion I R)) := by
  have heval : (AdicCompletion.eval I R 1).ker =
      I • (⊤ : Submodule R (AdicCompletion I R)) := by
    simpa using (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := 1) hI).symm
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ↔
    x ∈ (I.map (algebraMap R (AdicCompletion I R))).restrictScalars R
  rw [← Ideal.smul_top_eq_map, ← heval, LinearMap.mem_ker, RingHom.mem_ker]
  have hfac : Function.Injective
      (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)) := by
    change Function.Injective
      (Ideal.quotientEquivAlgOfEq R (pow_one I) :
        R ⧸ I ^ 1 →ₐ[R] R ⧸ I)
    exact (Ideal.quotientEquivAlgOfEq R (pow_one I)).injective
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  change (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp))
      ((AdicCompletion.evalₐ I 1) x) = 0 ↔ (AdicCompletion.eval I R 1) x = 0
  simp only [AdicCompletion.evalₐ, AlgHom.comp_apply]
  rw [← map_zero (Ideal.Quotient.factorₐ R (show I ^ 1 ≤ I by simp)), hfac.eq_iff]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp))
      ((AdicCompletion.eval I R 1) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ 1 • ⊤ : Ideal R) = I ^ 1 by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R 1) x = 0
  exact hquot.eq_iff

theorem deRhamReduction_ker_eq_span_explicit :
    RingHom.ker (deRhamReduction C p) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := ker_evalOne_eq_mapped_ideal I hI
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  ext x
  have hinj : Function.Injective (RingHom.kerLift (thetaQ C p)) :=
    RingHom.kerLift_injective _
  change (RingHom.kerLift (thetaQ C p))
    (AdicCompletion.evalOneₐ I x) = 0 ↔
      x ∈ Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)}
  rw [← map_zero (RingHom.kerLift (thetaQ C p)), hinj.eq_iff]
  exact Ideal.ext_iff.mp (hker.trans hmap) x

theorem deRhamPlus_isAdicComplete :
    IsAdicComplete (RingHom.ker (deRhamReduction C p)) (deRhamPlus C p) := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hcomplete : IsAdicComplete
      (I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p))) (deRhamPlus C p) :=
    (IsAdicComplete.map_algebraMap_iff I (deRhamPlus C p)).2
      (AdicCompletion.isAdicComplete (M :=
      AInfInvertP C p) hI)
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      Ideal.span {toDeRhamPlus C p (explicitThetaQKernelElement C p)} := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simp only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmap, ← deRhamReduction_ker_eq_span_explicit C p] at hcomplete
  exact hcomplete

instance (priority := 100) deRhamPlus_isLocalRing : IsLocalRing (deRhamPlus C p) := by
  exact @isLocalRing_of_isAdicComplete_maximal (deRhamPlus C p) _
    (RingHom.ker (deRhamReduction C p))
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p)

theorem deRhamPlus_isUnit_iff_reduction_ne_zero (x : deRhamPlus C p) :
    IsUnit x ↔ deRhamReduction C p x ≠ 0 := by
  simpa [RingHom.mem_ker] using
    (@isUnit_iff_notMem_of_isAdicComplete_maximal (deRhamPlus C p) _
      (RingHom.ker (deRhamReduction C p))
      (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) x)

private theorem unit_pow_decomposition_of_complete_principal
    {R : Type*} [CommRing R] (m : Ideal R) [m.IsMaximal]
    [IsAdicComplete m R] (t : R) (hm : m = Ideal.span {t})
    {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = t ^ n * u := by
  classical
  have hsome : ∃ n : ℕ, x ∉ m ^ (n + 1) := by
    by_contra h
    push Not at h
    apply hx
    apply IsHausdorff.haus (I := m) (M := R) inferInstance x
    intro n
    have hxmem : x ∈ m ^ n := by
      cases n with
      | zero => simp
      | succ k => simpa only [Nat.succ_eq_add_one] using h k
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hxmem
  let n := Nat.find hsome
  have hn : x ∉ m ^ (n + 1) := Nat.find_spec hsome
  have hmem : x ∈ m ^ n := by
    cases hncase : Nat.find hsome with
    | zero => simp [n, hncase]
    | succ k =>
      have hk : x ∈ m ^ (k + 1) :=
        not_not.mp (Nat.find_min hsome (by simpa only [hncase] using Nat.lt_succ_self k))
      simpa only [n, hncase, Nat.succ_eq_add_one] using hk
  rw [hm, Ideal.span_singleton_pow] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have huunit : IsUnit u := by
    apply (isUnit_iff_notMem_of_isAdicComplete_maximal m u).2
    intro hum
    apply hn
    rw [hm, Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hm ▸ hum)
    refine ⟨v, ?_⟩
    calc
      x = t ^ n * u := hu
      _ = t ^ n * (t * v) := by rw [hv]
      _ = t ^ (n + 1) * v := by rw [pow_succ, mul_assoc]
  exact ⟨n, u, huunit, hu⟩

theorem deRhamPlus_unit_pow_decomposition {x : deRhamPlus C p} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : deRhamPlus C p), IsUnit u ∧
      x = (toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n * u := by
  let m := RingHom.ker (deRhamReduction C p)
  exact @unit_pow_decomposition_of_complete_principal (deRhamPlus C p) _ m
    (deRhamReduction_ker_maximal C p) (deRhamPlus_isAdicComplete C p) _
    (deRhamReduction_ker_eq_span_explicit C p) x hx

instance (priority := 100) deRhamPlus_isDomain : IsDomain (deRhamPlus C p) := by
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have ht (n : ℕ) : t ^ n ≠ 0 := completedThetaGenerator_pow_ne_zero C p n
  have hzero : NoZeroDivisors (deRhamPlus C p) := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha
    obtain ⟨k, v, hv, hbv⟩ := deRhamPlus_unit_pow_decomposition C p hb
    have hpowunit : t ^ (n + k) * (u * v) = 0 := by
      simpa [t, hau, hbv, pow_add, mul_comm, mul_left_comm, mul_assoc] using hab
    obtain ⟨w, hw⟩ := (hu.mul hv).exists_right_inv
    have hpowzero : t ^ (n + k) = 0 := by
      calc
        t ^ (n + k) = t ^ (n + k) * 1 := (mul_one _).symm
        _ = t ^ (n + k) * ((u * v) * w) := by rw [hw]
        _ = 0 := by rw [← mul_assoc, hpowunit, zero_mul]
    exact (ht (n + k) hpowzero).elim
  have hnontrivial : Nontrivial (deRhamPlus C p) := by
    exact ⟨⟨0, 1, by simpa only [pow_zero] using (ht 0).symm⟩⟩
  letI : NoZeroDivisors (deRhamPlus C p) := hzero
  letI : Nontrivial (deRhamPlus C p) := hnontrivial
  exact NoZeroDivisors.to_isDomain (deRhamPlus C p)

theorem deRhamPlus_isDiscreteValuationRing :
    IsDiscreteValuationRing (deRhamPlus C p) := by
  letI : IsLocalRing (deRhamPlus C p) := deRhamPlus_isLocalRing C p
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  let t := toDeRhamPlus C p (explicitThetaQKernelElement C p)
  have hmax : IsLocalRing.maximalIdeal (deRhamPlus C p) = Ideal.span {t} := by
    calc
      IsLocalRing.maximalIdeal (deRhamPlus C p) =
          RingHom.ker (deRhamReduction C p) :=
        (IsLocalRing.eq_maximalIdeal (deRhamReduction_ker_maximal C p)).symm
      _ = Ideal.span {t} := deRhamReduction_ker_eq_span_explicit C p
  have ht : Irreducible t :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t
      (completedThetaGenerator_ne_zero C p) hmax
  have hfactor : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization
      (deRhamPlus C p) := by
    refine ⟨t, ht, ?_⟩
    intro x hx
    obtain ⟨n, u, hu, hxu⟩ := deRhamPlus_unit_pow_decomposition C p hx
    exact ⟨n, hxu ▸ associated_mul_unit_right (t ^ n) u hu⟩
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfactor

theorem nativeCompletedThetaGenerator_mem :
    toDeRhamPlus C p (explicitThetaQKernelElement C p) ∈
      nativeInvertedSubmonoid C p := by
  apply Submonoid.subset_closure
  exact ⟨explicitThetaQKernelElement C p,
    explicitThetaQKernelElement_mem_generators C p, rfl⟩

theorem deRhamGeneratorLocalization_isField :
    IsField (deRhamGeneratorLocalization C p) := by
  let R := deRhamPlus C p
  let S := deRhamGeneratorLocalization C p
  let M := nativeInvertedSubmonoid C p
  letI : Nontrivial S := deRhamGeneratorLocalization_nontrivial C p
  refine ⟨exists_pair_ne S, mul_comm, ?_⟩
  intro z hz
  obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj M z
  have hsunit : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have ha : a ≠ 0 := by
    intro ha0
    have hz0 : z * algebraMap R S s = 0 := by simpa [ha0] using hzs
    apply hz
    exact hsunit.mul_right_inj.mp (by simpa [mul_comm] using hz0)
  obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha
  have htunit : IsUnit (algebraMap R S
      (toDeRhamPlus C p (explicitThetaQKernelElement C p))) :=
    IsLocalization.map_units S
      ⟨_, nativeCompletedThetaGenerator_mem C p⟩
  have haunit : IsUnit (algebraMap R S a) := by
    rw [hau, map_mul, map_pow]
    exact (htunit.pow n).mul (hu.map (algebraMap R S))
  have hzunit : IsUnit z := by
    apply isUnit_of_mul_isUnit_left
    rw [hzs]
    exact haunit
  exact hzunit.exists_right_inv

private theorem ker_eval_eq_mapped_pow
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  have heval : (AdicCompletion.eval I R n).ker =
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := n) hI).symm
  have hquot : Function.Injective
      (Ideal.quotientEquivAlgOfEq R
        (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) :=
    (Ideal.quotientEquivAlgOfEq R _).injective
  ext x
  change x ∈ RingHom.ker (AdicCompletion.evalₐ I n).toRingHom ↔
    x ∈ ((I.map (algebraMap R (AdicCompletion I R))) ^ n).restrictScalars R
  rw [← Ideal.map_pow, ← Ideal.smul_top_eq_map, ← heval,
    LinearMap.mem_ker, RingHom.mem_ker]
  change (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp))
      ((AdicCompletion.eval I R n) x) =
    (Ideal.quotientEquivAlgOfEq R
      (show (I ^ n • ⊤ : Ideal R) = I ^ n by ext y; simp)) 0 ↔
    (AdicCompletion.eval I R n) x = 0
  exact hquot.eq_iff

theorem deRhamProjectiveFiltration_eq_adic (n : ℕ) :
    deRhamProjectiveFiltration C p n = deRhamAdicFiltration C p n := by
  let I := RingHom.ker (thetaQ C p)
  have hI : I.FG := by
    dsimp [I]
    rw [thetaQ_ker_eq_span_explicit C p]
    exact Submodule.fg_span_singleton _
  have hker := ker_eval_eq_mapped_pow I hI n
  have hmap : I.map (algebraMap (AInfInvertP C p) (deRhamPlus C p)) =
      RingHom.ker (deRhamReduction C p) := by
    change (RingHom.ker (thetaQ C p)).map _ = _
    simpa only [thetaQ_ker_eq_span_explicit C p, Ideal.map_span,
      Set.image_singleton] using (deRhamReduction_ker_eq_span_explicit C p).symm
  change RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
    (RingHom.ker (deRhamReduction C p)) ^ n
  rw [hker, ← hmap]

theorem deRhamProjectiveFiltration_eq_span_explicit_pow (n : ℕ) :
    deRhamProjectiveFiltration C p n =
      Ideal.span {(toDeRhamPlus C p (explicitThetaQKernelElement C p)) ^ n} := by
  rw [deRhamProjectiveFiltration_eq_adic C p n]
  change (RingHom.ker (deRhamReduction C p)) ^ n = _
  rw [deRhamReduction_ker_eq_span_explicit C p, Ideal.span_singleton_pow]

theorem deRhamGeneratorLocalization_isFractionRing :
    IsFractionRing (deRhamPlus C p) (deRhamGeneratorLocalization C p) := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  let R := deRhamPlus C p
  let S := deRhamGeneratorLocalization C p
  let M := nativeInvertedSubmonoid C p
  apply IsLocalization.of_le M (nonZeroDivisors R)
  · intro a ha
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro ha0
    exact nativeInvertedSubmonoid_no_zero C p (ha0 ▸ ha)
  · intro a ha
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    obtain ⟨n, u, hu, hau⟩ := deRhamPlus_unit_pow_decomposition C p ha0
    have htunit : IsUnit (algebraMap R S
        (toDeRhamPlus C p (explicitThetaQKernelElement C p))) :=
      IsLocalization.map_units S
        ⟨_, nativeCompletedThetaGenerator_mem C p⟩
    rw [hau, map_mul, map_pow]
    exact (htunit.pow n).mul (hu.map (algebraMap R S))

/-- The generator localization is canonically the fraction field of the completion. -/
def deRhamFractionEquiv :
    deRhamTotalQuotient C p ≃ₐ[deRhamPlus C p]
      deRhamGeneratorLocalization C p := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  letI : IsFractionRing (deRhamPlus C p)
      (deRhamGeneratorLocalization C p) :=
    deRhamGeneratorLocalization_isFractionRing C p
  exact IsLocalization.algEquiv (nonZeroDivisors (deRhamPlus C p)) _ _

theorem toGeneratorDeRham_injective :
    Function.Injective
      (algebraMap (deRhamPlus C p) (deRhamGeneratorLocalization C p)) := by
  letI : IsDomain (deRhamPlus C p) := deRhamPlus_isDomain C p
  letI : IsFractionRing (deRhamPlus C p)
      (deRhamGeneratorLocalization C p) :=
    deRhamGeneratorLocalization_isFractionRing C p
  exact IsFractionRing.injective _ _

end
end LeanNTBench.PAdicHodge.ValuedFontaine
