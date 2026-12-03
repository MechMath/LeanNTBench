import Mathlib

open scoped BigOperators
open Asymptotics Filter
open Topology MeasureTheory
open Finset Real

namespace Apostol_Ch4_Ex20

noncomputable def sumPrimeFlogP (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * Real.log p

noncomputable def sumPrimeF (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p

lemma sumPrimeF_eq (f : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    sumPrimeF f x = sumPrimeFlogP f x / Real.log x +
      ∫ t in (2 : ℝ)..x, sumPrimeFlogP f t / (t * Real.log t ^ 2) := by
  simp only [sumPrimeF, sumPrimeFlogP]
  let a : ℕ → ℝ := Set.indicator (setOf Nat.Prime) (fun n ↦ f n * Real.log n)
  have h0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
  have h1 : a 1 = 0 := by simp [a, Nat.not_prime_one]
  have hF (y : ℝ) :
      (∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p * Real.log p) =
        ∑ n ∈ Icc 0 ⌊y⌋₊, a n := by
    rw [show Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ by
      ext n; simp only [mem_Icc, mem_Ioc]; omega]
    rw [sum_filter, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [a, Set.indicator_apply, Nat.not_prime_zero]
  have hF' (y : ℝ) :
      (∑ p ∈ Icc 1 ⌊y⌋₊, if Nat.Prime p then f p * Real.log p else 0) =
        ∑ n ∈ Icc 0 ⌊y⌋₊, a n := by
    rw [← sum_filter]
    exact hF y
  have hfloor : 0 ≤ ⌊x⌋₊ := Nat.zero_le _
  trans ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * a n
  · rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext n; simp only [mem_Icc, mem_Ioc]; omega]
    rw [sum_filter]
    rw [← add_sum_Ioc_eq_sum_Icc hfloor]
    simp [h0, Nat.not_prime_zero]
    apply sum_congr rfl
    intro n hn
    by_cases hp : Nat.Prime n
    · have hl : Real.log (n : ℝ) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
      simp [a, hp, hl, field]
    · simp [a, hp]
  rw [sum_mul_eq_sub_integral_mul₁ (c := a) (f := fun t : ℝ ↦ (Real.log t)⁻¹) h0 h1 x
    (fun z hz ↦ by
      have hz0 : z ≠ 0 := by linarith [hz.1]
      have hz1 : Real.log z ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [hz.1]) (by linarith [hz.1])
      fun_prop (disch := assumption))
    (by
      refine ContinuousOn.integrableOn_Icc fun z hz ↦ ?_
      have hz0 : z ≠ 0 := by linarith [hz.1]
      have hz1 : Real.log z ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [hz.1]) (by linarith [hz.1])
      have hd : (fun u : ℝ ↦ deriv (fun y : ℝ ↦ (Real.log y)⁻¹) u) =
          fun u ↦ -(u * Real.log u ^ 2)⁻¹ := by
        funext u
        rw [Real.deriv_inv_log]
        field
      change ContinuousWithinAt (fun u : ℝ ↦ deriv (fun y : ℝ ↦ (Real.log y)⁻¹) u) _ z
      rw [hd]
      have hzden : z * Real.log z ^ 2 ≠ 0 := mul_ne_zero hz0 (pow_ne_zero _ hz1)
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))]
  rw [← intervalIntegral.integral_of_le hx]
  have int_deriv (g : ℝ → ℝ) :
      ∫ u in (2 : ℝ)..x, deriv (fun y : ℝ ↦ (Real.log y)⁻¹) u * g u =
        ∫ u in (2 : ℝ)..x, g u * -(u * Real.log u ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Real.deriv_inv_log, div_eq_mul_inv]
    ring
  rw [int_deriv]
  rw [← hF x]
  simp_rw [← hF]
  have hneg :
      (∫ t in (2 : ℝ)..x,
        sumPrimeFlogP f t * -(t * Real.log t ^ 2)⁻¹) =
        -∫ t in (2 : ℝ)..x, sumPrimeFlogP f t / (t * Real.log t ^ 2) := by
    calc
      _ = ∫ t in (2 : ℝ)..x, -(sumPrimeFlogP f t / (t * Real.log t ^ 2)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := intervalIntegral.integral_neg
  have hneg' := hneg
  simp only [sumPrimeFlogP] at hneg'
  rw [hneg']
  have hlx : Real.log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx]) (by linarith [hx])
  field_simp [hlx]
  ring

lemma integrable_kernel_Ioi_two :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ 2)) (Set.Ioi 2) := by
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ),
      HasDerivAt (fun y : ℝ ↦ -(Real.log y)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    change 2 ≤ t at ht
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht]) (by linarith [ht])
    convert ((Real.hasDerivAt_log ht0).inv hlog).neg using 1 <;> field
  have hpos : ∀ t ∈ Set.Ioi (2 : ℝ), 0 ≤ 1 / (t * Real.log t ^ 2) := by
    intro t ht
    change 2 < t at ht
    have ht1 : 1 < t := by linarith
    positivity
  have hlim : Tendsto (fun t : ℝ ↦ -(Real.log t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim

lemma integral_kernel_Ioi {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, 1 / (t * Real.log t ^ 2) = 1 / Real.log x := by
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun y : ℝ ↦ -(Real.log y)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [hx.trans ht]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.trans ht]) (by linarith [hx.trans ht])
    convert ((Real.hasDerivAt_log ht0).inv hlog).neg using 1 <;> field
  have hpos : ∀ t ∈ Set.Ioi x, 0 ≤ 1 / (t * Real.log t ^ 2) := by
    intro t ht
    have ht1 : 1 < t := by linarith [hx.trans_lt ht]
    positivity
  have hlim : Tendsto (fun t : ℝ ↦ -(Real.log t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  simpa using hi

lemma integral_inv_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (t * Real.log t) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
    convert (Real.hasDerivAt_log htlog).comp t (Real.hasDerivAt_log ht0) using 1 <;> field
  · refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
    have htden : t * Real.log t ≠ 0 := mul_ne_zero ht0 htlog
    fun_prop (disch := assumption)

lemma integral_inv_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  let D : ℝ → ℝ := fun t ↦ 1 / Real.log t - 1 / Real.log t ^ 2
  have hD : IntervalIntegrable D volume (2 : ℝ) x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
    have htlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ htlog
    change ContinuousWithinAt (fun t ↦ 1 / Real.log t - 1 / Real.log t ^ 2) _ t
    fun_prop (disch := assumption)
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t ^ 2) volume 2 x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
    have htlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ htlog
    fun_prop (disch := assumption)
  have hftc : ∫ t in (2 : ℝ)..x, D t = x / Real.log x - 2 / Real.log 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht2 : 2 ≤ t := ht.1
      have ht0 : t ≠ 0 := by linarith
      have htlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
      convert (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) htlog using 1 <;>
        dsimp [D] <;> field
    · exact hD
  calc
    _ = ∫ t in (2 : ℝ)..x, (D t + 1 / Real.log t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [D]
    _ = (∫ t in (2 : ℝ)..x, D t) + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 :=
      intervalIntegral.integral_add hD hI2
    _ = _ := by rw [hftc]

theorem statement (f : ℕ → ℝ) (a b c : ℝ)
    (hf : (fun x : ℝ => sumPrimeFlogP f x - ((a * x + b) * Real.log x + c * x))
      =O[atTop] (fun _ : ℝ => (1 : ℝ))) :
    ∃ A : ℝ, (fun x : ℝ =>
        sumPrimeF f x
          - (a * x
              + (a + c) * (x / Real.log x + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
              + b * Real.log (Real.log x) + A))
      =O[atTop] (fun x : ℝ => 1 / Real.log x) := by
  let P : ℝ → ℝ := sumPrimeFlogP f
  let M : ℝ → ℝ := fun x ↦ (a * x + b) * Real.log x + c * x
  let E : ℝ → ℝ := fun x ↦ P x - M x
  let k : ℝ → ℝ := fun x ↦ 1 / (x * Real.log x ^ 2)
  let coeff : ℕ → ℝ := Set.indicator (setOf Nat.Prime) (fun n ↦ f n * Real.log n)
  have hF (y : ℝ) : P y = ∑ n ∈ Icc 0 ⌊y⌋₊, coeff n := by
    change sumPrimeFlogP f y = _
    unfold sumPrimeFlogP
    rw [show Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ by
      ext n; simp only [mem_Icc, mem_Ioc]; omega]
    rw [sum_filter, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [coeff, Set.indicator_apply, Nat.not_prime_zero]
  have hkLoc : MeasureTheory.LocallyIntegrableOn k (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    change (2 : ℝ) ≤ t at ht
    have ht0 : t ≠ 0 := by linarith [ht]
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht]) (by linarith [ht])
    have htden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ htlog)
    fun_prop (disch := assumption)
  have hsumLoc : MeasureTheory.LocallyIntegrableOn
      (fun t ↦ k t * ∑ n ∈ Icc 0 ⌊t⌋₊, coeff n) (Set.Ici (2 : ℝ)) :=
    locallyIntegrableOn_mul_sum_Icc coeff (a := 2) (m := 0) (by norm_num) hkLoc
  have hMloc : MeasureTheory.LocallyIntegrableOn (fun t ↦ M t * k t) (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    change (2 : ℝ) ≤ t at ht
    have ht0 : t ≠ 0 := by linarith [ht]
    have htlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht]) (by linarith [ht])
    have htden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ htlog)
    fun_prop (disch := assumption)
  have hEkEq : (fun t ↦ E t * k t) =ᵐ[MeasureTheory.volume.restrict (Set.Ici (2 : ℝ))]
      (fun t ↦ k t * ∑ n ∈ Icc 0 ⌊t⌋₊, coeff n - M t * k t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change (P t - M t) * k t = _
    rw [hF t]
    ring
  have hEkLoc : MeasureTheory.LocallyIntegrableOn (fun t ↦ E t * k t) (Set.Ici (2 : ℝ)) :=
    MeasureTheory.LocallyIntegrableOn.congr hEkEq.symm (hsumLoc.sub hMloc)
  have hE : E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [E, P, M] using hf
  have hEk : (fun t ↦ E t * k t) =O[atTop] k := by
    have h := hE.mul (isBigO_refl (l := atTop) k)
    simpa [k, mul_one] using h
  have hkAt : MeasureTheory.IntegrableAtFilter k atTop :=
    ⟨Set.Ioi (2 : ℝ), Ioi_mem_atTop (2 : ℝ), by simpa [k] using integrable_kernel_Ioi_two⟩
  have hEkInt : MeasureTheory.IntegrableOn (fun t ↦ E t * k t) (Set.Ici (2 : ℝ)) :=
    hEkLoc.integrableOn_of_isBigO_atTop hEk hkAt
  obtain ⟨C, hCevent⟩ := hE.bound
  have hC : ∀ᶠ t : ℝ in atTop, ‖E t‖ ≤ C := by
    filter_upwards [hCevent] with t ht
    simpa using ht
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hC
  have hCnonneg : 0 ≤ C := by
    have h := hX (max X 2) (le_max_left _ _)
    exact le_trans (norm_nonneg _) h
  have hTail : (fun x : ℝ ↦ ∫ t in Set.Ioi x, E t * k t) =O[atTop]
      (fun x ↦ 1 / Real.log x) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (max X 2)] with x hx
    have hxX : X ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
    let s : Set ℝ := Set.Ioi x
    have hsM : s ⊆ Set.Ici (2 : ℝ) := by
      intro t ht
      exact le_of_lt (lt_of_le_of_lt hx2 ht)
    have hEint : IntegrableOn (fun t ↦ E t * k t) s := hEkInt.mono_set hsM
    have hkx : IntegrableOn k s :=
      integrable_kernel_Ioi_two |>.mono_set (Set.Ioi_subset_Ioi hx2)
    have hnorm : Integrable (fun t ↦ ‖E t * k t‖) (volume.restrict s) := hEint.norm
    have hCk : Integrable (fun t ↦ C * k t) (volume.restrict s) := hkx.const_mul C
    have hle : (fun t ↦ ‖E t * k t‖) ≤ᵐ[volume.restrict s] (fun t ↦ C * k t) := by
      filter_upwards [ae_restrict_mem (by simpa [s] using measurableSet_Ioi)] with t ht
      have htx : x < t := ht
      have htX : X ≤ t := hxX.trans htx.le
      have hEt := hX t htX
      have hkpos : 0 ≤ k t := by
        dsimp [k]
        have ht1 : 1 < t := by linarith [hx2, htx]
        positivity
      rw [norm_mul, Real.norm_of_nonneg hkpos]
      exact mul_le_mul_of_nonneg_right hEt hkpos
    have hbound : ‖∫ t in s, E t * k t‖ ≤ C * (1 / Real.log x) := by
      calc
        ‖∫ t in s, E t * k t‖ ≤ ∫ t in s, ‖E t * k t‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in s, C * k t := MeasureTheory.integral_mono_ae hnorm hCk hle
        _ = C * ∫ t in s, k t := by rw [MeasureTheory.integral_const_mul]
        _ = C * (1 / Real.log x) := by rw [integral_kernel_Ioi hx2]
    have hlog : 0 < Real.log x := Real.log_pos (by linarith [hx2])
    have htarget : 0 ≤ 1 / Real.log x := by positivity
    rw [Real.norm_of_nonneg htarget]
    exact hbound
  have hModel {x : ℝ} (hx : 2 ≤ x) :
      M x / Real.log x + ∫ t in (2 : ℝ)..x, M t * k t =
        a * x + (a + c) * (x / Real.log x + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2)
          + b * Real.log (Real.log x) + (b - 2 * a / Real.log 2 - b * Real.log (Real.log 2)) := by
    have hxlog : Real.log x ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx]) (by linarith [hx])
    have hMend : M x / Real.log x = a * x + b + c * (x / Real.log x) := by
      dsimp [M]
      field_simp [hxlog]
    have hI1 : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht2 : 2 ≤ t := ht.1
      have ht0 : t ≠ 0 := by linarith
      have htlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
      fun_prop (disch := assumption)
    have hIlog : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * Real.log t)) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht2 : 2 ≤ t := ht.1
      have ht0 : t ≠ 0 := by linarith
      have htlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
      have htden : t * Real.log t ≠ 0 := mul_ne_zero ht0 htlog
      fun_prop (disch := assumption)
    have hI2 : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t ^ 2) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht2 : 2 ≤ t := ht.1
      have ht0 : t ≠ 0 := by linarith
      have htlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
      have htlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ htlog
      fun_prop (disch := assumption)
    have hI1a : IntervalIntegrable (fun t : ℝ ↦ a * (1 / Real.log t)) volume 2 x := by
      simpa [mul_comm] using hI1.const_mul a
    have hIlogb : IntervalIntegrable (fun t : ℝ ↦ b * (1 / (t * Real.log t))) volume 2 x := by
      simpa [mul_comm] using hIlog.const_mul b
    have hI2c : IntervalIntegrable (fun t : ℝ ↦ c * (1 / Real.log t ^ 2)) volume 2 x := by
      simpa [mul_comm] using hI2.const_mul c
    have hMint : ∫ t in (2 : ℝ)..x, M t * k t =
        a * (∫ t in (2 : ℝ)..x, 1 / Real.log t)
          + b * (∫ t in (2 : ℝ)..x, 1 / (t * Real.log t))
          + c * (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) := by
      calc
        _ = ∫ t in (2 : ℝ)..x,
            (a * (1 / Real.log t) + b * (1 / (t * Real.log t)))
              + c * (1 / Real.log t ^ 2) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          have ht2 : 2 ≤ t := ht.1
          have ht0 : t ≠ 0 := by linarith
          have htlog : Real.log t ≠ 0 :=
            Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht2]) (by linarith [ht2])
          have htlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ htlog
          have htden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 htlog2
          dsimp [M, k]
          field_simp
        _ = (∫ t in (2 : ℝ)..x, a * (1 / Real.log t) + b * (1 / (t * Real.log t)))
              + ∫ t in (2 : ℝ)..x, c * (1 / Real.log t ^ 2) :=
          intervalIntegral.integral_add (hI1a.add hIlogb) hI2c
        _ = (a * (∫ t in (2 : ℝ)..x, 1 / Real.log t)
              + b * (∫ t in (2 : ℝ)..x, 1 / (t * Real.log t)))
              + c * (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) := by
          have haI : (∫ t in (2 : ℝ)..x, a * (1 / Real.log t)) =
              a * (∫ t in (2 : ℝ)..x, 1 / Real.log t) :=
            intervalIntegral.integral_const_mul a (fun t : ℝ ↦ 1 / Real.log t)
          have hbI : (∫ t in (2 : ℝ)..x, b * (1 / (t * Real.log t))) =
              b * (∫ t in (2 : ℝ)..x, 1 / (t * Real.log t)) :=
            intervalIntegral.integral_const_mul b (fun t : ℝ ↦ 1 / (t * Real.log t))
          have hcI : (∫ t in (2 : ℝ)..x, c * (1 / Real.log t ^ 2)) =
              c * (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) :=
            intervalIntegral.integral_const_mul c (fun t : ℝ ↦ 1 / Real.log t ^ 2)
          have hab : (∫ t in (2 : ℝ)..x,
              a * (1 / Real.log t) + b * (1 / (t * Real.log t))) =
              (∫ t in (2 : ℝ)..x, a * (1 / Real.log t)) +
                ∫ t in (2 : ℝ)..x, b * (1 / (t * Real.log t)) :=
            intervalIntegral.integral_add hI1a hIlogb
          have habc : (∫ t in (2 : ℝ)..x,
              (a * (1 / Real.log t) + b * (1 / (t * Real.log t))) +
                c * (1 / Real.log t ^ 2)) =
              (∫ t in (2 : ℝ)..x,
                a * (1 / Real.log t) + b * (1 / (t * Real.log t))) +
                ∫ t in (2 : ℝ)..x, c * (1 / Real.log t ^ 2) :=
            intervalIntegral.integral_add (hI1a.add hIlogb) hI2c
          rw [hab, haI, hbI, hcI]
    rw [hMend, hMint]
    have hLi := integral_inv_log (x := x) hx
    have hLlog := integral_inv_mul_log (x := x) hx
    linear_combination a * hLi + b * hLlog
  have hElog : (fun x : ℝ ↦ E x / Real.log x) =O[atTop]
      (fun x : ℝ ↦ 1 / Real.log x) := by
    have h := hE.mul (isBigO_refl (l := atTop) (fun x : ℝ ↦ 1 / Real.log x))
    simpa [div_eq_mul_inv, mul_one] using h
  have hRem : (fun x : ℝ ↦ E x / Real.log x - ∫ t in Set.Ioi x, E t * k t)
      =O[atTop] (fun x : ℝ ↦ 1 / Real.log x) := hElog.sub hTail
  let A : ℝ := b - 2 * a / Real.log 2 - b * Real.log (Real.log 2) +
    ∫ t in Set.Ioi (2 : ℝ), E t * k t
  have hEq : (fun x : ℝ => sumPrimeF f x -
      (a * x + (a + c) * (x / Real.log x +
        ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) +
        b * Real.log (Real.log x) + A)) =ᶠ[atTop]
      (fun x : ℝ => E x / Real.log x - ∫ t in Set.Ioi x, E t * k t) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hAbel : sumPrimeF f x = P x / Real.log x +
        ∫ t in (2 : ℝ)..x, P t * k t := by
      simpa [P, k, div_eq_mul_inv] using sumPrimeF_eq f hx
    have hPval : P x / Real.log x = M x / Real.log x + E x / Real.log x := by
      dsimp [E]
      ring
    have hMInt : IntervalIntegrable (fun t : ℝ ↦ M t * k t) volume 2 x := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      apply hMloc.integrableOn_compact_subset
      · intro t ht
        exact ht.1
      · exact isCompact_Icc
    have hEInt : IntervalIntegrable (fun t : ℝ ↦ E t * k t) volume 2 x := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      apply hEkLoc.integrableOn_compact_subset
      · intro t ht
        exact ht.1
      · exact isCompact_Icc
    have hSplit : (∫ t in (2 : ℝ)..x, P t * k t) =
        (∫ t in (2 : ℝ)..x, M t * k t) +
          ∫ t in (2 : ℝ)..x, E t * k t := by
      rw [← intervalIntegral.integral_add hMInt hEInt]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp [E]
      ring
    rw [hAbel, hPval, hSplit]
    dsimp [A]
    have hEkIoi : IntegrableOn (fun t : ℝ ↦ E t * k t) (Set.Ioi (2 : ℝ)) :=
      hEkInt.mono_set (by intro t ht; change (2 : ℝ) < t at ht; exact le_of_lt ht)
    have hIoi := intervalIntegral.integral_Ioi_sub_Ioi hEkIoi hx
    linear_combination hModel hx - hIoi
  refine ⟨A, ?_⟩
  exact hRem.congr' hEq.symm Filter.EventuallyEq.rfl

end Apostol_Ch4_Ex20
