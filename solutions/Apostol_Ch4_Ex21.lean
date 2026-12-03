import Mathlib

open scoped BigOperators
open Asymptotics Filter Topology

namespace Apostol_Ch4_Ex21

private lemma harmonic_floor_isEquivalent_log :
    (fun x : ℝ => (harmonic ⌊x⌋₊ : ℝ)) ~[atTop] Real.log := by
  rw [isEquivalent_iff_tendsto_one]
  · have hone : Tendsto (fun x : ℝ => 1 + 1 / Real.log x) atTop (𝓝 1) := by
      convert tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop) <;>
        norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := 1)) hone
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
      change 1 ≤ (harmonic ⌊x⌋₊ : ℝ) / Real.log x
      exact (le_div_iff₀ hlog).2 (by simpa using log_le_harmonic_floor x (by positivity))
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
      change (harmonic ⌊x⌋₊ : ℝ) / Real.log x ≤ _
      rw [div_le_iff₀ hlog]
      have hhi := harmonic_floor_le_one_add_log x (by linarith)
      calc
        (harmonic ⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := hhi
        _ = (1 + 1 / Real.log x) * Real.log x := by field_simp; ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact ne_of_gt (Real.log_pos hx)

private lemma error_sum_isLittleO (R : ℝ → ℝ)
    (hRsmall : R =o[atTop] id)
    (D : ℝ) (hD : 0 ≤ D)
    (hRbound : ∀ y : ℝ, 1 ≤ y → |R y| ≤ D * y) :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, R (x / n)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  rw [isLittleO_iff]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨A, hA⟩ := (eventually_atTop.1 (hRsmall.bound hε'))
  let B := max A 2
  have hB : 2 ≤ B := le_max_right _ _
  have hsmall : ∀ y, B ≤ y → |R y| ≤ (ε / 4) * |y| := by
    intro y hy
    exact hA y (le_trans (le_max_left _ _) hy)
  filter_upwards [eventually_ge_atTop (max B (Real.exp (max 1 (8 * D * B / ε))))] with x hx
  have hxB : B ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hB.trans hxB
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hlogpos : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx2)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  let M := ⌊x / B⌋₊
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, R (x / n)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |R (x / n)| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (s := Finset.Icc 1 ⌊x⌋₊)
            (f := fun n => R (x / n))
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (ε / 4) * (x / n) +
          ∑ n ∈ Finset.Ioc M ⌊x⌋₊, D * (x / n) := by
      have hM : M ≤ ⌊x⌋₊ := by
        apply Nat.floor_mono
        exact div_le_self hxpos.le (by linarith : 1 ≤ B)
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M ⌊x⌋₊) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hU : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 M ∪ Finset.Ioc M ⌊x⌋₊ := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hU, Finset.sum_union hdisj]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro n hnmem
        have hn := Finset.mem_Icc.mp hnmem
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn.1
        have hdiv : B ≤ x / n := by
          rw [le_div_iff₀ hnpos]
          have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn.2
          calc
            B * n ≤ B * M := mul_le_mul_of_nonneg_left hnM (by positivity)
            _ ≤ B * (x / B) := mul_le_mul_of_nonneg_left
              (Nat.floor_le (div_nonneg hxpos.le (by linarith : 0 ≤ B))) (by linarith)
            _ = x := by
              have hB0 : B ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hB)
              exact mul_div_cancel₀ x hB0
        simpa [abs_of_pos (div_pos hxpos hnpos)] using hsmall (x / n) hdiv
      · apply Finset.sum_le_sum
        intro n hnmem
        have hn := Finset.mem_Ioc.mp hnmem
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn.1)
        have hdiv1 : 1 ≤ x / n := by
          rw [le_div_iff₀ hnpos]
          have hnreal : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn.2
          simpa only [one_mul] using hnreal.trans hfloor
        simpa [abs_of_pos (div_pos hxpos hnpos)] using hRbound (x / n) hdiv1
    _ ≤ (ε / 4) * x * (1 + Real.log x) + D * B * x := by
      apply add_le_add
      · have hrecip : (∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) ≤
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ)⁻¹) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.Icc_subset_Icc_right (by
              apply Nat.floor_mono
              exact div_le_self hxpos.le (by linarith : 1 ≤ B))
          · intro _ _ _
            positivity
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        have hh : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ)⁻¹)) ≤ 1 + Real.log x := by
          simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log x (by linarith)
        convert mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hrecip.trans hh) hxpos.le) hε'.le using 1 <;> ring
      · calc
          ∑ n ∈ Finset.Ioc M ⌊x⌋₊, D * (x / n)
              ≤ ∑ _n ∈ Finset.Ioc M ⌊x⌋₊, D * B := by
                apply Finset.sum_le_sum
                intro n hnmem
                have hn := Finset.mem_Ioc.mp hnmem
                have hnpos : 0 < (n : ℝ) := by
                  exact_mod_cast (Nat.zero_lt_of_lt hn.1)
                have hMn : x / B < n := by
                  exact lt_of_lt_of_le (Nat.lt_floor_add_one (x / B)) (by exact_mod_cast hn.1)
                have : x / n < B := (div_lt_iff₀ hnpos).2 (by
                  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hB)] at hMn
                  nlinarith)
                nlinarith [div_nonneg hxpos.le hnpos.le]
          _ ≤ D * B * x := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hc : (Finset.Ioc M ⌊x⌋₊).card ≤ ⌊x⌋₊ := by
                  rw [Nat.card_Ioc]
                  omega
                have hc' : ((Finset.Ioc M ⌊x⌋₊).card : ℝ) ≤ x :=
                  (show ((Finset.Ioc M ⌊x⌋₊).card : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hc) |>.trans hfloor
                nlinarith [mul_nonneg hD (by positivity : 0 ≤ B)]
    _ ≤ ε * ‖x * Real.log x‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxpos hlogpos)]
      have hloglarge : 8 * D * B / ε ≤ Real.log x := by
        apply (Real.le_log_iff_exp_le hxpos).2
        exact le_trans (Real.exp_le_exp.mpr (le_max_right _ _))
                  ((le_max_right _ _).trans hx)
      have hlogone : 1 ≤ Real.log x := by
        apply (Real.le_log_iff_exp_le hxpos).2
        exact le_trans (Real.exp_le_exp.mpr (le_max_left _ _))
          ((le_max_right _ _).trans hx)
      have hDB : D * B ≤ (ε / 8) * Real.log x := by
        have hε0 : 0 < ε := hε
        calc
          D * B = (ε / 8) * (8 * D * B / ε) := by field_simp
          _ ≤ (ε / 8) * Real.log x := by gcongr
      have hmain : (ε / 4) * x * (1 + Real.log x) ≤
          (ε * 3 / 4) * x * Real.log x := by
        have hxε : 0 < ε * x := mul_pos hε hxpos
        nlinarith [mul_pos hxpos hlogpos]
      have htail : D * B * x ≤ (ε / 8) * x * Real.log x := by
        nlinarith [mul_le_mul_of_nonneg_right hDB hxpos.le]
      nlinarith [mul_pos hxpos hlogpos]

theorem statement (S T : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hST : ∀ x : ℝ, 1 ≤ x → T x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, S (x / n))
    (hSbound : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |S x| ≤ C * x)
    (hSeq : S ~[atTop] (fun x : ℝ => c * x)) :
    T ~[atTop] (fun x : ℝ => c * x * Real.log x) := by
  let R : ℝ → ℝ := fun x => S x - c * x
  have hRsmall : R =o[atTop] id := by
    have h := hSeq.isLittleO
    have hg : (fun x : ℝ => c * x) =Θ[atTop] id := by
      exact (isTheta_const_mul_left hc.ne').mpr (by simpa using (isTheta_refl id atTop))
    simpa only [R, Pi.sub_apply] using hg.isLittleO_congr_right.mp h
  obtain ⟨C, hC⟩ := hSbound
  let D := max 0 (C + c)
  have hD : 0 ≤ D := le_max_left _ _
  have hRbound : ∀ y : ℝ, 1 ≤ y → |R y| ≤ D * y := by
    intro y hy
    dsimp only [R]
    calc
      |S y - c * y| ≤ |S y| + |c * y| := abs_sub _ _
      _ ≤ C * y + c * y := by
        exact add_le_add (hC y hy) (by rw [abs_mul, abs_of_pos hc, abs_of_nonneg (by linarith)])
      _ = (C + c) * y := by ring
      _ ≤ D * y := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hErr := error_sum_isLittleO R hRsmall D hD hRbound
  have hMain : (fun x : ℝ => c * x * (harmonic ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x : ℝ => c * x * Real.log x) := by
    have hx : (fun x : ℝ => c * x) ~[atTop] (fun x : ℝ => c * x) :=
      IsEquivalent.refl
    exact hx.mul harmonic_floor_isEquivalent_log
  have hEq : ∀ᶠ x in atTop,
      T x - c * x * (harmonic ⌊x⌋₊ : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, R (x / n) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [hST x hx]
    dsimp only [R]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
    congr 2
    simpa [harmonic_eq_sum_Icc]
  have hDiff : (fun x => T x - c * x * (harmonic ⌊x⌋₊ : ℝ)) =o[atTop]
      (fun x : ℝ => c * x * Real.log x) := by
    apply (isLittleO_congr hEq (EventuallyEq.rfl)).mpr
    simpa [mul_assoc] using hErr.const_mul_right hc.ne'
  convert hMain.add_isLittleO hDiff using 1
  ext x
  simp

end Apostol_Ch4_Ex21
