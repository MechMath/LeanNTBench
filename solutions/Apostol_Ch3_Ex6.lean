/- @problem
id:          NT-0026
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex6.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/35
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators
open scoped LSeries.notation

/-! ### Exercise 6 -/
namespace Apostol_Ch3_Ex6

open ArithmeticFunction

/-- The Möbius function `μ`. -/
local notation "μ" => ArithmeticFunction.moebius
/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient
/-- Euler's constant `C` (Euler–Mascheroni). -/
noncomputable def eulerC : ℝ := Real.eulerMascheroniConstant

lemma harmonic_log_error {n : ℕ} (hn : 0 < n) :
    ‖(harmonic n : ℝ) - Real.log n - eulerC‖ ≤ 1 / n := by
  have hlow : (harmonic n : ℝ) - Real.log (n + 1) < eulerC := by
    simpa [eulerC, Real.eulerMascheroniSeq] using
      Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhigh : eulerC < (harmonic n : ℝ) - Real.log n := by
    simpa [eulerC, Real.eulerMascheroniSeq', hn.ne'] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) (by positivity)]
    calc
      Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 := by
        exact Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / n := by field_simp; ring
  have hpos : 0 ≤ (harmonic n : ℝ) - Real.log n - eulerC := by linarith
  have hbound : (harmonic n : ℝ) - Real.log n - eulerC ≤ 1 / n := by
    linarith
  rw [Real.norm_of_nonneg hpos]
  exact hbound


lemma harmonic_quotient_log_error {N a : ℕ} (ha : 0 < a) (hNa : a ≤ N) :
    ‖(harmonic (N / a) : ℝ) -
      (Real.log ((N : ℝ) / a) + eulerC)‖ ≤ 2 / ((N / a : ℕ) : ℝ) := by
  let m : ℕ := N / a
  have hmpos : 0 < m := Nat.div_pos hNa (by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : (0 : ℝ) < (N : ℝ) / a := div_pos hNR haR
  have hmulLo : a * (N / a) ≤ N := Nat.mul_div_le N a
  have hmulHi : N < a * (N / a + 1) := Nat.lt_mul_div_succ N ha
  have hLo : (m : ℝ) ≤ (N : ℝ) / a := by
    dsimp [m]
    apply (le_div_iff₀ haR).2
    have hmulLo' : (N / a) * a ≤ N := by simpa [Nat.mul_comm] using hmulLo
    exact_mod_cast hmulLo'
  have hHi : (N : ℝ) / a < m + 1 := by
    dsimp [m]
    apply (div_lt_iff₀ haR).2
    have hmulHi' : N < (N / a + 1) * a := by simpa [Nat.mul_comm] using hmulHi
    exact_mod_cast hmulHi'
  have hlogLo : 0 ≤ Real.log ((N : ℝ) / a) - Real.log m := by
    exact sub_nonneg.mpr (Real.log_le_log hmR hLo)
  have hratio : (N : ℝ) / a / m ≤ 1 + 1 / m := by
    apply (div_le_iff₀ hmR).2
    calc
      (N : ℝ) / a ≤ m + 1 := hHi.le
      _ = (1 + 1 / m) * m := by field_simp
  have hlogHi : Real.log ((N : ℝ) / a) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div hu.ne' hmR.ne']
    calc
      Real.log (((N : ℝ) / a) / m) ≤ ((N : ℝ) / a) / m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu hmR)
      _ ≤ (1 + 1 / m) - 1 := sub_le_sub_right hratio _
      _ = 1 / m := by ring
  have hmerr := harmonic_log_error hmpos
  calc
    ‖(harmonic m : ℝ) - (Real.log ((N : ℝ) / a) + eulerC)‖
        = ‖((harmonic m : ℝ) - Real.log m - eulerC) -
            (Real.log ((N : ℝ) / a) - Real.log m)‖ := by congr 1 <;> ring
    _ ≤ ‖(harmonic m : ℝ) - Real.log m - eulerC‖ +
        ‖Real.log ((N : ℝ) / a) - Real.log m‖ := norm_sub_le _ _
    _ ≤ 1 / m + 1 / m := add_le_add hmerr (by
      rw [Real.norm_of_nonneg hlogLo]
      exact hlogHi)
    _ = 2 / ((N / a : ℕ) : ℝ) := by dsimp [m]; ring


private lemma mobius_square_tsum :
    (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 1 / (riemannZeta (2 : ℂ)).re := by
  have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) := by
    apply hdom.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have hcomplex :
      (∑' n : ℕ, ((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) =
        (riemannZeta (2 : ℂ))⁻¹ := by
    have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius
      (s := (2 : ℂ)) (by norm_num)
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num)] at hprod
    have hseries : L ↗(μ : ArithmeticFunction ℂ) (2 : ℂ) =
        (∑' n : ℕ, ((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [LSeries]
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · rw [LSeries.term_of_ne_zero hn]
        simp [div_eq_mul_inv]
    rw [← hseries]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hprod)
  have hIm : (riemannZeta (2 : ℂ)).im = 0 := by
    exact riemannZeta_im_eq_zero_of_one_lt (x := 2) (by norm_num)
  have hreal : (riemannZeta (2 : ℂ)).re ≠ 0 := by
    exact (riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)).ne'
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.ofReal_tsum] at hre
  simp only [Complex.ofReal_re] at hre
  rw [Complex.inv_re] at hre
  simp [Complex.normSq, hIm] at hre
  field_simp [hreal] at hre ⊢
  exact hre

private lemma inv_square_tail_bound (N : ℕ) (hN : 0 < N) :
    (∑' m : ℕ, (1 : ℝ) / (N + m + 1 : ℝ) ^ 2) ≤ 1 / N := by
  let f : ℕ → ℝ := fun m => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2
  let g : ℕ → ℝ := fun m => (1 : ℝ) / (N + m : ℝ) -
    (1 : ℝ) / (N + m + 1 : ℝ)
  have hgnonneg : ∀ m, 0 ≤ g m := by
    intro m
    dsimp [g]
    have hm : (0 : ℝ) < N + m := by exact_mod_cast (Nat.add_pos_left hN m)
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hm
    linarith
  have hpartial (k : ℕ) : (∑ m ∈ Finset.range k, g m) =
      1 / (N : ℝ) - 1 / (N + k : ℝ) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [g]
      push_cast
      ring
  have hden : Tendsto (fun k : ℕ => (N + k : ℝ)) atTop atTop := by
    exact Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun k => by
        have hk : (k : ℝ) ≤ (N : ℝ) + k := by
          exact_mod_cast (Nat.le_add_left k N)
        simpa [Nat.cast_add] using hk)
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ => (N + k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hlim : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, g m) atTop
      (nhds (1 / (N : ℝ))) := by
    have hsub : Tendsto (fun k : ℕ => (1 / (N : ℝ)) - (N + k : ℝ)⁻¹) atTop
        (nhds ((1 / (N : ℝ)) - 0)) := tendsto_const_nhds.sub hinv
    have heq : ∀ k : ℕ,
        (1 / (N : ℝ)) - (N + k : ℝ)⁻¹ = ∑ m ∈ Finset.range k, g m := by
      intro k
      symm
      simpa [one_div] using hpartial k
    simpa using hsub.congr heq
  have hsumg : HasSum g (1 / (N : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hgnonneg _).2 hlim
  have hf_nonneg : ∀ m, 0 ≤ f m := by
    intro m
    dsimp [f]
    positivity
  have hcmp : ∀ m, f m ≤ g m := by
    intro m
    dsimp [f, g]
    have hm : (0 : ℝ) < N + m := by exact_mod_cast (Nat.add_pos_left hN m)
    have hn : (0 : ℝ) < N + m + 1 := by positivity
    rw [one_div, one_div]
    field_simp
    nlinarith
  have hf : Summable f := hsumg.summable.of_nonneg_of_le hf_nonneg hcmp
  calc
    ∑' m, f m ≤ ∑' m, g m := Summable.tsum_le_tsum hcmp hf hsumg.summable
    _ = 1 / (N : ℝ) := hsumg.tsum_eq

noncomputable def muInvSq : ArithmeticFunction ℝ where
  toFun n := (μ n : ℝ) / (n : ℝ) ^ 2
  map_zero' := by simp

noncomputable def invNat : ArithmeticFunction ℝ where
  toFun n := (n : ℝ)⁻¹
  map_zero' := by simp

private lemma muInvSq_mul_invNat_apply {n : ℕ} (hn : 0 < n) :
    (muInvSq * invNat) n = (φ n : ℝ) / (n : ℝ) ^ 2 := by
  have hsumTot : ∀ k : ℕ, k > 0 → (∑ i ∈ k.divisors, (φ i : ℝ)) = (k : ℝ) := by
    intro k hk
    exact_mod_cast Nat.sum_totient k
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (φ i : ℝ)) (g := fun i => (i : ℝ))).mp hsumTot
  rw [ArithmeticFunction.mul_apply]
  calc
    (∑ x ∈ n.divisorsAntidiagonal,
        muInvSq x.1 * invNat x.2) =
        (1 / (n : ℝ) ^ 2) *
          ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (x.2 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hprodne : x.1 * x.2 ≠ 0 := by rw [hprod]; exact hn.ne'
      have hdneN : x.1 ≠ 0 := by
        intro h
        apply hprodne
        simp [h]
      have hmneN : x.2 ≠ 0 := by
        intro h
        apply hprodne
        simp [h]
      have hdpos : 0 < x.1 := Nat.pos_of_ne_zero hdneN
      have hmpos : 0 < x.2 := Nat.pos_of_ne_zero hmneN
      have hdne : (x.1 : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hmne : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hcast : (x.1 : ℝ) * x.2 = n := by exact_mod_cast hprod
      dsimp [muInvSq, invNat]
      field_simp [hdne, hmne, hnne]
      rw [← hcast]
      ring
    _ = (φ n : ℝ) / (n : ℝ) ^ 2 := by
      rw [hinv n hn]
      field_simp

lemma weighted_totient_sum_eq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ^ 2) =
      ∑ a ∈ Finset.Ioc 0 N,
        ((μ a : ℝ) / (a : ℝ) ^ 2) * (harmonic (N / a) : ℝ) := by
  have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (muInvSq * invNat) n := by
      apply Finset.sum_congr rfl
      intro n hn
      symm
      exact muInvSq_mul_invNat_apply (Finset.mem_Ioc.mp hn).1
    _ = ∑ a ∈ Finset.Ioc 0 N, muInvSq a *
          ∑ b ∈ Finset.Ioc 0 (N / a), invNat b :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum muInvSq invNat N
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp ha).1
      have hinner : (∑ b ∈ Finset.Ioc 0 (N / a), invNat b) =
          (harmonic (N / a) : ℝ) := by
        calc
          _ = ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ)⁻¹ := by
            rw [show Finset.Ioc 0 (N / a) = Finset.Icc 1 (N / a) by
              ext b; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
            apply Finset.sum_congr rfl
            intro b hb
            rfl
          _ = (harmonic (N / a) : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [hinner]
      simp [muInvSq, ha0]

private noncomputable def logSq (t : ℝ) : ℝ := Real.log t / t ^ 2

private lemma logSq_antitone {N M : ℕ} (hN : 3 ≤ N) :
    AntitoneOn logSq (Set.Icc (N : ℝ) M) := by
  intro x hx y hy hxy
  have htwo : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    exact (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hx' : Real.exp (1 / (2 : ℝ)) ≤ x := by
    exact htwo.trans (hNreal.trans hx.1)
  have hy' : Real.exp (1 / (2 : ℝ)) ≤ y := hx'.trans hxy
  have hmono := (Real.log_div_self_rpow_antitoneOn (a := 2) (by norm_num : (0 : ℝ) < 2))
    hx' hy' hxy
  dsimp [logSq]
  simpa [Real.rpow_natCast] using hmono

private lemma integral_logSq {N M : ℕ} (hNM : N ≤ M) (hN : 0 < N) :
    (∫ t in (N : ℝ)..M, logSq t) =
      (Real.log N + 1) / N - (Real.log M + 1) / M := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hInt : IntervalIntegrable logSq MeasureTheory.volume N M := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hMR] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    change ContinuousWithinAt (fun t : ℝ => Real.log t / t ^ 2) (Set.uIcc (N : ℝ) M) t
    fun_prop (disch := assumption)
  have hderiv : ∀ t ∈ Set.uIcc (N : ℝ) M,
      HasDerivAt (fun t : ℝ => -((Real.log t + 1) / t)) (logSq t) t := by
    intro t ht
    rw [Set.uIcc_of_le hMR] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).add_const 1).div (hasDerivAt_id t) ht0
    convert h.neg using 1 <;> dsimp [logSq] <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  have hNRne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hMRne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hN hNM).ne'
  simp [div_eq_mul_inv]
  ring

private lemma reciprocal_finite_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) ≤ 1 + Real.log N := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n hn
    simp [one_div]
  rw [hsum]
  have hh := harmonic_floor_le_one_add_log (N : ℝ) (by exact_mod_cast hN)
  simpa using hh

private lemma harmonic_model_error (N : ℕ) (hN : 0 < N) :
    ‖∑ a ∈ Finset.Ioc 0 N,
        ((μ a : ℝ) / (a : ℝ) ^ 2) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ ≤
      4 * (1 + Real.log N) / N := by
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      ‖((μ a : ℝ) / (a : ℝ) ^ 2) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ ≤
        4 / ((a : ℝ) * N) := by
    rcases Finset.mem_Ioc.mp ha with ⟨ha, hNa⟩
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hmpos : 0 < N / a := Nat.div_pos hNa ha
    have hmR : (0 : ℝ) < (N / a : ℕ) := by exact_mod_cast hmpos
    have hquot := harmonic_quotient_log_error ha hNa
    have hHiNat : N < a * (N / a + 1) := Nat.lt_mul_div_succ N ha
    have hHi : (N : ℝ) / a < (N / a : ℕ) + 1 := by
      apply (div_lt_iff₀ haR).2
      exact_mod_cast (by simpa [Nat.mul_comm] using hHiNat)
    have hmOne : 1 ≤ N / a := Nat.one_le_iff_ne_zero.mpr hmpos.ne'
    have hmSucc : N / a + 1 ≤ 2 * (N / a) := by omega
    have hmSuccR : ((N / a : ℕ) : ℝ) + 1 ≤ 2 * ((N / a : ℕ) : ℝ) := by
      exact_mod_cast hmSucc
    have hmul : (N : ℝ) < 2 * a * (N / a : ℕ) := by
      calc
        (N : ℝ) < a * ((N / a : ℕ) + 1) := by exact_mod_cast hHiNat
        _ ≤ a * (2 * (N / a : ℕ)) := by exact mul_le_mul_of_nonneg_left hmSuccR (by positivity)
        _ = 2 * a * (N / a : ℕ) := by ring
    have hq : 2 / ((N / a : ℕ) : ℝ) ≤ 4 * a / N := by
      rw [div_le_div_iff₀ hmR hNR]
      nlinarith
    have hμ : |(μ a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have herr : |(harmonic (N / a) : ℝ) -
        (Real.log ((N : ℝ) / a) + eulerC)| ≤ 2 / ((N / a : ℕ) : ℝ) := by
      simpa [Real.norm_eq_abs] using hquot
    simp only [norm_mul, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (a : ℝ))]
    calc
      (|(μ a : ℝ)| / (a : ℝ) ^ 2) *
          |(harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC)| ≤
        (1 / (a : ℝ) ^ 2) * (2 / ((N / a : ℕ) : ℝ)) := by
          calc
            _ ≤ (1 / (a : ℝ) ^ 2) *
                |(harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC)| := by gcongr
            _ ≤ (1 / (a : ℝ) ^ 2) * (2 / ((N / a : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left herr (by positivity)
      _ ≤ (1 / (a : ℝ) ^ 2) * (4 * a / N) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 4 / ((a : ℝ) * N) := by field_simp
  calc
    ‖∑ a ∈ Finset.Ioc 0 N,
        ((μ a : ℝ) / (a : ℝ) ^ 2) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ ≤
        ∑ a ∈ Finset.Ioc 0 N,
          ‖((μ a : ℝ) / (a : ℝ) ^ 2) *
            ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Ioc 0 N, (4 / ((a : ℝ) * N)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact hterm a ha
    _ = 4 / N * ∑ a ∈ Finset.Ioc 0 N, (1 : ℝ) / a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      field_simp
    _ ≤ 4 / N * (1 + Real.log N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hset : Finset.Ioc 0 N = Finset.Icc 1 N := by
        ext a
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hset]
      exact reciprocal_finite_sum_le N (by omega)
    _ = 4 * (1 + Real.log N) / N := by ring

private lemma logSq_tail_bound (N : ℕ) (hN : 3 ≤ N) :
    Summable (fun m : ℕ => logSq (N + m + 1 : ℝ)) ∧
      ∑' m : ℕ, logSq (N + m + 1 : ℝ) ≤ (Real.log N + 1) / N := by
  let g : ℕ → ℝ := fun m => logSq (N + m + 1 : ℝ)
  have hnonneg : ∀ m, 0 ≤ g m := by
    intro m
    dsimp [g, logSq]
    apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ N + m + 1 by omega)
    · positivity
  have hpartial (k : ℕ) : (∑ m ∈ Finset.range k, g m) ≤
      (Real.log N + 1) / N := by
    have hshift : (∑ m ∈ Finset.range k, g m) =
        ∑ i ∈ Finset.Ico N (N + k), logSq (i + 1 : ℝ) := by
      apply Finset.sum_bij (fun m _ => N + m)
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_Ico]
        omega
      · intro m hm n hn h
        exact Nat.add_left_cancel h
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        refine ⟨i - N, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · omega
      · intro m hm
        dsimp [g]
        congr 1
        push_cast
        ring
    have hint := (logSq_antitone hN).sum_le_integral_Ico (a := N) (b := N + k)
      (by omega)
    have hInt := integral_logSq (N := N) (M := N + k) (by omega) (by omega)
    have hlognonneg : 0 ≤ Real.log (N + k) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ N + k by omega)
    have hdenpos : (0 : ℝ) < N + k := by exact_mod_cast (show 0 < N + k by omega)
    rw [hshift]
    calc
      ∑ i ∈ Finset.Ico N (N + k), logSq (i + 1 : ℝ) ≤
          ∫ t in (N : ℝ)..((N + k : ℕ) : ℝ) , logSq t := by simpa [Nat.cast_add] using hint
      _ ≤ (Real.log N + 1) / N := by
        rw [show (∫ t in (N : ℝ)..((N + k : ℕ) : ℝ), logSq t) =
            (Real.log N + 1) / N - (Real.log (N + k) + 1) / (N + k) by
              simpa [Nat.cast_add] using hInt]
        have hnonneg' : 0 ≤ (Real.log (N + k) + 1) / (N + k) :=
          div_nonneg (by linarith) (by positivity)
        linarith
  have hsummable : Summable g := summable_of_sum_range_le hnonneg hpartial
  exact ⟨hsummable, Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

private noncomputable def muLogSq (n : ℕ) : ℝ := (μ n : ℝ) * Real.log n / (n : ℝ) ^ 2

private lemma muLogSq_summable : Summable muLogSq := by
  have htail := (logSq_tail_bound 3 (by norm_num)).1
  have htail' : Summable (fun n : ℕ => logSq ((n + 4 : ℕ) : ℝ)) := by
    convert htail using 1 <;> ext n <;> congr 1 <;> push_cast <;> ring
  have hbase : Summable (fun n : ℕ => logSq n) :=
    (summable_nat_add_iff (f := fun n : ℕ => logSq n) 4).mp htail'
  apply hbase.of_norm_bounded
  intro n
  by_cases hn : n = 0
  · simp [muLogSq, logSq, hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlog : 0 ≤ Real.log n := by
      apply Real.log_nonneg
      exact_mod_cast hnpos
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    simp only [Real.norm_eq_abs, muLogSq, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg (n : ℝ)), abs_of_nonneg hlog]
    calc
      |(μ n : ℝ)| * Real.log n / (n : ℝ) ^ 2 ≤
          1 * Real.log n / (n : ℝ) ^ 2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hμ hlog) (by positivity)
      _ = logSq n := by simp [logSq]

private lemma muLogSq_cutoff_error (N : ℕ) (hN : 3 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, muLogSq n) - (∑' n : ℕ, muLogSq n)‖ ≤
      (Real.log N + 1) / N := by
  have hsum := muLogSq_summable
  have hshift : Summable (fun n : ℕ => muLogSq (n + 1)) :=
    (summable_nat_add_iff (f := muLogSq) 1).mpr hsum
  have hshift_eq : (∑' n : ℕ, muLogSq (n + 1)) = ∑' n : ℕ, muLogSq n := by
    have h0 : muLogSq 0 = 0 := by simp [muLogSq]
    simpa [h0] using hsum.sum_add_tsum_nat_add 1
  have hfinite : (∑ n ∈ Finset.Icc 1 N, muLogSq n) =
      ∑ n ∈ Finset.range N, muLogSq (n + 1) := by
    symm
    apply Finset.sum_bij (fun n _ => n + 1)
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro n hn
      rfl
  have hsplit := hshift.sum_add_tsum_nat_add N
  have hsum' : (∑ n ∈ Finset.range N, muLogSq (n + 1)) +
      (∑' m : ℕ, muLogSq (m + N + 1)) = ∑' n : ℕ, muLogSq (n + 1) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsplit
  rw [← hfinite, hshift_eq] at hsum'
  have hidx : ∀ m : ℕ, muLogSq (m + N + 1) = muLogSq (N + m + 1) := by
    intro m
    congr 1
    omega
  rw [tsum_congr hidx] at hsum'
  have htailSum : Summable (fun m : ℕ => muLogSq (N + m + 1)) := by
    convert hshift.comp_injective (i := fun m : ℕ => N + m)
      (by intro x y h; exact Nat.add_left_cancel h) using 1
  have htailDom : Summable (fun m : ℕ => logSq (N + m + 1 : ℝ)) :=
    (logSq_tail_bound N hN).1
  have htailBound : ‖∑' m : ℕ, muLogSq (N + m + 1)‖ ≤
      (Real.log N + 1) / N := by
    calc
      ‖∑' m : ℕ, muLogSq (N + m + 1)‖ ≤
          ∑' m : ℕ, ‖muLogSq (N + m + 1)‖ := norm_tsum_le_tsum_norm htailSum.norm
      _ ≤ ∑' m : ℕ, logSq (N + m + 1 : ℝ) := by
        apply Summable.tsum_le_tsum
        · intro m
          have hlog : 0 ≤ Real.log (N + m + 1 : ℕ) := by
            apply Real.log_nonneg
            exact_mod_cast (show 1 ≤ N + m + 1 by omega)
          have hμ : |(μ (N + m + 1) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          have hcast : ((N + m + 1 : ℕ) : ℝ) = (N : ℝ) + m + 1 := by push_cast; ring
          have hlog' : 0 ≤ Real.log ((N : ℝ) + m + 1) := by rw [← hcast]; exact hlog
          have hpoint : ‖muLogSq (N + m + 1)‖ ≤ logSq ((N : ℝ) + m + 1) := by
            dsimp [muLogSq, logSq]
            rw [hcast, abs_div, abs_mul,
              abs_of_nonneg hlog', abs_of_nonneg (sq_nonneg ((N : ℝ) + m + 1))]
            simpa using div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hμ hlog') (by positivity)
          simpa [Nat.cast_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hpoint
        · exact htailSum.norm
        · exact htailDom
      _ ≤ (Real.log N + 1) / N := (logSq_tail_bound N hN).2
  calc
    ‖(∑ n ∈ Finset.Icc 1 N, muLogSq n) - (∑' n : ℕ, muLogSq n)‖ =
        ‖-∑' m : ℕ, muLogSq (N + m + 1)‖ := by rw [← hsum']; congr 1; ring
    _ = ‖∑' m : ℕ, muLogSq (N + m + 1)‖ := norm_neg _
    _ ≤ (Real.log N + 1) / N := htailBound

private lemma mobius_square_cutoff_error (N : ℕ) (hN : 0 < N) :
    ‖(∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2) -
        1 / (riemannZeta (2 : ℂ)).re‖ ≤ 1 / N := by
  let a : ℕ → ℝ := fun n => (μ n : ℝ) / (n : ℝ) ^ 2
  have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable a := by
    apply hdom.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have hshift : Summable (fun n : ℕ => a (n + 1)) :=
    (summable_nat_add_iff (f := a) 1).mpr hsum
  have hshift_eq : (∑' n : ℕ, a (n + 1)) = ∑' n : ℕ, a n := by
    have ha0 : a 0 = 0 := by simp [a]
    have := hsum.sum_add_tsum_nat_add 1
    simpa [ha0] using this
  have hfinite : (∑ n ∈ Finset.Icc 1 N, a n) =
      ∑ n ∈ Finset.range N, a (n + 1) := by
    symm
    apply Finset.sum_bij (fun n _ => n + 1)
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro n hn
      rfl
  have htail : (∑' m : ℕ, a (N + m + 1)) =
      (∑' n : ℕ, a n) - (∑ n ∈ Finset.Icc 1 N, a n) := by
    have hsplit := hshift.sum_add_tsum_nat_add N
    have hsum' : (∑ n ∈ Finset.range N, a (n + 1)) +
        (∑' m : ℕ, a (m + N + 1)) = ∑' n : ℕ, a (n + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsplit
    rw [← hfinite, hshift_eq] at hsum'
    have hidx : ∀ m : ℕ, a (m + N + 1) = a (N + m + 1) := by
      intro m
      congr 1
      omega
    rw [tsum_congr hidx] at hsum'
    linarith
  have htailSummable : Summable (fun m : ℕ => a (N + m + 1)) := by
    convert hshift.comp_injective (i := fun m : ℕ => N + m)
      (by intro x y h; exact Nat.add_left_cancel h) using 1
  have hdomtail : Summable (fun m : ℕ => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2) := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (N + 1)).mpr hdom
    convert h using 1 <;> ext m <;> push_cast <;> ring
  have htail_bound : ‖∑' m : ℕ, a (N + m + 1)‖ ≤ 1 / N := by
    calc
      ‖∑' m : ℕ, a (N + m + 1)‖ ≤ ∑' m : ℕ, ‖a (N + m + 1)‖ := by
        exact norm_tsum_le_tsum_norm htailSummable.norm
      _ ≤ ∑' m : ℕ, (1 : ℝ) / (N + m + 1 : ℝ) ^ 2 := by
        apply Summable.tsum_le_tsum (f := fun m : ℕ => ‖a (N + m + 1)‖)
          (g := fun m : ℕ => (1 : ℝ) / (N + m + 1 : ℝ) ^ 2)
        · intro m
          dsimp [a]
          rw [abs_div]
          rw [abs_of_nonneg (sq_nonneg ((N + m + 1 : ℕ) : ℝ))]
          have hden : ((N + m + 1 : ℕ) : ℝ) = (N : ℝ) + m + 1 := by push_cast; ring
          rw [hden]
          have hμ : |(μ (N + m + 1) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          exact div_le_div_of_nonneg_right hμ (by positivity)
        · exact htailSummable.norm
        · exact hdomtail
      _ ≤ 1 / N := inv_square_tail_bound N hN
  rw [mobius_square_tsum] at htail
  calc
    ‖(∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2) -
        1 / (riemannZeta (2 : ℂ)).re‖ =
        ‖-∑' m : ℕ, a (N + m + 1)‖ := by rw [htail]; simp [a]
    _ = ‖∑' m : ℕ, a (N + m + 1)‖ := norm_neg _
    _ ≤ 1 / N := htail_bound



/-- (Apostol Ch.3, Ex. 6)
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{\varphi(n)}{n^2}
   = \frac{1}{\zeta(2)}\log x + \frac{C}{\zeta(2)} - A + O\!\left(\frac{\log x}{x}\right), \]
where $C$ is Euler's constant and $A = \sum_{n=1}^{\infty}\frac{\mu(n)\log n}{n^2}$. -/
theorem statement :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((φ n : ℝ) / (n : ℝ) ^ 2))
        - (1 / (riemannZeta 2).re) * Real.log x
        - eulerC / (riemannZeta 2).re
        + (∑' n : ℕ, ((μ n : ℝ) * Real.log n / (n : ℝ) ^ 2)))
      =O[atTop] (fun x : ℝ => Real.log x / x) := by
  let C : ℝ := 1 / (riemannZeta (2 : ℂ)).re
  let K : ℝ := 2 * (12 + ‖eulerC‖ + ‖C‖)
  have hK : 0 ≤ K := by positivity
  apply IsBigO.of_bound K
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  let N := ⌊x⌋₊
  have hxpos : (0 : ℝ) < x := by linarith
  have hNlow : 3 ≤ N := by
    apply Nat.le_floor
    exact_mod_cast (show (3 : ℝ) ≤ x by linarith)
  have hNpos : 0 < N := by omega
  have hNreal : (N : ℝ) ≤ x := by
    dsimp [N]
    exact Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one x
  have hNhalf : x / 2 ≤ N := by
    have hNN : (N : ℝ) + 1 ≤ 2 * N := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
    linarith
  have hNinv : (1 : ℝ) / N ≤ 2 / x := by
    rw [div_le_div_iff₀ (by exact_mod_cast hNpos) hxpos]
    nlinarith
  have hlogNnonneg : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ N by omega)
  have hlogNle : Real.log N ≤ Real.log x := Real.log_le_log
    (by exact_mod_cast (show 0 < N by omega)) hNreal
  have hlogxlarge : 1 ≤ Real.log x := by
    have hlog4 : 1 ≤ Real.log 4 := by
      apply (Real.le_log_iff_exp_le (by norm_num)).2
      nlinarith [Real.exp_one_lt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) hx)
  have hlogdiff : ‖Real.log N - Real.log x‖ ≤ 1 / N := by
    have hloglow : Real.log N ≤ Real.log x := hlogNle
    have hratio : x / N ≤ 1 + 1 / N := by
      apply (div_le_iff₀ (by exact_mod_cast hNpos)).2
      calc
        x ≤ (N : ℝ) + 1 := hxN.le
        _ = (1 + 1 / N) * N := by field_simp
    have hloghi : Real.log x - Real.log N ≤ 1 / N := by
      rw [← Real.log_div hxpos.ne' (by exact_mod_cast hNpos.ne')]
      calc
        Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos (by exact_mod_cast hNpos))
        _ ≤ (1 + 1 / N) - 1 := sub_le_sub_right hratio _
        _ = 1 / N := by ring
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ^ 2
  let M : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ 2
  let Lsum : ℝ := ∑ n ∈ Finset.Icc 1 N, muLogSq n
  let E : ℝ := ∑ a ∈ Finset.Ioc 0 N,
      ((μ a : ℝ) / (a : ℝ) ^ 2) *
        ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))
  have hmodel : S = E + (Real.log N + eulerC) * M - Lsum := by
    dsimp [S]
    rw [weighted_totient_sum_eq]
    dsimp [E, M, Lsum]
    calc
      (∑ a ∈ Finset.Ioc 0 N,
          ((μ a : ℝ) / (a : ℝ) ^ 2) * (harmonic (N / a) : ℝ)) =
        ∑ a ∈ Finset.Ioc 0 N,
          ((μ a : ℝ) / (a : ℝ) ^ 2) *
            ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC) +
              (Real.log ((N : ℝ) / a) + eulerC)) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = E + ∑ a ∈ Finset.Ioc 0 N,
            ((μ a : ℝ) / (a : ℝ) ^ 2) *
              (Real.log ((N : ℝ) / a) + eulerC) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
      _ = E + (Real.log N + eulerC) * M - Lsum := by
            have hlogpart : ∀ a ∈ Finset.Ioc 0 N,
                Real.log ((N : ℝ) / a) = Real.log N - Real.log a := by
              intro a ha
              rw [Real.log_div (by exact_mod_cast hNpos.ne')
                (by exact_mod_cast (Finset.mem_Ioc.mp ha).1.ne')]
            have hsumlog :
                (∑ a ∈ Finset.Ioc 0 N,
                  ((μ a : ℝ) / (a : ℝ) ^ 2) *
                    (Real.log ((N : ℝ) / a) + eulerC)) =
                ∑ a ∈ Finset.Ioc 0 N,
                  ((μ a : ℝ) / (a : ℝ) ^ 2) *
                    ((Real.log N + eulerC) - Real.log a) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hlogpart a ha]
              ring
            rw [hsumlog]
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            rw [show (∑ a ∈ Finset.Ioc 0 N,
                ((μ a : ℝ) / (a : ℝ) ^ 2) * (Real.log N + eulerC)) =
                  (Real.log N + eulerC) * M by
                    rw [← Finset.sum_mul]
                    rw [show (∑ a ∈ Finset.Ioc 0 N,
                      ((μ a : ℝ) / (a : ℝ) ^ 2)) = M by
                        dsimp [M]
                        rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
                          ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]]
                    ring]
            rw [show (∑ a ∈ Finset.Ioc 0 N,
                ((μ a : ℝ) / (a : ℝ) ^ 2) * Real.log a) = Lsum by
                  dsimp [Lsum, muLogSq]
                  rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
                    ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring]
            ring
  have hE : ‖E‖ ≤ 4 * (1 + Real.log N) / N := by
    dsimp [E]
    exact harmonic_model_error N hNpos
  have hMtail : ‖M - C‖ ≤ 1 / N := by
    dsimp [M, C]
    exact mobius_square_cutoff_error N hNpos
  have hLtail : ‖Lsum - (∑' n : ℕ, muLogSq n)‖ ≤ (Real.log N + 1) / N := by
    dsimp [Lsum]
    exact muLogSq_cutoff_error N hNlow
  have hcoef : ‖Real.log N + eulerC‖ ≤ Real.log N + ‖eulerC‖ := by
    calc
      ‖Real.log N + eulerC‖ ≤ ‖Real.log N‖ + ‖eulerC‖ := norm_add_le _ _
      _ = Real.log N + ‖eulerC‖ := by rw [Real.norm_of_nonneg hlogNnonneg]
  have hmodelErr : ‖E + (Real.log N + eulerC) * (M - C) +
      C * (Real.log N - Real.log x) + ((∑' n : ℕ, muLogSq n) - Lsum)‖ ≤
      K * (Real.log x / x) := by
    calc
      ‖E + (Real.log N + eulerC) * (M - C) +
          C * (Real.log N - Real.log x) + ((∑' n : ℕ, muLogSq n) - Lsum)‖ ≤
        ‖E‖ + ‖(Real.log N + eulerC) * (M - C)‖ +
          ‖C * (Real.log N - Real.log x)‖ +
          ‖(∑' n : ℕ, muLogSq n) - Lsum‖ := by
            calc
              _ = ‖(E + (Real.log N + eulerC) * (M - C)) +
                    (C * (Real.log N - Real.log x) +
                      ((∑' n : ℕ, muLogSq n) - Lsum))‖ := by congr 1 <;> ring
              _ ≤ ‖E + (Real.log N + eulerC) * (M - C)‖ +
                    ‖C * (Real.log N - Real.log x) +
                      ((∑' n : ℕ, muLogSq n) - Lsum)‖ := norm_add_le _ _
              _ ≤ (‖E‖ + ‖(Real.log N + eulerC) * (M - C)‖) +
                    (‖C * (Real.log N - Real.log x)‖ +
                      ‖(∑' n : ℕ, muLogSq n) - Lsum‖) :=
                    add_le_add (norm_add_le _ _) (norm_add_le _ _)
              _ = _ := by ring
      _ ≤ 4 * (1 + Real.log N) / N +
            (Real.log N + ‖eulerC‖) / N + ‖C‖ / N +
            (Real.log N + 1) / N := by
            have hA : ‖(Real.log N + eulerC) * (M - C)‖ ≤
                (Real.log N + ‖eulerC‖) / N := by
              rw [norm_mul]
              calc
                ‖Real.log N + eulerC‖ * ‖M - C‖ ≤
                    (Real.log N + ‖eulerC‖) * (1 / N) :=
                  mul_le_mul hcoef hMtail (by positivity) (by positivity)
                _ = (Real.log N + ‖eulerC‖) / N := by ring
            have hB : ‖C * (Real.log N - Real.log x)‖ ≤ ‖C‖ / N := by
              rw [norm_mul]
              calc
                ‖C‖ * ‖Real.log N - Real.log x‖ ≤ ‖C‖ * (1 / N) :=
                  mul_le_mul_of_nonneg_left hlogdiff (norm_nonneg _)
                _ = ‖C‖ / N := by ring
            have hD : ‖(∑' n : ℕ, muLogSq n) - Lsum‖ ≤
                (Real.log N + 1) / N := by
              simpa [norm_sub_rev] using hLtail
            calc
              _ = ‖E‖ + ‖(Real.log N + eulerC) * (M - C)‖ +
                    ‖C * (Real.log N - Real.log x)‖ +
                    ‖(∑' n : ℕ, muLogSq n) - Lsum‖ := rfl
              _ ≤ 4 * (1 + Real.log N) / N +
                    (Real.log N + ‖eulerC‖) / N + ‖C‖ / N +
                    (Real.log N + 1) / N := by
                    simp only [add_assoc]
                    exact add_le_add hE (add_le_add hA (add_le_add hB hD))
      _ ≤ K * (Real.log x / x) := by
            have hNinv' : (1 : ℝ) / N ≤ 2 / x := hNinv
            have hsumconst : 4 * (1 + Real.log N) + (Real.log N + ‖eulerC‖) +
                ‖C‖ + (Real.log N + 1) ≤
                (12 + ‖eulerC‖ + ‖C‖) * Real.log x := by
              have hg : 0 ≤ ‖eulerC‖ * (Real.log x - 1) :=
                mul_nonneg (norm_nonneg _) (by linarith)
              have hc : 0 ≤ ‖C‖ * (Real.log x - 1) :=
                mul_nonneg (norm_nonneg _) (by linarith)
              nlinarith [hlogNle, hlogNnonneg, hlogxlarge, hg, hc]
            have hfactor : (4 * (1 + Real.log N) / N +
                (Real.log N + ‖eulerC‖) / N + ‖C‖ / N +
                (Real.log N + 1) / N) ≤
                (12 + ‖eulerC‖ + ‖C‖) * Real.log x * (2 / x) := by
              calc
                _ = (4 * (1 + Real.log N) + (Real.log N + ‖eulerC‖) +
                    ‖C‖ + (Real.log N + 1)) * (1 / N) := by ring
                _ ≤ ((12 + ‖eulerC‖ + ‖C‖) * Real.log x) * (1 / N) :=
                  mul_le_mul_of_nonneg_right hsumconst (by positivity)
                _ ≤ ((12 + ‖eulerC‖ + ‖C‖) * Real.log x) * (2 / x) := by
                  gcongr
            calc
              _ ≤ (12 + ‖eulerC‖ + ‖C‖) * Real.log x * (2 / x) := hfactor
              _ = K * (Real.log x / x) := by dsimp [K]; ring
  have htarget : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg (by linarith)) hxpos.le
  have hidentity :
      (∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ^ 2) -
        (1 / (riemannZeta (2 : ℂ)).re) * Real.log x -
        eulerC / (riemannZeta (2 : ℂ)).re +
        (∑' n : ℕ, ((μ n : ℝ) * Real.log n / (n : ℝ) ^ 2)) =
      E + (Real.log N + eulerC) * (M - C) +
        C * (Real.log N - Real.log x) + ((∑' n : ℕ, muLogSq n) - Lsum) := by
    calc
      _ = S - C * Real.log x - eulerC * C + (∑' n : ℕ, muLogSq n) := by
        simp [S, C, muLogSq]
        ring
      _ = E + (Real.log N + eulerC) * (M - C) +
          C * (Real.log N - Real.log x) + ((∑' n : ℕ, muLogSq n) - Lsum) := by
        rw [hmodel]
        ring
  rw [hidentity, Real.norm_of_nonneg htarget]
  exact hmodelErr

end Apostol_Ch3_Ex6
