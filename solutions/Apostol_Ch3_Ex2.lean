/- @problem
id:          NT-0021
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex2.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/30
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 2 -/
namespace Apostol_Ch3_Ex2

open ArithmeticFunction

/-- `d(n) = σ₀(n)`, the number-of-divisors function. -/
local notation "d" => ArithmeticFunction.sigma 0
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

noncomputable def invNat : ArithmeticFunction ℝ :=
  ⟨fun n : ℕ ↦ (n : ℝ)⁻¹, by simp⟩

lemma invNat_mul_apply {n : ℕ} (hn : n ≠ 0) :
    (invNat * invNat) n = (d n : ℝ) / n := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
  have hterm (k : ℕ) (hk : k ∈ n.divisors) :
      (k : ℝ)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    have hmul : k * (n / k) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    have hmulR : ((n / k : ℕ) : ℝ) * k = n := by
      exact_mod_cast (by simpa [Nat.mul_comm] using hmul)
    rw [← mul_inv_rev, hmulR]
  change (∑ k ∈ n.divisors, (k : ℝ)⁻¹ * ((n / k : ℕ) : ℝ)⁻¹) = _
  rw [Finset.sum_congr rfl hterm]
  simp [ArithmeticFunction.sigma_zero_apply, Finset.sum_const, div_eq_mul_inv]

lemma weighted_divisor_sum_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (d n : ℝ) / n) =
      ∑ a ∈ Finset.Ioc 0 N, (1 / (a : ℝ)) * (harmonic (N / a) : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (invNat * invNat) n := by
      apply Finset.sum_congr rfl
      intro n hn
      symm
      exact invNat_mul_apply (Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1)
    _ = ∑ a ∈ Finset.Ioc 0 N, invNat a * ∑ b ∈ Finset.Ioc 0 (N / a), invNat b := by
      exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum invNat invNat N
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
      simp [invNat, ha0]

local notation "logInv" => (fun t : ℝ ↦ Real.log t / t)

lemma integral_log_div {N : ℕ} (hN : 3 ≤ N) :
    (∫ t in (3 : ℝ)..N, Real.log t / t) =
      (1 / 2) * ((Real.log N) ^ 2 - (Real.log 3) ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNreal : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hInt : IntervalIntegrable logInv MeasureTheory.volume 3 N := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hNreal] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop (disch := assumption)
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) N,
      HasDerivAt (fun t : ℝ ↦ (1 / 2) * (Real.log t) ^ 2) (Real.log t / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hNreal] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    convert ((Real.hasDerivAt_log ht0).pow 2).const_mul (1 / 2) using 1 <;>
      dsimp <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  ring

lemma logInv_sum_bound {N : ℕ} (hN : 3 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, Real.log n / n) -
      (1 / 2) * (Real.log N) ^ 2‖ ≤
      ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
        (1 / 2) * (Real.log 3) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.log t / t
  have hexp : Real.exp 1 ≤ (3 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hanti : AntitoneOn g (Set.Icc (3 : ℝ) N) := by
    intro x hx y hy hxy
    apply Real.log_div_self_antitoneOn
    · exact hexp.trans hx.1
    · exact hexp.trans hy.1
    · exact hxy
  have hI := AntitoneOn.integral_le_sum_Ico (by exact_mod_cast hN) hanti
  have hS := AntitoneOn.sum_le_integral_Ico (by exact_mod_cast hN) hanti
  have hIval := integral_log_div hN
  let small : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n
  have hdecomp : (∑ n ∈ Finset.Icc 1 N, g n) =
      small + ∑ n ∈ Finset.Ioc 3 N, g n := by
    have hsets : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Ioc 3 N := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdis : Disjoint (Finset.Icc 1 3) (Finset.Ioc 3 N) := by
      apply Finset.disjoint_left.mpr
      intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
      omega
    rw [hsets, Finset.sum_union hdis]
  have hshift : (∑ n ∈ Finset.Ioc 3 N, g n) =
      ∑ n ∈ Finset.Ico 3 N, g (n + 1) := by
    apply Finset.sum_bij (fun n _ ↦ n - 1)
    · intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨h3, hN'⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h₁ : n₁ - 1 + 1 = n₁ := Nat.sub_add_cancel (by
        rcases Finset.mem_Ioc.mp hn₁ with ⟨h3, _⟩
        omega)
      have h₂ : n₂ - 1 + 1 = n₂ := Nat.sub_add_cancel (by
        rcases Finset.mem_Ioc.mp hn₂ with ⟨h3, _⟩
        omega)
      omega
    · intro b hb
      rcases Finset.mem_Ico.mp hb with ⟨h3, hN'⟩
      refine ⟨b + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨h3, hN'⟩
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        norm_cast
        omega
      rw [hcast]
  have hsub : Finset.Ico 3 N ⊆ Finset.Icc 1 N := by
    intro n hn
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    omega
  have hnonneg : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Ico 3 N → 0 ≤ g n := by
    intro n hn _
    simp only [Finset.mem_Icc] at hn
    dsimp [g]
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast hn.1)
    · positivity
  have hlower : (∫ t in (3 : ℝ)..N, g t) ≤ ∑ n ∈ Finset.Icc 1 N, g n := by
    dsimp [g] at hI ⊢
    exact hI.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
  have hupper : ∑ n ∈ Finset.Icc 1 N, g n ≤ small + ∫ t in (3 : ℝ)..N, g t := by
    calc
      _ = small + ∑ n ∈ Finset.Ioc 3 N, g n := hdecomp
      _ = small + ∑ n ∈ Finset.Ico 3 N, g (n + 1) := by rw [hshift]
      _ ≤ small + ∫ t in (3 : ℝ)..N, g t := by simpa [add_comm] using add_le_add_left hS small
  have hsmall_nonneg : 0 ≤ small := by
    dsimp [small]
    apply Finset.sum_nonneg
    intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp [g]
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast hn.1)
    · positivity
  rw [hIval] at hlower hupper
  have hlog3sq : 0 ≤ (Real.log 3) ^ 2 := sq_nonneg _
  have habs₁ : small ≤ ‖small‖ := le_abs_self _
  have habs₂ : -‖small‖ ≤ small := neg_abs_le _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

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

lemma weighted_harmonic_floor_error {N : ℕ} (hN : 0 < N) :
    ‖∑ a ∈ Finset.Ioc 0 N,
        (1 / (a : ℝ)) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ ≤ 4 := by
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      ‖(1 / (a : ℝ)) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ ≤
        4 / N := by
    rcases Finset.mem_Ioc.mp ha with ⟨ha, hNa⟩
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hmpos : 0 < N / a := Nat.div_pos hNa ha
    have hmR : (0 : ℝ) < (N / a : ℕ) := by exact_mod_cast hmpos
    have hquot := harmonic_quotient_log_error ha hNa
    have hu : (N : ℝ) / a < (N / a : ℕ) + 1 := by
      exact (div_lt_iff₀ haR).2 (by
        have h := Nat.lt_mul_div_succ N ha
        have h' : N < (N / a + 1) * a := by simpa [Nat.mul_comm] using h
        exact_mod_cast h')
    have hNle : (N : ℝ) ≤ 2 * a * (N / a : ℕ) := by
      have hsmall : (N : ℝ) / a ≤ 2 * (N / a : ℕ) := by
        have hmOne : (1 : ℝ) ≤ (N / a : ℕ) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
        nlinarith
      calc
        (N : ℝ) = ((N : ℝ) / a) * a := by field_simp
        _ ≤ (2 * (N / a : ℕ)) * a := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = 2 * a * (N / a : ℕ) := by ring
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (a : ℝ)) *
          ‖(harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC)‖ ≤
        (1 / (a : ℝ)) * (2 / ((N / a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ ≤ 4 / N := by
        field_simp [haR.ne', hmR.ne', hNR.ne']
        nlinarith [hNle]
  calc
    _ ≤ ∑ a ∈ Finset.Ioc 0 N,
        ‖(1 / (a : ℝ)) *
          ((harmonic (N / a) : ℝ) - (Real.log ((N : ℝ) / a) + eulerC))‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.Ioc 0 N, (4 : ℝ) / N := Finset.sum_le_sum fun a ha ↦ hterm a ha
    _ = 4 := by simp [Nat.card_Ioc]; field_simp

lemma harmonic_sum_Ioc (N : ℕ) :
    (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) = (harmonic N : ℝ) := by
  rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma weighted_model_sum_eq (N : ℕ) (hN : 0 < N) :
    (∑ a ∈ Finset.Ioc 0 N,
      (1 / (a : ℝ)) * (Real.log ((N : ℝ) / a) + eulerC)) =
      (Real.log N + eulerC) * (harmonic N : ℝ) -
        ∑ a ∈ Finset.Icc 1 N, Real.log a / a := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      (1 / (a : ℝ)) * (Real.log ((N : ℝ) / a) + eulerC) =
        (Real.log N + eulerC) * (1 / (a : ℝ)) - Real.log a / a := by
    rcases Finset.mem_Ioc.mp ha with ⟨ha, _⟩
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    rw [Real.log_div hNR.ne' haR.ne']
    ring
  calc
    _ = ∑ a ∈ Finset.Ioc 0 N,
        ((Real.log N + eulerC) * (1 / (a : ℝ)) - Real.log a / a) :=
      Finset.sum_congr rfl fun a ha ↦ hterm a ha
    _ = (∑ a ∈ Finset.Ioc 0 N, (Real.log N + eulerC) * (1 / (a : ℝ))) -
        ∑ a ∈ Finset.Ioc 0 N, Real.log a / a := by rw [Finset.sum_sub_distrib]
    _ = (Real.log N + eulerC) * (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) -
        ∑ a ∈ Finset.Ioc 0 N, Real.log a / a := by rw [Finset.mul_sum]
    _ = _ := by
      rw [harmonic_sum_Ioc]
      rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]

lemma integer_cutoff_bound (N : ℕ) (hN : 3 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) -
        (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N‖ ≤
      7 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
        (1 / 2) * (Real.log 3) ^ 2 := by
  have hNpos : 0 < N := by omega
  have hsum : (∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) =
      ∑ n ∈ Finset.Ioc 0 N, ((d n : ℝ) / n) := by
    rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  let E : ℝ := ∑ a ∈ Finset.Ioc 0 N,
      (1 / (a : ℝ)) * ((harmonic (N / a) : ℝ) -
        (Real.log ((N : ℝ) / a) + eulerC))
  let H : ℝ := harmonic N
  let L : ℝ := ∑ n ∈ Finset.Icc 1 N, Real.log n / n
  have hdecomp : (∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) =
      E + ((Real.log N + eulerC) * H - L) := by
    rw [hsum, weighted_divisor_sum_eq_harmonic]
    calc
      _ = ∑ a ∈ Finset.Ioc 0 N,
          ((1 / (a : ℝ)) * ((harmonic (N / a) : ℝ) -
              (Real.log ((N : ℝ) / a) + eulerC)) +
            (1 / (a : ℝ)) * (Real.log ((N : ℝ) / a) + eulerC)) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = E + ∑ a ∈ Finset.Ioc 0 N,
          (1 / (a : ℝ)) * (Real.log ((N : ℝ) / a) + eulerC) := by
        dsimp [E]
        rw [Finset.sum_add_distrib]
      _ = E + ((Real.log N + eulerC) * H - L) := by
        rw [weighted_model_sum_eq N (by omega)]
  have hE : ‖E‖ ≤ 4 := by
    dsimp [E]
    exact weighted_harmonic_floor_error hNpos
  have hgamma0 : 0 ≤ eulerC := by
    unfold eulerC
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hgamma1 : eulerC ≤ 1 := by
    unfold eulerC
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogN : Real.log (N : ℝ) ≤ N := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by exact_mod_cast (by omega : 0 < N))
    exact h.trans (by linarith)
  have hdelta : ‖H - (Real.log N + eulerC)‖ ≤ 1 / N := by
    have h := harmonic_log_error (n := N) hNpos
    simpa [H, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  have heta : ‖L - (1 / 2) * (Real.log N) ^ 2‖ ≤
      ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
        (1 / 2) * (Real.log 3) ^ 2 := by
    dsimp [L]
    exact logInv_sum_bound hN
  have hmodel : ‖((Real.log N + eulerC) * H - L) -
          (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N‖ ≤
      3 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
        (1 / 2) * (Real.log 3) ^ 2 := by
    have hidentity : ((Real.log N + eulerC) * H - L) -
          (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N =
          (Real.log N + eulerC) * (H - (Real.log N + eulerC)) +
            (eulerC ^ 2 - (L - (1 / 2) * (Real.log N) ^ 2)) := by ring
    rw [hidentity]
    calc
      _ ≤ ‖(Real.log N + eulerC) * (H - (Real.log N + eulerC))‖ +
          ‖eulerC ^ 2 - (L - (1 / 2) * (Real.log N) ^ 2)‖ := norm_add_le _ _
      _ ≤ ‖Real.log N + eulerC‖ * (1 / N) +
          (‖eulerC ^ 2‖ + ‖L - (1 / 2) * (Real.log N) ^ 2‖) := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hdelta (norm_nonneg _))
          (norm_sub_le _ _)
      _ ≤ 2 + (1 + (‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
          (1 / 2) * (Real.log 3) ^ 2)) := by
        have hnormcoef : ‖Real.log N + eulerC‖ ≤ N + 1 := by
          rw [Real.norm_of_nonneg (add_nonneg hlog0 hgamma0)]
          exact add_le_add hlogN hgamma1
        have hcoef : (‖Real.log N + eulerC‖) * (1 / (N : ℝ)) ≤ 2 := by
          have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          have hnpos : (0 : ℝ) < N := by positivity
          calc
            _ ≤ ((N : ℝ) + 1) * (1 / N) :=
              mul_le_mul_of_nonneg_right hnormcoef (by positivity)
            _ = 1 + 1 / (N : ℝ) := by field_simp [ne_of_gt hnpos]
            _ ≤ 2 := by
              have hinv : 1 / (N : ℝ) ≤ 1 := (div_le_one hnpos).2 (by exact_mod_cast hNreal)
              linarith
        have hg2 : ‖eulerC ^ 2‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (sq_nonneg eulerC)]
          nlinarith [hgamma0, hgamma1]
        exact add_le_add hcoef (add_le_add hg2 heta)
      _ = 3 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
          (1 / 2) * (Real.log 3) ^ 2 := by ring
  rw [hdecomp]
  calc
    _ ≤ ‖E‖ + ‖((Real.log N + eulerC) * H - L) -
        (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N‖ := by
      convert norm_add_le E _ using 1 <;> ring
    _ ≤ _ := add_le_add hE hmodel
    _ = _ := by ring

/-- (Apostol Ch.3, Ex. 2)
If $x \ge 2$ then
\[ \sum_{n\le x}\frac{d(n)}{n} = \tfrac12\log^2 x + 2C\log x + O(1), \]
where $C$ is Euler's constant. -/
theorem statement :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((d n : ℝ) / n))
        - (1 / 2) * (Real.log x) ^ 2 - 2 * eulerC * Real.log x)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have hconstant : 0 ≤ 9 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
      (1 / 2) * (Real.log 3) ^ 2 := by positivity
  refine IsBigO.of_bound (9 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
      (1 / 2) * (Real.log 3) ^ 2) ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  let N : ℕ := ⌊x⌋₊
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hNreal : (N : ℝ) ≤ x := by
    dsimp [N]
    exact Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one x
  have hN3 : 3 ≤ N := by
    apply Nat.le_floor
    dsimp [N]
    exact hx
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogNle : Real.log N ≤ N := by
    have h := Real.log_le_sub_one_of_pos hNR
    exact h.trans (by linarith)
  have hlogxle : Real.log x ≤ x := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    linarith
  have hlogdiff : 0 ≤ Real.log x - Real.log N ∧
      Real.log x - Real.log N ≤ 1 / N := by
    have hloglo : Real.log N ≤ Real.log x := Real.log_le_log hNR hNreal
    have hratio : x / N ≤ 1 + 1 / N := by
      apply (div_le_iff₀ hNR).2
      calc
        x ≤ (N : ℝ) + 1 := hxN.le
        _ = (1 + 1 / N) * N := by field_simp
    have hloghi : Real.log x - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by linarith : x ≠ 0) hNR.ne']
      calc
        Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hNR)
        _ ≤ (1 + 1 / N) - 1 := sub_le_sub_right hratio _
        _ = 1 / N := by ring
    exact ⟨sub_nonneg.mpr hloglo, hloghi⟩
  have hgamma0 : 0 ≤ eulerC := by
    unfold eulerC
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hgamma1 : eulerC ≤ 1 := by
    unfold eulerC
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hmain : ‖((1 / 2) * (Real.log N) ^ 2 + 2 * eulerC * Real.log N) -
      ((1 / 2) * (Real.log x) ^ 2 + 2 * eulerC * Real.log x)‖ ≤ 2 := by
    have hid : ((1 / 2) * (Real.log N) ^ 2 + 2 * eulerC * Real.log N) -
        ((1 / 2) * (Real.log x) ^ 2 + 2 * eulerC * Real.log x) =
        (Real.log N - Real.log x) *
          ((1 / 2) * (Real.log N + Real.log x) + 2 * eulerC) := by ring
    rw [hid, norm_mul]
    have hcoef0 : 0 ≤ (1 / 2) * (Real.log N + Real.log x) + 2 * eulerC := by
      positivity
    have hcoef : (1 / 2) * (Real.log N + Real.log x) + 2 * eulerC ≤ 2 * N := by
      have hxleN : x ≤ (N : ℝ) + 1 := hxN.le
      have hsum : Real.log N + Real.log x ≤ (N : ℝ) + ((N : ℝ) + 1) :=
        add_le_add hlogNle (hlogxle.trans hxleN)
      have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      nlinarith [hgamma1, hN3R]
    have hnormdiff : ‖Real.log N - Real.log x‖ ≤ 1 / N := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hlogdiff.1]
      exact hlogdiff.2
    rw [Real.norm_of_nonneg hcoef0]
    calc
      ‖Real.log N - Real.log x‖ *
          ((1 / 2) * (Real.log N + Real.log x) + 2 * eulerC) ≤
        (1 / N) * (2 * N) := mul_le_mul hnormdiff hcoef (by positivity) (by positivity)
      _ = 2 := by field_simp
  have hcutoff := integer_cutoff_bound N hN3
  have hresult : ‖(∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) -
      (1 / 2) * (Real.log x) ^ 2 - 2 * eulerC * Real.log x‖ ≤
      9 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
        (1 / 2) * (Real.log 3) ^ 2 := by
    have hid : (∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) -
          (1 / 2) * (Real.log x) ^ 2 - 2 * eulerC * Real.log x =
        ((∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) -
          (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N) +
          (((1 / 2) * (Real.log N) ^ 2 + 2 * eulerC * Real.log N) -
            ((1 / 2) * (Real.log x) ^ 2 + 2 * eulerC * Real.log x)) := by ring
    rw [hid]
    calc
      _ ≤ ‖(∑ n ∈ Finset.Icc 1 N, ((d n : ℝ) / n)) -
          (1 / 2) * (Real.log N) ^ 2 - 2 * eulerC * Real.log N‖ +
          ‖((1 / 2) * (Real.log N) ^ 2 + 2 * eulerC * Real.log N) -
            ((1 / 2) * (Real.log x) ^ 2 + 2 * eulerC * Real.log x)‖ := norm_add_le _ _
      _ ≤ (7 + ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log n / n‖ +
          (1 / 2) * (Real.log 3) ^ 2) + 2 := add_le_add hcutoff hmain
      _ = _ := by ring
  simpa [N] using hresult

end Apostol_Ch3_Ex2
