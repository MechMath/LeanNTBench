/- @problem
id:          NT-0024
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex3.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/33
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators

/-! ### Exercise 3 -/
namespace Apostol_Ch3_Ex3

open ArithmeticFunction

/-- `d(n) = σ₀(n)`, the number-of-divisors function. -/
local notation "d" => ArithmeticFunction.sigma 0

noncomputable def invPow (α : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ) ^ (-α)
  map_zero' := by simp

lemma invPow_mul_apply {α : ℝ} {n : ℕ} (hn : n ≠ 0) :
    (invPow α * invPow α) n = (d n : ℝ) * (n : ℝ) ^ (-α) := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
  have hterm (a : ℕ) (ha : a ∈ n.divisors) :
      invPow α a * invPow α (n / a) = (n : ℝ) ^ (-α) := by
    have ha0 : a ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors ha)
    have hb0 : n / a ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors ha))
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) (Nat.pos_of_ne_zero hn)))
    simp [invPow, ha0, hb0]
    have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hbR : (0 : ℝ) ≤ (n / a : ℕ) := Nat.cast_nonneg _
    have hmul : (a : ℝ) * (n / a : ℕ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    rw [← Real.mul_rpow haR hbR, hmul]
  change (∑ a ∈ n.divisors, invPow α a * invPow α (n / a)) = _
  rw [Finset.sum_congr rfl hterm]
  simp [ArithmeticFunction.sigma_zero_apply, Finset.sum_const]

lemma weighted_divisor_sum_eq (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (d n : ℝ) * (n : ℝ) ^ (-α)) =
      ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (b : ℝ) ^ (-α) := by
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (invPow α * invPow α) n := by
      apply Finset.sum_congr rfl
      intro n hn
      symm
      exact invPow_mul_apply (Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1)
    _ = ∑ a ∈ Finset.Ioc 0 N, invPow α a *
          ∑ b ∈ Finset.Ioc 0 (N / a), invPow α b :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (invPow α) (invPow α) N
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp ha).1
      change (if a = 0 then 0 else (a : ℝ) ^ (-α)) *
        ∑ b ∈ Finset.Ioc 0 (N / a), invPow α b = _
      rw [if_neg ha0]
      apply congrArg ((a : ℝ) ^ (-α) * ·)
      apply Finset.sum_congr rfl
      intro b hb
      rcases Finset.mem_Ioc.mp hb with ⟨hb, _⟩
      simp [invPow, Nat.ne_of_gt hb]

lemma sum_invpow_lt_error (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α)) -
      ((N : ℝ) ^ (1 - α)) / (1 - α)| ≤ 1 / (1 - α) := by
  let f : ℝ → ℝ := fun t => t ^ (-α)
  have hanti {M : ℕ} (hM : 1 ≤ M) : AntitoneOn f (Set.Icc (↑(1 : ℕ) : ℝ) M) := by
    intro x hx y hy hxy
    dsimp [f]
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx.1
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLower := (hanti hN).integral_le_sum_Ico hN
  have hUpper := (hanti hN).sum_le_integral_Ico hN
  have hSumLower : (∫ t in ((1 : ℕ) : ℝ)..N, f t) ≤
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ico 1 N, f n := hLower
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)^(-α) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Icc_self)
        intro n hn hnot
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hSumUpper : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α)) ≤
      1 + ∫ t in ((1 : ℕ) : ℝ)..N, f t := by
    have hdecomp : Finset.Icc 1 N = {1} ∪ Finset.Ioc 1 N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdis : Disjoint ({1} : Finset ℕ) (Finset.Ioc 1 N) := by
      apply Finset.disjoint_left.mpr
      intro n hn1 hn2
      simp only [Finset.mem_singleton] at hn1
      simp only [Finset.mem_Ioc] at hn2
      omega
    rw [hdecomp, Finset.sum_union hdis]
    simp only [Finset.sum_singleton]
    have hshift : (∑ n ∈ Finset.Ioc 1 N, f n) = ∑ n ∈ Finset.Ico 1 N, f (n+1) := by
      apply Finset.sum_bij (fun n _ => n-1)
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨h1, hNn⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro n hn m hm heq
        have hn' : n - 1 + 1 = n := Nat.sub_add_cancel (by
          rcases Finset.mem_Ioc.mp hn with ⟨h1, _⟩; omega)
        have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (by
          rcases Finset.mem_Ioc.mp hm with ⟨h1, _⟩; omega)
        omega
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨h1, hNn⟩
        refine ⟨b+1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨h1, _⟩
        have hcast : ((n-1:ℕ):ℝ)+1=n := by norm_cast; omega
        simpa [f, hcast]
    rw [hshift]
    have hone : (↑(1 : ℕ) : ℝ) ^ (-α) = 1 := by simp
    rw [hone]
    simpa [add_comm] using add_le_add_left hUpper (1 : ℝ)
  have hInt : (∫ t in ((1 : ℕ) : ℝ)..N, f t) =
      (((N : ℝ) ^ (1 - α)) - 1) / (1 - α) := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α))]
    simp
    ring_nf
  rw [hInt] at hSumLower hSumUpper
  have hrpos : (0 : ℝ) < 1 - α := by linarith
  have hdiffLo : -1 / (1 - α) ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)^(-α)) - (N:ℝ)^(1-α)/(1-α) := by
    have := sub_le_sub_right hSumLower ((N:ℝ)^(1-α)/(1-α))
    rw [show (((N:ℝ)^(1-α)-1)/(1-α)) - (N:ℝ)^(1-α)/(1-α) = -1/(1-α) by field] at this
    exact this
  have hdiffHi : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)^(-α)) - (N:ℝ)^(1-α)/(1-α) ≤
      1 - 1/(1-α) := by
    have := sub_le_sub_right hSumUpper ((N:ℝ)^(1-α)/(1-α))
    rw [show 1 + ((N:ℝ)^(1-α)-1)/(1-α) - (N:ℝ)^(1-α)/(1-α) =
      1 - 1/(1-α) by field] at this
    exact this
  have hinv : 1 ≤ 1 / (1 - α) := by
    apply (le_div_iff₀ hrpos).2
    rw [one_mul]
    linarith
  rw [abs_le]
  constructor
  · simpa [neg_div] using hdiffLo
  · exact hdiffHi.trans (by nlinarith [hinv])

set_option maxHeartbeats 1000000 in
lemma riemannZeta_real_tsum (α : ℝ) (hα : 1 < α) :
    (riemannZeta (α : ℂ)).re = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ α) := by
  have hsummable : Summable (fun n : ℕ => 1 / ((n + 1 : ℝ) ^ α)) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 α).mpr hα
    exact h.congr fun n => by
      rw [abs_of_nonneg (by positivity)]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow
    (s := (α : ℂ)) (by simpa using hα)
  have hcomplex :
      (∑' n : ℕ, (((1 / ((n + 1 : ℝ) ^ α) : ℝ) : ℂ))) = riemannZeta (α : ℂ) := by
    calc
      _ = ∑' n : ℕ, 1 / ((n + 1 : ℂ) ^ (α : ℂ)) := by
        apply tsum_congr
        intro n
        rw [Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_cpow (by positivity : 0 ≤ (n + 1 : ℝ)) α]
        norm_cast
      _ = riemannZeta (α : ℂ) := hz.symm
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.ofReal_tsum (fun n : ℕ => 1 / ((n + 1 : ℝ) ^ α)), Complex.ofReal_re] at hre
  exact hre.symm

set_option maxHeartbeats 1000000 in
lemma power_tail_bound (α : ℝ) (hα : 1 < α) {N : ℕ} (hN : 0 < N) :
    |(∑' m : ℕ, 1 / ((N + m + 1 : ℝ) ^ α)) -
        ((N : ℝ) ^ (1 - α)) / (α - 1)| ≤ (N : ℝ) ^ (-α) := by
  let f : ℕ → ℝ := fun m => 1 / ((N + m + 1 : ℝ) ^ α)
  let g : ℕ → ℝ := fun m =>
    (((N + m : ℝ) ^ (1 - α)) - ((N + m + 1 : ℝ) ^ (1 - α))) / (α - 1)
  let delta : ℕ → ℝ := fun m => 1 / ((N + m : ℝ) ^ α) - 1 / ((N + m + 1 : ℝ) ^ α)
  have hA (m : ℕ) : (0 : ℝ) < N + m := by
    exact_mod_cast Nat.add_pos_left hN m
  have hanti {m : ℕ} : AntitoneOn (fun t : ℝ => t ^ (-α))
      (Set.Icc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := by
      have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hN m
      exact lt_of_lt_of_le hpos hx.1
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hIco (m : ℕ) : Finset.Ico (N + m) (N + m + 1) = {N + m} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hInt (m : ℕ) : (∫ t in (N + m : ℝ)..(N + m + 1), t ^ (-α)) = g m := by
    dsimp [g]
    rw [integral_rpow (Or.inr ⟨by linarith [hα],
      Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
    rw [show (-α : ℝ) + 1 = 1 - α by ring]
    have hαne : α - 1 ≠ 0 := by linarith
    have hden : 1 - α ≠ 0 := by linarith
    have : ((N : ℝ) + (m : ℝ) + 1) ^ (1 - α) - ((N : ℝ) + (m : ℝ)) ^ (1 - α) =
        -(((N : ℝ) + (m : ℝ)) ^ (1 - α) - ((N : ℝ) + (m : ℝ) + 1) ^ (1 - α)) := by ring
    rw [this]
    field_simp [hαne, hden]
    <;> ring
  have hcmp₁ (m : ℕ) : f m ≤ g m := by
    have h := hanti.sum_le_integral_Ico (show N + m ≤ N + m + 1 by omega)
    have hI : (∫ t in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), t ^ (-α)) = g m := by
      simpa [Nat.cast_add, Nat.cast_one] using hInt m
    rw [hI] at h
    rw [hIco, Finset.sum_singleton] at h
    have hpow : ((N + m + 1 : ℝ) ^ (-α)) =
        1 / ((N + m + 1 : ℝ) ^ α) := by
      rw [Real.rpow_neg (by positivity)]
      simp [one_div]
    simpa [f, Nat.cast_add, Nat.cast_one, hpow] using h
  have hleft (m : ℕ) : g m ≤ 1 / ((N + m : ℝ) ^ α) := by
    have h := hanti.integral_le_sum_Ico (show N + m ≤ N + m + 1 by omega)
    have hI : (∫ t in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), t ^ (-α)) = g m := by
      simpa [Nat.cast_add, Nat.cast_one] using hInt m
    rw [hI] at h
    rw [hIco, Finset.sum_singleton] at h
    have hpow : ((↑(N + m) : ℝ) ^ (-α)) = 1 / ((↑(N + m) : ℝ) ^ α) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ (↑(N + m : ℕ) : ℝ))]
      simp [one_div]
    rw [hpow] at h
    simpa [Nat.cast_add] using h
  have hcmp₂ (m : ℕ) : g m - f m ≤ delta m := by
    have h := hleft m
    dsimp [delta, f]
    linarith
  have hgpartial (k : ℕ) : ∑ m ∈ Finset.range k, g m =
      (((N : ℝ) ^ (1 - α)) - ((N + k : ℝ) ^ (1 - α))) / (α - 1) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [g]
      push_cast
      conv_rhs => rw [show (↑N + (↑k + 1 : ℝ)) = (↑N + ↑k + 1) by ring]
      field_simp [show α - 1 ≠ 0 by linarith]
      ring
  have hNplus : Tendsto (fun k : ℕ => (N + k : ℝ)) atTop atTop := by
    exact Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun k => by
        have hk : (k : ℝ) ≤ (N : ℝ) + k := by exact_mod_cast Nat.le_add_left k N
        simpa [Nat.cast_add] using hk)
      tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun k : ℕ => (N + k : ℝ) ^ (1 - α)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp hNplus
    simpa only [show (1 - α : ℝ) = -(α - 1) by ring] using h
  have hsumg_lim : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, g m) atTop
      (nhds (((N : ℝ) ^ (1 - α)) / (α - 1))) := by
    have hconst : Tendsto (fun _ : ℕ => (N : ℝ) ^ (1 - α)) atTop
        (nhds ((N : ℝ) ^ (1 - α))) := tendsto_const_nhds
    have h := (hconst.sub hpow).div_const (α - 1)
    have heq : ∀ k : ℕ,
        ((((N : ℝ) ^ (1 - α)) - ((N + k : ℝ) ^ (1 - α))) / (α - 1)) =
          ∑ m ∈ Finset.range k, g m := by intro k; exact (hgpartial k).symm
    simpa using h.congr' (Filter.Eventually.of_forall heq)
  have hgnonneg : ∀ m, 0 ≤ g m := by
    intro m
    exact le_trans (le_of_lt (by positivity : 0 < f m)) (hcmp₁ m)
  have hsumg : HasSum g (((N : ℝ) ^ (1 - α)) / (α - 1)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hgnonneg _).2 hsumg_lim
  have hf_nonneg : ∀ m, 0 ≤ f m := by intro m; dsimp [f]; positivity
  have hf : Summable f := hsumg.summable.of_nonneg_of_le hf_nonneg hcmp₁
  have hdpartial (k : ℕ) : ∑ m ∈ Finset.range k, delta m =
      1 / (N : ℝ) ^ α - 1 / ((N + k : ℝ) ^ α) := by
    induction k with
    | zero => simp [delta]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [delta]
      push_cast
      ring
  have hpow' : Tendsto (fun k : ℕ => 1 / ((N + k : ℝ) ^ α)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < α)).comp hNplus
    have heq (k : ℕ) : (N + k : ℝ) ^ (-α) = 1 / ((N + k : ℝ) ^ α) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ (N + k : ℝ))]
      simp [one_div]
    exact h.congr' (Filter.Eventually.of_forall fun k => heq k)
  have hsumd_lim : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, delta m) atTop
      (nhds (1 / (N : ℝ) ^ α)) := by
    have hconst : Tendsto (fun _ : ℕ => 1 / (N : ℝ) ^ α) atTop
        (nhds (1 / (N : ℝ) ^ α)) := tendsto_const_nhds
    have h := hconst.sub hpow'
    have heq : ∀ k : ℕ,
        (1 / (N : ℝ) ^ α - 1 / ((N + k : ℝ) ^ α)) = ∑ m ∈ Finset.range k, delta m := by
      intro k
      symm
      exact hdpartial k
    simpa using h.congr' (Filter.Eventually.of_forall heq)
  have hdnnonneg : ∀ m, 0 ≤ delta m := by
    intro m
    have h' := hcmp₂ m
    have hgapm : 0 ≤ g m - f m := sub_nonneg.mpr (hcmp₁ m)
    dsimp [delta] at h' ⊢
    linarith
  have hsumd : HasSum delta (1 / (N : ℝ) ^ α) :=
    (hasSum_iff_tendsto_nat_of_nonneg hdnnonneg _).2 hsumd_lim
  have hgapnonneg : ∀ m, 0 ≤ g m - f m := by intro m; exact sub_nonneg.mpr (hcmp₁ m)
  have hgap_summable : Summable (fun m => g m - f m) := hsumg.summable.sub hf
  have hgap_le : ∀ m, g m - f m ≤ delta m := by
    intro m
    have h := hcmp₂ m
    dsimp [delta] at h ⊢
    linarith [hcmp₁ m]
  have hgap : (∑' m, (g m - f m)) ≤ 1 / (N : ℝ) ^ α :=
    calc
      _ ≤ ∑' m, delta m := Summable.tsum_le_tsum hgap_le hgap_summable hsumd.summable
      _ = _ := hsumd.tsum_eq
  have hdiff' : (∑' m, g m) - (∑' m, f m) = ∑' m, (g m - f m) :=
    (hsumg.summable.tsum_sub hf).symm
  have hupper : ∑' m, f m ≤ ((N : ℝ) ^ (1 - α)) / (α - 1) := by
    calc
      _ ≤ ∑' m, g m := Summable.tsum_le_tsum hcmp₁ hf hsumg.summable
      _ = _ := hsumg.tsum_eq
  rw [abs_le]
  constructor
  · have hlower : ((N : ℝ) ^ (1 - α)) / (α - 1) - (∑' m, f m) ≤
        1 / (N : ℝ) ^ α := by
      calc
        _ = (∑' m, g m) - (∑' m, f m) := by rw [hsumg.tsum_eq]
        _ = ∑' m, (g m - f m) := hdiff'
        _ ≤ _ := hgap
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpowN : (N : ℝ) ^ (-α) = 1 / (N : ℝ) ^ α := by
      rw [Real.rpow_neg hn.le]
      simp [one_div]
    rw [hpowN]
    linarith
  · have hnonneg : 0 ≤ (N : ℝ) ^ (-α) := Real.rpow_nonneg (by positivity) _
    linarith [hupper]

lemma partial_zeta_tail_identity (α : ℝ) (hα : 1 < α) (M : ℕ) :
    (∑ b ∈ Finset.Ioc 0 M, 1 / ((b : ℝ) ^ α)) +
        (∑' m : ℕ, 1 / ((M + m + 1 : ℝ) ^ α)) = (riemannZeta (α : ℂ)).re := by
  let q : ℕ → ℝ := fun n => 1 / ((n + 1 : ℝ) ^ α)
  have hq : Summable q := by
    have h := (Real.summable_one_div_nat_add_rpow 1 α).mpr hα
    exact h.congr fun n => by
      rw [abs_of_nonneg (by positivity)]
  have hfin : (∑ b ∈ Finset.Ioc 0 M, 1 / ((b : ℝ) ^ α)) =
      ∑ n ∈ Finset.range M, q n := by
    apply Finset.sum_bij (fun b _ => b - 1)
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      simp only [Finset.mem_range]
      omega
    · intro b hb c hc hbc
      simp only [Finset.mem_Ioc] at hb hc
      omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      have hbcast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by norm_cast; omega
      simp [q, hbcast]
  have hshift := hq.sum_add_tsum_nat_add M
  have htail : (∑' n : ℕ, q (n + M)) = ∑' n : ℕ, 1 / ((M + n + 1 : ℝ) ^ α) := by
    apply tsum_congr
    intro n
    dsimp [q]
    congr 2
    push_cast
    ring
  have hz := riemannZeta_real_tsum α hα
  calc
    _ = (∑ n ∈ Finset.range M, q n) + ∑' n : ℕ, q (n + M) := by rw [hfin, ← htail]
    _ = ∑' n : ℕ, q n := hshift
    _ = _ := hz.symm

lemma partial_zeta_error (α : ℝ) (hα : 1 < α) {M : ℕ} (hM : 0 < M) :
    |(∑ b ∈ Finset.Ioc 0 M, (b : ℝ) ^ (-α)) - (riemannZeta (α : ℂ)).re +
        ((M : ℝ) ^ (1 - α)) / (α - 1)| ≤ (M : ℝ) ^ (-α) := by
  have hsum : (∑ b ∈ Finset.Ioc 0 M, (b : ℝ) ^ (-α)) =
      ∑ b ∈ Finset.Ioc 0 M, 1 / ((b : ℝ) ^ α) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (Finset.mem_Ioc.mp hb).1
    rw [Real.rpow_neg hb0.le]
    simp [one_div]
  have hid := partial_zeta_tail_identity α hα M
  rw [← hsum] at hid
  have htail := power_tail_bound α hα hM
  have hform : (∑ b ∈ Finset.Ioc 0 M, (b : ℝ) ^ (-α)) - (riemannZeta (α : ℂ)).re +
      ((M : ℝ) ^ (1 - α)) / (α - 1) =
      ((M : ℝ) ^ (1 - α)) / (α - 1) -
        (∑' m : ℕ, 1 / ((M + m + 1 : ℝ) ^ α)) := by
    linarith [hid]
  rw [hform]
  have htail' : |(∑' m : ℕ, 1 / ((M + m + 1 : ℝ) ^ α)) -
      ((M : ℝ) ^ (1 - α)) / (α - 1)| ≤ (M : ℝ) ^ (-α) := htail
  simpa [abs_sub_comm] using htail'

lemma power_unit_interval_upper (α : ℝ) (hα : 1 < α) {M : ℕ} (hM : 0 < M) :
    ((M : ℝ) ^ (1 - α) - ((M + 1 : ℕ) : ℝ) ^ (1 - α)) ≤
      (α - 1) * (M : ℝ) ^ (-α) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-α))
      (Set.Icc (M : ℝ) ((M + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hM) hx.1
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hInt : (∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-α)) =
      (((M + 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (1 - α) := by
    rw [integral_rpow (Or.inr ⟨by linarith [hα],
      Set.notMem_uIcc_of_lt (by exact_mod_cast hM) (by positivity)⟩)]
    simp_rw [show (-α : ℝ) + 1 = 1 - α by ring]
  have hUpper := hanti.integral_le_sum_Ico (a := M) (b := M + 1) (by omega)
  have hsum : (∑ n ∈ Finset.Ico M (M + 1), (n : ℝ) ^ (-α)) = (M : ℝ) ^ (-α) := by
    have hs : Finset.Ico M (M + 1) = {M} := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton]
  rw [hsum, hInt] at hUpper
  have hden : 0 < α - 1 := by linarith
  rw [show (((M + 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (1 - α) =
      ((M : ℝ) ^ (1 - α) - ((M + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) by
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by norm_cast
    rw [hcast]
    have hnum : ((M : ℝ) + 1) ^ (1 - α) - (M : ℝ) ^ (1 - α) =
        -((M : ℝ) ^ (1 - α) - ((M : ℝ) + 1) ^ (1 - α)) := by ring
    have hinv : (1 - α : ℝ)⁻¹ = -((α - 1 : ℝ)⁻¹) := by
      rw [show (1 - α : ℝ) = -(α - 1) by ring, inv_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv, hnum, hinv]
    ring] at hUpper
  simpa [mul_comm] using (div_le_iff₀ hden).mp hUpper

lemma power_unit_interval_increasing (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {M : ℕ} (hM : 0 < M) :
    (((M + 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) ≤
      (1 - α) * (M : ℝ) ^ (-α) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-α))
      (Set.Icc (M : ℝ) ((M + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hM) hx.1
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hInt : (∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-α)) =
      (((M + 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (1 - α) := by
    rw [integral_rpow (Or.inr ⟨by linarith [hα1],
      Set.notMem_uIcc_of_lt (by exact_mod_cast hM) (by positivity)⟩)]
    simp_rw [show (-α : ℝ) + 1 = 1 - α by ring]
  have hUpper := hanti.integral_le_sum_Ico (a := M) (b := M + 1) (by omega)
  have hsum : (∑ n ∈ Finset.Ico M (M + 1), (n : ℝ) ^ (-α)) = (M : ℝ) ^ (-α) := by
    have hs : Finset.Ico M (M + 1) = {M} := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton]
  rw [hsum, hInt] at hUpper
  have hden : 0 < 1 - α := by linarith
  simpa [mul_comm] using (div_le_iff₀ hden).mp hUpper

lemma finite_invpow_upper (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α)) ≤
      ((N : ℝ) ^ (1 - α)) / (1 - α) + 1 / (1 - α) := by
  have h := sum_invpow_lt_error α hα0 hα1 hN
  have hupper := (abs_le.mp h).2
  linarith

lemma nat_div_real_bounds {N a : ℕ} (ha : 0 < a) :
    ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a ∧
      (N : ℝ) / a < (N / a : ℕ) + 1 := by
  have hmulLo : a * (N / a) ≤ N := Nat.mul_div_le N a
  have hmulHi : N < a * (N / a + 1) := Nat.lt_mul_div_succ N ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  constructor
  · apply (le_div_iff₀ haR).2
    have hmulLo' : (N / a) * a ≤ N := by simpa [Nat.mul_comm] using hmulLo
    exact_mod_cast hmulLo'
  · apply (div_lt_iff₀ haR).2
    have hmulHi' : N < (N / a + 1) * a := by simpa [Nat.mul_comm] using hmulHi
    exact_mod_cast hmulHi'

lemma floor_power_error (α : ℝ) (hα : 1 < α) {N a : ℕ}
    (ha : 0 < a) (hNa : a ≤ N) :
    |((N / a : ℕ) : ℝ) ^ (1 - α) - ((N : ℝ) / a) ^ (1 - α)| ≤
      (α - 1) * ((N / a : ℕ) : ℝ) ^ (-α) := by
  let m : ℕ := N / a
  have hmpos : 0 < m := Nat.div_pos hNa ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hbounds := nat_div_real_bounds (N := N) ha
  have hboundsM : (m : ℝ) ≤ (N : ℝ) / a ∧
      (N : ℝ) / a < (m : ℝ) + 1 := by simpa [m] using hbounds
  have hdecrlo : ((N : ℝ) / a) ^ (1 - α) ≤ (m : ℝ) ^ (1 - α) := by
    exact Real.rpow_le_rpow_of_nonpos hmR hboundsM.1 (by linarith)
  have hdecrhi : ((m + 1 : ℕ) : ℝ) ^ (1 - α) ≤ ((N : ℝ) / a) ^ (1 - α) := by
    have hmcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_cast
    rw [hmcast]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hmR hboundsM.1)
      hboundsM.2.le (by linarith)
  have hunit := power_unit_interval_upper α hα hmpos
  have hnonneg : 0 ≤ (m : ℝ) ^ (1 - α) - ((N : ℝ) / a) ^ (1 - α) :=
    sub_nonneg.mpr hdecrlo
  have hupper : (m : ℝ) ^ (1 - α) - ((N : ℝ) / a) ^ (1 - α) ≤
      (α - 1) * (m : ℝ) ^ (-α) := by
    linarith
  rw [abs_of_nonneg hnonneg]
  simpa [m] using hupper

lemma floor_power_error_lt (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {N a : ℕ} (ha : 0 < a) (hNa : a ≤ N) :
    |((N : ℝ) / a) ^ (1 - α) - ((N / a : ℕ) : ℝ) ^ (1 - α)| ≤
      (1 - α) * ((N / a : ℕ) : ℝ) ^ (-α) := by
  let m : ℕ := N / a
  have hmpos : 0 < m := Nat.div_pos hNa ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hbounds := nat_div_real_bounds (N := N) ha
  have hboundsM : (m : ℝ) ≤ (N : ℝ) / a ∧
      (N : ℝ) / a < (m : ℝ) + 1 := by simpa [m] using hbounds
  have hincLo : (m : ℝ) ^ (1 - α) ≤ ((N : ℝ) / a) ^ (1 - α) := by
    exact Real.rpow_le_rpow (by linarith) hboundsM.1 (by linarith)
  have hincHi : ((N : ℝ) / a) ^ (1 - α) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
    have hmcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_cast
    rw [hmcast]
    exact Real.rpow_le_rpow (by linarith) hboundsM.2.le (by linarith)
  have hunit := power_unit_interval_increasing α hα0 hα1 hmpos
  have hnonneg : 0 ≤ ((N : ℝ) / a) ^ (1 - α) - (m : ℝ) ^ (1 - α) :=
    sub_nonneg.mpr hincLo
  have hupper : ((N : ℝ) / a) ^ (1 - α) - (m : ℝ) ^ (1 - α) ≤
      (1 - α) * (m : ℝ) ^ (-α) := by
    linarith
  rw [abs_of_nonneg hnonneg]
  simpa [m] using hupper

lemma floor_weight_error_bound (α : ℝ) (hα : 1 < α) {N a : ℕ}
    (ha : 0 < a) (hNa : a ≤ N) :
    (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) ≤
      2 ^ α * (N : ℝ) ^ (-α) := by
  have hmpos : 0 < N / a := Nat.div_pos hNa ha
  have hm1 : 1 ≤ N / a := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hmR : (1 : ℝ) ≤ (N / a : ℕ) := by exact_mod_cast hm1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := nat_div_real_bounds (N := N) ha
  have hyR : (0 : ℝ) < (N : ℝ) / a := div_pos hNR haR
  have hhalf : ((N : ℝ) / a) / 2 ≤ (N / a : ℕ) := by
    have hupper : (N : ℝ) / a < (N / a : ℕ) + 1 := hb.2
    have hone : (1 : ℝ) ≤ (N / a : ℕ) := by exact_mod_cast hm1
    nlinarith
  have hpow : ((N / a : ℕ) : ℝ) ^ (-α) ≤
      (((N : ℝ) / a) / 2) ^ (-α) := by
    exact Real.rpow_le_rpow_of_nonpos (div_pos hyR (by norm_num)) hhalf (by linarith)
  have haPow : 0 ≤ (a : ℝ) ^ (-α) := by positivity
  have hratio : (a : ℝ) ^ (-α) * (((N : ℝ) / a) / 2) ^ (-α) =
      2 ^ α * (N : ℝ) ^ (-α) := by
    have hdiv : ((N : ℝ) / a) / 2 = (N : ℝ) / (2 * a) := by field_simp
    rw [hdiv, Real.div_rpow (by positivity) (by positivity)]
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hpa : (a : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos haR _).ne'
    have hp2 : (2 : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hpa, hp2]
    have htwo : (2 : ℝ) ^ α * 2 ^ (-α) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : α + (-α) = 0 := by ring
      rw [this, Real.rpow_zero]
    nlinarith
  calc
    _ ≤ (a : ℝ) ^ (-α) * (((N : ℝ) / a) / 2) ^ (-α) :=
      mul_le_mul_of_nonneg_left hpow haPow
    _ = _ := hratio

lemma nat_rpow_neg_identity (α : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ 1 * (N : ℝ) ^ (-α) := by simp
    _ = (N : ℝ) ^ (1 + (-α)) := (Real.rpow_add hNR 1 (-α)).symm
    _ = (N : ℝ) ^ (1 - α) := by congr 1 <;> ring

lemma integer_weighted_sum_eq_early (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) =
      ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (b : ℝ) ^ (-α) := by
  have hconvert : (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) =
      ∑ n ∈ Finset.Ioc 0 N, (d n : ℝ) * (n : ℝ) ^ (-α) := by
    rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
    apply Finset.sum_congr rfl
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [Real.rpow_neg hnR.le]
    field_simp
  rw [hconvert]
  exact weighted_divisor_sum_eq α N

lemma harmonic_log_diff_bound_early {N : ℕ} (hN : 0 < N) :
    |(harmonic N : ℝ) - Real.log N| ≤ 1 := by
  have hlogstep : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_add_right N 1
  have hloglo : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    have h := log_add_one_le_harmonic N
    simpa [Nat.cast_add] using hlogstep.trans h
  have hloghi : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
  rw [abs_le]
  constructor <;> linarith

lemma harmonic_sum_Ioc_early (N : ℕ) :
    (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) = (harmonic N : ℝ) := by
  rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma weighted_main_identity_early (α : ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ a ∈ Finset.Ioc 0 N,
      (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α)) =
      (N : ℝ) ^ (1 - α) * (harmonic N : ℝ) := by
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α) =
        (N : ℝ) ^ (1 - α) * (1 / (a : ℝ)) := by
    have haR : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.div_rpow (le_of_lt hNR) (le_of_lt haR)]
    rw [div_eq_mul_inv, Real.rpow_neg haR.le]
    have hpowprod : (a : ℝ) ^ α * (a : ℝ) ^ (1 - α) = a := by
      rw [← Real.rpow_add haR]
      have hexp : α + (1 - α) = 1 := by ring
      rw [hexp, Real.rpow_one]
    field_simp
    exact hpowprod.symm
  calc
    _ = ∑ a ∈ Finset.Ioc 0 N, (N : ℝ) ^ (1 - α) * (1 / (a : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hterm a ha
    _ = (N : ℝ) ^ (1 - α) *
        (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) := by rw [Finset.mul_sum]
    _ = _ := by rw [harmonic_sum_Ioc_early]

lemma integer_cutoff_bound_gt (α : ℝ) (hα : 1 < α) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
      (((N : ℝ) ^ (1 - α) * Real.log N) / (1 - α)) -
        ((riemannZeta (α : ℂ)).re) ^ 2‖ ≤
      (2 * 2 ^ α + ‖(riemannZeta (α : ℂ)).re‖ *
        (1 + 1 / (α - 1)) + 1 / (α - 1)) * (N : ℝ) ^ (1 - α) := by
  let p : ℝ := 1 - α
  let r : ℝ := α - 1
  let Z : ℝ := (riemannZeta (α : ℂ)).re
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α
  let H : ℕ → ℝ := fun m => ∑ b ∈ Finset.Ioc 0 m, (b : ℝ) ^ (-α)
  let T : ℝ := ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α)
  let y : ℕ → ℝ := fun a => (N : ℝ) / a
  have hp : p = -r := by dsimp [p, r]; ring
  have hr : 0 < r := by dsimp [r]; linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < N := by omega
  have hdecomp : S = ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * H (N / a) := by
    dsimp [S, H]
    exact integer_weighted_sum_eq_early α N
  have hTzeta : ‖T - Z‖ ≤ (1 + 1 / r) * (N : ℝ) ^ p := by
    have htail := partial_zeta_error α hα hNpos
    have hTident : T = ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) := rfl
    have hsmall : (N : ℝ) ^ (-α) ≤ (N : ℝ) ^ p := by
      rw [hp]
      exact Real.rpow_le_rpow_of_exponent_le hNR (by dsimp [r]; linarith)
    have htail' : ‖T - Z + (N : ℝ) ^ p / r‖ ≤ (N : ℝ) ^ (-α) := by
      dsimp [T, Z, p, r]
      simpa using htail
    have hid : T - Z = (T - Z + (N : ℝ) ^ p / r) - (N : ℝ) ^ p / r := by ring
    rw [hid]
    calc
      _ ≤ ‖T - Z + (N : ℝ) ^ p / r‖ + ‖(N : ℝ) ^ p / r‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) ^ (-α) + (N : ℝ) ^ p / r := by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt hr))]
        exact add_le_add htail' le_rfl
      _ ≤ (1 + 1 / r) * (N : ℝ) ^ p := by
        calc
          _ ≤ (N : ℝ) ^ p + (N : ℝ) ^ p / r := add_le_add hsmall le_rfl
          _ = (1 + 1 / r) * (N : ℝ) ^ p := by ring
  have hlog : ‖(harmonic N : ℝ) - Real.log N‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact harmonic_log_diff_bound_early hNpos
  have hmainid : (∑ a ∈ Finset.Ioc 0 N,
      (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r)) =
        Z * T - ((N : ℝ) ^ p / r) * (harmonic N : ℝ) := by
    have hfirst : (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * Z) = Z * T := by
      calc
        _ = ∑ a ∈ Finset.Ioc 0 N, Z * (a : ℝ) ^ (-α) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = Z * T := by rw [Finset.mul_sum]
    have hsecond : (∑ a ∈ Finset.Ioc 0 N,
        (1 / r) * ((a : ℝ) ^ (-α) * (y a) ^ p)) =
          (1 / r) * (∑ a ∈ Finset.Ioc 0 N,
            (a : ℝ) ^ (-α) * (y a) ^ p) := by rw [Finset.mul_sum]
    have hmodel' : (∑ a ∈ Finset.Ioc 0 N,
        (a : ℝ) ^ (-α) * (y a) ^ p) =
          (N : ℝ) ^ p * (harmonic N : ℝ) := by
      dsimp [y, p]
      exact weighted_main_identity_early α N hNpos
    calc
      _ = ∑ a ∈ Finset.Ioc 0 N,
          ((a : ℝ) ^ (-α) * Z -
            ((1 / r) * ((a : ℝ) ^ (-α) * (y a) ^ p))) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * Z) -
          ∑ a ∈ Finset.Ioc 0 N,
            ((1 / r) * ((a : ℝ) ^ (-α) * (y a) ^ p)) := by
              rw [Finset.sum_sub_distrib]
      _ = Z * T - (1 / r) *
          (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * (y a) ^ p) := by
              rw [hfirst, hsecond]
      _ = _ := by rw [hmodel']; ring
  let Q : ℝ := ∑ a ∈ Finset.Ioc 0 N,
      (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r)
  have hQid : Q = Z * T - ((N : ℝ) ^ p / r) * (harmonic N : ℝ) := by
    dsimp [Q]
    exact hmainid
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      ‖(a : ℝ) ^ (-α) * H (N / a) -
        (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r)‖ ≤
        2 * 2 ^ α * (N : ℝ) ^ (-α) := by
    rcases Finset.mem_Ioc.mp ha with ⟨ha0, haN⟩
    have hpart := partial_zeta_error α hα (Nat.div_pos haN ha0)
    have hfloor := floor_power_error α hα ha0 haN
    have hweight := floor_weight_error_bound α hα ha0 haN
    have hpa : 0 ≤ (a : ℝ) ^ (-α) := by positivity
    have hpartial : ‖H (N / a) -
        (Z - ((N / a : ℕ) : ℝ) ^ p / r)‖ ≤ ((N / a : ℕ) : ℝ) ^ (-α) := by
      dsimp [H, Z, p, r]
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpart
    have hfloor' : ‖(y a) ^ p - ((N / a : ℕ) : ℝ) ^ p‖ ≤
        r * ((N / a : ℕ) : ℝ) ^ (-α) := by
      change |((N : ℝ) / a) ^ (1 - α) -
        ((N / a : ℕ) : ℝ) ^ (1 - α)| ≤ (α - 1) *
          ((N / a : ℕ) : ℝ) ^ (-α)
      rw [abs_sub_comm]
      exact hfloor
    have hsplit : (a : ℝ) ^ (-α) * H (N / a) -
        (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r) =
        (a : ℝ) ^ (-α) * (H (N / a) -
          (Z - ((N / a : ℕ) : ℝ) ^ p / r)) +
        (a : ℝ) ^ (-α) * ((y a) ^ p - ((N / a : ℕ) : ℝ) ^ p) / r := by ring
    rw [hsplit]
    calc
      _ ≤ ‖(a : ℝ) ^ (-α) * (H (N / a) -
            (Z - ((N / a : ℕ) : ℝ) ^ p / r))‖ +
          ‖(a : ℝ) ^ (-α) * ((y a) ^ p - ((N / a : ℕ) : ℝ) ^ p) / r‖ := norm_add_le _ _
      _ ≤ (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) +
          (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) := by
        rw [norm_mul, Real.norm_of_nonneg hpa]
        have hfirst : (a : ℝ) ^ (-α) *
            ‖H (N / a) - (Z - ((N / a : ℕ) : ℝ) ^ p / r)‖ ≤
              (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left hpartial hpa
        have hsecond : ‖(a : ℝ) ^ (-α) *
              ((y a) ^ p - ((N / a : ℕ) : ℝ) ^ p) / r‖ ≤
              (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) := by
          rw [norm_div, norm_mul, Real.norm_of_nonneg hpa,
            Real.norm_of_nonneg (le_of_lt hr)]
          calc
            (a : ℝ) ^ (-α) *
                ‖(y a) ^ p - ((N / a : ℕ) : ℝ) ^ p‖ / r ≤
              (a : ℝ) ^ (-α) *
                (r * ((N / a : ℕ) : ℝ) ^ (-α)) / r := by
                  apply div_le_div_of_nonneg_right ?_ (le_of_lt hr)
                  exact mul_le_mul_of_nonneg_left hfloor' hpa
            _ = (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) := by field_simp
        exact add_le_add hfirst hsecond
      _ ≤ 2 * 2 ^ α * (N : ℝ) ^ (-α) := by
        calc
          _ = 2 * ((a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α)) := by ring
          _ ≤ 2 * (2 ^ α * (N : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
          _ = _ := by ring
  have hSminusQ : ‖S - Q‖ ≤ 2 * 2 ^ α * (N : ℝ) ^ p := by
    rw [hdecomp]
    dsimp [Q]
    have hEq : (∑ a ∈ Finset.Ioc 0 N,
        ((a : ℝ) ^ (-α) * H (N / a) -
          (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r))) =
        (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * H (N / a)) -
          ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r) := by
      rw [Finset.sum_sub_distrib]
    rw [← hEq]
    calc
      _ ≤ ∑ a ∈ Finset.Ioc 0 N,
          ‖(a : ℝ) ^ (-α) * H (N / a) -
            (a : ℝ) ^ (-α) * (Z - (y a) ^ p / r)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.Ioc 0 N, 2 * 2 ^ α * (N : ℝ) ^ (-α) :=
        Finset.sum_le_sum fun a ha => hterm a ha
      _ = (N : ℝ) * (2 * 2 ^ α * (N : ℝ) ^ (-α)) := by simp [Nat.card_Ioc]
      _ = 2 * 2 ^ α * (N : ℝ) ^ p := by
        calc
          _ = 2 * 2 ^ α * ((N : ℝ) * (N : ℝ) ^ (-α)) := by ring
          _ = _ := by rw [nat_rpow_neg_identity α hNpos]
  have hmodel : ‖Q - (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r)‖ ≤
      (‖Z‖ * (1 + 1 / r) + 1 / r) * (N : ℝ) ^ p := by
    rw [hQid]
    have hid : Z * T - ((N : ℝ) ^ p / r) * (harmonic N : ℝ) -
        (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r) =
        Z * (T - Z) - ((N : ℝ) ^ p / r) *
          ((harmonic N : ℝ) - Real.log N) := by ring
    rw [hid]
    calc
      _ ≤ ‖Z * (T - Z)‖ +
          ‖((N : ℝ) ^ p / r) * ((harmonic N : ℝ) - Real.log N)‖ := norm_sub_le _ _
      _ ≤ ‖Z‖ * ((1 + 1 / r) * (N : ℝ) ^ p) +
          ((N : ℝ) ^ p / r) * 1 := by
        rw [norm_mul, norm_mul,
          Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt hr))]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hTzeta (norm_nonneg Z))
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by ring
  have hcombine : ‖S - (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r)‖ ≤
      (2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r) * (N : ℝ) ^ p := by
    calc
      _ = ‖(S - Q) + (Q - (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r))‖ := by congr 1 <;> ring
      _ ≤ ‖S - Q‖ + ‖Q - (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r)‖ := norm_add_le _ _
      _ ≤ _ := by
        calc
          _ ≤ 2 * 2 ^ α * (N : ℝ) ^ p +
              (‖Z‖ * (1 + 1 / r) + 1 / r) * (N : ℝ) ^ p :=
                add_le_add hSminusQ hmodel
          _ = _ := by ring
  have heq : S - ((N : ℝ) ^ (1 - α) * Real.log N) / (1 - α) - Z ^ 2 =
      S - (Z ^ 2 - (N : ℝ) ^ p * Real.log N / r) := by
    dsimp [S, Z, p, r]
    field_simp [show (α - 1 : ℝ) ≠ 0 by linarith,
      show (1 - α : ℝ) ≠ 0 by linarith]
    ring
  rw [heq]
  exact hcombine

lemma invpow_sum_eq_Ioc (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α)) =
      ∑ n ∈ Finset.Ioc 0 N, (n : ℝ) ^ (-α) := by
  rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]

lemma harmonic_sum_Ioc (N : ℕ) :
    (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) = (harmonic N : ℝ) := by
  rw [show Finset.Ioc 0 N = Finset.Icc 1 N by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma harmonic_log_diff_bound {N : ℕ} (hN : 0 < N) :
    |(harmonic N : ℝ) - Real.log N| ≤ 1 := by
  have hloglo : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    have hlogstep : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.le_add_right N 1
    have h := log_add_one_le_harmonic N
    simpa [Nat.cast_add] using hlogstep.trans h
  have hloghi : (harmonic N : ℝ) ≤ 1 + Real.log N := by
    exact harmonic_le_one_add_log N
  rw [abs_le]
  constructor <;> linarith

lemma finite_invpow_abs_bound (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) ≤
      ((N : ℝ) ^ (1 - α) + 1) / (1 - α) := by
  have h := finite_invpow_upper α hα0 hα1 hN
  have hp : 0 < 1 - α := by linarith
  rw [add_div]
  calc
    _ ≤ (N : ℝ) ^ (1 - α) / (1 - α) + 1 / (1 - α) := h
    _ = _ := by ring

lemma weighted_main_identity (α : ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ a ∈ Finset.Ioc 0 N,
      (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α)) =
      (N : ℝ) ^ (1 - α) * (harmonic N : ℝ) := by
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α) =
        (N : ℝ) ^ (1 - α) * (1 / (a : ℝ)) := by
    have haR : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.div_rpow (le_of_lt hNR) (le_of_lt haR)]
    rw [div_eq_mul_inv, Real.rpow_neg haR.le]
    have hpowprod : (a : ℝ) ^ α * (a : ℝ) ^ (1 - α) = a := by
      rw [← Real.rpow_add haR]
      have hexp : α + (1 - α) = 1 := by ring
      rw [hexp, Real.rpow_one]
    field_simp
    exact hpowprod.symm
  calc
    _ = ∑ a ∈ Finset.Ioc 0 N, (N : ℝ) ^ (1 - α) * (1 / (a : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hterm a ha
    _ = (N : ℝ) ^ (1 - α) *
        (∑ a ∈ Finset.Ioc 0 N, 1 / (a : ℝ)) := by rw [Finset.mul_sum]
    _ = _ := by rw [harmonic_sum_Ioc]

lemma floor_power_log_error (α x : ℝ) {N : ℕ} (hα : 0 < α)
    (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x) (hxN : x < (N : ℝ) + 1) :
    |x ^ (1 - α) * Real.log x - (N : ℝ) ^ (1 - α) * Real.log N| ≤
      (2 * |1 - α| + 1) * (N : ℝ) ^ (1 - α) := by
  by_cases hEq : x = N
  · subst x
    simp
    positivity
  have hNlt : (N : ℝ) < x := lt_of_le_of_ne hNx (Ne.symm hEq)
  let p : ℝ := 1 - α
  let f : ℝ → ℝ := fun t => t ^ p * Real.log t
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hxpos : 0 < x := lt_of_lt_of_le hNpos hNx
  have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have htwoN : x ≤ 2 * (N : ℝ) := by nlinarith
  have hcont : ContinuousOn f (Set.Icc (N : ℝ) x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    exact ((Real.continuousAt_rpow_const t p (Or.inl htne)).mul
      (Real.continuousAt_log htne)).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (N : ℝ) x,
      HasDerivAt f (t ^ (p - 1) * (p * Real.log t + 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1.le
    have htne : t ≠ 0 := ne_of_gt htpos
    have hr := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl htne)
    have hl := Real.hasDerivAt_log htne
    have hmul := hr.mul hl
    convert hmul using 1
    have hrpow : t ^ (p - 1) = t ^ p / t := Real.rpow_sub_one htne p
    rw [hrpow]
    field_simp [htne]
  have hdiffOn : DifferentiableOn ℝ f (Set.Ioo (N : ℝ) x) := by
    intro t ht
    exact (hdiff t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f hNlt hcont hdiffOn
  have hcLo : (N : ℝ) ≤ c := hc.1.le
  have hcHi : c ≤ x := hc.2.le
  have hcpos : 0 < c := lt_of_lt_of_le hNpos hcLo
  have hclog0 : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hclog : Real.log c ≤ 2 * (N : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hcpos
    linarith [h.trans (by linarith : c - 1 ≤ 2 * (N : ℝ))]
  have hnegpow : c ^ (-α) ≤ (N : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hNpos hcLo (by linarith)
  have hcoeff : ‖p * Real.log c + 1‖ ≤ 2 * |p| * (N : ℝ) + 1 := by
    calc
      _ ≤ ‖p * Real.log c‖ + ‖(1 : ℝ)‖ := norm_add_le _ _
      _ = |p| * Real.log c + 1 := by
        rw [norm_mul, Real.norm_of_nonneg hclog0]
        simp [Real.norm_eq_abs]
      _ ≤ 2 * |p| * (N : ℝ) + 1 := by nlinarith [abs_nonneg p]
  have hexp : p - 1 = -α := by dsimp [p]; ring
  have hderivval : deriv f c = c ^ (-α) * (p * Real.log c + 1) := by
    have hcderiv := (hdiff c hc).deriv
    rw [hexp] at hcderiv
    exact hcderiv
  have hderivnorm : ‖deriv f c‖ ≤ (2 * |p| + 1) * (N : ℝ) ^ (1 - α) := by
    rw [hderivval, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hNpow : (N : ℝ) ^ (-α) ≤ (N : ℝ) ^ (1 - α) := by
      exact Real.rpow_le_rpow_of_exponent_le hNle (by linarith)
    have hNmul := nat_rpow_neg_identity α (by omega : 0 < N)
    calc
      _ ≤ (N : ℝ) ^ (-α) * (2 * |p| * (N : ℝ) + 1) :=
        mul_le_mul hnegpow hcoeff (by positivity) (by positivity)
      _ = 2 * |p| * (N : ℝ) ^ (1 - α) + (N : ℝ) ^ (-α) := by
        calc
          _ = 2 * |p| * ((N : ℝ) * (N : ℝ) ^ (-α)) + (N : ℝ) ^ (-α) := by ring
          _ = _ := by rw [hNmul]
      _ ≤ (2 * |p| + 1) * (N : ℝ) ^ (1 - α) := by
        have hpow_nonneg : 0 ≤ (N : ℝ) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
        nlinarith
  have hslope : deriv f c = (f x - f N) / (x - N) := by simpa [f] using hderiv
  have hdiffval : f x - f N = (x - N) * deriv f c := by
    field_simp [ne_of_gt (sub_pos.mpr hNlt)] at hslope
    nlinarith
  have hdist : |x - N| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hNx)]
    linarith
  have hderivabs : |deriv f c| ≤ (2 * |p| + 1) * (N : ℝ) ^ (1 - α) := by
    simpa [Real.norm_eq_abs] using hderivnorm
  rw [show x ^ (1 - α) * Real.log x - (N : ℝ) ^ (1 - α) * Real.log N =
      (x - N) * deriv f c by simpa [f] using hdiffval]
  rw [abs_mul]
  calc
    _ ≤ 1 * |deriv f c| :=
      mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
    _ ≤ (2 * |p| + 1) * (N : ℝ) ^ (1 - α) := by simpa using hderivabs

lemma floor_rpow_scale_gt (α x : ℝ) {N : ℕ} (hα : 1 < α)
    (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x) (hxN : x < (N : ℝ) + 1) :
    (N : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (α - 1) * x ^ (1 - α) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhalf : x / 2 ≤ (N : ℝ) := by nlinarith [hxN, (show (1 : ℝ) ≤ N by exact_mod_cast hN)]
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith : (0 : ℝ) < x) (by norm_num))
    hhalf (by linarith : 1 - α ≤ 0)
  have hscale : (x / 2) ^ (1 - α) = (2 : ℝ) ^ (α - 1) * x ^ (1 - α) := by
    rw [Real.div_rpow (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show 1 - α = -(α - 1) by ring]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp [one_div, mul_comm]
  exact hpow.trans_eq hscale

lemma partial_power_error (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {M : ℕ} (hM : 1 ≤ M) :
    |(∑ b ∈ Finset.Ioc 0 M, (b : ℝ) ^ (-α)) -
        ((M : ℝ) ^ (1 - α)) / (1 - α)| ≤ 1 / (1 - α) := by
  have h := sum_invpow_lt_error α hα0 hα1 hM
  rw [invpow_sum_eq_Ioc] at h
  exact h

lemma integer_weighted_sum_eq (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) =
      ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (b : ℝ) ^ (-α) := by
  have hconvert : (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) =
      ∑ n ∈ Finset.Ioc 0 N, (d n : ℝ) * (n : ℝ) ^ (-α) := by
    rw [show Finset.Icc 1 N = Finset.Ioc 0 N by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
    apply Finset.sum_congr rfl
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [Real.rpow_neg hnR.le]
    field_simp
  rw [hconvert]
  exact weighted_divisor_sum_eq α N

lemma integer_cutoff_bound_lt (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
      (((N : ℝ) ^ (1 - α) * Real.log N) / (1 - α))‖ ≤
      (2 / (1 - α) ^ 2 + 3 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  let p : ℝ := 1 - α
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α
  let H : ℕ → ℝ := fun m => ∑ b ∈ Finset.Ioc 0 m, (b : ℝ) ^ (-α)
  let y : ℕ → ℝ := fun a => (N : ℝ) / a
  have hp : 0 < p := by dsimp [p]; linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < N := by omega
  have hNpow : 1 ≤ (N : ℝ) ^ p := by
    exact Real.one_le_rpow hNR (le_of_lt hp)
  have hdecomp : S = ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * H (N / a) := by
    dsimp [S, H]
    exact integer_weighted_sum_eq α N
  let Q : ℝ := ∑ a ∈ Finset.Ioc 0 N,
      (a : ℝ) ^ (-α) * (y a) ^ p / p
  have hQid : Q = ((N : ℝ) ^ p * (harmonic N : ℝ)) / p := by
    dsimp [Q, y, p]
    rw [show (∑ a ∈ Finset.Ioc 0 N,
        (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α) / (1 - α)) =
        (∑ a ∈ Finset.Ioc 0 N,
          (a : ℝ) ^ (-α) * ((N : ℝ) / a) ^ (1 - α)) / (1 - α) by
      rw [Finset.sum_div]]
    rw [weighted_main_identity α N (by omega)]
  have hsum_bound : (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α)) ≤
      (2 / p) * (N : ℝ) ^ p := by
    rw [← invpow_sum_eq_Ioc]
    have h := finite_invpow_abs_bound α hα0 hα1 hN
    dsimp [p]
    have hp' : 0 < 1 - α := by linarith
    have hcalc : ((N : ℝ) ^ (1 - α) + 1) / (1 - α) ≤
        (2 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
      have hmul := add_le_add_left hNpow 0
      dsimp [p] at hNpow
      rw [add_comm] at hmul
      apply (div_le_iff₀ hp').2
      calc
        (N : ℝ) ^ (1 - α) + 1 ≤ 2 * (N : ℝ) ^ (1 - α) := by nlinarith
        _ = (2 / (1 - α) * (N : ℝ) ^ (1 - α)) * (1 - α) := by field_simp
    exact h.trans hcalc
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioc 0 N) :
      ‖(a : ℝ) ^ (-α) * H (N / a) -
        (a : ℝ) ^ (-α) * (y a) ^ p / p‖ ≤
        (a : ℝ) ^ (-α) * (1 / p + 1) := by
    rcases Finset.mem_Ioc.mp ha with ⟨ha0, haN⟩
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    have hmpos : 0 < N / a := Nat.div_pos haN ha0
    have hm1 : 1 ≤ N / a := Nat.one_le_iff_ne_zero.mpr (by omega)
    have hpErr := partial_power_error α hα0 hα1 hm1
    have hfloor := floor_power_error_lt α hα0 hα1 ha0 haN
    have hmPowNonneg : 0 ≤ ((N / a : ℕ) : ℝ) ^ (-α) := by positivity
    have haPowNonneg : 0 ≤ (a : ℝ) ^ (-α) := by positivity
    have hpartial : ‖H (N / a) -
        ((N / a : ℕ) : ℝ) ^ p / p‖ ≤ 1 / p := by
      dsimp [H, p]
      simpa using hpErr
    have hfloor' : ‖((N / a : ℕ) : ℝ) ^ p - (y a) ^ p‖ ≤
        p * ((N / a : ℕ) : ℝ) ^ (-α) := by
      simpa [y, p, abs_sub_comm] using hfloor
    have hsplit : (a : ℝ) ^ (-α) * H (N / a) -
        (a : ℝ) ^ (-α) * (y a) ^ p / p =
        (a : ℝ) ^ (-α) * (H (N / a) - ((N / a : ℕ) : ℝ) ^ p / p) +
          (a : ℝ) ^ (-α) * (((N / a : ℕ) : ℝ) ^ p - (y a) ^ p) / p := by ring
    rw [hsplit]
    calc
      _ ≤ ‖(a : ℝ) ^ (-α) *
            (H (N / a) - ((N / a : ℕ) : ℝ) ^ p / p)‖ +
          ‖(a : ℝ) ^ (-α) * (((N / a : ℕ) : ℝ) ^ p - (y a) ^ p) / p‖ := norm_add_le _ _
      _ ≤ (a : ℝ) ^ (-α) * (1 / p) +
          (a : ℝ) ^ (-α) * (((N / a : ℕ) : ℝ) ^ (-α)) := by
        rw [norm_mul, Real.norm_of_nonneg haPowNonneg]
        have hfirst : (a : ℝ) ^ (-α) *
            ‖H (N / a) - ((N / a : ℕ) : ℝ) ^ p / p‖ ≤
              (a : ℝ) ^ (-α) * (1 / p) :=
          mul_le_mul_of_nonneg_left hpartial haPowNonneg
        have hsecond : ‖(a : ℝ) ^ (-α) *
              (((N / a : ℕ) : ℝ) ^ p - (y a) ^ p) / p‖ ≤
              (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) := by
          rw [norm_div, norm_mul, Real.norm_of_nonneg haPowNonneg,
            Real.norm_of_nonneg (le_of_lt hp)]
          calc
            (a : ℝ) ^ (-α) *
                ‖((N / a : ℕ) : ℝ) ^ p - (y a) ^ p‖ / p ≤
              (a : ℝ) ^ (-α) *
                (p * ((N / a : ℕ) : ℝ) ^ (-α)) / p := by
                  apply div_le_div_of_nonneg_right ?_ (le_of_lt hp)
                  exact mul_le_mul_of_nonneg_left hfloor' haPowNonneg
            _ = (a : ℝ) ^ (-α) * ((N / a : ℕ) : ℝ) ^ (-α) := by field_simp
        exact add_le_add hfirst hsecond
      _ ≤ (a : ℝ) ^ (-α) * (1 / p + 1) := by
        have hmle : ((N / a : ℕ) : ℝ) ^ (-α) ≤ 1 := by
          have hbase : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ) := by exact_mod_cast hm1
          exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
        nlinarith [mul_nonneg haPowNonneg (sub_nonneg.mpr hmle)]
  have hSminusQ : ‖S - Q‖ ≤ (1 / p + 1) *
      ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) := by
    rw [hdecomp]
    dsimp [Q]
    have hEq : (∑ a ∈ Finset.Ioc 0 N,
        ((a : ℝ) ^ (-α) * H (N / a) -
          (a : ℝ) ^ (-α) * (y a) ^ p / p)) =
        (∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * H (N / a)) -
          ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) * (y a) ^ p / p := by
      rw [Finset.sum_sub_distrib]
    rw [← hEq]
    calc
      _ ≤ ∑ a ∈ Finset.Ioc 0 N,
          ‖(a : ℝ) ^ (-α) * H (N / a) -
            (a : ℝ) ^ (-α) * (y a) ^ p / p‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ioc 0 N,
          (a : ℝ) ^ (-α) * (1 / p + 1) := Finset.sum_le_sum fun a ha => hterm a ha
      _ = (1 / p + 1) * ∑ a ∈ Finset.Ioc 0 N, (a : ℝ) ^ (-α) := by
        calc
          _ = ∑ a ∈ Finset.Ioc 0 N, (1 / p + 1) * (a : ℝ) ^ (-α) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
          _ = _ := by rw [Finset.mul_sum]
  have hmodel : ‖Q - ((N : ℝ) ^ p * Real.log N / p)‖ ≤
      ((N : ℝ) ^ p) / p := by
    rw [hQid]
    rw [show ((N : ℝ) ^ p * (harmonic N : ℝ)) / p -
        (N : ℝ) ^ p * Real.log N / p =
        (N : ℝ) ^ p / p * ((harmonic N : ℝ) - Real.log N) by ring]
    rw [norm_mul]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt hp))]
    have hlog := harmonic_log_diff_bound hNpos
    calc
      _ ≤ (N : ℝ) ^ p / p * 1 := by
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hcombine : ‖S - ((N : ℝ) ^ p * Real.log N / p)‖ ≤
      (1 / p + 1) * ((2 / p) * (N : ℝ) ^ p) + (N : ℝ) ^ p / p := by
    calc
      _ = ‖(S - Q) + (Q - (N : ℝ) ^ p * Real.log N / p)‖ := by congr 1 <;> ring
      _ ≤ ‖S - Q‖ + ‖Q - (N : ℝ) ^ p * Real.log N / p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add
        (hSminusQ.trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity))) hmodel
  have hcoeff : (1 / p + 1) * (2 / p) * (N : ℝ) ^ p +
      (N : ℝ) ^ p / p = (2 / p ^ 2 + 3 / p) * (N : ℝ) ^ p := by
    field_simp
    ring
  calc
    _ = ‖S - (N : ℝ) ^ p * Real.log N / p‖ := by
      dsimp [S, p]
    _ ≤ (2 / p ^ 2 + 3 / p) * (N : ℝ) ^ p := by
      calc
        _ ≤ (1 / p + 1) * (2 / p * (N : ℝ) ^ p) +
            (N : ℝ) ^ p / p := hcombine
        _ = (2 / p ^ 2 + 3 / p) * (N : ℝ) ^ p := by
          calc
            _ = ((1 / p + 1) * (2 / p) + 1 / p) * (N : ℝ) ^ p := by ring
            _ = _ := by
              have hc : (1 / p + 1) * (2 / p) + 1 / p = 2 / p ^ 2 + 3 / p := by
                field_simp
                ring
              rw [hc]
  

/-- (Apostol Ch.3, Ex. 3)
If $x \ge 2$ and $\alpha > 0$, $\alpha \ne 1$, then
\[ \sum_{n\le x}\frac{d(n)}{n^{\alpha}}
   = \frac{x^{1-\alpha}\log x}{1-\alpha} + \zeta(\alpha)^2 + O\!\left(x^{1-\alpha}\right). \] -/
theorem statement (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((d n : ℝ) / (n : ℝ) ^ α))
        - (x ^ (1 - α) * Real.log x) / (1 - α) - ((riemannZeta α).re) ^ 2)
      =O[atTop] (fun x : ℝ => x ^ (1 - α)) := by
  by_cases hlt : α < 1
  · let p : ℝ := 1 - α
    let Z : ℝ := (riemannZeta (α : ℂ)).re
    let C : ℝ := (2 / p ^ 2 + 3 / p) + (2 * p + 1) / p + ‖Z‖ ^ 2
    have hp : 0 < p := by dsimp [p]; linarith
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    let N : ℕ := ⌊x⌋₊
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hNreal : (N : ℝ) ≤ x := by dsimp [N]; exact Nat.floor_le hx0
    have hxN : x < (N : ℝ) + 1 := by dsimp [N]; exact Nat.lt_floor_add_one x
    have hN3 : 3 ≤ N := by apply Nat.le_floor; dsimp [N]; exact hx
    have hN1 : 1 ≤ N := le_trans (by norm_num) hN3
    have hNpos : 0 < N := by omega
    have hNrealpos : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNpow : (N : ℝ) ^ p ≤ x ^ p := by
      exact Real.rpow_le_rpow (by positivity) hNreal (le_of_lt hp)
    have hxpow1 : 1 ≤ x ^ p := Real.one_le_rpow (by linarith) (le_of_lt hp)
    have hcut := integer_cutoff_bound_lt α hα hlt hN1
    have hfloor := floor_power_log_error α x hα hN1 hNreal hxN
    have hbridge : ‖((N : ℝ) ^ p * Real.log N) / p -
        (x ^ p * Real.log x) / p‖ ≤ ((2 * p + 1) / p) * (N : ℝ) ^ p := by
      have hid : ((N : ℝ) ^ p * Real.log N) / p -
          (x ^ p * Real.log x) / p =
          (((N : ℝ) ^ p * Real.log N) - x ^ p * Real.log x) / p := by ring
      rw [hid, norm_div, Real.norm_of_nonneg (le_of_lt hp)]
      have hnum : ‖(N : ℝ) ^ p * Real.log N - x ^ p * Real.log x‖ ≤
          (2 * p + 1) * (N : ℝ) ^ p := by
        rw [Real.norm_eq_abs]
        simpa [p, abs_of_pos hp, abs_sub_comm] using hfloor
      calc
        _ ≤ ((2 * p + 1) * (N : ℝ) ^ p) / p :=
          div_le_div_of_nonneg_right hnum (le_of_lt hp)
        _ = ((2 * p + 1) / p) * (N : ℝ) ^ p := by ring
    have hZconst : ‖Z ^ 2‖ ≤ ‖Z‖ ^ 2 := by rw [norm_pow]
    have hid : (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
        (x ^ p * Real.log x) / p - Z ^ 2 =
        ((∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
            (((N : ℝ) ^ p * Real.log N) / p)) +
          ((((N : ℝ) ^ p * Real.log N) / p - (x ^ p * Real.log x) / p) - Z ^ 2) := by ring
    have hresult : ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
        (x ^ p * Real.log x) / p - Z ^ 2‖ ≤ C * x ^ p := by
      rw [hid]
      calc
        _ ≤ ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
              (((N : ℝ) ^ p * Real.log N) / p)‖ +
            ‖(((N : ℝ) ^ p * Real.log N) / p - (x ^ p * Real.log x) / p) - Z ^ 2‖ :=
              norm_add_le _ _
        _ ≤ (2 / p ^ 2 + 3 / p) * (N : ℝ) ^ p +
            (‖((N : ℝ) ^ p * Real.log N) / p - (x ^ p * Real.log x) / p‖ + ‖Z ^ 2‖) := by
              apply add_le_add hcut
              exact norm_sub_le _ _
        _ ≤ (2 / p ^ 2 + 3 / p) * x ^ p +
            ((2 * p + 1) / p * x ^ p + ‖Z‖ ^ 2) := by
              have hcoef1 : 0 ≤ 2 / p ^ 2 + 3 / p := by positivity
              have hcoef2 : 0 ≤ (2 * p + 1) / p := by positivity
              have hbound1 := mul_le_mul_of_nonneg_left hNpow hcoef1
              have hbound2 := mul_le_mul_of_nonneg_left hNpow hcoef2
              have hbound3 : ‖Z‖ ^ 2 ≤ ‖Z‖ ^ 2 * x ^ p := by nlinarith
              nlinarith [hbridge, hZconst]
        _ ≤ C * x ^ p := by
              dsimp [C]
              nlinarith [hxpow1]
    have hg : ‖x ^ p‖ = x ^ p := Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
    simpa [N, Z, p, hg] using hresult
  · have hgt : 1 < α := lt_of_le_of_ne (le_of_not_gt hlt) hα1.symm
    let p : ℝ := 1 - α
    let r : ℝ := α - 1
    let Z : ℝ := (riemannZeta (α : ℂ)).re
    let K : ℝ := (2 : ℝ) ^ r
    let C : ℝ := (2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r +
        (2 * r + 1) / r) * K
    have hr : 0 < r := by dsimp [r]; linarith
    have hp : p = -r := by dsimp [p, r]; ring
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    let N : ℕ := ⌊x⌋₊
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hNreal : (N : ℝ) ≤ x := by dsimp [N]; exact Nat.floor_le hx0
    have hxN : x < (N : ℝ) + 1 := by dsimp [N]; exact Nat.lt_floor_add_one x
    have hN3 : 3 ≤ N := by apply Nat.le_floor; dsimp [N]; exact hx
    have hN1 : 1 ≤ N := le_trans (by norm_num) hN3
    have hNpos : 0 < N := by omega
    have hNscale := floor_rpow_scale_gt α x hgt hN1 hNreal hxN
    have hcut := integer_cutoff_bound_gt α hgt hN1
    have hfloor := floor_power_log_error α x hα hN1 hNreal hxN
    have hbridge : ‖((N : ℝ) ^ p * Real.log N) / (1 - α) -
        (x ^ p * Real.log x) / (1 - α)‖ ≤ ((2 * r + 1) / r) * (N : ℝ) ^ p := by
      have hid : ((N : ℝ) ^ p * Real.log N) / (1 - α) -
          (x ^ p * Real.log x) / (1 - α) =
          (((N : ℝ) ^ p * Real.log N) - x ^ p * Real.log x) / (1 - α) := by ring
      rw [hid, norm_div]
      rw [show ‖(1 - α : ℝ)‖ = r by
        have hneg : 1 - α < 0 := by linarith
        rw [Real.norm_eq_abs, abs_of_neg hneg]
        dsimp [r]
        ring]
      have hnum : ‖(N : ℝ) ^ (1 - α) * Real.log N -
          x ^ (1 - α) * Real.log x‖ ≤ (2 * r + 1) * (N : ℝ) ^ p := by
        rw [Real.norm_eq_abs]
        have hneg : 1 - α < 0 := by linarith
        have habs : |1 - α| = r := by
          rw [abs_of_neg hneg]
          dsimp [r]
          ring
        simpa [p, habs, abs_sub_comm] using hfloor
      have hpnorm : p = 1 - α := rfl
      rw [← hpnorm] at hnum
      calc
        _ ≤ ((2 * r + 1) * (N : ℝ) ^ p) / r :=
          div_le_div_of_nonneg_right hnum (le_of_lt hr)
        _ = ((2 * r + 1) / r) * (N : ℝ) ^ p := by ring
    have hid : (∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
        (x ^ p * Real.log x) / (1 - α) - Z ^ 2 =
        (((∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
            ((N : ℝ) ^ p * Real.log N) / (1 - α)) - Z ^ 2) +
          (((N : ℝ) ^ p * Real.log N) / (1 - α) - (x ^ p * Real.log x) / (1 - α)) := by ring
    have hresult : ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
        (x ^ p * Real.log x) / (1 - α) - Z ^ 2‖ ≤ C * x ^ p := by
      rw [hid]
      calc
        _ ≤ ‖(∑ n ∈ Finset.Icc 1 N, (d n : ℝ) / (n : ℝ) ^ α) -
              ((N : ℝ) ^ p * Real.log N) / (1 - α) - Z ^ 2‖ +
            ‖((N : ℝ) ^ p * Real.log N) / (1 - α) - (x ^ p * Real.log x) / (1 - α)‖ :=
              norm_add_le _ _
        _ ≤ (2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r) * (N : ℝ) ^ p +
            ((2 * r + 1) / r * (N : ℝ) ^ p) := by
              exact add_le_add hcut hbridge
        _ ≤ C * x ^ p := by
              have hcoef : 0 ≤ 2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r + (2 * r + 1) / r := by
                positivity
              dsimp [C, K]
              calc
                _ = (2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r +
                      (2 * r + 1) / r) * (N : ℝ) ^ p := by
                        rw [Real.norm_eq_abs]
                        ring
                _ ≤ (2 * 2 ^ α + ‖Z‖ * (1 + 1 / r) + 1 / r +
                      (2 * r + 1) / r) * ((2 : ℝ) ^ r * x ^ p) :=
                    mul_le_mul_of_nonneg_left hNscale hcoef
                _ = _ := by
                  rw [Real.norm_eq_abs]
                  ring
    have hg : ‖x ^ p‖ = x ^ p := Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
    simpa [N, Z, p, hg] using hresult

end Apostol_Ch3_Ex3
