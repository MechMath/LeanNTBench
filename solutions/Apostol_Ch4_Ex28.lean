/- Standalone proof of Apostol Ch.4, Ex.28.  The finite Selberg inversion,
   divisor estimates, and normalized Ex.27 identity below are adapted from
   `solutions/Apostol_Ch4_Ex27.lean` (pr465/pr514/pr500/pr653). -/
import Mathlib

/- NT0062 proof. Finite divisor estimates adapted from the independently verified
   NT0064/Ex29 work; Selberg finite inversion and model calculation by pr514;
   real cutoff bridge by pr653; dyadic and hyperbola estimates from this work. -/


open Finset
namespace NT0063Dyadic
 theorem quotient_double_le (N d : ℕ) : 2 * (N / 2 / d) ≤ N / d := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  omega
 theorem upper_quotient (N d : ℕ) (hd : N / 2 < d) (hdN : d ≤ N) : N / d = 1 := by
  have hd0 : 0 < d := by omega
  apply Nat.div_eq_of_lt_le
  · omega
  · omega
 theorem dyadic (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    (∑ d ∈ Icc 1 N, a d) - (∑ d ∈ Icc 1 (N / 2), a d) ≤
    (∑ d ∈ Icc 1 N, a d * (N / d : ℕ)) -
    2 * (∑ d ∈ Icc 1 (N / 2), a d * (N / 2 / d : ℕ)) := by
  have hsub : Icc 1 (N / 2) ⊆ Icc 1 N := by
    intro d hd
    simp only [mem_Icc] at *
    omega
  have hsmall :
      2 * (∑ d ∈ Icc 1 (N / 2), a d * (N / 2 / d : ℕ)) ≤
      ∑ d ∈ Icc 1 (N / 2), a d * (N / d : ℕ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hh : (2:ℝ) * (N / 2 / d : ℕ) ≤ (N / d : ℕ) := by
      exact_mod_cast quotient_double_le N d
    nlinarith [mul_le_mul_of_nonneg_left hh (ha d)]
  have hlarge :
      (∑ d ∈ Icc 1 N \ Icc 1 (N / 2), a d * (N / d : ℕ)) =
      ∑ d ∈ Icc 1 N \ Icc 1 (N / 2), a d := by
    apply sum_congr rfl
    intro d hd
    simp only [mem_sdiff, mem_Icc, not_and] at hd
    have hq := upper_quotient N d (by have := hd.2 hd.1.1; omega) hd.1.2
    simp [hq]
  have hA := sum_sdiff hsub (f := a)
  have hT := sum_sdiff hsub (f := fun d => a d * (N / d : ℕ))
  rw [hlarge] at hT
  linarith
end NT0063Dyadic


open Filter Asymptotics
open scoped Topology

namespace NT0063Shapiro

private theorem error_eventually_linear (R : ℝ → ℝ)
    (hR : R =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∀ᶠ x : ℝ in atTop, |R x| ≤ x := by
  have hb := hR.bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (Real.exp 1)] with x hx hlarge
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hlarge
  have hlog : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxpos).2
    simpa using hlarge
  have hq : |x / Real.log x| ≤ x := by
    rw [abs_of_nonneg (div_nonneg hxpos.le (by positivity))]
    exact div_le_self hxpos.le hlog
  simp only [Real.norm_eq_abs, one_mul] at hx
  exact hx.trans hq

private theorem model_dyadic_bound (T : ℝ → ℝ) (a b : ℝ)
    (hT : (fun x : ℝ => T x - (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∀ᶠ x : ℝ in atTop,
      T x - 2 * T (x / 2) ≤ (|a * Real.log 2| + 2) * x := by
  let R : ℝ → ℝ := fun x => T x - (a * x * Real.log x + b * x)
  have herror := error_eventually_linear R hT
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
    exact tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [herror, hhalf.eventually herror,
      eventually_ge_atTop (2 : ℝ)] with x hx hxhalf hx2
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (x / 2) = Real.log x - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hx0) (by norm_num)]
  have hmain : a * x * Real.log x + b * x -
      2 * (a * (x / 2) * Real.log (x / 2) + b * (x / 2)) =
      (a * Real.log 2) * x := by rw [hlog]; ring
  have heq : T x - 2 * T (x / 2) =
      (a * Real.log 2) * x + R x - 2 * R (x / 2) := by
    dsimp [R]
    rw [← hmain]
    ring
  rw [heq]
  have hax : (a * Real.log 2) * x ≤ |a * Real.log 2| * x := by
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
  have herr : R x - 2 * R (x / 2) ≤ 2 * x := by
    have := (neg_abs_le (R (x / 2)))
    linarith [le_abs_self (R x)]
  linarith

private theorem dyadic_recurrence_bound (A : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hA0 : A 0 = 0) (hApos : ∀ N, 0 ≤ A N)
    (hmono : Monotone A)
    (hdiff : ∀ᶠ N : ℕ in atTop, A N - A (N / 2) ≤ C * N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, A N ≤ K * N := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hdiff
  let M := max M₀ 2
  have hM : 2 ≤ M := le_max_right _ _
  have hdiff' : ∀ N ≥ M, A N - A (N / 2) ≤ C * N := by
    intro N hN
    exact hM₀ N ((le_max_left _ _).trans hN)
  let K : ℝ := 2 * C + A M
  have hK : 0 ≤ K := by dsimp [K]; linarith [hApos M]
  have hKC : 2 * C ≤ K := by dsimp [K]; linarith [hApos M]
  refine ⟨K, hK, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      by_cases hN0 : N = 0
      · subst N
        simp [hA0]
      by_cases hNM : N < M
      · have hAN : A N ≤ A M := hmono hNM.le
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
        have hAM : 0 ≤ A M := hApos M
        dsimp [K]
        nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ N by positivity)]
      · have hN : M ≤ N := by omega
        have hN2 : 2 ≤ N := hM.trans hN
        have hhalf : N / 2 < N := Nat.div_lt_self (by omega) (by omega)
        have ih' := ih (N / 2) hhalf
        have hd := hdiff' N hN
        have hdiv : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ N := by
          exact_mod_cast Nat.mul_div_le N 2
        have hNreal : (0 : ℝ) ≤ N := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hKC) hNreal,
          mul_nonneg hK (sub_nonneg.mpr hdiv)]

private theorem shapiro_linear_bound (A : ℕ → ℝ) (T : ℝ → ℝ)
    (a b : ℝ) (hA0 : A 0 = 0) (hApos : ∀ N, 0 ≤ A N)
    (hmono : Monotone A)
    (hdiff : ∀ N : ℕ, A N - A (N / 2) ≤
      T N - 2 * T ((N : ℝ) / 2))
    (hT : (fun x : ℝ => T x - (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, A N ≤ K * N := by
  have hmodel := model_dyadic_bound T a b hT
  have hnat : ∀ᶠ N : ℕ in atTop,
      A N - A (N / 2) ≤ (|a * Real.log 2| + 2) * N := by
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually hmodel] with N hN
    exact (hdiff N).trans hN
  exact dyadic_recurrence_bound A (|a * Real.log 2| + 2)
    (by positivity) hA0 hApos hmono hnat

def countSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, a n

noncomputable def weightedFloor (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)

private theorem weightedFloor_nat (a : ℕ → ℝ) (N : ℕ) :
    weightedFloor a N = ∑ n ∈ Finset.Icc 1 N, a n * (N / n : ℕ) := by
  unfold weightedFloor
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.floor_div_natCast, Nat.floor_natCast]

private theorem weightedFloor_half (a : ℕ → ℝ) (N : ℕ) :
    weightedFloor a ((N : ℝ) / 2) =
      ∑ n ∈ Finset.Icc 1 (N / 2), a n * (N / 2 / n : ℕ) := by
  unfold weightedFloor
  have hf : ⌊(N : ℝ) / 2⌋₊ = N / 2 := by
    change ⌊(N : ℝ) / (2 : ℕ)⌋₊ = N / 2
    rw [Nat.floor_div_natCast]
    simp
  rw [hf]
  apply Finset.sum_congr rfl
  intro n _
  change a n * (⌊((N : ℝ) / 2) / (n : ℕ)⌋₊ : ℝ) =
    a n * (N / 2 / n : ℕ)
  rw [Nat.floor_div_natCast, hf]

theorem cumulative_linear_bound (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, countSum a N ≤ K * N := by
  apply shapiro_linear_bound (countSum a) (weightedFloor a) acoef bcoef
  · simp [countSum]
  · intro N
    exact Finset.sum_nonneg (fun n hn => ha n)
  · intro M N hMN
    unfold countSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hMN) (fun n hn hnot => ha n)
  · intro N
    simpa only [countSum, weightedFloor_nat, weightedFloor_half] using
      NT0063Dyadic.dyadic a ha N
  · exact hhyp

theorem cumulative_ratio_bounded (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      0 ≤ countSum a ⌊x⌋₊ / x ∧ countSum a ⌊x⌋₊ / x ≤ K := by
  obtain ⟨K, hK, hbound⟩ := cumulative_linear_bound a acoef bcoef ha hhyp
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hA0 : 0 ≤ countSum a ⌊x⌋₊ := by
    exact Finset.sum_nonneg (fun n hn => ha n)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hAK := hbound ⌊x⌋₊
  constructor
  · exact div_nonneg hA0 hx0.le
  · apply (div_le_iff₀ hx0).2
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hfloor)]

theorem cumulative_ratio_isBoundedUnder (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    atTop.IsBoundedUnder (· ≤ ·)
        (fun x : ℝ => countSum a ⌊x⌋₊ / x) ∧
      atTop.IsBoundedUnder (· ≥ ·)
        (fun x : ℝ => countSum a ⌊x⌋₊ / x) := by
  obtain ⟨K, hK, hbound⟩ := cumulative_ratio_bounded a acoef bcoef ha hhyp
  constructor
  · apply isBoundedUnder_of_eventually_le (a := K)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (hbound x hx).2
  · apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (hbound x hx).1


end NT0063Shapiro


open Finset
open Asymptotics Filter

namespace NT0063Hyperbola

def partialA (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, a n

noncomputable def partialPsi (M : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 M, ArithmeticFunction.vonMangoldt d

private theorem sqrt_cover (N d n : ℕ) (hdn : d * n ≤ N) :
    d ≤ Nat.sqrt N ∨ n ≤ Nat.sqrt N := by
  by_contra! h
  have hsq := Nat.lt_succ_sqrt N
  nlinarith [Nat.mul_le_mul (show Nat.sqrt N + 1 ≤ d by omega)
    (show Nat.sqrt N + 1 ≤ n by omega)]

private theorem hyperbola_pairs (N : ℕ) (f g : ℕ → ℝ) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N, f p.1 * g p.2) =
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ Nat.sqrt N,
        f p.1 * g p.2) +
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ Nat.sqrt N,
        f p.1 * g p.2) -
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with
        p.1 ≤ Nat.sqrt N ∧ p.2 ≤ Nat.sqrt N, f p.1 * g p.2) := by
  classical
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hprod : p.1 * p.2 ≤ N
  · rcases sqrt_cover N p.1 p.2 hprod with hleft | hright
    · by_cases hright : p.2 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]
    · by_cases hleft : p.1 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]
  · by_cases hleft : p.1 ≤ Nat.sqrt N
    · by_cases hright : p.2 ≤ Nat.sqrt N
      · have hsq := Nat.sqrt_le N
        exfalso
        nlinarith [Nat.mul_le_mul hleft hright]
      · simp [hprod, hleft, hright]
    · by_cases hright : p.2 ≤ Nat.sqrt N <;> simp [hprod, hleft, hright]

private theorem pair_sum_left (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
      f p.1 * g p.2) =
      ∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
  rw [sum_filter, sum_product]
  have houter : ∀ d ∈ Ioc 0 N,
      (if d ≤ s then
        ∑ n ∈ Ioc 0 N, if d * n ≤ N then f d * g n else 0
       else 0) =
      if d ≤ s then f d * ∑ n ∈ Ioc 0 (N / d), g n else 0 := by
    intro d hd
    split_ifs with hds
    · rw [← sum_filter, ← mul_sum]
      have hsets : (Ioc 0 N).filter (fun n => d * n ≤ N) = Ioc 0 (N / d) := by
        ext n
        simp only [mem_filter, mem_Ioc]
        constructor
        · intro ⟨hn, hprod⟩
          exact ⟨hn.1, (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).2
            (by simpa [mul_comm] using hprod)⟩
        · intro ⟨hn, hdiv⟩
          exact ⟨⟨hn, (le_trans hdiv (Nat.div_le_self N d))⟩,
            by simpa [mul_comm] using
              (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).1 hdiv⟩
      rw [hsets]
    · rfl
  have hfactor (d n : ℕ) :
      (if d * n ≤ N ∧ d ≤ s then f d * g n else 0) =
        if d ≤ s then (if d * n ≤ N then f d * g n else 0) else 0 := by
    by_cases hd : d ≤ s <;> by_cases hp : d * n ≤ N <;> simp [hd, hp]
  simp_rw [hfactor]
  calc
    (∑ d ∈ Ioc 0 N,
        ∑ n ∈ Ioc 0 N,
          if d ≤ s then (if d * n ≤ N then f d * g n else 0) else 0) =
      ∑ d ∈ Ioc 0 N,
        if d ≤ s then f d * ∑ n ∈ Ioc 0 (N / d), g n else 0 := by
          apply sum_congr rfl
          intro d hd
          by_cases hds : d ≤ s
          · simpa only [if_pos hds] using houter d hd
          · simp [hds]
    _ = ∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), g n := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc]
      omega

private theorem pair_sum_right (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
      f p.1 * g p.2) =
      ∑ n ∈ Ioc 0 s, g n * ∑ d ∈ Ioc 0 (N / n), f d := by
  have hswap :
      (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
        f p.1 * g p.2) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
        g p.1 * f p.2 := by
    simp only [sum_filter, sum_product]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro d hd
    simp only [mul_comm d n]
    ring
  rw [hswap]
  exact pair_sum_left N s g f hs

private theorem pair_sum_overlap (N s : ℕ) (f g : ℕ → ℝ) (hs : s ≤ N) :
    (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ s ∧ p.2 ≤ s,
      f p.1 * g p.2) =
      (∑ d ∈ Ioc 0 s, f d) * (∑ n ∈ Ioc 0 s, g n) := by
  have hsets : ((Ioc 0 N ×ˢ Ioc 0 N).filter
      (fun p => p.1 ≤ s ∧ p.2 ≤ s)) = Ioc 0 s ×ˢ Ioc 0 s := by
    ext p
    simp only [mem_filter, mem_product, mem_Ioc]
    omega
  rw [hsets, sum_product, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]

private theorem pair_sum_all (N : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, f d * ∑ n ∈ Ioc 0 (N / d), g n) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N,
        f p.1 * g p.2 := by
  have hsets : ((Ioc 0 N ×ˢ Ioc 0 N).filter
      (fun p => p.1 * p.2 ≤ N)) =
      (Ioc 0 N ×ˢ Ioc 0 N).filter
        (fun p => p.1 * p.2 ≤ N ∧ p.1 ≤ N) := by
    ext p
    simp only [mem_filter, mem_product, mem_Ioc]
    tauto
  rw [hsets]
  exact (pair_sum_left N N f g le_rfl).symm

theorem hyperbola_identity (N : ℕ) (a : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * partialA a (N / d)) =
      (∑ d ∈ Ioc 0 (Nat.sqrt N),
        ArithmeticFunction.vonMangoldt d * partialA a (N / d)) +
      (∑ n ∈ Ioc 0 (Nat.sqrt N), a n * partialPsi (N / n)) -
      partialA a (Nat.sqrt N) * partialPsi (Nat.sqrt N) := by
  let f : ℕ → ℝ := fun d => ArithmeticFunction.vonMangoldt d
  let s := Nat.sqrt N
  have hs : s ≤ N := Nat.sqrt_le_self N
  calc
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * partialA a (N / d)) =
        ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N,
          f p.1 * a p.2 := by
            exact pair_sum_all N f a
    _ = (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.1 ≤ s,
          f p.1 * a p.2) +
        (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N ∧ p.2 ≤ s,
          f p.1 * a p.2) -
        (∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 ≤ s ∧ p.2 ≤ s,
          f p.1 * a p.2) := hyperbola_pairs N f a
    _ = (∑ d ∈ Ioc 0 s, f d * ∑ n ∈ Ioc 0 (N / d), a n) +
        (∑ n ∈ Ioc 0 s, a n * ∑ d ∈ Ioc 0 (N / n), f d) -
        (∑ d ∈ Ioc 0 s, f d) * (∑ n ∈ Ioc 0 s, a n) := by
          rw [pair_sum_left N s f a hs, pair_sum_right N s f a hs,
            pair_sum_overlap N s f a hs]
    _ = (∑ d ∈ Ioc 0 (Nat.sqrt N),
          ArithmeticFunction.vonMangoldt d * partialA a (N / d)) +
        (∑ n ∈ Ioc 0 (Nat.sqrt N), a n * partialPsi (N / n)) -
        partialA a (Nat.sqrt N) * partialPsi (Nat.sqrt N) := by
          dsimp [s, f, partialA, partialPsi]
          rw [mul_comm (∑ d ∈ Ioc 0 (Nat.sqrt N),
            ArithmeticFunction.vonMangoldt d)
            (∑ n ∈ Ioc 0 (Nat.sqrt N), a n)]


theorem hyperbola_overlap_isBigO (A Ψ : ℕ → ℝ)
    (CA CΨ : ℝ) (hCA : 0 ≤ CA) (hCΨ : 0 ≤ CΨ)
    (hA : ∀ N : ℕ, |A N| ≤ CA * N)
    (hΨ : ∀ N : ℕ, |Ψ N| ≤ CΨ * N) :
    (fun N : ℕ => A (Nat.sqrt N) * Ψ (Nat.sqrt N)) =O[atTop]
      (fun N : ℕ => (N : ℝ)) := by
  apply IsBigO.of_bound (CA * CΨ)
  filter_upwards [] with N
  let s := Nat.sqrt N
  have hs : (s : ℝ) * s ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  have hAs := hA s
  have hΨs := hΨ s
  have hnonnegA : 0 ≤ CA * (s : ℝ) := mul_nonneg hCA (Nat.cast_nonneg _)
  have hnonnegΨ : 0 ≤ CΨ * (s : ℝ) := mul_nonneg hCΨ (Nat.cast_nonneg _)
  calc
    ‖A (Nat.sqrt N) * Ψ (Nat.sqrt N)‖ = |A s| * |Ψ s| := by
      simp only [Real.norm_eq_abs, abs_mul]
      rfl
    _ ≤ (CA * s) * (CΨ * s) :=
      mul_le_mul hAs hΨs (abs_nonneg _) hnonnegA
    _ = (CA * CΨ) * (s * s) := by ring
    _ ≤ (CA * CΨ) * N :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hCA hCΨ)
    _ = (CA * CΨ) * ‖(N : ℝ)‖ := by simp


end NT0063Hyperbola


namespace NT0062RealBridge

theorem floor_sqrt_eq_nat_sqrt_floor (x : ℝ) (hx : 0 ≤ x) :
    ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  let s := Nat.sqrt N
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hs2 : s * s ≤ N := Nat.sqrt_le N
  have hNs : N + 1 ≤ (s + 1) * (s + 1) := by
    exact Nat.succ_le_iff.mpr (Nat.lt_succ_sqrt N)
  have hNsR : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
    have h : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by
      exact_mod_cast hNs
    nlinarith
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg x)).2
  constructor
  · apply (Real.le_sqrt (Nat.cast_nonneg s) hx).2
    nlinarith [show (s : ℝ) * s ≤ x from
      (by exact_mod_cast hs2 : (s : ℝ) * s ≤ N).trans hN]
  · apply (Real.sqrt_lt' (by positivity : (0 : ℝ) < s + 1)).2
    linarith


end NT0062RealBridge
namespace Apostol_Ch4_Ex27

/-- Chebyshev's psi-function. -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private theorem Icc_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

private theorem A_quotient (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (x : ℝ) (n : ℕ) :
    A (x / n) = NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
  rw [hA, NT0063Hyperbola.partialA, ← Icc_eq_Ioc]
  rw [Nat.floor_div_natCast]

private theorem psi_quotient (x : ℝ) (n : ℕ) :
    psi (x / n) = NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) := by
  rw [psi, NT0063Hyperbola.partialPsi, ← Icc_eq_Ioc]
  rw [Nat.floor_div_natCast]

private theorem error_eq_overlap (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n) -
      ((∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
          A (x / n) * ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n) =
      -NT0063Hyperbola.partialA a (Nat.sqrt ⌊x⌋₊) *
        NT0063Hyperbola.partialPsi (Nat.sqrt ⌊x⌋₊) := by
  let N := ⌊x⌋₊
  have hs : ⌊Real.sqrt x⌋₊ = Nat.sqrt N :=
    NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx
  simp_rw [A_quotient a A hA x, psi_quotient x]
  rw [hs]
  simp only [Icc_eq_Ioc]
  have hid := NT0063Hyperbola.hyperbola_identity N a
  dsimp [N] at hid
  have hcomm1 :
      (∑ n ∈ Ioc 0 ⌊x⌋₊,
        NT0063Hyperbola.partialA a (⌊x⌋₊ / n) *
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n *
          NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  have hcomm2 :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        NT0063Hyperbola.partialA a (⌊x⌋₊ / n) *
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt n *
          NT0063Hyperbola.partialA a (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  have hcomm3 :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) * a n) =
      ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        a n * NT0063Hyperbola.partialPsi (⌊x⌋₊ / n) := by
    apply sum_congr rfl
    intro n hn
    ring
  rw [hcomm1, hcomm2, hcomm3]
  linarith [hid]

theorem statement_a (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n)
          - ((∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
              + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
      =O[atTop] (fun x : ℝ => x) := by
  obtain ⟨C, hC, hbound⟩ :=
    NT0063Shapiro.cumulative_linear_bound a acoef bcoef hnonneg hhyp
  let Cψ : ℝ := Real.log 4 + 4
  have hCψ : 0 ≤ Cψ := by dsimp [Cψ]; positivity
  apply IsBigO.of_bound (C * Cψ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [error_eq_overlap a A hA x hx]
  let N := ⌊x⌋₊
  let s := Nat.sqrt N
  have hAs : |NT0063Hyperbola.partialA a s| ≤ C * s := by
    have hnonnegA : 0 ≤ NT0063Hyperbola.partialA a s := by
      exact Finset.sum_nonneg fun n hn => hnonneg n
    rw [abs_of_nonneg hnonnegA]
    simpa only [NT0063Hyperbola.partialA, Icc_eq_Ioc] using hbound s
  have hpsis : |NT0063Hyperbola.partialPsi s| ≤ Cψ * s := by
    have heq : NT0063Hyperbola.partialPsi s = Chebyshev.psi s := by
      rw [NT0063Hyperbola.partialPsi, Chebyshev.psi_eq_sum_Icc,
        Nat.floor_natCast]
      have hset : Icc 0 s = insert 0 (Ioc 0 s) := by
        ext n
        simp only [mem_Icc, mem_insert, mem_Ioc]
        omega
      rw [hset, sum_insert (by simp)]
      simp
    rw [heq, abs_of_nonneg (Chebyshev.psi_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hs2 : (s : ℝ) * s ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx
  have hprod :
      |NT0063Hyperbola.partialA a s * NT0063Hyperbola.partialPsi s| ≤
        (C * Cψ) * x := by
    calc
      _ = |NT0063Hyperbola.partialA a s| *
          |NT0063Hyperbola.partialPsi s| := abs_mul _ _
      _ ≤ (C * s) * (Cψ * s) := by
        exact mul_le_mul hAs hpsis (abs_nonneg _)
          (mul_nonneg hC (Nat.cast_nonneg _))
      _ = (C * Cψ) * ((s : ℝ) * s) := by ring
      _ ≤ (C * Cψ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC hCψ)
      _ ≤ (C * Cψ) * x :=
        mul_le_mul_of_nonneg_left hNx (mul_nonneg hC hCψ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, neg_mul, abs_neg,
    show s = Nat.sqrt ⌊x⌋₊ from rfl] using hprod


end Apostol_Ch4_Ex27


open Finset Asymptotics Filter





open Finset Asymptotics Filter
namespace Apostol_Ch4_Ex29

open Finset

private theorem count_multiples_below (N d : ℕ) (hd : 0 < d) :
    (∑ y ∈ Icc 1 N, if d * y ≤ N then (1 : ℕ) else 0) = N / d := by
  have hfilter : (Icc 1 N).filter (fun y => d * y ≤ N) = Icc 1 (N / d) := by
    ext y
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hy, hyN⟩, hprod⟩
      exact ⟨hy, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hprod)⟩
    · rintro ⟨hy, hydiv⟩
      have hprod : y * d ≤ N := (Nat.le_div_iff_mul_le hd).1 hydiv
      have hyN : y ≤ N := by
        have hd1 : 1 ≤ d := hd
        nlinarith [Nat.mul_le_mul_left y hd1]
      exact ⟨⟨hy, hyN⟩, by simpa [mul_comm] using hprod⟩
  calc
    _ = ((Icc 1 N).filter (fun y => d * y ≤ N)).card := by
      rw [card_filter]
    _ = (Icc 1 (N / d)).card := by rw [hfilter]
    _ = N / d := by simp


private theorem sum_floor_eq_hyperbola (N : ℕ) :
    (∑ d ∈ Icc 1 N, N / d) =
      ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card := by
  rw [card_filter, sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  exact (count_multiples_below N d (mem_Icc.mp hd).1).symm


private theorem card_small_hyperbola (N r : ℕ) :
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card =
      ∑ d ∈ Icc 1 r, N / d := by
  rw [card_filter, sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  exact count_multiples_below N d (mem_Icc.mp hd).1

private theorem card_swap_hyperbola (N r : ℕ) :
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card =
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card := by
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    rcases p with ⟨d, y⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [mul_comm] using hp.2⟩
  · intro p hp q hq heq
    exact Prod.swap_injective heq
  · intro p hp
    refine ⟨p.swap, ?_, rfl⟩
    rcases p with ⟨d, y⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [mul_comm] using hp.2⟩

private theorem union_hyperbola (N : ℕ) :
    let r := Nat.sqrt N
    (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) =
      ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) ∪
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) := by
  dsimp
  ext p
  rcases p with ⟨d, y⟩
  simp only [mem_filter, mem_product, mem_union, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    by_cases hdr : d ≤ Nat.sqrt N
    · exact Or.inl ⟨⟨⟨hd1, hdr⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    · have hyr : y ≤ Nat.sqrt N := by
        by_contra hy
        have hd' : Nat.sqrt N + 1 ≤ d := by omega
        have hy' : Nat.sqrt N + 1 ≤ y := by omega
        have hmul : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ d * y :=
          Nat.mul_le_mul hd' hy'
        have hsq : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := by
          simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
        omega
      exact Or.inr ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr⟩⟩, hprod⟩
  · rintro (⟨⟨⟨hd1, hdr⟩, ⟨hy1, hyN⟩⟩, hprod⟩ |
      ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr⟩⟩, hprod⟩)
    · exact ⟨⟨⟨hd1, hdr.trans (Nat.sqrt_le_self N)⟩, ⟨hy1, hyN⟩⟩, hprod⟩
    · exact ⟨⟨⟨hd1, hdN⟩, ⟨hy1, hyr.trans (Nat.sqrt_le_self N)⟩⟩, hprod⟩


private theorem inter_hyperbola (N : ℕ) :
    let r := Nat.sqrt N
    ((Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) ∩
      ((Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) =
      Icc 1 r ×ˢ Icc 1 r := by
  dsimp
  ext p
  rcases p with ⟨d, y⟩
  simp only [mem_inter, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd, hyN⟩, hp⟩, ⟨⟨hdN, hy⟩, hp'⟩⟩
    exact ⟨hd, hy⟩
  · rintro ⟨hd, hy⟩
    have hprod : d * y ≤ N :=
      (Nat.mul_le_mul hd.2 hy.2).trans (Nat.sqrt_le N)
    have hdN : d ≤ N := hd.2.trans (Nat.sqrt_le_self N)
    have hyN : y ≤ N := hy.2.trans (Nat.sqrt_le_self N)
    exact ⟨⟨⟨hd, ⟨hy.1, hyN⟩⟩, hprod⟩,
      ⟨⟨⟨hd.1, hdN⟩, hy⟩, hprod⟩⟩

theorem floor_sum_hyperbola (N : ℕ) :
    (∑ d ∈ Icc 1 N, N / d) + (Nat.sqrt N) ^ 2 =
      2 * ∑ d ∈ Icc 1 (Nat.sqrt N), N / d := by
  let r := Nat.sqrt N
  let S := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  let L := (Icc 1 r ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  let R := (Icc 1 N ×ˢ Icc 1 r).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  have hS : S = L ∪ R := union_hyperbola N
  have hI : L ∩ R = Icc 1 r ×ˢ Icc 1 r := inter_hyperbola N
  have hScard : S.card = ∑ d ∈ Icc 1 N, N / d := (sum_floor_eq_hyperbola N).symm
  have hLcard : L.card = ∑ d ∈ Icc 1 r, N / d := card_small_hyperbola N r
  have hRcard : R.card = ∑ d ∈ Icc 1 r, N / d := by
    rw [← card_swap_hyperbola N r]
    exact hLcard
  have hIcard : (L ∩ R).card = r ^ 2 := by
    rw [hI, card_product]
    simp [pow_two]
  have hcard : S.card + (L ∩ R).card = L.card + R.card := by
    have hle : (L ∩ R).card ≤ L.card :=
      card_le_card (Finset.inter_subset_left)
    rw [hS, card_union]
    omega
  rw [hScard, hIcard, hLcard, hRcard] at hcard
  simpa only [r, two_mul, pow_two] using hcard


private theorem harmonic_gamma_error (r : ℕ) (hr : 0 < r) :
    0 ≤ (harmonic r : ℝ) - Real.log r - Real.eulerMascheroniConstant ∧
    (harmonic r : ℝ) - Real.log r - Real.eulerMascheroniConstant ≤ 1 / r := by
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hlow := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' r
  have hupp := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant r
  have hgap : Real.log ((r : ℝ) + 1) - Real.log r ≤ 1 / r := by
    have hqpos : 0 < ((r : ℝ) + 1) / r := by positivity
    have hlog := Real.log_le_sub_one_of_pos hqpos
    rw [Real.log_div (by positivity : (r : ℝ) + 1 ≠ 0)
      (by positivity : (r : ℝ) ≠ 0)] at hlog
    calc
      Real.log ((r : ℝ) + 1) - Real.log r ≤ ((r : ℝ) + 1) / r - 1 := hlog
      _ = 1 / r := by field_simp; ring
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq',
    show r ≠ 0 by omega, if_false] at hlow hupp
  constructor
  · linarith
  · linarith


private theorem floor_harmonic_error (N r : ℕ) :
    0 ≤ (N : ℝ) * (harmonic r : ℝ) -
      ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ) ∧
    (N : ℝ) * (harmonic r : ℝ) -
      ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ) ≤ r := by
  have hsum : (N : ℝ) * (harmonic r : ℝ) =
      ∑ d ∈ Icc 1 r, (N : ℝ) / d := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hpoint (d : ℕ) (hd : d ∈ Icc 1 r) :
      0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) ∧
      (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hfloor : ⌊(N : ℝ) / d⌋₊ = N / d := by
      rw [Nat.floor_div_natCast]
      simp
    have hlo := Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity)
    have hhi := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [hfloor] at hlo hhi
    constructor <;> linarith
  rw [hsum, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun d hd => (hpoint d hd).1)
  · calc
      _ ≤ ∑ d ∈ Icc 1 r, (1 : ℝ) := sum_le_sum (fun d hd => (hpoint d hd).2)
      _ = r := by simp


private theorem log_sqrt_error (N : ℕ) (hN : 0 < N) :
    let r := Nat.sqrt N
    0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r := by
  dsimp
  let r := Nat.sqrt N
  change 0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r
  have hr : 0 < r := Nat.sqrt_pos.mpr hN
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (r : ℝ) ^ 2 ≤ N := by
    have h : r ^ 2 ≤ N := by simpa [r, pow_two] using Nat.sqrt_le N
    exact_mod_cast h
  have hhi : (N : ℝ) < (r + 1 : ℝ) ^ 2 := by
    have h : N < (r + 1) ^ 2 := by
      simpa only [r, Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt N
    exact_mod_cast h
  have hloglo : 2 * Real.log (r : ℝ) ≤ Real.log (N : ℝ) := by
    calc
      2 * Real.log (r : ℝ) = Real.log ((r : ℝ) ^ 2) := by simp [Real.log_pow]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hlo
  have hloghi : Real.log (N : ℝ) ≤ 2 * Real.log ((r : ℝ) + 1) := by
    calc
      Real.log (N : ℝ) ≤ Real.log (((r : ℝ) + 1) ^ 2) :=
        Real.log_le_log hNreal hhi.le
      _ = 2 * Real.log ((r : ℝ) + 1) := by simp [Real.log_pow]
  have hgap : Real.log ((r : ℝ) + 1) - Real.log r ≤ 1 / r := by
    have hqpos : 0 < ((r : ℝ) + 1) / r := by positivity
    have hlog := Real.log_le_sub_one_of_pos hqpos
    rw [Real.log_div (by positivity : (r : ℝ) + 1 ≠ 0)
      (by positivity : (r : ℝ) ≠ 0)] at hlog
    calc
      _ ≤ ((r : ℝ) + 1) / r - 1 := hlog
      _ = 1 / r := by field_simp; ring
  constructor
  · linarith
  · rw [show (2 : ℝ) / r = 2 * (1 / r) by ring]
    linarith


theorem floor_sum_asymptotic_error (N : ℕ) (hN : 0 < N) :
    |(∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ)) -
      ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤
      12 * (Nat.sqrt N : ℝ) := by
  let r := Nat.sqrt N
  let F : ℝ := ∑ d ∈ Icc 1 r, ((N / d : ℕ) : ℝ)
  let D : ℝ := ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ)
  let H : ℝ := (harmonic r : ℝ)
  let γ : ℝ := Real.eulerMascheroniConstant
  have hr : 0 < r := Nat.sqrt_pos.mpr hN
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hhyper : D + (r : ℝ) ^ 2 = 2 * F := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (floor_sum_hyperbola N)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat] at hh
    exact hh
  have hfloor := floor_harmonic_error N r
  change 0 ≤ (N : ℝ) * H - F ∧ (N : ℝ) * H - F ≤ r at hfloor
  have hharm := harmonic_gamma_error r hr
  change 0 ≤ H - Real.log (r : ℝ) - γ ∧
    H - Real.log (r : ℝ) - γ ≤ 1 / r at hharm
  have hlog := log_sqrt_error N hN
  change 0 ≤ Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ∧
    Real.log (N : ℝ) - 2 * Real.log (r : ℝ) ≤ 2 / r at hlog
  have hlowNat : r * r ≤ N := Nat.sqrt_le N
  have hhighNat : N ≤ r ^ 2 + 2 * r := by
    have hh : N < (r + 1) * (r + 1) := by
      simpa only [r, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
    have heq : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hlow : (r : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (show r ^ 2 ≤ N by simpa [pow_two] using hlowNat)
  have hhigh : (N : ℝ) - (r : ℝ) ^ 2 ≤ 2 * r := by
    have hh : (N : ℝ) ≤ (r : ℝ) ^ 2 + 2 * r := by exact_mod_cast hhighNat
    linarith
  have hNupper : (N : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hp : 0 ≤ ((r : ℝ) - 1) * (3 * r + 1) := by
      apply mul_nonneg <;> nlinarith
    nlinarith [hhigh]
  have hNdiv : (N : ℝ) / r ≤ 4 * r := by
    apply (div_le_iff₀ hrreal).mpr
    nlinarith [hNupper]
  have hharmbound : (N : ℝ) * (H - Real.log (r : ℝ) - γ) ≤ 4 * r := by
    calc
      _ ≤ (N : ℝ) * (1 / r) := mul_le_mul_of_nonneg_left hharm.2 hNreal.le
      _ = (N : ℝ) / r := by ring
      _ ≤ 4 * r := hNdiv
  have hlogbound : (N : ℝ) * (Real.log (N : ℝ) - 2 * Real.log (r : ℝ)) ≤
      8 * r := by
    calc
      _ ≤ (N : ℝ) * (2 / r) := mul_le_mul_of_nonneg_left hlog.2 hNreal.le
      _ = 2 * ((N : ℝ) / r) := by ring
      _ ≤ 8 * r := by linarith [hNdiv]
  change |D - ((N : ℝ) * Real.log N + (2 * γ - 1) * N)| ≤ 12 * r
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hNreal.le hharm.1,
    mul_nonneg hNreal.le hlog.1, hlow]



open Asymptotics Filter

private theorem sqrt_isLittleO_x_div_log :
    (fun x : ℝ => Real.sqrt x) =o[atTop] (fun x => x / Real.log x) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hg
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((div_ne_zero hx0 hlog0) hg).elim
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.sqrt_eq_rpow]
    field_simp
    have hrpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      norm_num
    nlinarith


private theorem log_isLittleO_x_div_log :
    (fun x : ℝ => Real.log x) =o[atTop] (fun x => x / Real.log x) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hg
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((div_ne_zero hx0 hlog0) hg).elim
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp
    norm_num [Real.rpow_natCast]


private theorem main_floor_error (x : ℝ) (hx : 3 ≤ x) :
    let n := ⌊x⌋₊
    let c := 2 * Real.eulerMascheroniConstant - 1
    |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
      (2 + |c|) * Real.log x := by
  dsimp
  let n := ⌊x⌋₊
  let c := 2 * Real.eulerMascheroniConstant - 1
  have hn : (1 : ℝ) ≤ n := by
    have hf := Nat.floor_le (by linarith : 0 ≤ x)
    have hs := Nat.lt_floor_add_one x
    exact_mod_cast (show 1 ≤ n by
      have hn' : (n : ℝ) > 2 := by change x < (n : ℝ) + 1 at hs; linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ n))
  have hfloorlo : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloorhi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have ht0 : 0 ≤ x - (n : ℝ) := by linarith
  have ht1 : x - (n : ℝ) ≤ 1 := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxpos).2
    exact Real.exp_one_lt_three.le.trans hx
  have hlogdiff0 : 0 ≤ Real.log x - Real.log (n : ℝ) := by
    exact sub_nonneg.mpr (Real.log_le_log hnpos hfloorlo)
  have hlogdiff : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
    have hq : 0 < x / (n : ℝ) := div_pos hxpos hnpos
    have hh := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity : x ≠ 0) (by positivity : (n : ℝ) ≠ 0)] at hh
    have hm := mul_le_mul_of_nonneg_left hh hnpos.le
    have heq : (n : ℝ) * (x / n - 1) = x - n := by field_simp
    linarith
  have hmain0 : 0 ≤ x * Real.log x - (n : ℝ) * Real.log n := by
    nlinarith [mul_nonneg ht0 (show 0 ≤ Real.log x by linarith),
      mul_nonneg hnpos.le hlogdiff0]
  have hmain1 : x * Real.log x - (n : ℝ) * Real.log n ≤ Real.log x + 1 := by
    have hp : (x - n) * Real.log x ≤ Real.log x := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - (x - n) by linarith)
        (show 0 ≤ Real.log x by linarith)]
    nlinarith
  change |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
    (2 + |c|) * Real.log x
  have htri : |(n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x)| ≤
      |x * Real.log x - (n : ℝ) * Real.log n| + |c * (x - n)| := by
    have heq : (n : ℝ) * Real.log n + c * n - (x * Real.log x + c * x) =
        -((x * Real.log x - (n : ℝ) * Real.log n) + c * (x - n)) := by ring
    rw [heq, abs_neg]
    exact abs_add_le _ _
  rw [abs_of_nonneg hmain0, abs_mul, abs_of_nonneg ht0] at htri
  nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) (show 0 ≤ Real.log x - 1 by linarith)]


theorem divisor_asymptotic_of_discrete_error
    (hdisc : ∀ N : ℕ, 0 < N →
      |(∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤
        12 * (Nat.sqrt N : ℝ)) :
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  let E : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
  let g : ℝ → ℝ := fun x => x / Real.log x
  have hbound : ∀ᶠ x : ℝ in atTop,
      |E x| ≤ 12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    let N := ⌊x⌋₊
    have hN : 0 < N := by
      have hf := Nat.floor_le (by linarith : 0 ≤ x)
      have hs := Nat.lt_floor_add_one x
      have : (2 : ℝ) < N := by change x < (N : ℝ) + 1 at hs; linarith
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    have hsum :
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.sigma 0 n) =
          ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
      have hh := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
      simpa only [Finset.Icc_add_one_left_eq_Ioc, zero_add, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hh
    have hdisc' := hdisc N hN
    have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt x := by
      apply (Real.le_sqrt (by positivity : 0 ≤ (Nat.sqrt N : ℝ))
        (by positivity : 0 ≤ x)).2
      have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ N := by
        exact_mod_cast (show (Nat.sqrt N) ^ 2 ≤ N by simpa [pow_two] using Nat.sqrt_le N)
      have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      nlinarith
    have hmain := main_floor_error x hx
    change |(N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
      (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
      (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x at hmain
    dsimp [E]
    rw [hsum]
    have htri := abs_add_le
      ((∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N))
      ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
    have hsqrt' : 12 * (Nat.sqrt N : ℝ) ≤ 12 * Real.sqrt x := by linarith
    have heq :
        (∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x) =
        ((∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)) -
          ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)) +
        ((N : ℝ) * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)) := by ring
    rw [heq]
    linarith
  have hsqrtO : E =O[atTop] (fun x : ℝ =>
      12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x) := by
    apply IsBigO.of_norm_eventuallyLE
    simpa only [Real.norm_eq_abs] using hbound
  have hsqrtLittle : (fun x : ℝ =>
      12 * Real.sqrt x +
        (2 + |2 * Real.eulerMascheroniConstant - 1|) * Real.log x) =o[atTop] g := by
    exact (sqrt_isLittleO_x_div_log.const_mul_left 12).add
      (log_isLittleO_x_div_log.const_mul_left
        (2 + |2 * Real.eulerMascheroniConstant - 1|))
  exact hsqrtO.trans_isLittleO hsqrtLittle


theorem divisor_asymptotic :
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  exact divisor_asymptotic_of_discrete_error floor_sum_asymptotic_error


end Apostol_Ch4_Ex29



open Finset Asymptotics Filter

namespace NT0063ModelError

noncomputable def modelCoeff (a c : ℝ) (n : ℕ) : ℝ :=
  a + if n = 1 then c else 0

noncomputable def weightedFloor (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, f n * (⌊x / n⌋₊ : ℝ)

theorem weightedFloor_model (a c x : ℝ) :
    weightedFloor (modelCoeff a c) x =
      a * (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 0 n) + c * ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  have hfloor (n : ℕ) : ⌊x / n⌋₊ = N / n := by
    simpa only [N] using Nat.floor_div_natCast x n
  simp only [weightedFloor, modelCoeff, hfloor, add_mul, sum_add_distrib]
  have hmain : (∑ n ∈ Icc 1 N, a * ((N / n : ℕ) : ℝ)) =
      a * (∑ n ∈ Icc 1 N, ArithmeticFunction.sigma 0 n) := by
    rw [← mul_sum]
    congr 1
    have h := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
    simpa only [Icc_add_one_left_eq_Ioc, zero_add, Nat.cast_sum] using
      (congrArg (Nat.cast : ℕ → ℝ) h).symm
  rw [hmain]
  have hdelta : (∑ n ∈ Icc 1 N, (if n = 1 then c else 0) * ((N / n : ℕ) : ℝ)) =
      c * N := by
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp only [this]
      simp
  rw [hdelta]

private theorem x_div_log_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
      simpa only [pow_one, one_mul, add_zero] using h
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact Set.mem_Ioi.mpr (div_pos (Real.log_pos (by linarith)) (by linarith))
  have h := tendsto_inv_nhdsGT_zero.comp hlog
  simpa only [Function.comp_def, inv_div] using h

private theorem constant_isLittleO_x_div_log :
    (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun x => x / Real.log x) := by
  exact isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp x_div_log_atTop))

private theorem floor_sub_self_isLittleO :
    (fun x : ℝ => (⌊x⌋₊ : ℝ) - x) =o[atTop] (fun x => x / Real.log x) := by
  have hO : (fun x : ℝ => (⌊x⌋₊ : ℝ) - x) =O[atTop] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hlo := Nat.floor_le hx
    have hhi := Nat.lt_floor_add_one x
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith
  exact hO.trans_isLittleO constant_isLittleO_x_div_log

theorem weightedFloor_model_asymptotic (a b : ℝ) :
    (fun x : ℝ => weightedFloor (modelCoeff a
        (b - a * (2 * Real.eulerMascheroniConstant - 1))) x -
      (a * x * Real.log x + b * x))
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
  have hD := Apostol_Ch4_Ex29.divisor_asymptotic
  have hsum := hD.const_mul_left a
  have hfloor := floor_sub_self_isLittleO.const_mul_left
    (b - a * (2 * Real.eulerMascheroniConstant - 1))
  convert hsum.add hfloor using 1
  funext x
  rw [weightedFloor_model]
  ring

end NT0063ModelError



open Finset

private theorem sum_log_eq_log_factorial (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  have hprod : ∀ N : ℕ, (∏ n ∈ Icc 1 N, n) = N.factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have he : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← Real.log_prod]
  · congr 1
    simpa only [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) (hprod N)
  · intro n hn
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    exact_mod_cast (Nat.ne_of_gt hn0)

theorem log_sum_error_linear (N : ℕ) (hN : 0 < N) :
    0 ≤ (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) -
      ((N : ℝ) * Real.log N - N) ∧
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) -
      ((N : ℝ) * Real.log N - N) ≤ N := by
  have hlow := Stirling.le_log_factorial_stirling (n := N) (Nat.ne_of_gt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hconstant : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hp := Real.pi_gt_three
    linarith
  have hupper : (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, Real.log (N : ℝ) := by
        apply sum_le_sum
        intro n hn
        exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
          (by exact_mod_cast (mem_Icc.mp hn).2)
      _ = (N : ℝ) * Real.log N := by simp
  rw [sum_log_eq_log_factorial] at hupper ⊢
  constructor <;> nlinarith



open Filter

theorem linear_error_div_nlog_tendsto_zero (E : ℕ → ℝ) (C : ℝ)
    (hE : ∀ᶠ N : ℕ in atTop, |E N| ≤ C * N) :
    Tendsto (fun N : ℕ => E N / ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => C / Real.log (N : ℝ)) atTop (nhds 0) := by
    convert tendsto_const_nhds.div_atTop hlog using 1 <;> simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hinv
  filter_upwards [hE, eventually_gt_atTop (2 : ℕ)] with N hEN hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) * Real.log N := mul_pos hNp hlogp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  calc
    |E N| / ((N : ℝ) * Real.log N) ≤ (C * N) / ((N : ℝ) * Real.log N) :=
      div_le_div_of_nonneg_right hEN hden.le
    _ = C / Real.log N := by field_simp



open Asymptotics Filter

open Finset

namespace NT0063CompactBound

noncomputable def weightedFloor (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, a n * (⌊y / n⌋₊ : ℝ)

theorem weightedFloor_locally_bounded (a : ℕ → ℝ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |weightedFloor a y| ≤ C := by
  intro K hK
  let C : ℝ := ∑ n ∈ Icc 1 ⌊K⌋₊, |a n| * K
  have hC : 0 ≤ C := Finset.sum_nonneg fun n hn =>
    mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro y hy hyK
  have hfloor : ⌊y⌋₊ ≤ ⌊K⌋₊ := Nat.floor_mono hyK
  have hsubset : Icc 1 ⌊y⌋₊ ⊆ Icc 1 ⌊K⌋₊ :=
    Finset.Icc_subset_Icc_right hfloor
  calc
    |weightedFloor a y| ≤ ∑ n ∈ Icc 1 ⌊y⌋₊,
        |a n * (⌊y / n⌋₊ : ℝ)| := by
          simpa only [weightedFloor, Real.norm_eq_abs] using
            norm_sum_le (s := Icc 1 ⌊y⌋₊)
              (f := fun n => a n * (⌊y / n⌋₊ : ℝ))
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, |a n| * K := by
      apply sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hdiv : y / (n : ℝ) ≤ y := div_le_self (by linarith) (by exact_mod_cast hn1)
      have hfloorDiv : ⌊y / (n : ℝ)⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hdiv
      have hfloorK : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
      have hcast : (⌊y / (n : ℝ)⌋₊ : ℝ) ≤ (⌊K⌋₊ : ℝ) := by
        exact_mod_cast hfloorDiv.trans hfloor
      have hbound : (⌊y / (n : ℝ)⌋₊ : ℝ) ≤ K :=
        hcast.trans hfloorK
      simpa only [abs_mul, Nat.abs_cast] using
        mul_le_mul_of_nonneg_left hbound (abs_nonneg (a n))
    _ ≤ C := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro n hn hnnot
      exact mul_nonneg (abs_nonneg _) (by linarith)


theorem small_and_locally_bounded_implies_log_linear (R : ℝ → ℝ)
    (hsmall : R =o[atTop] (fun y : ℝ => y / Real.log y))
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |R y| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |R y * Real.log y| ≤ C * y := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 2
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right A 2)
  obtain ⟨C₀, hC₀, hloc⟩ := hlocal K hK
  let C := max 1 (C₀ * Real.log K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  by_cases hKy : K ≤ y
  · have hlogy : 0 < Real.log y :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        ((le_max_right A 2).trans hKy))
    have hR : |R y| ≤ y / Real.log y := by
      have h := hA y ((le_max_left A 2).trans hKy)
      have hdivpos : 0 < y / Real.log y := div_pos (by linarith) hlogy
      simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hdivpos] using h
    have hprod : |R y * Real.log y| ≤ y := by
      rw [abs_mul, abs_of_pos hlogy]
      have hh := mul_le_mul_of_nonneg_right hR hlogy.le
      rwa [div_mul_cancel₀ y hlogy.ne'] at hh
    have hC1 : 1 ≤ C := le_max_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ y by linarith)]
  · have hyK : y ≤ K := le_of_lt (lt_of_not_ge hKy)
    have hRy : |R y| ≤ C₀ := hloc y hy hyK
    have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
    have hlogle : Real.log y ≤ Real.log K := Real.log_le_log (by linarith) hyK
    have hprod : |R y * Real.log y| ≤ C₀ * Real.log K := by
      rw [abs_mul, abs_of_nonneg hlogy]
      exact (mul_le_mul_of_nonneg_right hRy hlogy).trans
        (mul_le_mul_of_nonneg_left hlogle hC₀)
    have hCD : C₀ * Real.log K ≤ C := le_max_right _ _
    nlinarith [mul_nonneg hC (show 0 ≤ y - 1 by linarith)]


theorem small_and_log_locally_bounded_implies_log_linear (R : ℝ → ℝ)
    (hsmall : R =o[atTop] (fun y : ℝ => y / Real.log y))
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |R y * Real.log y| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |R y * Real.log y| ≤ C * y := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 2
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right A 2)
  obtain ⟨B, hB, hloc⟩ := hlocal K hK
  let C := max 1 B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy
  by_cases hKy : K ≤ y
  · have hlogy : 0 < Real.log y :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        ((le_max_right A 2).trans hKy))
    have hR : |R y| ≤ y / Real.log y := by
      have h := hA y ((le_max_left A 2).trans hKy)
      have hdivpos : 0 < y / Real.log y := div_pos (by linarith) hlogy
      simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hdivpos] using h
    have hprod : |R y * Real.log y| ≤ y := by
      rw [abs_mul, abs_of_pos hlogy]
      have hh := mul_le_mul_of_nonneg_right hR hlogy.le
      rwa [div_mul_cancel₀ y hlogy.ne'] at hh
    have hC1 : 1 ≤ C := le_max_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ y by linarith)]
  · have hyK : y ≤ K := le_of_lt (lt_of_not_ge hKy)
    have hprod := hloc y hy hyK
    have hBC : B ≤ C := le_max_right _ _
    nlinarith [mul_nonneg hC (show 0 ≤ y - 1 by linarith)]


end NT0063CompactBound


open scoped BigOperators
open Asymptotics Filter Topology

namespace NT0063ErrorConvolution

/- Adapted from `solutions/Apostol_Ch4_Ex21.lean`; the proof is kept inline for NT-0063. -/
private lemma error_sum_isLittleO_linear (R : ℝ → ℝ)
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

private lemma error_sum_isLittleO_local (F : ℝ → ℝ)
    (hsmall : F =o[atTop] id)
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ C) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, F (x / d)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
  let K := max A 1
  obtain ⟨C, hC⟩ := hlocal K (le_max_right _ _)
  let D := max 1 C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound : ∀ y : ℝ, 1 ≤ y → |F y| ≤ D * y := by
    intro y hy
    by_cases hKy : K ≤ y
    · have h := hA y ((le_max_left _ _).trans hKy)
      have hD1 : 1 ≤ D := le_max_left _ _
      have h' : |F y| ≤ y := by
        simpa only [Real.norm_eq_abs, id_eq, one_mul,
          abs_of_nonneg (show 0 ≤ y by linarith)] using h
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1) (show 0 ≤ y by linarith)]
    · have h := hC y hy (le_of_lt (lt_of_not_ge hKy))
      have hCD : C ≤ D := le_max_right _ _
      have hCnonneg : 0 ≤ C := by
        have h1 := hC 1 (by norm_num) (le_max_right _ _)
        linarith [abs_nonneg (F 1)]
      nlinarith
  exact error_sum_isLittleO_linear F hsmall D hD hbound

private lemma moebius_error_sum_isLittleO (F : ℝ → ℝ)
    (hsmall : F =o[atTop] id)
    (hlocal : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ C) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * F (x / d)) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  have hsum := error_sum_isLittleO_local (fun y => |F y|) hsmall.abs_left
    (fun K hK => by
      obtain ⟨C, hC⟩ := hlocal K hK
      exact ⟨C, fun y hy hyK => by simpa using hC y hy hyK⟩)
  rw [isLittleO_iff] at hsum ⊢
  intro ε hε
  filter_upwards [hsum hε] with x hx
  calc
    ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius d : ℝ) * F (x / d)‖
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |F (x / d)| := by
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro d hd
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_nonneg (F (x / d))]
    _ = ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |F (x / d)|‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    _ ≤ ε * ‖x * Real.log x‖ := hx

theorem nt0063_error_convolution (R : ℝ → ℝ)
    (hRsmall : R =o[atTop] (fun y => y / Real.log y))
    (hRbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      1 ≤ y → |R y * Real.log y| ≤ C * y) :
    (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) *
        (R (x / d) * Real.log (x / d))) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
  let F : ℝ → ℝ := fun y => R y * Real.log y
  have hFsmall : F =o[atTop] id := by
    have hmul : F =o[atTop] (fun y => (y / Real.log y) * Real.log y) :=
      hRsmall.mul_isBigO (isBigO_refl Real.log atTop)
    apply hmul.trans_eventuallyEq
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    simpa only [id_eq] using div_mul_cancel₀ y (ne_of_gt (Real.log_pos hy))
  obtain ⟨C, hC0, hC⟩ := hRbound
  have hFlocal : ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |F y| ≤ B := by
    intro K hK
    refine ⟨C * K, fun y hy hyK => ?_⟩
    exact (hC y hy).trans (mul_le_mul_of_nonneg_left hyK hC0)
  exact moebius_error_sum_isLittleO F hFsmall hFlocal


end NT0063ErrorConvolution


open Finset
open scoped ArithmeticFunction.zeta
open scoped ArithmeticFunction.Moebius

namespace Apostol_Ch4_Ex28

private noncomputable def logWeighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩

private theorem selberg_convolution_identity (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f * ArithmeticFunction.zeta) n * Real.log n =
      (logWeighted f * ArithmeticFunction.zeta) n +
        (f * ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) n := by
  rw [mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
  simp only [logWeighted, ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply,
    ArithmeticFunction.log_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun d q => f d * Real.log q)]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [Nat.cast_div hdn (by exact_mod_cast hd0), Real.log_div (by exact_mod_cast hn)
      (by exact_mod_cast hd0)]
  ring

private theorem selberg_sum_identity (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * ArithmeticFunction.zeta) n * Real.log n) =
      (∑ n ∈ Ioc 0 N, f n * Real.log n * ((N / n : ℕ) : ℝ)) +
        (∑ n ∈ Ioc 0 N,
          (f * ArithmeticFunction.vonMangoldt) n * ((N / n : ℕ) : ℝ)) := by
  simp_rw [selberg_convolution_identity]
  rw [Finset.sum_add_distrib]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rfl

private theorem selberg_sum_identity_Icc (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (f * ArithmeticFunction.zeta) n * Real.log n) =
      (∑ n ∈ Icc 1 N, f n * Real.log n * ((N / n : ℕ) : ℝ)) +
        (∑ n ∈ Icc 1 N,
          (f * ArithmeticFunction.vonMangoldt) n * ((N / n : ℕ) : ℝ)) := by
  have hset : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simpa only [hset] using selberg_sum_identity f N

private noncomputable def mobiusLogKernel (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n : ℝ) * (Real.log N - Real.log n), by simp⟩

private theorem mobiusLogKernel_mul_zeta (N : ℕ) (n : ℕ) :
    (mobiusLogKernel N * ArithmeticFunction.zeta) n =
      (1 : ArithmeticFunction ℝ) n * Real.log N + ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [mobiusLogKernel, ArithmeticFunction.coe_mk, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have hsum : (∑ i ∈ n.divisors, (μ i : ℝ)) = (1 : ArithmeticFunction ℝ) n := by
    have h := congrArg (fun h : ArithmeticFunction ℝ => h n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    change ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.zeta) n =
      (1 : ArithmeticFunction ℝ) n at h
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa only [ArithmeticFunction.intCoe_apply] using h
  have hlog : (∑ i ∈ n.divisors, (μ i : ℝ) * Real.log i) =
      -ArithmeticFunction.vonMangoldt n := by
    simpa only [ArithmeticFunction.log_apply] using
      (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  rw [hsum, hlog]
  ring

private theorem apostol_inversion_finite (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), f n) =
      ∑ d ∈ Ioc 0 N,
        (μ d : ℝ) * (Real.log N - Real.log d) *
          ∑ n ∈ Ioc 0 (N / d), (f * ArithmeticFunction.zeta) n := by
  have hpoint (n : ℕ) :
      ((mobiusLogKernel N * ArithmeticFunction.zeta) * f) n =
        f n * Real.log N + (ArithmeticFunction.vonMangoldt * f) n := by
    rw [ArithmeticFunction.mul_apply]
    simp_rw [mobiusLogKernel_mul_zeta, add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst :
        (∑ p ∈ n.divisorsAntidiagonal,
          (1 : ArithmeticFunction ℝ) p.1 * Real.log N * f p.2) =
          f n * Real.log N := by
      calc
        _ = (∑ p ∈ n.divisorsAntidiagonal,
              (1 : ArithmeticFunction ℝ) p.1 * f p.2) * Real.log N := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro p _
                ring
        _ = f n * Real.log N := by rw [← ArithmeticFunction.mul_apply, one_mul]
    rw [hfirst, ← ArithmeticFunction.mul_apply]
  calc
    (∑ n ∈ Ioc 0 N, f n) * Real.log N +
        (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Ioc 0 (N / d), f n) =
      ∑ n ∈ Ioc 0 N,
        (f n * Real.log N + (ArithmeticFunction.vonMangoldt * f) n) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul,
              ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ = ∑ n ∈ Ioc 0 N, ((mobiusLogKernel N * ArithmeticFunction.zeta) * f) n := by
          apply Finset.sum_congr rfl
          intro n _
          exact (hpoint n).symm
    _ = ∑ n ∈ Ioc 0 N, (mobiusLogKernel N * (f * ArithmeticFunction.zeta)) n := by
          congr 1
          ac_rfl
    _ = ∑ d ∈ Ioc 0 N,
          (μ d : ℝ) * (Real.log N - Real.log d) *
            ∑ n ∈ Ioc 0 (N / d), (f * ArithmeticFunction.zeta) n := by
          rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
          rfl

private noncomputable def coeffFun (a : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else a n, by simp⟩

private theorem weighted_floor_as_convolution (a : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((⌊x / n⌋₊ : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (coeffFun a * ArithmeticFunction.zeta) n := by
  have hset : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [mem_Ioc] at hn
  rw [Nat.floor_div_natCast]
  simp [coeffFun, hn.1.ne']

private noncomputable def linearModelCoeff (a c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else a + if n = 1 then c else 0, by simp⟩

private theorem linearModelCoeff_apply_pos (a c : ℝ) {n : ℕ} (hn : 0 < n) :
    linearModelCoeff a c n = a + if n = 1 then c else 0 := by
  simp [linearModelCoeff, hn.ne']

private theorem linearModelCoeff_sum (a c : ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n) = a * N + c := by
  calc
    _ = ∑ n ∈ Ioc 0 N, (a + if n = 1 then c else 0) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact linearModelCoeff_apply_pos a c (Finset.mem_Ioc.mp hn).1
    _ = a * N + c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Ioc 0 N).card = N := by simp
          rw [hcard, Finset.sum_ite_eq']
          have h1 : 1 ≤ N := hN
          simp [h1, mul_comm]

private theorem linearModelCoeff_weighted_sum (a c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n * ((N / n : ℕ) : ℝ)) =
      a * (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + c * N := by
  calc
    _ = ∑ n ∈ Ioc 0 N,
          (a + if n = 1 then c else 0) * ((N / n : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [linearModelCoeff_apply_pos a c (Finset.mem_Ioc.mp hn).1]
    _ = a * (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + c * N := by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs :
              (∑ n ∈ Ioc 0 N,
                (if n = 1 then c else 0) * ((N / n : ℕ) : ℝ)) = c * N := by
            simp only [ite_mul, zero_mul]
            rw [Finset.sum_ite_eq']
            by_cases hN : 0 < N
            · have h1 : 1 ≤ N := hN
              simp [h1]
            · have : N = 0 := by omega
              subst N
              simp
          rw [hs]

private theorem vonMangoldt_floor_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 N, Real.log n := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  simp_rw [ArithmeticFunction.vonMangoldt_mul_zeta,
    ArithmeticFunction.log_apply]

private theorem linearModel_selberg_exact (a c : ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, linearModelCoeff a c n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), linearModelCoeff a c n) =
      (a * N + c) * Real.log N +
        a * (∑ n ∈ Ioc 0 N, Real.log n) +
          c * (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) := by
  rw [linearModelCoeff_sum a c hN]
  have hdiv (d : ℕ) (hd : d ∈ Ioc 0 N) : 0 < N / d := by
    obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
    exact Nat.div_pos hdN hd0
  calc
    _ = (a * N + c) * Real.log N +
        (∑ d ∈ Ioc 0 N,
          ArithmeticFunction.vonMangoldt d * (a * ((N / d : ℕ) : ℝ) + c)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro d hd
            rw [linearModelCoeff_sum a c (hdiv d hd)]
    _ = (a * N + c) * Real.log N +
          a * (∑ n ∈ Ioc 0 N, Real.log n) +
            c * (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) := by
            rw [← vonMangoldt_floor_sum]
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            have hsum1 :
                (∑ d ∈ Ioc 0 N,
                  ArithmeticFunction.vonMangoldt d * (a * ((N / d : ℕ) : ℝ))) =
                  a * ∑ d ∈ Ioc 0 N,
                    ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d _
              ring
            have hsum2 :
                (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * c) =
                  c * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d _
              ring
            rw [hsum1, hsum2]
            ring

private theorem vonMangoldt_sum_eq_psi (N : ℕ) :
    (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi N := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hset : Icc 0 N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

private theorem linearModel_selberg_error_linear (a c : ℝ) (N : ℕ) (hN : 0 < N) :
    |((∑ n ∈ Ioc 0 N, linearModelCoeff a c n) * Real.log N +
        ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Ioc 0 (N / d), linearModelCoeff a c n) -
        2 * a * N * Real.log N| ≤
      (|a| + |c| * (2 + Real.log 4 + 4)) * N := by
  rw [linearModel_selberg_exact a c N hN, vonMangoldt_sum_eq_psi]
  have hlogsum := log_sum_error_linear N hN
  have hψ0 : 0 ≤ Chebyshev.psi (N : ℝ) := Chebyshev.psi_nonneg _
  have hψ : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogN : Real.log (N : ℝ) ≤ N := Real.log_le_self (by positivity)
  have hsum :
      |(∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N| ≤ N := by
    have hset : Ioc 0 N = Icc 1 N := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hset]
    rw [abs_le]
    constructor <;> linarith [hlogsum.1, hlogsum.2]
  have ha0 : 0 ≤ |a| := abs_nonneg _
  have hc0 : 0 ≤ |c| := abs_nonneg _
  have hψconst : 0 ≤ Real.log 4 + 4 := by positivity
  have heq :
      (a * N + c) * Real.log N +
        a * (∑ n ∈ Ioc 0 N, Real.log n) + c * Chebyshev.psi N -
          2 * a * N * Real.log N =
        a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) +
          c * Real.log N + c * Chebyshev.psi N := by ring
  rw [heq]
  calc
    |a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) +
        c * Real.log N + c * Chebyshev.psi N| ≤
      |a| * |(∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N| +
        |c| * Real.log N + |c| * Chebyshev.psi N := by
          calc
            _ ≤ |a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N)| +
                |c * Real.log N| + |c * Chebyshev.psi N| := by
                  linarith [abs_add_le
                    (a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N) + c * Real.log N)
                    (c * Chebyshev.psi N),
                    abs_add_le
                      (a * ((∑ n ∈ Ioc 0 N, Real.log n) - N * Real.log N))
                      (c * Real.log N)]
            _ = _ := by rw [abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg hlog, abs_of_nonneg hψ0]
    _ ≤ (|a| + |c| * (2 + Real.log 4 + 4)) * N := by
          have h1 := mul_le_mul_of_nonneg_left hsum ha0
          have h2 := mul_le_mul_of_nonneg_left hlogN hc0
          have h3 := mul_le_mul_of_nonneg_left hψ hc0
          calc
            _ ≤ |a| * N + |c| * N + |c| * ((Real.log 4 + 4) * N) :=
              add_le_add (add_le_add h1 h2) h3
            _ ≤ _ := by nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ N by positivity)]

private noncomputable def deltaCoeff (a : ℕ → ℝ) (acoef c : ℝ) :
    ArithmeticFunction ℝ := coeffFun a - linearModelCoeff acoef c

private noncomputable def modelFloor (acoef c : ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊,
    linearModelCoeff acoef c n * ((⌊x⌋₊ / n : ℕ) : ℝ)

private noncomputable def errorFloor (a : ℕ → ℝ) (acoef c : ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) - modelFloor acoef c x

private theorem delta_convolution_sum_eq_error (a : ℕ → ℝ) (acoef c : ℝ)
    (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊,
      (deltaCoeff a acoef c * ArithmeticFunction.zeta) n) =
      errorFloor a acoef c x := by
  rw [deltaCoeff, sub_mul]
  change (∑ n ∈ Ioc 0 ⌊x⌋₊,
      ((coeffFun a * ArithmeticFunction.zeta) n -
       (linearModelCoeff acoef c * ArithmeticFunction.zeta) n)) = _
  rw [Finset.sum_sub_distrib]
  rw [← weighted_floor_as_convolution]
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  rfl

private theorem delta_sum_eq (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) =
      (∑ n ∈ Ioc 0 N, a n) -
        ∑ n ∈ Ioc 0 N, linearModelCoeff acoef c n := by
  change (∑ n ∈ Ioc 0 N,
      (coeffFun a n - linearModelCoeff acoef c n)) = _
  rw [Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp [coeffFun, (Finset.mem_Ioc.mp hn).1.ne']

private theorem delta_inversion (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) * Real.log N +
      (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
        ∑ n ∈ Ioc 0 (N / d), deltaCoeff a acoef c n) =
      ∑ d ∈ Ioc 0 N,
        (μ d : ℝ) * errorFloor a acoef c ((N : ℝ) / d) *
          Real.log ((N : ℝ) / d) := by
  rw [apostol_inversion_finite]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Finset.mem_Ioc.mp hd).1.ne'
  have hNpos : 0 < N := lt_of_lt_of_le (Finset.mem_Ioc.mp hd).1
    (Finset.mem_Ioc.mp hd).2
  have hlog : Real.log (N : ℝ) - Real.log (d : ℝ) =
      Real.log ((N : ℝ) / d) := by
    rw [Real.log_div (by exact_mod_cast hNpos.ne') (by exact_mod_cast hd0)]
  rw [hlog]
  have hfloor : ⌊((N : ℝ) / (d : ℝ))⌋₊ = N / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have herror := delta_convolution_sum_eq_error a acoef c ((N : ℝ) / d)
  rw [hfloor] at herror
  calc
    (μ d : ℝ) * Real.log ((N : ℝ) / d) *
        (∑ n ∈ Ioc 0 (N / d),
          (deltaCoeff a acoef c * ArithmeticFunction.zeta) n) =
      (μ d : ℝ) * errorFloor a acoef c ((N : ℝ) / d) *
          Real.log ((N : ℝ) / d) := by rw [herror]; ring

private theorem modelFloor_eq_modelWeighted (acoef c : ℝ) (x : ℝ) :
    modelFloor acoef c x =
      NT0063ModelError.weightedFloor
        (NT0063ModelError.modelCoeff acoef c) x := by
  unfold modelFloor NT0063ModelError.weightedFloor
  have hset : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [linearModelCoeff_apply_pos acoef c hn0, Nat.floor_div_natCast]
  rfl

private theorem errorFloor_small (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    (errorFloor a acoef
      (bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)))
        =o[Filter.atTop] (fun x : ℝ => x / Real.log x) := by
  have hm := NT0063ModelError.weightedFloor_model_asymptotic acoef bcoef
  have h := hhyp.sub hm
  convert h using 1
  funext x
  unfold errorFloor
  rw [modelFloor_eq_modelWeighted]
  ring

private noncomputable def deltaSelberg (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, deltaCoeff a acoef c n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), deltaCoeff a acoef c n

private theorem deltaSelberg_small (a : ℕ → ℝ) (acoef c : ℝ)
    (hsmall : errorFloor a acoef c =o[Filter.atTop]
      (fun x : ℝ => x / Real.log x))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      1 ≤ y → |errorFloor a acoef c y * Real.log y| ≤ C * y) :
    deltaSelberg a acoef c =o[Filter.atTop]
      (fun N : ℕ => (N : ℝ) * Real.log N) := by
  have h := NT0063ErrorConvolution.nt0063_error_convolution
    (errorFloor a acoef c) hsmall hbound
  have hc := h.comp_tendsto tendsto_natCast_atTop_atTop
  convert hc using 1
  funext N
  simp only [Function.comp_def, Nat.floor_natCast]
  rw [deltaSelberg, delta_inversion]
  have hset : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem errorFloor_local (a : ℕ → ℝ) (acoef c : ℝ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ K → |errorFloor a acoef c y| ≤ C := by
  intro K hK
  obtain ⟨C₁, hC₁, hbound₁⟩ := NT0063CompactBound.weightedFloor_locally_bounded a K hK
  obtain ⟨C₂, hC₂, hbound₂⟩ := NT0063CompactBound.weightedFloor_locally_bounded
    (NT0063ModelError.modelCoeff acoef c) K hK
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro y hy hyK
  have h₁ := hbound₁ y hy hyK
  have h₂ := hbound₂ y hy hyK
  have h₁' : |∑ n ∈ Icc 1 ⌊y⌋₊, a n * (⌊y / n⌋₊ : ℝ)| ≤ C₁ := by
    simpa only [NT0063CompactBound.weightedFloor] using h₁
  have h₂' : |modelFloor acoef c y| ≤ C₂ := by
    rw [modelFloor_eq_modelWeighted]
    simpa only [NT0063CompactBound.weightedFloor,
      NT0063ModelError.weightedFloor] using h₂
  unfold errorFloor
  exact (abs_sub _ _).trans (by linarith)

private theorem errorFloor_log_linear (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |errorFloor a acoef
        (bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)) y *
          Real.log y| ≤ C * y := by
  exact NT0063CompactBound.small_and_locally_bounded_implies_log_linear
    _ (errorFloor_small a acoef bcoef hhyp) (errorFloor_local a acoef _)

private noncomputable def modelSelberg (acoef c : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, linearModelCoeff acoef c n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), linearModelCoeff acoef c n

noncomputable def totalSelberg (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N, a n) * Real.log N +
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d *
      ∑ n ∈ Ioc 0 (N / d), a n

theorem totalSelberg_eq_countSum (a : ℕ → ℝ) (N : ℕ) :
    totalSelberg a N =
      (∑ n ∈ Icc 1 N, a n) * Real.log N +
        ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d *
          ∑ n ∈ Icc 1 (N / d), a n := by
  have hset (M : ℕ) : Ioc 0 M = Icc 1 M := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [totalSelberg, hset]

private theorem totalSelberg_eq_model_add_delta
    (a : ℕ → ℝ) (acoef c : ℝ) (N : ℕ) :
    totalSelberg a N = modelSelberg acoef c N +
      deltaSelberg a acoef c N := by
  rw [totalSelberg, modelSelberg, deltaSelberg,
    delta_sum_eq a acoef c N]
  simp_rw [delta_sum_eq a acoef c (N / _)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem totalSelberg_normalized_limit
    (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[Filter.atTop] (fun x : ℝ => x / Real.log x)) :
    Filter.Tendsto
      (fun N : ℕ => totalSelberg a N / ((N : ℝ) * Real.log N))
      Filter.atTop (nhds (2 * acoef)) := by
  let c := bcoef - acoef * (2 * Real.eulerMascheroniConstant - 1)
  let den : ℕ → ℝ := fun N => (N : ℝ) * Real.log N
  have hdelta := deltaSelberg_small a acoef c
    (errorFloor_small a acoef bcoef hhyp)
    (errorFloor_log_linear a acoef bcoef hhyp)
  have hdeltaLim : Filter.Tendsto (fun N => deltaSelberg a acoef c N / den N)
      Filter.atTop (nhds 0) := hdelta.tendsto_div_nhds_zero
  let C := |acoef| + |c| * (2 + Real.log 4 + 4)
  have hmodelBound : ∀ᶠ N : ℕ in Filter.atTop,
      |modelSelberg acoef c N - 2 * acoef * den N| ≤ C * N := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    convert linearModel_selberg_error_linear acoef c N (by omega) using 1 <;>
      simp only [modelSelberg, den, C] <;> ring
  have hmodelLim : Filter.Tendsto
      (fun N => (modelSelberg acoef c N - 2 * acoef * den N) / den N)
      Filter.atTop (nhds 0) :=
    linear_error_div_nlog_tendsto_zero _ C hmodelBound
  have herror : Filter.Tendsto
      (fun N => (totalSelberg a N - 2 * acoef * den N) / den N)
      Filter.atTop (nhds 0) := by
    convert hmodelLim.add hdeltaLim using 1
    · funext N
      rw [totalSelberg_eq_model_add_delta]
      ring
    · norm_num
  have hden : ∀ᶠ N : ℕ in Filter.atTop, den N ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
    dsimp [den]
    have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact mul_ne_zero (by positivity) (Real.log_pos hNr).ne'
  have hshift : Filter.Tendsto
      (fun N => (totalSelberg a N - 2 * acoef * den N) / den N +
        2 * acoef) Filter.atTop (nhds (2 * acoef)) := by
    convert herror.add_const (2 * acoef) using 1 <;> ring
  apply hshift.congr'
  filter_upwards [hden] with N hN
  rw [sub_div, mul_div_cancel_right₀ _ hN]
  ring


end Apostol_Ch4_Ex28


open Filter Asymptotics
open scoped Topology

namespace NT0063LiminfSqueeze

/-- Rational harmonic sums have leading term `log N`. -/
theorem harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsub : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N)
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hzero : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) * (Real.log N)⁻¹)
      atTop (𝓝 0) := by simpa using hsub.mul hinv
  have hone : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) *
        (Real.log N)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using hzero.add_const 1
  apply hone.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hN)).ne'
  field_simp
  ring

/-- Passing from integer to real cutoffs preserves the `x log x` normalization. -/
theorem floor_mul_log_div_tendsto_one :
    Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
        (x * Real.log x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).mul hlog
  have h' : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) / x) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 1) := by
    simpa using h
  convert h' using 1
  ext x
  ring

/-- Transfer any normalized integer Selberg sum to a real cutoff. -/
theorem real_normalized_of_nat_normalized (S : ℕ → ℝ) (L : ℝ)
    (hS : Tendsto (fun N : ℕ => S N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => S ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 L) := by
  have hcomp : Tendsto
      (fun x : ℝ => S ⌊x⌋₊ /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)))
      atTop (𝓝 L) := hS.comp tendsto_nat_floor_atTop
  have h := hcomp.mul floor_mul_log_div_tendsto_one
  have h' : Tendsto
      (fun x : ℝ =>
        (S ⌊x⌋₊ /
          ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
          (x * Real.log x))) atTop (𝓝 L) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hden : (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.log_pos hfloor).ne'
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

end NT0063LiminfSqueeze



open Finset Filter Asymptotics
open scoped Topology

namespace Apostol_Ch4_Ex27

private theorem bigO_div_xlog_tendsto_zero (E : ℝ → ℝ)
    (hE : E =O[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => E x / (x * Real.log x)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsmall : (fun x : ℝ => x) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
    apply (isLittleO_iff_tendsto' ?_).2
    · apply hinv.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxne : x ≠ 0 := by positivity
      field_simp
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
      have hxne : x ≠ 0 := by positivity
      have hlogne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      exact False.elim ((mul_ne_zero hxne hlogne) hzero)
  exact (hE.trans_isLittleO hsmall).tendsto_div_nhds_zero

private theorem totalSelberg_real_limit (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ => Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ /
        (x * Real.log x)) atTop (𝓝 (2 * acoef)) :=
  NT0063LiminfSqueeze.real_normalized_of_nat_normalized _ _
    (Apostol_Ch4_Ex28.totalSelberg_normalized_limit a acoef bcoef hhyp)

private theorem totalSelberg_as_real (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n) (x : ℝ) :
    Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ =
      A x * Real.log (⌊x⌋₊ : ℝ) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n := by
  rw [Apostol_Ch4_Ex28.totalSelberg_eq_countSum, hA x]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [hA (x / n), Nat.floor_div_natCast]
  simp only [mul_comm]

private theorem floor_log_count_correction (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n) (A : ℝ → ℝ)
    (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x))
          =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ =>
      (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1))
      atTop (𝓝 0) := by
  have hratio := NT0063Shapiro.cumulative_ratio_isBoundedUnder
    a acoef bcoef hnonneg (by simpa only [NT0063Shapiro.weightedFloor] using hhyp)
  have hident : (fun x : ℝ => NT0063Shapiro.countSum a ⌊x⌋₊ / x) =
      (fun x => A x / x) := by
    funext x
    rw [hA]
    rfl
  rw [hident] at hratio
  have hb : atTop.IsBoundedUnder (· ≤ ·)
      (norm ∘ fun x : ℝ => A x / x) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, isBoundedUnder_le_abs]
      using hratio
  have hlogratio : Tendsto
      (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x)
      atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hzero : Tendsto
      (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1)
      atTop (𝓝 0) := by simpa using hlogratio.sub_const 1
  have h := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
    hzero hb
  apply h.congr'
  exact Filter.Eventually.of_forall (fun x => by
    change (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1) * (A x / x) =
      (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1)
    ring)

theorem statement_b (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x)) :
    (fun x : ℝ =>
        (A x / x
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / n) * ArithmeticFunction.vonMangoldt n)
          + (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
          - 2 * acoef)
      =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  let E : ℝ → ℝ := fun x =>
    (∑ n ∈ Icc 1 ⌊x⌋₊, A (x / n) * ArithmeticFunction.vonMangoldt n) -
      ((∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
          A (x / n) * ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n)
  have hE : E =O[atTop] (fun x : ℝ => x) :=
    statement_a a acoef bcoef hnonneg A hA hhyp
  have hElim := bigO_div_xlog_tendsto_zero E hE
  have hmain := totalSelberg_real_limit a acoef bcoef hhyp
  have hfloor := floor_log_count_correction a acoef bcoef hnonneg A hA hhyp
  have hcombined : Tendsto (fun x : ℝ =>
      Apostol_Ch4_Ex28.totalSelberg a ⌊x⌋₊ / (x * Real.log x) -
        (A x / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x - 1) -
        E x / (x * Real.log x)) atTop (𝓝 (2 * acoef)) := by
    simpa using (hmain.sub hfloor).sub hElim
  have htarget : Tendsto (fun x : ℝ =>
      A x / x +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
            A (x / n) * ArithmeticFunction.vonMangoldt n) +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n))
        atTop (𝓝 (2 * acoef)) := by
    apply hcombined.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxne : x ≠ 0 := by positivity
    have hlogne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [totalSelberg_as_real a A hA x]
    dsimp [E]
    field_simp
    ring
  have hzero : Tendsto (fun x : ℝ =>
      (A x / x +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊,
            A (x / n) * ArithmeticFunction.vonMangoldt n) +
        (1 / (x * Real.log x)) *
          (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / n) * a n)) -
          2 * acoef) atTop (𝓝 0) := by
    simpa using htarget.sub_const (2 * acoef)
  exact (isLittleO_one_iff ℝ).2 hzero


end Apostol_Ch4_Ex27




open Finset Filter Asymptotics

namespace NT0063Mass

noncomputable def reciprocalMass (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, a n / n

theorem mass_floor_error (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ (N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N ∧
    (N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N ≤
      NT0063Shapiro.countSum a N := by
  have hmass : (N : ℝ) * reciprocalMass a N =
      ∑ n ∈ Icc 1 N, a n * ((N : ℝ) / n) := by
    simp only [reciprocalMass, mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  have hfloor : NT0063Shapiro.weightedFloor a N =
      ∑ n ∈ Icc 1 N, a n * (((N / n : ℕ)) : ℝ) := by
    simp only [NT0063Shapiro.weightedFloor, Nat.floor_natCast]
    apply sum_congr rfl
    intro n hn
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [hmass, hfloor, ← sum_sub_distrib]
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      0 ≤ a n * ((N : ℝ) / n) - a n * ((N / n : ℕ) : ℝ) ∧
      a n * ((N : ℝ) / n) - a n * ((N / n : ℕ) : ℝ) ≤ a n := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hfloorN : ⌊(N : ℝ) / n⌋₊ = N / n := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hlo := Nat.floor_le (show 0 ≤ (N : ℝ) / n by positivity)
    have hhi := Nat.lt_floor_add_one ((N : ℝ) / n)
    rw [hfloorN] at hlo hhi
    constructor <;> nlinarith [ha n]
  constructor
  · exact sum_nonneg (fun n hn => (hpoint n hn).1)
  · exact (sum_le_sum (fun n hn => (hpoint n hn).2)).trans_eq rfl


theorem reciprocalMass_limit_of_weighted_limit (a : ℕ → ℝ) (acoef K : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hK : 0 ≤ K)
    (hbound : ∀ N : ℕ, NT0063Shapiro.countSum a N ≤ K * N)
    (hT : Tendsto (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) atTop (nhds acoef)) :
    Tendsto (fun N : ℕ => reciprocalMass a N / Real.log N)
      atTop (nhds acoef) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => K / Real.log (N : ℝ)) atTop (nhds 0) := by
    exact tendsto_const_nhds.div_atTop hlog
  have herr : Tendsto (fun N : ℕ =>
      ((N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N) /
        ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact div_nonneg (mass_floor_error a ha N).1
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hN)))
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlogp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
      have he := (mass_floor_error a ha N).2.trans (hbound N)
      calc
        ((N : ℝ) * reciprocalMass a N - NT0063Shapiro.weightedFloor a N) /
            ((N : ℝ) * Real.log N)
            ≤ (K * N) / ((N : ℝ) * Real.log N) :=
          div_le_div_of_nonneg_right he (mul_pos hNp hlogp).le
        _ = K / Real.log N := by field_simp
    · exact hzero
  have hsum := herr.add hT
  simp only [zero_add] at hsum
  convert hsum using 1
  funext N
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    by_cases hl : Real.log (N : ℝ) = 0
    · simp [hl]
    · field_simp
      ring


theorem weighted_limit_of_hypothesis (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) atTop (nhds acoef) := by
  let E (x : ℝ) := NT0063Shapiro.weightedFloor a x -
    (acoef * x * Real.log x + bcoef * x)
  have hE : Tendsto (fun N : ℕ => E N / ((N : ℝ) / Real.log N))
      atTop (nhds 0) := hhyp.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => bcoef / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlogInv : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hh : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlog
    exact tendsto_const_nhds.div_atTop hh
  have herror : Tendsto (fun N : ℕ => E N /
      ((N : ℝ) * Real.log N)) atTop (nhds 0) := by
    have hp := hE.mul hlogInv
    simpa only [zero_mul] using hp.congr' (by
      filter_upwards [eventually_gt_atTop (2 : ℕ)] with N hN
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hl : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      field_simp)
  have hsum := (herror.add hb).const_add acoef
  have heq : (fun N : ℕ => NT0063Shapiro.weightedFloor a N /
      ((N : ℝ) * Real.log N)) =ᶠ[atTop]
      (fun N : ℕ => acoef +
        (E N / ((N : ℝ) * Real.log N) + bcoef / Real.log N)) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hl : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hN)).ne'
    dsimp [E]
    field_simp
    ring
  simpa using hsum.congr' heq.symm


theorem log_floor_sqrt_ratio_limit :
    Tendsto (fun x : ℝ => Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x)
      atTop (nhds (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop
  have hfloor : Tendsto (fun x : ℝ => (⌊Real.sqrt x⌋₊ : ℝ) /
      Real.sqrt x) atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop.comp hsqrt
  have hlogratio : Tendsto (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x)) atTop (nhds 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hfloor
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop
  have hdiff : Tendsto (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x) / Real.log x)
      atTop (nhds 0) := by
    convert hlogratio.mul (tendsto_inv_atTop_zero.comp hlog) using 1 <;>
      simp [div_eq_mul_inv]
  have hmain := hdiff.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (nhds (1 / 2)))
  have heq : (fun x : ℝ =>
      Real.log ((⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x) / Real.log x + 1 / 2)
      =ᶠ[atTop] (fun x : ℝ => Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxp : 0 < x := by linarith
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxp).ne'
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.log_div (by
      have hf : (0 : ℝ) < (⌊Real.sqrt x⌋₊ : ℝ) := by
        have hsq : 1 < Real.sqrt x := by
          nlinarith [Real.sq_sqrt hxp.le, Real.sqrt_nonneg x]
        exact_mod_cast (Nat.floor_pos.2 hsq.le)
      exact hf.ne') hs, Real.log_sqrt hxp.le]
    field_simp
    ring
  simpa only [zero_add] using hmain.congr' heq


theorem reciprocalMass_sqrt_limit (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x))
        =o[atTop] (fun x : ℝ => x / Real.log x)) :
    Tendsto (fun x : ℝ => reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log x)
      atTop (nhds (acoef / 2)) := by
  obtain ⟨K, hK, hbound⟩ := NT0063Shapiro.cumulative_linear_bound a acoef bcoef ha hhyp
  have hnat := reciprocalMass_limit_of_weighted_limit a acoef K ha hK hbound
    (weighted_limit_of_hypothesis a acoef bcoef hhyp)
  have hk : Tendsto (fun x : ℝ => ⌊Real.sqrt x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop
  have hratio := (hnat.comp hk).mul log_floor_sqrt_ratio_limit
  have heq : (fun x : ℝ =>
      (reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log (⌊Real.sqrt x⌋₊ : ℝ)) *
        (Real.log (⌊Real.sqrt x⌋₊ : ℝ) / Real.log x)) =ᶠ[atTop]
      (fun x : ℝ => reciprocalMass a ⌊Real.sqrt x⌋₊ / Real.log x) := by
    filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono hk] with x hx
    have hl : Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hx)).ne'
    field_simp
  convert hratio.congr' heq using 1 <;> ring


end NT0063Mass

open Finset Filter Asymptotics
open scoped Topology

namespace NT0063PsiRealError

private theorem short_samples_large (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), B ≤ x / (n : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop ((K * K + 1 : ℕ) : ℝ)] with x hx n hn
  have hx0 : 0 ≤ x := by
    have hnonneg : (0 : ℝ) ≤ (K * K + 1 : ℕ) := by positivity
    exact hnonneg.trans hx
  have hN : K * K ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    have hcast : ((K * K : ℕ) : ℝ) ≤ (K * K + 1 : ℕ) := by exact_mod_cast Nat.le_succ _
    exact hcast.trans hx
  have hKs : K ≤ Nat.sqrt ⌊x⌋₊ := Nat.le_sqrt.mpr hN
  have hns : n ≤ Nat.sqrt ⌊x⌋₊ := (mem_Ioc.mp hn).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hsquare : ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2 ≤ x := by
    have hs := Nat.sqrt_le ⌊x⌋₊
    have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    nlinarith [show ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ)^2 ≤ ⌊x⌋₊ by
      exact_mod_cast (by simpa [pow_two] using hs)]
  apply (le_div_iff₀ hnpos).2
  have hKR : B < (K : ℝ) := hK
  have hKsR : (K : ℝ) ≤ Nat.sqrt ⌊x⌋₊ := by exact_mod_cast hKs
  have hnsR : (n : ℝ) ≤ Nat.sqrt ⌊x⌋₊ := by exact_mod_cast hns
  nlinarith

theorem psi_replacement_of_short_mass
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (L : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y))
    (hmass : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
          a n * (Ψ (x / n) - x / n)) / (x * Real.log x))
      atTop (𝓝 0) := by
  let E : ℝ → ℝ := fun x =>
    ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (Ψ (x / n) - x / n)
  let D : ℝ → ℝ := fun x => x * Real.log x
  have hratioBound : ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x| ≤
        |L| + 1 := by
    filter_upwards [hmass.norm.eventually
      (eventually_lt_nhds (by linarith : |L| < |L| + 1))] with x hx
    simpa only [Real.norm_eq_abs] using hx.le
  have hlittle : E =o[atTop] D := by
    rw [isLittleO_iff]
    intro ε hε
    let δ := ε / (|L| + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hψ.bound hδ)
    filter_upwards [short_samples_large B, hratioBound,
      eventually_ge_atTop (2 : ℝ)] with x hsamp hmassB hx
    have hxpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hsum0 : 0 ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ) := by
      exact Finset.sum_nonneg (fun n hn => div_nonneg (ha n) (by positivity))
    have hmassAbs :
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x ≤
          |L| + 1 := by
      exact (le_abs_self _).trans hmassB
    have hsumBound : ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ) ≤
        (|L| + 1) * Real.log x := by
      apply (div_le_iff₀ hlog).mp hmassAbs
    have hE : |E x| ≤ δ * x *
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) := by
      calc
        |E x| ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
            |a n * (Ψ (x / n) - x / n)| := by
              simpa only [E, Real.norm_eq_abs] using
                norm_sum_le (s := Ioc 0 (Nat.sqrt ⌊x⌋₊))
                  (f := fun n => a n * (Ψ (x / n) - x / n))
        _ ≤ ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), δ * x * (a n / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          have hypos : 0 < x / (n : ℝ) := div_pos hxpos hnpos
          have he := hB (x / (n : ℝ)) (hsamp n hn)
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n),
            abs_of_pos hypos] at he ⊢
          calc
            a n * |Ψ (x / ↑n) - x / ↑n| ≤ a n * (δ * (x / ↑n)) :=
              mul_le_mul_of_nonneg_left he (ha n)
            _ = δ * x * (a n / ↑n) := by ring
        _ = _ := by rw [Finset.mul_sum]
    simp only [Real.norm_eq_abs, E, D]
    rw [abs_of_pos (mul_pos hxpos hlog)]
    calc
      |∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (Ψ (x / ↑n) - x / ↑n)| ≤
          δ * x * ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / ↑n := hE
      _ ≤ δ * x * ((|L| + 1) * Real.log x) := by
        exact mul_le_mul_of_nonneg_left hsumBound (mul_nonneg hδ.le hxpos.le)
      _ = ε * (x * Real.log x) := by
        dsimp [δ]
        field_simp
  simpa only [E, D] using hlittle.tendsto_div_nhds_zero

theorem psi_short_weighted_limit
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (L : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y))
    (hmass : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * Ψ (x / n)) /
          (x * Real.log x))
      atTop (𝓝 L) := by
  have herror := psi_replacement_of_short_mass a Ψ L ha hψ hmass
  have hsum := herror.add hmass
  have hsum' : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
          a n * (Ψ (x / n) - x / n)) / (x * Real.log x) +
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 L) := by simpa only [zero_add] using hsum
  apply hsum'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hx0, hlog0]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  have hterms :
      (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n * (x / (n : ℝ))) =
        ∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), x * (a n / (n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hterms]
  ring

end NT0063PsiRealError


open Finset Asymptotics Filter
open scoped Topology

namespace NT0063Ha

theorem short_a_mass (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊), a n / (n : ℝ)) / Real.log x)
      atTop (𝓝 (acoef / 2)) := by
  have h := NT0063Mass.reciprocalMass_sqrt_limit a acoef bcoef ha hhyp
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx]
  simp only [NT0063Mass.reciprocalMass]
  have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]

theorem psi_short_weighted_limit_of_hypothesis
    (a : ℕ → ℝ) (Ψ : ℝ → ℝ) (acoef bcoef : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hhyp : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x))
    (hψ : (fun y : ℝ => Ψ y - y) =o[atTop] (fun y => y)) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * Ψ (x / n)) /
          (x * Real.log x))
      atTop (𝓝 (acoef / 2)) := by
  have hm := short_a_mass a acoef bcoef ha hhyp
  have h := NT0063PsiRealError.psi_short_weighted_limit a Ψ (acoef / 2) ha hψ hm
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x hx]
  have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]

end NT0063Ha


open Filter Asymptotics
open scoped Topology

namespace NT0063LiminfFinal

/-- Rational harmonic sums have leading term `log N`. -/
theorem harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsub : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N)
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hzero : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) * (Real.log N)⁻¹)
      atTop (𝓝 0) := by simpa using hsub.mul hinv
  have hone : Tendsto
      (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) *
        (Real.log N)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using hzero.add_const 1
  apply hone.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hN)).ne'
  field_simp
  ring

/-- Passing from integer to real cutoffs preserves the `x log x` normalization. -/
theorem floor_mul_log_div_tendsto_one :
    Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
        (x * Real.log x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).mul hlog
  have h' : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) / x) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 1) := by
    simpa using h
  convert h' using 1
  ext x
  ring

/-- Transfer any normalized integer Selberg sum to a real cutoff. -/
theorem real_normalized_of_nat_normalized (S : ℕ → ℝ) (L : ℝ)
    (hS : Tendsto (fun N : ℕ => S N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => S ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 L) := by
  have hcomp : Tendsto
      (fun x : ℝ => S ⌊x⌋₊ /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)))
      atTop (𝓝 L) := hS.comp tendsto_nat_floor_atTop
  have h := hcomp.mul floor_mul_log_div_tendsto_one
  have h' : Tendsto
      (fun x : ℝ =>
        (S ⌊x⌋₊ /
          ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) /
          (x * Real.log x))) atTop (𝓝 L) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hden : (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.log_pos hfloor).ne'
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

/-- A linear error disappears under `x log x` normalization. -/
theorem linear_error_div_xlog_tendsto_zero (E : ℝ → ℝ)
    (hE : E =O[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => E x / (x * Real.log x)) atTop (𝓝 0) := by
  have hx : (fun x : ℝ => x) =o[atTop]
      (fun x : ℝ => x * Real.log x) := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
    · have hlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      apply hlog.congr'
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by positivity
      field_simp
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hzero
      have hx0 : x ≠ 0 := by positivity
      exact False.elim (hx0 ((mul_eq_zero.mp hzero).resolve_right
        (Real.log_pos (by linarith)).ne'))
  exact (hE.trans_isLittleO hx).tendsto_div_nhds_zero

/-- The integer square-root cutoff contributes half of the logarithmic mass. -/
theorem nat_sqrt_log_div_log_tendsto_half :
    Tendsto (fun N : ℕ => Real.log (Nat.sqrt N : ℝ) / Real.log N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have heq : (fun N : ℕ => (Nat.sqrt N : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt (N : ℝ)) := by
    have h := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).comp_tendsto hsqrt
    simpa only [Function.comp_def, Nat.cast_id, Real.nat_floor_real_sqrt_eq_nat_sqrt]
      using h
  have hlog := heq.log hsqrt
  have hne : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hne2 : ∀ᶠ N : ℕ in atTop, Real.log (Real.sqrt (N : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hs : (1 : ℝ) < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hN'
    exact (Real.log_pos hs).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hne2).mp hlog
  have hratio' : Tendsto
      (fun N : ℕ => Real.log (Nat.sqrt N : ℝ) /
        Real.log (Real.sqrt (N : ℝ))) atTop (𝓝 1) := hratio
  have hhalf : Tendsto
      (fun N : ℕ => (Real.log (Nat.sqrt N : ℝ) /
        Real.log (Real.sqrt (N : ℝ))) / 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hratio'.div_const 2
  apply hhalf.congr'
  filter_upwards [hne] with N hN
  rw [Real.log_sqrt (Nat.cast_nonneg N)]
  field_simp

/-- Discrete summation by parts for reciprocal weights. -/
theorem reciprocal_partial_summation (c : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, c d / d) =
      (∑ d ∈ Finset.Icc 1 N, c d) / N +
        ∑ k ∈ Finset.Icc 1 (N - 1),
          (∑ d ∈ Finset.Icc 1 k, c d) / ((k : ℝ) * (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst N
      simp
    have hpos : 0 < N := Nat.pos_of_ne_zero hN
    have hsum : ∀ f : ℕ → ℝ,
        (∑ d ∈ Finset.Icc 1 (N + 1), f d) =
          (∑ d ∈ Finset.Icc 1 N, f d) + f (N + 1) := by
      intro f
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hsum2 : ∀ f : ℕ → ℝ,
        (∑ d ∈ Finset.Icc 1 N, f d) =
          (∑ d ∈ Finset.Icc 1 (N - 1), f d) + f N := by
      intro f
      calc
        (∑ d ∈ Finset.Icc 1 N, f d) =
            ∑ d ∈ Finset.Icc 1 (N - 1 + 1), f d := by rw [Nat.sub_add_cancel hpos]
        _ = (∑ d ∈ Finset.Icc 1 (N - 1), f d) + f N := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), Nat.sub_add_cancel hpos]
    rw [hsum, hsum, show N + 1 - 1 = N by omega]
    rw [hsum2 (fun k => (∑ d ∈ Finset.Icc 1 k, c d) /
      ((k : ℝ) * (k + 1))), ih]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hN1r : (N + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Floor weights differ from reciprocal weights by at most one coefficient each. -/
theorem weighted_floor_reciprocal_bounds (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n / n) -
        (∑ n ∈ Finset.Icc 1 N, a n) / N ≤
      (∑ n ∈ Finset.Icc 1 N, a n * ((N / n : ℕ) : ℝ)) / N ∧
      (∑ n ∈ Finset.Icc 1 N, a n * ((N / n : ℕ) : ℝ)) / N ≤
        ∑ n ∈ Finset.Icc 1 N, a n / n := by
  by_cases hN : N = 0
  · subst N; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      a n / (n : ℝ) - a n / (N : ℝ) ≤
        a n * ((N / n : ℕ) : ℝ) / N ∧
      a n * ((N / n : ℕ) : ℝ) / N ≤ a n / (n : ℝ) := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hfloor : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.floor_le (div_nonneg hNpos.le hnR.le)
    have hceil : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.lt_floor_add_one _
    constructor
    · apply (le_div_iff₀ hNpos).2
      have he : 0 ≤ (((N / n : ℕ) : ℝ) + 1) - (N : ℝ) / n := by linarith
      have hid : (a n / n - a n / N) * (N : ℝ) =
          a n * ((N : ℝ) / n - 1) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp
      rw [hid]
      nlinarith [mul_nonneg (ha n) he]
    · apply (div_le_iff₀ hNpos).2
      have he : 0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) := by linarith
      have hid : (a n / n) * (N : ℝ) = a n * ((N : ℝ) / n) := by ring
      rw [hid]
      nlinarith [mul_nonneg (ha n) he]
  constructor
  · rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).2

/-- A vanishing sequence averaged with harmonic weights remains negligible. -/
theorem harmonic_weighted_error (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (harmonic N : ℝ)) atTop (𝓝 0) := by
  have hgpos : ∀ k : ℕ, 0 ≤ (1 / (k + 1 : ℝ)) := by
    intro k
    positivity
  have hgsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1 / (k + 1 : ℝ))) atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hfg : (fun k : ℕ => e k / (k + 1 : ℝ)) =o[atTop]
      (fun k : ℕ => 1 / (k + 1 : ℝ)) := by
    apply (Asymptotics.isLittleO_iff_tendsto ?_).2
    · convert he using 1
      ext k
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    · intro k hk
      have hk' : (1 / (k + 1 : ℝ)) ≠ 0 := by positivity
      exact False.elim (hk' hk)
  have hsum := hfg.sum_range hgpos hgsum
  have hsum' : Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (∑ k ∈ Finset.range N, 1 / (k + 1 : ℝ)))
      atTop (𝓝 0) := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).1 hsum
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN hden
    have hzero : (0 : ℝ) < ∑ k ∈ Finset.range N, 1 / (k + 1 : ℝ) := by
      apply Finset.sum_pos'
      · intro k hk; positivity
      · exact ⟨0, Finset.mem_range.mpr hN, by norm_num⟩
    exact False.elim ((ne_of_gt hzero) hden)
  simpa [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, one_div] using hsum'

/-- The harmonic-weighted error normalized by `log N` also vanishes. -/
theorem harmonic_weighted_error_div_log (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) / Real.log N)
      atTop (𝓝 0) := by
  have h := (harmonic_weighted_error e he).mul harmonic_div_log_tendsto_one
  have h' : Tendsto
      (fun N : ℕ =>
        ((∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) /
          (harmonic N : ℝ)) * ((harmonic N : ℝ) / Real.log N))
      atTop (𝓝 0) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hh : (harmonic N : ℝ) ≠ 0 := by
    have : (0 : ℚ) < harmonic N := by
      rw [harmonic]
      apply Finset.sum_pos'
      · intro k hk; positivity
      · exact ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
    exact_mod_cast this.ne'
  field_simp

/-- If partial sums have density one, their reciprocal-weighted sum has logarithmic density one. -/
theorem reciprocal_sum_div_log_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d / d) / Real.log N)
      atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (∑ d ∈ Finset.Icc 1 k, c d) / (k : ℝ) - 1
  have he : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_sub_nhds_zero_iff.mpr hC
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simp only [e, if_neg (by omega : k ≠ 0)]
  have hErr := harmonic_weighted_error_div_log e he
  have hratio : Tendsto
      (fun N : ℕ =>
        ((∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ)) / Real.log N)
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hC.mul hlog
  have hbase : Tendsto (fun N : ℕ =>
      ((harmonic N : ℝ) - 1) / Real.log N) atTop (𝓝 1) := by
    have hlog : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h := harmonic_div_log_tendsto_one.sub hlog
    simpa only [sub_div, one_div, sub_zero] using h
  have htarget := (hratio.add (hbase.add hErr))
  have htarget' : Tendsto (fun N : ℕ =>
      ((∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ)) / Real.log N +
        ((harmonic N : ℝ) - 1) / Real.log N +
        (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) / Real.log N)
      atTop (𝓝 1) := by simpa [add_assoc] using htarget
  apply htarget'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNpos : 0 < N := by omega
  have hsum : (∑ k ∈ Finset.range N, e k / (k + 1 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (N - 1), e k / (k + 1 : ℝ) := by
    have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp), show e 0 = 0 by simp [e]]
    simp
  have hmain : (∑ k ∈ Finset.Icc 1 (N - 1),
      (∑ d ∈ Finset.Icc 1 k, c d) / ((k : ℝ) * (k + 1))) =
      ((harmonic N : ℝ) - 1) +
        ∑ k ∈ Finset.Icc 1 (N - 1), e k / (k + 1 : ℝ) := by
    have hbase : ((harmonic N : ℝ) - 1) =
        ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (k + 1 : ℝ) := by
      rw [harmonic]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      norm_num only [zero_add, Nat.cast_one, inv_one]
      ring_nf
      apply Finset.sum_congr rfl
      intro k hk
      simp [Nat.cast_add, add_comm]
    rw [hbase, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp only [e, if_neg hk0]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hk1R : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [reciprocal_partial_summation, hsum, hmain]
  ring

/-- A PNT partial-sum limit gives half the logarithmic Λ mass below `sqrt N`. -/
theorem short_reciprocal_mass_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun N : ℕ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N), c d / d) /
          Real.log N) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hsqrt : Tendsto (fun N : ℕ => Nat.sqrt N) atTop atTop := by
    have h := tendsto_nat_floor_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt] using h
  have hmass := (reciprocal_sum_div_log_of_partial_sum c hC).comp hsqrt
  have hprod := hmass.mul nat_sqrt_log_div_log_tendsto_half
  have hprod' : Tendsto (fun N : ℕ =>
      ((∑ d ∈ Finset.Icc 1 (Nat.sqrt N), c d / d) /
          Real.log (Nat.sqrt N : ℝ)) *
        (Real.log (Nat.sqrt N : ℝ) / Real.log N))
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
  have hs : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hlog : Real.log (Nat.sqrt N : ℝ) ≠ 0 := by
    apply (Real.log_pos _).ne'
    exact_mod_cast (by omega : 1 < Nat.sqrt N)
  have hset : Finset.Ioc 0 (Nat.sqrt N) = Finset.Icc 1 (Nat.sqrt N) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset]
  field_simp

/-- Real-cutoff form of the half-logarithmic reciprocal mass. -/
theorem real_short_reciprocal_mass_of_partial_sum
    (c : ℕ → ℝ)
    (hC : Tendsto
      (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, c d) / (N : ℝ))
      atTop (𝓝 1)) :
    Tendsto
      (fun x : ℝ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), c d / d) /
          Real.log x) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hmass := (short_reciprocal_mass_of_partial_sum c hC).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have heq := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hne : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hprod := hmass.mul hlog
  have hprod' : Tendsto
      (fun x : ℝ =>
        ((∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), c d / d) /
          Real.log (⌊x⌋₊ : ℝ)) *
        (Real.log (⌊x⌋₊ : ℝ) / Real.log x))
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : 1 < (⌊x⌋₊ : ℝ) := by
    have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hlogne : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfloor).ne'
  field_simp

/-- Adapt Chebyshev's psi asymptotic to the integer partial-sum interface. -/
theorem vonMangoldt_partial_sum_of_psi_equiv
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    Tendsto
      (fun N : ℕ =>
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) / (N : ℝ))
      atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'
  have hreal : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hpnt
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  convert hnat using 1
  ext N
  congr 1
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hzero : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt.map_zero
  rw [← Finset.add_sum_Ioc_eq_sum_Icc
    (f := ArithmeticFunction.vonMangoldt) (by omega : 0 ≤ N)]
  rw [hzero, zero_add]
  congr

/-- Chebyshev's psi asymptotic supplies the real short Λ mass. -/
theorem real_short_vonMangoldt_mass_of_psi_equiv
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    Tendsto
      (fun x : ℝ =>
        (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          ArithmeticFunction.vonMangoldt d / d) /
          Real.log x) atTop (𝓝 (1 / 2 : ℝ)) :=
  real_short_reciprocal_mass_of_partial_sum _
    (vonMangoldt_partial_sum_of_psi_equiv hpnt)

/-- Every divisor in the short hyperbola sum samples the large argument range. -/
theorem short_range_samples_atTop (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt N),
      B ≤ (N : ℝ) / d := by
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine eventually_atTop.mpr ⟨K * K, ?_⟩
  intro N hN d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hds : d ≤ Nat.sqrt N := (Finset.mem_Ioc.mp hd).2
  have hKs : K ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  apply (le_div_iff₀ hdposR).2
  have hKR : B < (K : ℝ) := hK
  have hdsR : (d : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hds
  have hKsR : (K : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hKs
  have hsqR : ((Nat.sqrt N : ℕ) : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast hsq
  nlinarith

/-- Eventual liminf/limsup bounds hold uniformly on the short hyperbola range. -/
theorem short_range_local_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt N),
      liminf F atTop - ε ≤ F ((N : ℝ) / d) ∧
      F ((N : ℝ) / d) ≤ limsup F atTop + ε := by
  have hFl : ∀ᶠ x : ℝ in atTop, liminf F atTop - ε < F x :=
    eventually_lt_of_lt_liminf (by linarith) hlower
  have hFu : ∀ᶠ x : ℝ in atTop, F x < limsup F atTop + ε :=
    eventually_lt_of_limsup_lt (by linarith) hupper
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hFl.and hFu)
  filter_upwards [short_range_samples_atTop B] with N hN d hd
  exact ⟨(hB _ (hN d hd)).1.le, (hB _ (hN d hd)).2.le⟩

/-- Uniform large-argument bound for the real hyperbola cutoff. -/
theorem real_short_range_samples_atTop (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
      B ≤ x / d := by
  have hnat : ∀ᶠ x : ℝ in atTop,
      ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊), B ≤ (⌊x⌋₊ : ℝ) / d :=
    tendsto_nat_floor_atTop.eventually (short_range_samples_atTop B)
  filter_upwards [hnat, eventually_ge_atTop (0 : ℝ)] with x hN hx d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  exact (hN d hd).trans (div_le_div_of_nonneg_right hfloor hdposR.le)

/-- Uniform liminf/limsup bounds on the real short hyperbola range. -/
theorem real_short_range_local_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
      liminf F atTop - ε ≤ F (x / d) ∧
      F (x / d) ≤ limsup F atTop + ε := by
  have hFl : ∀ᶠ x : ℝ in atTop, liminf F atTop - ε < F x :=
    eventually_lt_of_lt_liminf (by linarith) hlower
  have hFu : ∀ᶠ x : ℝ in atTop, F x < limsup F atTop + ε :=
    eventually_lt_of_limsup_lt (by linarith) hupper
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hFl.and hFu)
  filter_upwards [real_short_range_samples_atTop B] with x hx d hd
  exact ⟨(hB _ (hx d hd)).1.le, (hB _ (hx d hd)).2.le⟩

/-- A nonnegative weighted average inherits eventual bounds from all sampled values. -/
theorem weighted_sum_bounds
    {ι : Type*} [Preorder ι]
    (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (sample : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (α β : ℝ)
    (hw : ∀ᶠ x in atTop, ∀ d ∈ s x, 0 ≤ w x d)
    (hmass : Tendsto (fun x => ∑ d ∈ s x, w x d) atTop (𝓝 (1 / 2 : ℝ)))
    (hlocal : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ∀ d ∈ s x, α - ε ≤ F (sample x d) ∧ F (sample x d) ≤ β + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      α / 2 - ε ≤ ∑ d ∈ s x, F (sample x d) * w x d ∧
      (∑ d ∈ s x, F (sample x d) * w x d) ≤ β / 2 + ε := by
  intro ε hε
  have hlowlim : Tendsto (fun N => (α - ε) * ∑ d ∈ s N, w N d)
      atTop (𝓝 ((α - ε) / 2)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hmass)
  have hhighlim : Tendsto (fun N => (β + ε) * ∑ d ∈ s N, w N d)
      atTop (𝓝 ((β + ε) / 2)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hmass)
  have hlow : ∀ᶠ N in atTop,
      α / 2 - ε < (α - ε) * ∑ d ∈ s N, w N d :=
    hlowlim.eventually (eventually_gt_nhds (by linarith))
  have hhigh : ∀ᶠ N in atTop,
      (β + ε) * ∑ d ∈ s N, w N d < β / 2 + ε :=
    hhighlim.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hw, hlocal ε hε, hlow, hhigh] with N hW hN hl hh
  have hsumlow : (α - ε) * ∑ d ∈ s N, w N d ≤
      ∑ d ∈ s N, F (sample N d) * w N d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right (hN d hd).1 (hW d hd)
  have hsumhigh : (∑ d ∈ s N, F (sample N d) * w N d) ≤
      (β + ε) * ∑ d ∈ s N, w N d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right (hN d hd).2 (hW d hd)
  exact ⟨le_trans hl.le hsumlow, le_trans hsumhigh hh.le⟩

/-- The short von Mangoldt weighted sum, conditional only on its normalized mass limit. -/
theorem vonMangoldt_short_sum_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hmass : Tendsto
      (fun N : ℕ =>
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)
      atTop (𝓝 (1 / 2 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          F ((N : ℝ) / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt N),
          F ((N : ℝ) / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)) ≤
        limsup F atTop / 2 + ε := by
  apply weighted_sum_bounds
    (fun N => Finset.Ioc 0 (Nat.sqrt N))
    (fun N d => (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log N)
    (fun N d => (N : ℝ) / d) F
    (liminf F atTop) (limsup F atTop) ?_ hmass ?_
  · refine eventually_atTop.mpr ⟨2, ?_⟩
    intro N hN d hd
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdposR.le)
      hlog.le
  · exact short_range_local_bounds F hupper hlower

/-- Real-cutoff version of the short von Mangoldt weighted sum. -/
theorem real_vonMangoldt_short_sum_bounds (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hmass : Tendsto
      (fun x : ℝ =>
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
      atTop (𝓝 (1 / 2 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) ≤
        limsup F atTop / 2 + ε := by
  apply weighted_sum_bounds
    (fun x : ℝ => Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊))
    (fun x d => (ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
    (fun x d => x / d) F
    (liminf F atTop) (limsup F atTop) ?_ hmass ?_
  · refine eventually_atTop.mpr ⟨2, ?_⟩
    intro x hx d hd
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdposR.le)
      hlog.le
  · exact real_short_range_local_bounds F hupper hlower

/-- The Λ weighted bounds with only the psi asymptotic as analytic input. -/
theorem real_vonMangoldt_short_sum_bounds_of_psi_equiv (F : ℝ → ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hpnt : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      liminf F atTop / 2 - ε ≤
        ∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) ∧
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
          F (x / d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) ≤
        limsup F atTop / 2 + ε := by
  apply real_vonMangoldt_short_sum_bounds F hupper hlower
  convert real_short_vonMangoldt_mass_of_psi_equiv hpnt using 1
  ext x
  rw [Finset.sum_div]

/-- Rewrite the normalized Λ short sum in terms of the cumulative count. -/
theorem real_vonMangoldt_weighted_sum_eq (A : ℝ → ℝ) (x : ℝ)
    (hx : 0 < x) :
    (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
        (A (x / d) / (x / d)) *
          ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)) =
      (∑ d ∈ Finset.Ioc 0 (Nat.sqrt ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt d * A (x / d)) /
        (x * Real.log x) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hxne : x ≠ 0 := hx.ne'
  have hxd : x / (d : ℝ) ≠ 0 := div_ne_zero hxne hdne
  field_simp

/-- The analytic end of the hyperbola identity, with its two weighted sums isolated. -/
theorem inequalities_from_weighted_bounds
    (F HΛ Ha S : ℕ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hidentity : ∀ N, S N = F N + HΛ N + Ha N)
    (hS : Tendsto S atTop (𝓝 (2 * a)))
    (hHa : Tendsto Ha atTop (𝓝 (a / 2)))
    (hΛ : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, liminf F atTop / 2 - ε ≤ HΛ N ∧
        HΛ N ≤ limsup F atTop / 2 + ε) :
    2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2 ∧
      limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a := by
  let α := liminf F atTop
  let β := limsup F atTop
  have hlo : 2 * a - β / 2 - a / 2 ≤ α := by
    apply (le_liminf_iff' hupper.isCoboundedUnder_ge hlower).2
    intro y hy
    let ε := (2 * a - β / 2 - a / 2 - y) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ N in atTop, 2 * a - ε < S N :=
      hS.eventually (eventually_gt_nhds (by linarith))
    have hHa' : ∀ᶠ N in atTop, Ha N < a / 2 + ε :=
      hHa.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with N hSN hHN hΛN
    rw [hidentity] at hSN
    dsimp [ε] at *
    linarith [hΛN.2]
  have hhi : β ≤ 2 * a - α / 2 - a / 2 := by
    apply (limsup_le_iff hlower.isCoboundedUnder_le hupper).2
    intro y hy
    let ε := (y - (2 * a - α / 2 - a / 2)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ N in atTop, S N < 2 * a + ε :=
      hS.eventually (eventually_lt_nhds (by linarith))
    have hHa' : ∀ᶠ N in atTop, a / 2 - ε < Ha N :=
      hHa.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with N hSN hHN hΛN
    rw [hidentity] at hSN
    dsimp [ε] at *
    linarith [hΛN.1]
  constructor <;> dsimp [α, β] at * <;> linarith

/-- The same endpoint with real cutoff, matching the benchmark's liminf and limsup. -/
theorem real_inequalities_from_weighted_bounds
    (F HΛ Ha S : ℝ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hidentity : ∀ x, S x = F x + HΛ x + Ha x)
    (hS : Tendsto S atTop (𝓝 (2 * a)))
    (hHa : Tendsto Ha atTop (𝓝 (a / 2)))
    (hΛ : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in atTop, liminf F atTop / 2 - ε ≤ HΛ x ∧
        HΛ x ≤ limsup F atTop / 2 + ε) :
    2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2 ∧
      limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a := by
  let α := liminf F atTop
  let β := limsup F atTop
  have hlo : 2 * a - β / 2 - a / 2 ≤ α := by
    apply (le_liminf_iff' hupper.isCoboundedUnder_ge hlower).2
    intro y hy
    let ε := (2 * a - β / 2 - a / 2 - y) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ x in atTop, 2 * a - ε < S x :=
      hS.eventually (eventually_gt_nhds (by linarith))
    have hHa' : ∀ᶠ x in atTop, Ha x < a / 2 + ε :=
      hHa.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with x hSx hHx hΛx
    rw [hidentity] at hSx
    dsimp [ε] at *
    linarith [hΛx.2]
  have hhi : β ≤ 2 * a - α / 2 - a / 2 := by
    apply (limsup_le_iff hlower.isCoboundedUnder_le hupper).2
    intro y hy
    let ε := (y - (2 * a - α / 2 - a / 2)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS' : ∀ᶠ x in atTop, S x < 2 * a + ε :=
      hS.eventually (eventually_lt_nhds (by linarith))
    have hHa' : ∀ᶠ x in atTop, a / 2 - ε < Ha x :=
      hHa.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hS', hHa', hΛ ε hε] with x hSx hHx hΛx
    rw [hidentity] at hSx
    dsimp [ε] at *
    linarith [hΛx.1]
  constructor <;> dsimp [α, β] at * <;> linarith

/-- Algebraic end of Apostol's Exercise 28 once the two weighted sums are bounded. -/
theorem conclude (F : ℝ → ℝ) (a : ℝ)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) F)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) F)
    (hlo : 2 * a ≤ liminf F atTop + limsup F atTop / 2 + a / 2)
    (hhi : limsup F atTop + liminf F atTop / 2 + a / 2 ≤ 2 * a) :
    liminf F atTop = a ∧ limsup F atTop = a ∧ Tendsto F atTop (𝓝 a) := by
  have hle : liminf F atTop ≤ limsup F atTop := liminf_le_limsup hupper hlower
  have hinf : liminf F atTop = a := by linarith
  have hsup : limsup F atTop = a := by linarith
  exact ⟨hinf, hsup, tendsto_of_liminf_eq_limsup hinf hsup hupper hlower⟩

end NT0063LiminfFinal


open Finset

namespace NT0063LambdaRewrite

theorem lambda_weighted_average (A : ℝ → ℝ) (x : ℝ) (hx : 1 < x) :
    (1 / (x * Real.log x)) *
      (∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        A (x / d) * ArithmeticFunction.vonMangoldt d) =
      ∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
        (A (x / d) / (x / d)) *
          ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp

end NT0063LambdaRewrite



open Finset Filter Asymptotics
open scoped Topology

namespace NT0063Final

noncomputable def psiAux (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private theorem psiAux_eq_chebyshev (x : ℝ) : psiAux x = Chebyshev.psi x := by
  rw [psiAux, Chebyshev.psi_eq_sum_Icc]
  have hset : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

theorem final_of_normalized_ex27
    (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ)) -
        (acoef * x * Real.log x + bcoef * x)) =o[atTop]
          (fun x : ℝ => x / Real.log x))
    (pnt : psiAux ~[atTop] (fun x : ℝ => x))
    (hEx27 : Tendsto
      (fun x : ℝ =>
        A x / x +
          (1 / (x * Real.log x)) *
            (∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊,
              A (x / d) * ArithmeticFunction.vonMangoldt d) +
          (1 / (x * Real.log x)) *
            (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psiAux (x / n) * a n))
      atTop (𝓝 (2 * acoef))) :
    let α := liminf (fun x : ℝ => A x / x) atTop
    let β := limsup (fun x : ℝ => A x / x) atTop
    α + β / 2 + acoef / 2 ≥ 2 * acoef ∧
      β + α / 2 + acoef / 2 ≤ 2 * acoef ∧
      α = acoef ∧ β = acoef ∧
      Tendsto (fun x : ℝ => A x / x) atTop (𝓝 acoef) := by
  dsimp only
  let F : ℝ → ℝ := fun x => A x / x
  let HΛ : ℝ → ℝ := fun x =>
    ∑ d ∈ Ioc 0 (Nat.sqrt ⌊x⌋₊),
      F (x / d) *
        ((ArithmeticFunction.vonMangoldt d / (d : ℝ)) / Real.log x)
  let Ha : ℝ → ℝ := fun x =>
    (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * psiAux (x / n)) /
      (x * Real.log x)
  let S : ℝ → ℝ := fun x => F x + HΛ x + Ha x
  have hhyp' : (fun x : ℝ => NT0063Shapiro.weightedFloor a x -
      (acoef * x * Real.log x + bcoef * x)) =o[atTop]
        (fun x : ℝ => x / Real.log x) := hhyp
  have hbound := NT0063Shapiro.cumulative_ratio_isBoundedUnder
    a acoef bcoef hnonneg hhyp'
  have hFupper : atTop.IsBoundedUnder (· ≤ ·) F := by
    convert hbound.1 using 1
    funext x
    simp only [F, NT0063Shapiro.countSum, hA]
  have hFlower : atTop.IsBoundedUnder (· ≥ ·) F := by
    convert hbound.2 using 1
    funext x
    simp only [F, NT0063Shapiro.countSum, hA]
  have hpnt' : Chebyshev.psi ~[atTop] (fun x : ℝ => x) := by
    convert pnt using 1
  have hΛ := NT0063LiminfFinal.real_vonMangoldt_short_sum_bounds_of_psi_equiv
    F hFupper hFlower hpnt'
  have hHa' := NT0063Ha.psi_short_weighted_limit_of_hypothesis
    a psiAux acoef bcoef hnonneg hhyp' pnt.isLittleO
  have hHa : Tendsto Ha atTop (𝓝 (acoef / 2)) := by
    convert hHa' using 1
  have hS : Tendsto S atTop (𝓝 (2 * acoef)) := by
    apply hEx27.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hcut := NT0062RealBridge.floor_sqrt_eq_nat_sqrt_floor x (by linarith)
    have hset : Icc 1 (Nat.sqrt ⌊x⌋₊) = Ioc 0 (Nat.sqrt ⌊x⌋₊) := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    change _ = S x
    dsimp [S, F, HΛ, Ha]
    rw [← hcut]
    have hset' : Ioc 0 ⌊Real.sqrt x⌋₊ = Icc 1 ⌊Real.sqrt x⌋₊ := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hset']
    have hlam := NT0063LambdaRewrite.lambda_weighted_average A x hx
    rw [← hset, ← hcut] at hlam
    rw [← hlam]
    have hcomm :
        (∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, psiAux (x / n) * a n) =
          ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, a n * psiAux (x / n) := by
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hcomm]
    ring
  have hineq := NT0063LiminfFinal.real_inequalities_from_weighted_bounds
    F HΛ Ha S acoef hFupper hFlower (fun x => rfl) hS hHa hΛ
  have hfinal := NT0063LiminfFinal.conclude F acoef hFupper hFlower
    hineq.1 hineq.2
  dsimp [F] at hineq hfinal
  exact ⟨hineq.1, hineq.2, hfinal.1, hfinal.2.1, hfinal.2.2⟩

end NT0063Final

namespace Apostol_Ch4_Ex28

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

theorem statement (a : ℕ → ℝ) (acoef bcoef : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (A : ℝ → ℝ) (hA : ∀ x, A x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
    (hhyp : (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x / n⌋₊ : ℝ))
          - (acoef * x * Real.log x + bcoef * x))
      =o[atTop] (fun x : ℝ => x / Real.log x))
    (pnt : (psi) ~[atTop] (fun x : ℝ => x)) :
    let α := Filter.liminf (fun x : ℝ => A x / x) atTop
    let β := Filter.limsup (fun x : ℝ => A x / x) atTop
    (α + β / 2 + acoef / 2 ≥ 2 * acoef)
      ∧ (β + α / 2 + acoef / 2 ≤ 2 * acoef)
      ∧ α = acoef ∧ β = acoef
      ∧ Tendsto (fun x : ℝ => A x / x) atTop (nhds acoef) := by
  have hpsi : psi = NT0063Final.psiAux := by
    funext x
    rfl
  have hpnt' : NT0063Final.psiAux ~[atTop] (fun x : ℝ => x) := by
    simpa only [← hpsi] using pnt
  have hEx27small := Apostol_Ch4_Ex27.statement_b a acoef bcoef hnonneg A hA hhyp
  have hpsi27 : Apostol_Ch4_Ex27.psi = NT0063Final.psiAux := by
    funext x
    rfl
  have hEx27 : Tendsto
      (fun x : ℝ =>
        A x / x +
          (1 / (x * Real.log x)) *
            (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              A (x / d) * ArithmeticFunction.vonMangoldt d) +
          (1 / (x * Real.log x)) *
            (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              NT0063Final.psiAux (x / n) * a n))
      atTop (nhds (2 * acoef)) := by
    have hz := (isLittleO_one_iff ℝ).mp hEx27small
    have hshift := hz.add_const (2 * acoef)
    have hshift' : Tendsto
        (fun x : ℝ =>
          (A x / x +
            (1 / (x * Real.log x)) *
              (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                A (x / d) * ArithmeticFunction.vonMangoldt d) +
            (1 / (x * Real.log x)) *
              (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
                Apostol_Ch4_Ex27.psi (x / n) * a n) - 2 * acoef) +
              2 * acoef)
        atTop (nhds (2 * acoef)) := by
      simpa only [zero_add] using hshift
    apply hshift'.congr'
    filter_upwards with x
    rw [hpsi27]
    ring
  exact NT0063Final.final_of_normalized_ex27
    a acoef bcoef hnonneg A hA hhyp hpnt' hEx27

#print axioms statement

end Apostol_Ch4_Ex28

