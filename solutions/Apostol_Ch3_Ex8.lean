/- @problem
id:          NT-0027
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex8.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/36
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics
open scoped BigOperators
open scoped LSeries.notation

/-! ### Exercise 8 -/
namespace Apostol_Ch3_Ex8

/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient
local notation "μ" => ArithmeticFunction.moebius

open ArithmeticFunction

private lemma totient_moebius_div_sum {n : ℕ} (hn : 0 < n) :
    (φ n : ℝ) = ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  have hsum : ∀ m : ℕ, m > 0 → (∑ d ∈ m.divisors, (φ d : ℝ)) = (m : ℝ) := by
    intro m hm
    exact_mod_cast Nat.sum_totient m
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := ℝ) (f := fun m ↦ (φ m : ℝ)) (g := fun m ↦ (m : ℝ))).mp hsum n hn
  have hanti : (∑ p ∈ n.divisorsAntidiagonal,
      (μ p.1 : ℝ) * (p.2 : ℝ)) =
      ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * (d : ℝ) := by
    simpa using (Nat.sum_divisorsAntidiagonal'
      (fun a b ↦ (μ a : ℝ) * (b : ℝ)) (n := n))
  rw [hanti] at hinv
  have hrev : (∑ d ∈ n.divisors, (μ (n / d) : ℝ) * (d : ℝ)) =
      ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ) := by
    calc
      _ = ∑ d ∈ n.divisors,
          (μ (n / d) : ℝ) * ((n / (n / d) : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        rw [Nat.div_div_self hdvd hn.ne']
      _ = ∑ d ∈ n.divisors,
          ((μ d : ℝ) * ((n / d : ℕ) : ℝ)) := by
        exact Nat.sum_div_divisors n (fun d ↦ (μ d : ℝ) * ((n / d : ℕ) : ℝ))
  rw [hrev] at hinv
  exact hinv.symm

private lemma power_sum_rpow_error (β : ℝ) (hβ : 0 ≤ β) (M : ℕ) (hM : 1 ≤ M) :
    ‖(∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) -
        (M : ℝ) ^ (β + 1) / (β + 1)‖ ≤ (M : ℝ) ^ β := by
  let f : ℝ → ℝ := fun t ↦ t ^ β
  have hfmono : MonotoneOn f (Set.Icc ((1 : ℕ) : ℝ) (M : ℝ)) := by
    intro x hx y hy hxy
    dsimp [f]
    exact Real.rpow_le_rpow (by linarith [hx.1]) hxy hβ
  have hleft : (∑ m ∈ Finset.Ico 1 M, (m : ℝ) ^ β) ≤
      ∫ t in (1 : ℝ)..(M : ℝ), f t := by
    simpa [f] using MonotoneOn.sum_le_integral_Ico (a := 1) (b := M)
      (by exact_mod_cast hM) hfmono
  have hright : (∫ t in (1 : ℝ)..(M : ℝ), f t) ≤
      ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ) ^ β := by
    simpa [f] using MonotoneOn.integral_le_sum_Ico (a := 1) (b := M)
      (by exact_mod_cast hM) hfmono
  have hleftset : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfullLeft : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) =
      (∑ m ∈ Finset.Ico 1 M, (m : ℝ) ^ β) + (M : ℝ) ^ β := by
    rw [hleftset]
    have hs := Finset.sum_Ico_succ_top (a := 1) (b := M) (f := fun m : ℕ => (m : ℝ) ^ β)
      (by exact_mod_cast hM)
    simpa using hs
  have hrightset : Finset.Icc 1 M = insert 1 (Finset.Ico 2 (M + 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hfullRight : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) =
      1 + ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ) ^ β := by
    rw [hrightset, Finset.sum_insert (by simp)]
    have hshift : (∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ) ^ β) =
        ∑ m ∈ Finset.Ico 2 (M + 1), (m : ℝ) ^ β := by
      simpa [Nat.cast_add, add_comm] using (Finset.sum_Ico_add
        (f := fun m : ℕ => (m : ℝ) ^ β) (a := 1) (b := M) (c := 1))
    rw [hshift]
    simp
  have hI : (∫ t in (1 : ℝ)..(M : ℝ), f t) =
      ((M : ℝ) ^ (β + 1) - 1) / (β + 1) := by
    simpa [f] using integral_rpow (a := 1) (b := (M : ℝ)) (r := β)
      (Or.inl (by linarith))
  have hElo : 0 ≤ (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) -
      ∫ t in (1 : ℝ)..(M : ℝ), f t := by
    rw [hfullRight]
    have hone : 0 ≤ (1 : ℝ) := by norm_num
    linarith [hright]
  have hEhi : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) -
      ∫ t in (1 : ℝ)..(M : ℝ), f t ≤ (M : ℝ) ^ β := by
    rw [hfullLeft]
    linarith [hleft]
  have hdecomp : (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) -
      (M : ℝ) ^ (β + 1) / (β + 1) =
      ((∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ β) -
        ∫ t in (1 : ℝ)..(M : ℝ), f t) - 1 / (β + 1) := by
    rw [hI]
    ring
  have hp : 1 ≤ β + 1 := by linarith
  have hpnonneg : 0 ≤ β + 1 := by linarith
  have hinv : 0 ≤ 1 / (β + 1) ∧ 1 / (β + 1) ≤ (M : ℝ) ^ β := by
    constructor
    · positivity
    · have hMβ : 1 ≤ (M : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hM) hβ
      rw [div_le_iff₀ (by linarith : 0 < β + 1)]
      nlinarith
  rw [Real.norm_eq_abs, hdecomp]
  apply abs_le.mpr
  constructor <;> nlinarith [hElo, hEhi, hinv.1, hinv.2]

private lemma totient_weighted_sum_reindex (α : ℝ) (hα : α ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (φ n : ℝ) / (n : ℝ) ^ α) =
      ∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
        ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ (1 - α) := by
  let β : ℝ := 1 - α
  let F : ArithmeticFunction ℝ :=
    ⟨fun d ↦ if d = 0 then 0 else (μ d : ℝ) / (d : ℝ) ^ α, by simp⟩
  let G : ArithmeticFunction ℝ :=
    ⟨fun m ↦ if m = 0 then 0 else (m : ℝ) ^ β, by simp⟩
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hpoint (n : ℕ) (hn : 0 < n) : (F * G) n = (φ n : ℝ) / (n : ℝ) ^ α := by
    have hconv : (F * G) n = (G * F) n := by rw [mul_comm]
    rw [hconv, ArithmeticFunction.mul_apply]
    rw [Nat.sum_divisorsAntidiagonal' (n := n) (fun a b ↦ G a * F b)]
    have hphi := totient_moebius_div_sum hn
    rw [hphi]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hmdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hmdvd) hdpos
    have hdm : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hmdvd
    have hdecomp :
        ((μ d : ℝ) * ((n / d : ℕ) : ℝ)) / (n : ℝ) ^ α =
          ((μ d : ℝ) / (d : ℝ) ^ α) * ((n / d : ℕ) : ℝ) ^ β := by
      rw [← hdm, Real.mul_rpow (by positivity) (by positivity)]
      dsimp [β]
      rw [Real.rpow_sub (by exact_mod_cast hmpos) 1 α]
      field_simp
      rw [Real.rpow_one]
    dsimp [F, G]
    have hquot : n / d ≠ 0 := Nat.ne_of_gt hmpos
    simp [hquot, hdpos.ne']
    rw [mul_comm]
    exact hdecomp.symm
  have hsumConv : (∑ n ∈ Finset.Ioc 0 N, (F * G) n) =
      ∑ n ∈ Finset.Ioc 0 N, (φ n : ℝ) / (n : ℝ) ^ α := by
    apply Finset.sum_congr rfl
    intro n hn
    exact hpoint n (Finset.mem_Ioc.mp hn).1
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (F * G) n := hsumConv.symm
    _ = ∑ n ∈ Finset.Ioc 0 N, F n * ∑ m ∈ Finset.Ioc 0 (N / n), G m :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F G N
    _ = ∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
        ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ (1 - α) := by
      change ∑ d ∈ Finset.Ioc 0 N,
        (if d = 0 then 0 else (μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d),
            (if m = 0 then 0 else (m : ℝ) ^ β) = _
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Finset.mem_Ioc.mp hd).1.ne'
      rw [if_neg hd0]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_Ioc.mp hm).1.ne'
      simp [hm0, β]

private lemma power_sum_rpow_floor_error (β : ℝ) (hβ : 0 ≤ β) (y : ℝ) (hy : 1 ≤ y) :
    ‖(∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, (m : ℝ) ^ β) -
        y ^ (β + 1) / (β + 1)‖ ≤ 2 * y ^ β := by
  let M := ⌊y⌋₊
  have hM : 1 ≤ M := (Nat.one_le_floor_iff y).2 hy
  have hMy : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hgap : y - (M : ℝ) ≤ 1 := by
    have h := Nat.lt_floor_add_one y
    linarith
  have hsumInt := power_sum_rpow_error β hβ M hM
  have hsets : Finset.Ioc 0 M = Finset.Icc 1 M := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsumInt' : ‖(∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
      (M : ℝ) ^ (β + 1) / (β + 1)‖ ≤ (M : ℝ) ^ β := by
    simpa [hsets] using hsumInt
  have htail : (∫ t in (M : ℝ)..y, t ^ β) =
      (y ^ (β + 1) - (M : ℝ) ^ (β + 1)) / (β + 1) := by
    exact integral_rpow (a := (M : ℝ)) (b := y) (r := β) (Or.inl (by linarith))
  have htailNonneg : 0 ≤ ∫ t in (M : ℝ)..y, t ^ β := by
    apply intervalIntegral.integral_nonneg hMy
    intro t ht
    exact Real.rpow_nonneg (by linarith [ht.1]) β
  have htailLe : (∫ t in (M : ℝ)..y, t ^ β) ≤ y ^ β := by
    have hmono : MonotoneOn (fun t : ℝ => t ^ β) (Set.Icc (M : ℝ) y) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow (by linarith [ha.1]) hab hβ
    have hpoint : ∀ t ∈ Set.Icc (M : ℝ) y, t ^ β ≤ y ^ β := by
      intro t ht
      exact Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hβ
    have hc : IntervalIntegrable (fun _ : ℝ => y ^ β) MeasureTheory.volume (M : ℝ) y := intervalIntegrable_const
    have hf : IntervalIntegrable (fun t : ℝ => t ^ β) MeasureTheory.volume (M : ℝ) y :=
      (Real.continuous_rpow_const hβ).intervalIntegrable _ _
    have hcmp := intervalIntegral.integral_mono_on hMy hf hc hpoint
    rw [intervalIntegral.integral_const] at hcmp
    have hyβ : 0 ≤ y ^ β := Real.rpow_nonneg (by linarith) β
    have hcmp' : (∫ t in (M : ℝ)..y, t ^ β) ≤ (y - M) * y ^ β := by
      simpa [smul_eq_mul] using hcmp
    have hgap' := mul_le_mul_of_nonneg_right hgap hyβ
    nlinarith
  have hpowle : (M : ℝ) ^ β ≤ y ^ β := Real.rpow_le_rpow (by positivity) hMy hβ
  have hdecomp : (∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
      y ^ (β + 1) / (β + 1) =
      ((∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
        (M : ℝ) ^ (β + 1) / (β + 1)) - ∫ t in (M : ℝ)..y, t ^ β := by
    rw [htail]
    ring
  rw [Real.norm_eq_abs, hdecomp]
  calc
    |((∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
        (M : ℝ) ^ (β + 1) / (β + 1)) - ∫ t in (M : ℝ)..y, t ^ β| ≤
        |(∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
          (M : ℝ) ^ (β + 1) / (β + 1)| + |∫ t in (M : ℝ)..y, t ^ β| := by
            calc
              _ = |((∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ β) -
                  (M : ℝ) ^ (β + 1) / (β + 1)) +
                    -(∫ t in (M : ℝ)..y, t ^ β)| := by congr 1 <;> ring
              _ ≤ _ := abs_add_le _ _
              _ = _ := by rw [abs_neg]
    _ ≤ (M : ℝ) ^ β + y ^ β := by
      rw [abs_of_nonneg htailNonneg]
      exact add_le_add hsumInt' htailLe
    _ ≤ 2 * y ^ β := by nlinarith

private lemma rpow_floor_main_error (β : ℝ) (hβ : 0 ≤ β) (x : ℝ) (hx : 2 ≤ x) :
    ‖(⌊x⌋₊ : ℝ) ^ (β + 1) / (β + 1) -
        x ^ (β + 1) / (β + 1)‖ ≤ x ^ β := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).2 (by linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hgap : x - N ≤ 1 := by
    have h := Nat.lt_floor_add_one x
    dsimp [N] at hNx ⊢
    linarith
  have htail : (∫ t in (N : ℝ)..x, t ^ β) =
      (x ^ (β + 1) - (N : ℝ) ^ (β + 1)) / (β + 1) := by
    exact integral_rpow (a := (N : ℝ)) (b := x) (r := β) (Or.inl (by linarith))
  have htailNonneg : 0 ≤ ∫ t in (N : ℝ)..x, t ^ β := by
    apply intervalIntegral.integral_nonneg hNx
    intro t ht
    exact Real.rpow_nonneg (by linarith [ht.1]) β
  have htailLe : (∫ t in (N : ℝ)..x, t ^ β) ≤ x ^ β := by
    have hc : IntervalIntegrable (fun _ : ℝ => x ^ β) MeasureTheory.volume (N : ℝ) x :=
      intervalIntegrable_const
    have hf : IntervalIntegrable (fun t : ℝ => t ^ β) MeasureTheory.volume (N : ℝ) x :=
      (Real.continuous_rpow_const hβ).intervalIntegrable _ _
    have hpoint : ∀ t ∈ Set.Icc (N : ℝ) x, t ^ β ≤ x ^ β := by
      intro t ht
      exact Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hβ
    have hcmp := intervalIntegral.integral_mono_on hNx hf hc hpoint
    rw [intervalIntegral.integral_const] at hcmp
    have hcmp' : (∫ t in (N : ℝ)..x, t ^ β) ≤ (x - N) * x ^ β := by
      simpa [smul_eq_mul] using hcmp
    have hxβ : 0 ≤ x ^ β := Real.rpow_nonneg (by linarith) β
    have hgap' := mul_le_mul_of_nonneg_right hgap hxβ
    nlinarith
  have hdecomp : x ^ (β + 1) / (β + 1) - (N : ℝ) ^ (β + 1) / (β + 1) =
      ∫ t in (N : ℝ)..x, t ^ β := by rw [htail]; ring
  have hneg : (N : ℝ) ^ (β + 1) / (β + 1) -
      x ^ (β + 1) / (β + 1) = -(∫ t in (N : ℝ)..x, t ^ β) := by linarith [hdecomp]
  rw [Real.norm_eq_abs, hneg, abs_of_nonpos (by linarith [htailNonneg])]
  simpa using htailLe

private lemma rpow_weight_identity (α β : ℝ) (hαβ : α + β = 1)
    (d N : ℝ) (hd : 0 < d) (hm : 0 < N / d)
    (hdiv : d * (N / d) = N) :
    (1 / d ^ α) * (N / d) ^ β = N ^ β / d := by
  have hdpos : (0 : ℝ) < d := hd
  have hmpos : (0 : ℝ) < N / d := hm
  have hcast : d * (N / d) = N := hdiv
  have hmul : (d * (N / d)) ^ β = d ^ β * (N / d) ^ β := by
    exact Real.mul_rpow (x := d) (y := (N / d)) (z := β) hdpos.le hmpos.le
  have hpow : N ^ β = d ^ β * (N / d) ^ β := by
    exact (congrArg (fun t : ℝ => t ^ β) hcast).symm.trans hmul
  have hden : d ^ α * d ^ β = d := by
    rw [← Real.rpow_add hdpos, hαβ, Real.rpow_one]
  rw [hpow]
  field_simp [ne_of_gt hdpos]
  nlinarith [hden]

private lemma rpow_main_identity (α β : ℝ) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (d N : ℝ) (hd : 0 < d) (hm : 0 < N / d)
    (hdiv : d * (N / d) = N) :
    ((1 / d ^ α) * (N / d) ^ (β + 1)) / (β + 1) =
      (N ^ (β + 1) / (β + 1)) * (1 / d ^ 2) := by
  have hdpos : (0 : ℝ) < d := hd
  have hmpos : (0 : ℝ) < N / d := hm
  have hcast : d * (N / d) = N := hdiv
  have hmul : (d * (N / d)) ^ (β + 1) =
      d ^ (β + 1) * (N / d) ^ (β + 1) := by
    exact Real.mul_rpow (x := d) (y := (N / d))
      (z := β + 1) hdpos.le hmpos.le
  have hpow : N ^ (β + 1) = d ^ (β + 1) * (N / d) ^ (β + 1) := by
    exact (congrArg (fun t : ℝ => t ^ (β + 1)) hcast).symm.trans hmul
  have hweight := rpow_weight_identity α β hαβ d N hd hm hdiv
  have hmone : (N / d) ^ (β + 1) = (N / d) ^ β * (N / d) := by
    rw [Real.rpow_add hmpos, Real.rpow_one]
  have hNone : N ^ (β + 1) = N ^ β * N := by
    have hNp : (0 : ℝ) < N := by
      have := mul_pos hdpos hmpos
      nlinarith [hcast]
    rw [Real.rpow_add hNp, Real.rpow_one]
  rw [hmone, hNone]
  calc
    _ = (N ^ β / d * (N / d)) / (β + 1) := by
      rw [← mul_assoc, hweight]
    _ = ((N : ℝ) ^ β * N / (β + 1)) * (1 / (d : ℝ) ^ 2) := by
      have hmulcast := congrArg (fun t : ℝ => (N : ℝ) ^ β * t) hcast
      have hp : 0 < β + 1 := by linarith
      field_simp [ne_of_gt hdpos, ne_of_gt hp]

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

private lemma reciprocal_sum_le_log (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ Finset.Ioc 0 N, (1 : ℝ) / d) ≤ 1 + Real.log N := by
  have hsets : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsum : (∑ d ∈ Finset.Ioc 0 N, (1 : ℝ) / d) = harmonic N := by
    rw [hsets, harmonic_eq_sum_Icc]
    norm_cast
    simp [one_div]
  rw [hsum]
  exact harmonic_le_one_add_log N

private lemma floor_nat_div_real (N d : ℕ) (hd : 0 < d) :
    ⌊(N : ℝ) / d⌋₊ = N / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ hdR).2
    have h' : (N / d) * d ≤ N := by
      simpa [Nat.mul_comm] using (Nat.mul_div_le N d)
    exact_mod_cast h'
  have hhi : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).2
    have h := Nat.lt_mul_div_succ N hd
    have hR : (N : ℝ) < d * ((N / d : ℕ) + 1) := by exact_mod_cast h
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hR
  apply Nat.le_antisymm
  · have hf : ⌊(N : ℝ) / d⌋₊ < N / d + 1 :=
      (Nat.floor_lt (by positivity : 0 ≤ (N : ℝ) / d)).2 (by
        simpa [Nat.cast_add, Nat.cast_one] using hhi)
    exact Nat.le_of_lt_succ hf
  · exact Nat.le_floor hlo

private lemma totient_weighted_integer_bound (α : ℝ) (hα : α ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    ‖(∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
      ((N : ℝ) ^ (2 - α) / (2 - α)) * (1 / (riemannZeta (2 : ℂ)).re)‖ ≤
        5 * (N : ℝ) ^ (1 - α) * (1 + Real.log N) := by
  let β : ℝ := 1 - α
  let p : ℝ := 2 - α
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hp : p = β + 1 := by dsimp [p, β]; ring
  have hαβ : α + β = 1 := by dsimp [β]; ring
  have hsets : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsum := totient_weighted_sum_reindex α hα N
  rw [← hsets] at hsum
  let model (d : ℕ) := ((N : ℝ) ^ p / p) * ((μ d : ℝ) / (d : ℝ) ^ 2)
  have hmodel : (∑ d ∈ Finset.Ioc 0 N,
      ((μ d : ℝ) / (d : ℝ) ^ α) *
        (((N : ℝ) / d) ^ p / p)) =
      (N : ℝ) ^ p / p * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hle : d ≤ N := (Finset.mem_Ioc.mp hd).2
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hquot : (0 : ℝ) < (N : ℝ) / d := div_pos hNR hdR
    have hdiv : (d : ℝ) * ((N : ℝ) / d) = N := by
      field_simp [ne_of_gt hdR]
    have hid := rpow_main_identity α β hαβ hβ d N hdR hquot hdiv
    have hterm : ((μ d : ℝ) / (d : ℝ) ^ α) *
        (((N : ℝ) / d) ^ p / p) =
        ((N : ℝ) ^ p / p) * ((μ d : ℝ) / (d : ℝ) ^ 2) := by
      rw [hp]
      calc
        _ = (μ d : ℝ) * (((1 / (d : ℝ) ^ α) * ((N : ℝ) / d) ^ (β + 1)) /
              (β + 1)) := by ring
        _ = _ := by rw [hid]; ring
    simpa [hterm]
  have hsumEq : (∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) =
      ∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
        ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β := by
    simpa [β] using hsum
  have hlognonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hNβ : 0 ≤ (N : ℝ) ^ β := Real.rpow_nonneg (le_of_lt hNreal) β
  have hinnerErr (d : ℕ) (hd : d ∈ Finset.Ioc 0 N) :
      ‖(∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
          ((N : ℝ) / d) ^ p / p‖ ≤ 2 * ((N : ℝ) / d) ^ β := by
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hle : d ≤ N := (Finset.mem_Ioc.mp hd).2
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hratio : 1 ≤ (N : ℝ) / d := (le_div_iff₀ hdR).2 (by
      have hleR : (d : ℝ) ≤ N := by exact_mod_cast hle
      have hone : (1 : ℝ) * d = d := by ring
      rw [hone]
      simpa using hleR)
    have hfloor := floor_nat_div_real N d hdpos
    simpa [hfloor, hp, p, β] using
      (power_sum_rpow_floor_error β hβ ((N : ℝ) / d) hratio)
  have htermErr (d : ℕ) (hd : d ∈ Finset.Ioc 0 N) :
      ‖((μ d : ℝ) / (d : ℝ) ^ α) *
          ((∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
            ((N : ℝ) / d) ^ p / p)‖ ≤ 2 * (N : ℝ) ^ β / d := by
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hdiv : (d : ℝ) * ((N : ℝ) / d) = N := by
      field_simp [ne_of_gt hdR]
    have hweight := rpow_weight_identity α β hαβ d N hdR (div_pos hNreal hdR) hdiv
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hcoeff : ‖(μ d : ℝ) / (d : ℝ) ^ α‖ ≤ 1 / (d : ℝ) ^ α := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdR α)]
      exact div_le_div_of_nonneg_right hμ (Real.rpow_pos_of_pos hdR α).le
    rw [norm_mul]
    calc
      ‖(μ d : ℝ) / (d : ℝ) ^ α‖ *
          ‖(∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
            ((N : ℝ) / d) ^ p / p‖ ≤
          (1 / (d : ℝ) ^ α) * (2 * ((N : ℝ) / d) ^ β) :=
        mul_le_mul hcoeff (hinnerErr d hd) (norm_nonneg _) (by positivity)
      _ = 2 * ((1 / (d : ℝ) ^ α) * ((N : ℝ) / d) ^ β) := by ring
      _ = 2 * (N : ℝ) ^ β / d := by rw [hweight]; ring
  have hErrSum :
      ‖(∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
        ((N : ℝ) ^ p / p) * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2‖ ≤
      2 * (N : ℝ) ^ β * (1 + Real.log N) := by
    rw [← hmodel, ← Finset.sum_sub_distrib]
    calc
      ‖∑ d ∈ Finset.Ioc 0 N, (((μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β -
          ((μ d : ℝ) / (d : ℝ) ^ α) * (((N : ℝ) / d) ^ p / p))‖ =
        ‖∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
          ((∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
            ((N : ℝ) / d) ^ p / p)‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro d hd
          ring
      _ ≤
        ∑ d ∈ Finset.Ioc 0 N, ‖((μ d : ℝ) / (d : ℝ) ^ α) *
          ((∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
            ((N : ℝ) / d) ^ p / p)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Ioc 0 N, (2 * (N : ℝ) ^ β / d) :=
        Finset.sum_le_sum fun d hd => htermErr d hd
      _ = 2 * (N : ℝ) ^ β * ∑ d ∈ Finset.Ioc 0 N, (1 : ℝ) / d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        field_simp
      _ ≤ 2 * (N : ℝ) ^ β * (1 + Real.log N) := by
        exact mul_le_mul_of_nonneg_left (reciprocal_sum_le_log N hN)
          (by positivity)
  have hcut0 := mobius_square_cutoff_error N hN
  have hcut : ‖(∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
      1 / (riemannZeta (2 : ℂ)).re‖ ≤ 1 / N := by
    simpa [hsets] using hcut0
  have hpPos : 0 < p := by rw [hp]; linarith
  have hmainTail : ‖((N : ℝ) ^ p / p) *
      ((∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
        1 / (riemannZeta (2 : ℂ)).re)‖ ≤ (N : ℝ) ^ β := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ p / p)]
    calc
      ((N : ℝ) ^ p / p) *
          ‖(∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
            1 / (riemannZeta (2 : ℂ)).re‖ ≤ ((N : ℝ) ^ p / p) * (1 / N) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
      _ ≤ (N : ℝ) ^ β := by
        rw [hp, Real.rpow_add hNreal, Real.rpow_one]
        have hNβ : 0 ≤ (N : ℝ) ^ β := Real.rpow_nonneg hNreal.le β
        field_simp [ne_of_gt hNreal, ne_of_gt hpPos]
        nlinarith
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
          ((N : ℝ) ^ p / p) * (1 / (riemannZeta (2 : ℂ)).re) =
        ((∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
          ((N : ℝ) ^ p / p) * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) +
        ((N : ℝ) ^ p / p) *
          ((∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
            1 / (riemannZeta (2 : ℂ)).re) := by
    rw [hsumEq]
    ring
  rw [hdecomp]
  calc
    ‖(∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
        ((N : ℝ) ^ p / p) * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2 +
        ((N : ℝ) ^ p / p) *
          ((∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
            1 / (riemannZeta (2 : ℂ)).re)‖ ≤
        ‖(∑ d ∈ Finset.Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ α) *
          ∑ m ∈ Finset.Ioc 0 (N / d), (m : ℝ) ^ β) -
          ((N : ℝ) ^ p / p) * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2‖ +
        ‖((N : ℝ) ^ p / p) *
          ((∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / (d : ℝ) ^ 2) -
            1 / (riemannZeta (2 : ℂ)).re)‖ := norm_add_le _ _
    _ ≤ 2 * (N : ℝ) ^ β * (1 + Real.log N) + (N : ℝ) ^ β :=
      add_le_add hErrSum hmainTail
    _ ≤ 5 * (N : ℝ) ^ β * (1 + Real.log N) := by
      have hfactor : 1 ≤ 1 + Real.log N := by linarith
      nlinarith [hNβ]


/-- (Apostol Ch.3, Ex. 8)
If $\alpha \le 1$ and $x \ge 2$ then
\[ \sum_{n\le x}\frac{\varphi(n)}{n^{\alpha}}
   = \frac{x^{2-\alpha}}{2-\alpha}\cdot\frac{1}{\zeta(2)} + O\!\left(x^{1-\alpha}\log x\right). \] -/
theorem statement (α : ℝ) (hα : α ≤ 1) :
    (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((φ n : ℝ) / (n : ℝ) ^ α))
        - (x ^ (2 - α) / (2 - α)) * (1 / (riemannZeta 2).re))
      =O[atTop] (fun x : ℝ => x ^ (1 - α) * Real.log x) := by
  let C : ℝ := 1 / (riemannZeta (2 : ℂ)).re
  have hCnorm : ‖C‖ = |C| := Real.norm_eq_abs C
  apply IsBigO.of_bound (15 + 2 * |C|)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let N := ⌊x⌋₊
  let β : ℝ := 1 - α
  let p : ℝ := 2 - α
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hp : p = β + 1 := by dsimp [p, β]; ring
  have hNlow : 2 ≤ N := by
    apply Nat.le_floor
    exact_mod_cast hx
  have hNpos : 0 < N := by omega
  have hNreal : (N : ℝ) ≤ x := by
    dsimp [N]
    exact Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one x
  have hNxPos : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hxPos : (0 : ℝ) < x := by linarith
  have hlogLower : (1 / 2 : ℝ) ≤ Real.log x := by
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log
    (by exact_mod_cast (show 1 ≤ N by omega)) hNreal
  have hNβ : (N : ℝ) ^ β ≤ x ^ β := Real.rpow_le_rpow (by linarith) hNreal hβ
  have hInt := totient_weighted_integer_bound α hα N hNpos
  have hInt' : ‖(∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
      ((N : ℝ) ^ p / p) * C‖ ≤
      5 * (N : ℝ) ^ β * (1 + Real.log N) := by
    simpa [p, β, C] using hInt
  have hfloor := rpow_floor_main_error β hβ x hx
  have hfloor' : ‖(N : ℝ) ^ p / p - x ^ p / p‖ ≤ x ^ β := by
    simpa [N, ← hp] using hfloor
  have hlogNonneg : 0 ≤ Real.log x := by linarith
  have hpowNonneg : 0 ≤ x ^ β := Real.rpow_nonneg (le_of_lt hxPos) β
  have htargetNonneg : 0 ≤ x ^ β * Real.log x := mul_nonneg hpowNonneg hlogNonneg
  have hsumBound :
      ‖(∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
          (x ^ p / p) * C‖ ≤ (15 + 2 * |C|) * (x ^ β * Real.log x) := by
    have hdecomp :
        (∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
            (x ^ p / p) * C =
          ((∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
            ((N : ℝ) ^ p / p) * C) +
          (((N : ℝ) ^ p / p - x ^ p / p) * C) := by ring
    rw [hdecomp]
    have hlogsum : 1 + Real.log N ≤ 1 + Real.log x := by linarith
    have hinterm : 5 * (N : ℝ) ^ β * (1 + Real.log N) ≤
        5 * x ^ β * (1 + Real.log x) := by
      have hfirst := mul_le_mul hNβ hlogsum (by positivity) (by positivity)
      nlinarith [hNβ, hlogsum]
    have hlogfactor : 1 + Real.log x ≤ 3 * Real.log x := by linarith
    have hsmooth : ‖((N : ℝ) ^ p / p - x ^ p / p) * C‖ ≤
        2 * |C| * (x ^ β * Real.log x) := by
      rw [norm_mul, hCnorm]
      calc
        ‖(N : ℝ) ^ p / p - x ^ p / p‖ * |C| ≤ x ^ β * |C| :=
          mul_le_mul_of_nonneg_right hfloor' (abs_nonneg C)
        _ ≤ 2 * |C| * (x ^ β * Real.log x) := by
          have hlogmul := mul_le_mul_of_nonneg_left hlogLower hpowNonneg
          have habs : 0 ≤ |C| := abs_nonneg C
          nlinarith [hlogmul, hpowNonneg, habs]
    calc
      ‖((∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
            ((N : ℝ) ^ p / p) * C) +
          (((N : ℝ) ^ p / p - x ^ p / p) * C)‖ ≤
        ‖(∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) ^ α)) -
            ((N : ℝ) ^ p / p) * C‖ +
          ‖((N : ℝ) ^ p / p - x ^ p / p) * C‖ := norm_add_le _ _
      _ ≤ 5 * x ^ β * (1 + Real.log x) +
          2 * |C| * (x ^ β * Real.log x) := add_le_add (hInt'.trans hinterm) hsmooth
      _ ≤ (15 + 2 * |C|) * (x ^ β * Real.log x) := by
        have := mul_le_mul_of_nonneg_left hlogfactor (by positivity : 0 ≤ 5 * x ^ β)
        nlinarith [htargetNonneg]
  have hnorm : ‖x ^ β * Real.log x‖ = x ^ β * Real.log x :=
    Real.norm_of_nonneg htargetNonneg
  simpa [N, β, p, C, hnorm] using hsumBound

end Apostol_Ch3_Ex8
