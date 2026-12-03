/- @problem
id:          NT-0020
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex12
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch3_Ex12.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/29
upstream:
reviewed_by:
defects:
-/
import Mathlib


open Filter Asymptotics Topology MeasureTheory
open scoped BigOperators

/-! ### Exercise 12 -/
namespace Apostol_Ch3_Ex12

/-- Euler's totient `φ`. -/
local notation "φ" => Nat.totient

lemma coprime_full_period (k q : ℕ) :
    ((Finset.Ico 1 (1 + q * k)).filter (fun n ↦ k.Coprime n)).card = q * φ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hend : 1 + (q + 1) * k = 1 + q * k + k := by ring
    have hsplit : Finset.Ico 1 (1 + (q + 1) * k) =
        Finset.Ico 1 (1 + q * k) ∪ Finset.Ico (1 + q * k) (1 + q * k + k) := by
      rw [hend]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdis : Disjoint (Finset.Ico 1 (1 + q * k))
        (Finset.Ico (1 + q * k) (1 + q * k + k)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    have hperiod : ((Finset.Ico (1 + q * k) (1 + q * k + k)).filter
        (fun n ↦ k.Coprime n)).card = φ k := by
      rw [Nat.filter_Ico_card_eq_of_periodic (1 + q * k) k _ (Nat.periodic_coprime k)]
      simpa [Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
    rw [hsplit, Finset.filter_union]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis)]
    rw [hperiod, ih]
    ring

noncomputable def centeredCoeff (k n : ℕ) : ℝ :=
  if n = 0 then 0 else if k.Coprime n then 1 - (φ k : ℝ) / k else -((φ k : ℝ) / k)

lemma centered_partial_sum_bound (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 0 N, centeredCoeff k n‖ ≤ k := by
  classical
  let q := N / k
  let r := N % k
  let rem := (Finset.Ico (1 + q * k) (N + 1)).filter (fun n ↦ k.Coprime n)
  have hNk : q * k + r = N := by
    dsimp [q, r]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N k
  have hfull := coprime_full_period k q
  have hsplit : Finset.Ico 1 (N + 1) =
      Finset.Ico 1 (1 + q * k) ∪ Finset.Ico (1 + q * k) (N + 1) := by
    have heq : N + 1 = 1 + q * k + r := by omega
    rw [heq]
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdis : Disjoint (Finset.Ico 1 (1 + q * k))
      (Finset.Ico (1 + q * k) (N + 1)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hremle : rem.card ≤ r := by
    calc
      rem.card ≤ (Finset.Ico (1 + q * k) (N + 1)).card := Finset.card_filter_le _ _
      _ = r := by
        have hrend : N + 1 = 1 + q * k + r := by omega
        rw [hrend]
        simp
  have hcount : ((Finset.Ico 1 (N + 1)).filter (fun n ↦ k.Coprime n)).card =
      q * φ k + rem.card := by
    rw [hsplit, Finset.filter_union]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis)]
    dsimp [rem]
    rw [hfull]
  have hsum : (∑ n ∈ Finset.Icc 0 N, centeredCoeff k n) =
      ((Finset.Ico 1 (N + 1)).filter (fun n ↦ k.Coprime n)).card -
        (φ k : ℝ) / k * N := by
    have hzero : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsets : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hzero, Finset.sum_insert (by simp), hsets]
    have hczero : centeredCoeff k 0 = 0 := by simp [centeredCoeff]
    rw [hczero, zero_add]
    have hcoe : (∑ n ∈ Finset.Ico 1 (N + 1), centeredCoeff k n) =
        ∑ n ∈ Finset.Ico 1 (N + 1),
          (if k.Coprime n then 1 - (φ k : ℝ) / k else -((φ k : ℝ) / k)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn0 : n ≠ 0 := by omega
      simp [centeredCoeff, hn0]
    rw [hcoe]
    have hpoint (n : ℕ) : (if k.Coprime n then 1 - (φ k : ℝ) / k else -((φ k : ℝ) / k)) =
        (if k.Coprime n then (1 : ℝ) else 0) - (φ k : ℝ) / k := by
      by_cases hn : k.Coprime n
      · simp only [if_pos hn]
      · simp only [if_neg hn, zero_sub]
    rw [Finset.sum_congr rfl (fun n _ ↦ hpoint n), Finset.sum_sub_distrib]
    rw [show (∑ n ∈ Finset.Ico 1 (N + 1), if k.Coprime n then (1 : ℝ) else 0) =
        ((Finset.Ico 1 (N + 1)).filter (fun n ↦ k.Coprime n)).card by simp]
    simp
    ring
  rw [hsum, hcount]
  have hphi : φ k ≤ k := Nat.totient_le k
  have hNreal : (N : ℝ) = (q : ℝ) * k + r := by
    norm_cast
    exact hNk.symm
  have hremNonneg : (0 : ℝ) ≤ (rem.card : ℝ) := Nat.cast_nonneg _
  have hremleR : (rem.card : ℝ) ≤ r := by exact_mod_cast hremle
  have hrle : (r : ℝ) ≤ k := by
    have hr := Nat.mod_lt N hk
    exact_mod_cast hr.le
  have hfactor : (q * φ k : ℝ) - (φ k : ℝ) / k * ((q : ℝ) * k + r) =
      -((φ k : ℝ) * r / k) := by
    field_simp
    ring
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.norm_eq_abs]
  push_cast
  have hlo : -(k : ℝ) ≤ (q * φ k : ℝ) + rem.card - (φ k : ℝ) / k * N := by
    rw [hNreal]
    push_cast
    have hfactor' : (q : ℝ) * φ k - (φ k : ℝ) / k * ((q : ℝ) * k + r) =
        -((φ k : ℝ) * r / k) := hfactor
    rw [show (q : ℝ) * φ k + rem.card - (φ k : ℝ) / k *
      ((q : ℝ) * k + r) =
        ((q : ℝ) * φ k - (φ k : ℝ) / k * ((q : ℝ) * k + r)) + rem.card by ring,
      hfactor']
    have hratio : (φ k : ℝ) * r / k ≤ r := by
      rw [div_le_iff₀ hkR]
      have hphiR : (φ k : ℝ) ≤ k := by exact_mod_cast hphi
      have hm := mul_le_mul_of_nonneg_right hphiR (show (0 : ℝ) ≤ r by positivity)
      nlinarith [hm]
    nlinarith [hrle, hremNonneg, hremleR, hratio]
  have hup : (q * φ k : ℝ) + rem.card - (φ k : ℝ) / k * N ≤ k := by
    rw [hNreal]
    push_cast
    rw [show (q : ℝ) * φ k + rem.card - (φ k : ℝ) / k *
      ((q : ℝ) * k + r) =
        ((q : ℝ) * φ k - (φ k : ℝ) / k * ((q : ℝ) * k + r)) + rem.card by ring,
      hfactor]
    have hratio : 0 ≤ (φ k : ℝ) * r / k := by positivity
    have hratio2 : (φ k : ℝ) * r / k ≤ r := by
      rw [div_le_iff₀ hkR]
      have hphiR : (φ k : ℝ) ≤ k := by exact_mod_cast hphi
      have hm := mul_le_mul_of_nonneg_right hphiR (show (0 : ℝ) ≤ r by positivity)
      nlinarith [hm]
    nlinarith [hrle, hremleR, hratio, hratio2]
  exact abs_le.mpr ⟨hlo, hup⟩

lemma centered_weighted_tendsto (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n k),
          1 / (n : ℝ) ^ s) -
        ((φ k : ℝ) / k) * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s)
      atTop (𝓝 C) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-s)
  let c : ℕ → ℝ := centeredCoeff k
  have hc : c 0 = 0 := by simp [c, centeredCoeff]
  have hfdiff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by simpa using ht
    have htpos : (0 : ℝ) < t := by linarith
    have htne : t ≠ 0 := ne_of_gt htpos
    dsimp [f]
    fun_prop (disch := assumption)
  have hderiv (t : ℝ) : deriv f t = (-s) * t ^ (-s - 1) := by
    simp [f, Real.deriv_rpow_const]
  have hfint : LocallyIntegrableOn (deriv f) (Set.Ici (1 : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -s * t ^ (-s - 1)) (Set.Ici (1 : ℝ)) := by
      intro t ht
      have htpos : (0 : ℝ) < t := by have := ht; simp only [Set.mem_Ici] at this; linarith
      exact (continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inl (ne_of_gt htpos)))).continuousWithinAt
    rw [show (deriv f) = (fun t : ℝ ↦ -s * t ^ (-s - 1)) from funext hderiv]
    exact hcont.locallyIntegrableOn measurableSet_Ici
  have hprodO : (fun n : ℕ ↦ f n * ∑ j ∈ Finset.Icc 0 n, c j) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
    refine IsBigO.of_bound (k : ℝ) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpart := centered_partial_sum_bound k hk n
    dsimp [f, c] at *
    have hpartAbs : |∑ j ∈ Finset.Icc 0 n, centeredCoeff k j| ≤ k := by
      simpa [Real.norm_eq_abs] using hpart
    change |(n : ℝ) ^ (-s) * ∑ j ∈ Finset.Icc 0 n, centeredCoeff k j| ≤
      k * |(n : ℝ) ^ (-s)|
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    calc
      (↑n ^ (-s)) * |∑ j ∈ Finset.Icc 0 n, centeredCoeff k j| ≤
          (↑n ^ (-s)) * k := mul_le_mul_of_nonneg_left hpartAbs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = k * (↑n ^ (-s)) := by ring
  have hlim : Tendsto (fun n : ℕ ↦ f n * ∑ j ∈ Finset.Icc 0 n, c j)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    simpa using hprodO.trans_tendsto hpow
  have hderivO : (fun t : ℝ ↦ deriv f t * ∑ j ∈ Finset.Icc 0 ⌊t⌋₊, c j) =O[atTop]
      (fun t : ℝ ↦ t ^ (-s - 1)) := by
    refine IsBigO.of_bound (s * k) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : (0 : ℝ) < t := by linarith
    have hpart := centered_partial_sum_bound k hk ⌊t⌋₊
    have hderivnorm : ‖(-s) * t ^ (-s - 1)‖ = s * t ^ (-s - 1) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_neg (by linarith : -s < 0),
        Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
      ring
    rw [hderiv t, norm_mul, hderivnorm,
      Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
    calc
      (s * t ^ (-s - 1)) * ‖∑ j ∈ Finset.Icc 0 ⌊t⌋₊, centeredCoeff k j‖ ≤
          (s * t ^ (-s - 1)) * k := mul_le_mul_of_nonneg_left hpart (by positivity)
      _ = (s * k) * t ^ (-s - 1) := by ring
  have hgint : IntegrableAtFilter (fun t : ℝ ↦ t ^ (-s - 1)) atTop := by
    apply integrableAtFilter_rpow_atTop_iff.mpr
    linarith
  have hsum := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (c := c) hc hfdiff hfint
      (l := 0) hlim hderivO hgint
  refine ⟨-∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ j ∈ Finset.Icc 0 ⌊t⌋₊, c j, ?_⟩
  have hseq : (fun N : ℕ =>
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n k),
          1 / (n : ℝ) ^ s) -
        ((φ k : ℝ) / k) * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) =
      (fun N : ℕ => ∑ j ∈ Finset.Icc 0 N, f j * c j) := by
    funext N
    have hzero : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        (if Nat.Coprime n k then 1 / (n : ℝ) ^ s else 0) -
            ((φ k : ℝ) / k) * (1 / (n : ℝ) ^ s) = f n * c n := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : n ≠ 0 := by omega
      have hpow : (n : ℝ) ^ (-s) = 1 / (n : ℝ) ^ s := by
        rw [Real.rpow_neg hnpos.le s, one_div]
      by_cases hcop : Nat.Coprime n k
      · have hcop' : k.Coprime n := Nat.coprime_comm.mp hcop
        dsimp [f, c]
        simp only [centeredCoeff, if_pos hcop, if_neg hn0, if_pos hcop']
        rw [hpow]
        ring
      · have hcop' : ¬k.Coprime n := fun h ↦ hcop (Nat.coprime_comm.mpr h)
        dsimp [f, c]
        simp only [centeredCoeff, if_neg hcop, if_neg hn0, if_neg hcop']
        rw [hpow]
        ring
    calc
      _ = (∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n k then 1 / (n : ℝ) ^ s else 0) -
            ∑ n ∈ Finset.Icc 1 N, ((φ k : ℝ) / k) * (1 / (n : ℝ) ^ s) := by
        rw [Finset.sum_filter, Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N,
          ((if Nat.Coprime n k then 1 / (n : ℝ) ^ s else 0) -
            ((φ k : ℝ) / k) * (1 / (n : ℝ) ^ s)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ Finset.Icc 1 N, f n * c n := by
        apply Finset.sum_congr rfl
        intro n hn
        exact hterm n hn
      _ = ∑ n ∈ Finset.Icc 0 N, f n * c n := by
        rw [hzero, Finset.sum_insert (by simp), hc, mul_zero, zero_add]
  rw [hseq]
  simpa using hsum

lemma power_sum_sub_integral_tendsto (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) -
        ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-s)) atTop (𝓝 C) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-s)
  let E : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) - ∫ t in (1 : ℝ)..(N : ℝ), f t
  let A : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.Icc 1 (N + 1), f n) - ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), f t
  have hfcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have htpos : (0 : ℝ) < t := by have := ht; simp only [Set.mem_Ici] at this; linarith
    dsimp [f]
    exact continuousAt_id.rpow_const (Or.inl (ne_of_gt htpos))
  have hfanti : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [f]
    apply Real.rpow_le_rpow_of_exponent_nonpos
    · have := hx; simp only [Set.mem_Ici] at this; linarith
    · exact hxy
    · linarith
  have hfint (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume (a : ℝ) (b : ℝ) := by
    apply (hfcont.mono ?_).intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by exact_mod_cast hab)] at hx
    exact le_trans (by exact_mod_cast ha) hx.1
  have hAanti : Antitone A := by
    apply antitone_nat_of_succ_le
    intro N
    have hsum : (∑ n ∈ Finset.Icc 1 (N + 2), f n) =
        (∑ n ∈ Finset.Icc 1 (N + 1), f n) + f ((N + 2 : ℕ) : ℝ) := by
      convert Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (f := fun n : ℕ => f n)
        (by omega) using 1 <;> congr 1 <;> omega
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfint 1 (N + 1) (by omega) (by omega))
      (hfint (N + 1) (N + 2) (by omega) (by omega))
    have hsplit' :
        (∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), f t) +
          ∫ t in ((N + 1 : ℕ) : ℝ)..((N + 2 : ℕ) : ℝ), f t =
            ∫ t in (1 : ℝ)..((N + 2 : ℕ) : ℝ), f t := by
      simpa using hsplit
    have hlast : f (N + 2) ≤
        ∫ t in ((N + 1 : ℕ) : ℝ)..((N + 2 : ℕ) : ℝ), f t := by
      have hanti' : AntitoneOn f
          (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) :=
        hfanti.mono (by
          intro x hx
          exact le_trans (by exact_mod_cast (show 1 ≤ N + 1 by omega)) hx.1)
      have hpoint (t : ℝ) (ht : t ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) :
          f ((N + 2 : ℕ) : ℝ) ≤ f t := by
        exact hanti' ht (by constructor <;> simp) ht.2
      have hcmp := intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hfint (N + 1) (N + 2) (by omega) (by omega)) hpoint
      norm_num [intervalIntegral.integral_const] at hcmp
      convert hcmp using 1 <;> push_cast <;> ring
    dsimp [A]
    rw [show N + 1 + 1 = N + 2 by omega]
    rw [hsum, ← hsplit']
    push_cast at hsum hlast hsplit' ⊢
    ring_nf at hsum hlast hsplit' ⊢
    linarith
  have hAnonneg : ∀ N, 0 ≤ A N := by
    intro N
    have hIle : (∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), f t) ≤
        ∑ n ∈ Finset.Ico 1 (N + 1), f n := by
      have hanti' : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) := hfanti.mono (by
        intro x hx
        simpa using hx.1)
      simpa using AntitoneOn.integral_le_sum_Ico (a := 1) (b := N + 1) (by omega) hanti'
    have hsets : Finset.Icc 1 (N + 1) = Finset.Ico 1 (N + 2) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsum : (∑ n ∈ Finset.Icc 1 (N + 1), f n) =
        (∑ n ∈ Finset.Ico 1 (N + 1), f n) + f ((N + 1 : ℕ) : ℝ) := by
      rw [hsets]
      convert Finset.sum_Ico_succ_top (a := 1) (b := N + 1) (f := fun n : ℕ => f n)
        (by omega) using 1 <;> congr 1 <;> omega
    have hpos : 0 ≤ f (N + 1) := by
      dsimp [f]
      positivity
    dsimp [A]
    rw [hsum]
    push_cast at hIle hpos ⊢
    linarith
  let G : ℕ → ℝ := fun N ↦ -A N
  have hGmono : Monotone G := by
    apply monotone_nat_of_le_succ
    intro N
    dsimp [G]
    exact neg_le_neg (hAanti (Nat.le_succ N))
  have hGbdd : BddAbove (Set.range G) := by
    refine ⟨0, ?_⟩
    rintro y ⟨N, rfl⟩
    exact neg_nonpos.mpr (hAnonneg N)
  have hG := tendsto_atTop_ciSup hGmono hGbdd
  have hAtendsto : Tendsto A atTop (𝓝 (-(⨆ N, G N))) := by
    simpa [G] using hG.neg
  have hEeq : (fun N : ℕ => E (N + 1)) = A := by
    funext N
    dsimp [E, A, f]
    have hsets : Finset.Icc 1 (N + 1) = Finset.Ico 1 (N + 2) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hsets]
    apply congrArg (fun z : ℝ => z - ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), t ^ (-s))
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    have hnreal : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0.le
    rw [Real.rpow_neg hnreal s, one_div]
  have hEtendsto : Tendsto E atTop (𝓝 (-(⨆ N, G N))) :=
    (tendsto_add_atTop_iff_nat 1).mp (hEeq ▸ hAtendsto)
  refine ⟨-(⨆ N, G N), ?_⟩
  simpa [E] using hEtendsto

lemma floor_tail_integral_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℝ =>
      ∫ t in (⌊x⌋₊ : ℝ)..x, t ^ (-s)) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-s)
  have hfcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have htpos : (0 : ℝ) < t := by have := ht; simp only [Set.mem_Ici] at this; linarith
    dsimp [f]
    exact continuousAt_id.rpow_const (Or.inl (ne_of_gt htpos))
  have hfanti : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [f]
    apply Real.rpow_le_rpow_of_nonpos
    · have := hx; simp only [Set.mem_Ici] at this; linarith
    · exact hxy
    · linarith
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hs).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  have hlow : ∀ᶠ x : ℝ in atTop, 0 ≤ ∫ t in (⌊x⌋₊ : ℝ)..x, f t := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hN : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      have hxf := Nat.lt_floor_add_one x
      linarith
    have hN0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by positivity
    apply intervalIntegral.integral_nonneg (Nat.floor_le (by linarith : (0 : ℝ) ≤ x))
    intro t ht
    dsimp [f]
    exact Real.rpow_nonneg (le_trans hN0 ht.1) _
  have hupp : ∀ᶠ x : ℝ in atTop,
      (∫ t in (⌊x⌋₊ : ℝ)..x, f t) ≤ (⌊x⌋₊ : ℝ) ^ (-s) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    let N : ℝ := (⌊x⌋₊ : ℝ)
    have hNx : N ≤ x := by dsimp [N]; exact Nat.floor_le (by linarith)
    have hN1 : 1 ≤ N := by
      dsimp [N]
      have hxf := Nat.lt_floor_add_one x
      linarith
    have hlen : x - N ≤ 1 := by
      dsimp [N]
      have hxf := Nat.lt_floor_add_one x
      linarith
    have hcont : ContinuousOn f (Set.Icc N x) := hfcont.mono (by
      intro t ht
      exact le_trans hN1 ht.1)
    have hcont' : ContinuousOn f (Set.uIcc N x) := by
      simpa [Set.uIcc_of_le hNx] using hcont
    have hint : IntervalIntegrable f volume N x := hcont'.intervalIntegrable
    have hanti' : AntitoneOn f (Set.Icc N x) := hfanti.mono (by
      intro t ht
      exact le_trans hN1 ht.1)
    have hpoint (t : ℝ) (ht : t ∈ Set.Icc N x) : f t ≤ f N := by
      exact hanti' (by constructor <;> linarith) ht ht.1
    have hcmp := intervalIntegral.integral_mono_on hNx hint intervalIntegrable_const hpoint
    have hcmp' : (∫ t in N..x, f t) ≤ (x - N) * f N := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hcmp
    have hNnonneg : 0 ≤ f N := by dsimp [f]; positivity
    have hlenNonneg : 0 ≤ x - N := sub_nonneg.mpr hNx
    have hmul : (x - N) * f N ≤ f N := by nlinarith
    dsimp [N, f]
    exact le_trans hcmp' hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hfloor hlow hupp

lemma coprime_sum_integral_tendsto (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, Tendsto (fun x : ℝ =>
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n k),
          1 / (n : ℝ) ^ s) -
        ((φ k : ℝ) / k) * ∫ t in (1 : ℝ)..x, t ^ (-s)) atTop (𝓝 C) := by
  let alpha : ℝ := (φ k : ℝ) / k
  let S : ℕ → ℝ := fun N ↦
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n k), 1 / (n : ℝ) ^ s
  let P : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s
  let W : ℕ → ℝ := fun N ↦ S N - alpha * P N
  let B : ℕ → ℝ := fun N ↦ P N - ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-s)
  obtain ⟨cw, hw⟩ := centered_weighted_tendsto s hs k hk
  obtain ⟨cb, hb⟩ := power_sum_sub_integral_tendsto s hs
  have hw' : Tendsto W atTop (𝓝 cw) := by simpa [W, S, P, alpha] using hw
  have hb' : Tendsto B atTop (𝓝 cb) := by simpa [B, P] using hb
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hwx := hw'.comp hfloor
  have hbx := hb'.comp hfloor
  have htail := floor_tail_integral_tendsto s hs
  have hcomb : Tendsto (fun x : ℝ ↦ W ⌊x⌋₊ + alpha * B ⌊x⌋₊ -
      alpha * ∫ t in (⌊x⌋₊ : ℝ)..x, t ^ (-s)) atTop (𝓝 (cw + alpha * cb)) := by
    have hmul : Tendsto (fun x : ℝ ↦ alpha * B ⌊x⌋₊) atTop (𝓝 (alpha * cb)) :=
      tendsto_const_nhds.mul hbx
    have hadd : Tendsto (fun x : ℝ ↦ W ⌊x⌋₊ + alpha * B ⌊x⌋₊) atTop
        (𝓝 (cw + alpha * cb)) := hwx.add hmul
    simpa [mul_zero, sub_zero] using hadd.sub (tendsto_const_nhds.mul htail)
  have heq : (fun x : ℝ ↦ W ⌊x⌋₊ + alpha * B ⌊x⌋₊ -
      alpha * ∫ t in (⌊x⌋₊ : ℝ)..x, t ^ (-s)) =ᶠ[atTop]
      (fun x : ℝ ↦ S ⌊x⌋₊ - alpha * ∫ t in (1 : ℝ)..x, t ^ (-s)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    let N : ℝ := (⌊x⌋₊ : ℝ)
    have hN1 : 1 ≤ N := by
      dsimp [N]
      have hxf := Nat.lt_floor_add_one x
      linarith
    have hNx : N ≤ x := by
      dsimp [N]
      exact Nat.floor_le (by linarith)
    have hfcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ici (1 : ℝ)) := by
      apply continuousOn_of_forall_continuousAt
      intro t ht
      have htpos : (0 : ℝ) < t := by have := ht; simp only [Set.mem_Ici] at this; linarith
      exact continuousAt_id.rpow_const (Or.inl (ne_of_gt htpos))
    have hcont₁ : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.uIcc 1 N) := by
      have hcc : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc 1 N) :=
        hfcont.mono (by intro t ht; exact ht.1)
      simpa [Set.uIcc_of_le hN1] using hcc
    have hcont₂ : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.uIcc N x) := by
      have hcc : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc N x) :=
        hfcont.mono (by intro t ht; exact le_trans hN1 ht.1)
      simpa [Set.uIcc_of_le hNx] using hcc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hcont₁.intervalIntegrable (μ := volume))
      (hcont₂.intervalIntegrable (μ := volume))
    dsimp [W, B]
    change
      (S ⌊x⌋₊ - alpha * P ⌊x⌋₊) +
        alpha * (P ⌊x⌋₊ - ∫ t in (1 : ℝ)..N, t ^ (-s)) -
          alpha * ∫ t in N..x, t ^ (-s) =
        S ⌊x⌋₊ - alpha * ∫ t in (1 : ℝ)..x, t ^ (-s)
    rw [← hsplit]
    ring
  refine ⟨cw + alpha * cb, ?_⟩
  exact hcomb.congr' heq

lemma integral_rpow_from_one (s x : ℝ) (hs : 0 < s) (hx : 1 ≤ x) (hne : s ≠ 1) :
    ∫ t in (1 : ℝ)..x, t ^ (-s) = (x ^ (1 - s) - 1) / (1 - s) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hx]
    simp
  have hi := integral_rpow (a := 1) (b := x) (r := -s)
    (Or.inr ⟨by intro h; apply hne; linarith, by simpa using hzero⟩)
  rw [show -s + 1 = 1 - s by ring] at hi
  simpa using hi

lemma integral_rpow_neg_one_from_one (x : ℝ) (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, t ^ (-1 : ℝ) = Real.log x := by
  have heq : ∀ t ∈ Set.uIcc (1 : ℝ) x, t ^ (-1 : ℝ) = 1 / t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
    rw [Real.rpow_neg htpos.le 1, Real.rpow_one, one_div]
  rw [intervalIntegral.integral_congr heq]
  rw [integral_one_div_of_pos (by norm_num) (by linarith)]
  simp

/-- (Apostol Ch.3, Ex. 12)
For real $s>0$ and integer $k\ge 1$, find an asymptotic formula (error $\to 0$) for
$\sum_{\substack{n\le x\\(n,k)=1}} n^{-s}$.

Standard answer.  If $s\ne 1$, there is a constant $C(s,k)$ with
\[ \sum_{\substack{n\le x\\(n,k)=1}}\frac{1}{n^s}
   = \frac{\varphi(k)}{k}\cdot\frac{x^{1-s}}{1-s} + C(s,k) + o(1)\quad(x\to\infty); \]
and if $s=1$, there is a constant $C(1,k)$ with
\[ \sum_{\substack{n\le x\\(n,k)=1}}\frac{1}{n}
   = \frac{\varphi(k)}{k}\,\log x + C(1,k) + o(1)\quad(x\to\infty). \] -/
theorem statement (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    -- case `s ≠ 1`: main term `(φ k / k) · x^{1-s}/(1-s)`
    (s ≠ 1 → ∃ C : ℝ,
      (fun x : ℝ => (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
            (1 / (n : ℝ) ^ s))
          - ((φ k : ℝ) / k) * (x ^ (1 - s) / (1 - s)) - C)
        =o[atTop] (fun _ : ℝ => (1 : ℝ)))
    ∧ -- case `s = 1`: main term `(φ k / k) · log x`
    (s = 1 → ∃ C : ℝ,
      (fun x : ℝ => (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
            (1 / (n : ℝ) ^ s))
          - ((φ k : ℝ) / k) * Real.log x - C)
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) := by
  constructor
  · intro hne
    have hk0 : 0 < k := by omega
    obtain ⟨c, hc⟩ := coprime_sum_integral_tendsto s hs k hk0
    let alpha : ℝ := (φ k : ℝ) / k
    let g : ℝ → ℝ := fun x ↦
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n k),
          1 / (n : ℝ) ^ s) - alpha * ∫ t in (1 : ℝ)..x, t ^ (-s)
    have hc0 : Tendsto (fun x : ℝ ↦ g x - c) atTop (𝓝 0) := by
      simpa [g, alpha] using hc.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 c))
    let C : ℝ := c - alpha / (1 - s)
    have heq : (fun x : ℝ =>
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
              1 / (n : ℝ) ^ s)
            - ((φ k : ℝ) / k) * (x ^ (1 - s) / (1 - s)) - C) =ᶠ[atTop]
        (fun x : ℝ ↦ g x - c) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hIx := integral_rpow_from_one s x hs hx hne
      dsimp [g, C, alpha]
      rw [hIx]
      ring
    refine ⟨C, ?_⟩
    rw [Asymptotics.isLittleO_one_iff]
    exact hc0.congr' heq.symm
  · intro hsone
    have hk0 : 0 < k := by omega
    have hsone' : s = 1 := hsone
    obtain ⟨c, hc⟩ := coprime_sum_integral_tendsto s hs k hk0
    let alpha : ℝ := (φ k : ℝ) / k
    let g : ℝ → ℝ := fun x ↦
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n k),
          1 / (n : ℝ) ^ s) - alpha * ∫ t in (1 : ℝ)..x, t ^ (-s)
    have hc0 : Tendsto (fun x : ℝ ↦ g x - c) atTop (𝓝 0) := by
      simpa [g, alpha] using hc.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 c))
    have heq : (fun x : ℝ =>
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n k),
              1 / (n : ℝ) ^ s)
            - ((φ k : ℝ) / k) * Real.log x - c) =ᶠ[atTop]
        (fun x : ℝ ↦ g x - c) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp [g, alpha]
      rw [hsone', integral_rpow_neg_one_from_one x hx]
    refine ⟨c, ?_⟩
    rw [Asymptotics.isLittleO_one_iff]
    exact hc0.congr' heq.symm

end Apostol_Ch3_Ex12
