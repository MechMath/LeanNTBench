/- @problem
id:          NT-0057
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex13
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex13.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/66
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-!
Pentagonal number theorem portions adapted from Weiyi Wang's PentagonalNumberTheorem
(Generic.lean, Complex.lean, PowerSeries.lean), Apache License 2.0.
Source: https://github.com/wwylele/PentagonalNumberTheorem
-/

/-!

# Generic framework for Pentagonal number theorem

This file partially proves the Pentagonal number theorem for arbitrary topological ring,
without concerning about summability, multipliability, or the existence of certain limits.

Complete proof is delegated to Complex.lean and PowerSeries.lean.

Reference:
https://math.stackexchange.com/questions/55738/how-to-prove-eulers-pentagonal-theorem-some-hints-will-help
-/

open Filter

theorem tprod_one_sub_ordererd {ι α : Type*} [CommRing α] [TopologicalSpace α] [T2Space α]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [IsTopologicalAddGroup α]
    {f : ι → α} (hsum : Summable fun i ↦ f i * ∏ j ∈ Finset.Iio i, (1 - f j))
    (hmul : Multipliable (1 - f ·)) :
    ∏' i, (1 - f i) = 1 - ∑' i, f i * ∏ j ∈ Finset.Iio i, (1 - f j) := by
  obtain hempty | hempty := isEmpty_or_nonempty ι
  · simp
  obtain ⟨x, hx⟩ := hmul
  convert hx.tprod_eq
  unfold HasProd at hx
  obtain hx := hx.const_sub 1
  conv at hx in fun s ↦ _ =>
    ext s
    rw [Finset.prod_one_sub_ordered, sub_sub_cancel]
  obtain ⟨a, ha⟩ := hsum
  obtain h' := ha.comp Filter.tendsto_finset_Iic_atTop_atTop
  obtain hx' := hx.comp Filter.tendsto_finset_Iic_atTop_atTop
  rw [ha.tsum_eq, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
  apply tendsto_nhds_unique hx'
  convert h' using 1
  ext s
  apply Finset.sum_congr rfl
  intro i hi
  congrm _ * ∏ _ ∈ ?_, _
  ext j
  suffices j < i → j ≤ s by simpa
  intro hj
  exact (hj.trans_le (by simpa using hi)).le

variable {R : Type*} [CommRing R]

namespace Pentagonal

/--
We define an auxiliary sequence

$$Γ_N = \sum_{n=0}^{\infty} γ_{k, n} =
\sum_{n=0}^{\infty} \left( x^{(k+1)n} \prod_{i=0}^{n} 1 - x^{k + i + 1} \right)$$
-/
def γ (k n : ℕ) (x : R) : R :=
  x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))

/-- And a second auxiliary sequence

$$ ψ_{k, n} = x^{(k+1)n} (x^{2N + n + 3} - 1) \prod_{i=0}^{n-1} 1 - x^{k + i + 2} $$ -/
def ψ (k n : ℕ) (x : R) : R :=
  x ^ ((k + 1) * n) * (x ^ (2 * k + n + 3) - 1) * ∏ i ∈ Finset.range n, (1 - x ^ (k + i + 2))


/-- $γ$ and $ψ$ have relation

$$ γ_{k,n} + x^{3N + 5}γ_{k + 1, n} = ψ_{k, n+1} - ψ_{k, n} $$ -/
theorem ψ_sub_ψ (k n : ℕ) (x : R) :
    γ k n x + x ^ (3 * k + 5) * γ (k + 1) n x = ψ k (n + 1) x - ψ k n x := by
  unfold ψ
  rw [Finset.prod_range_succ]
  unfold γ
  rw [Finset.prod_range_succ']
  rw [Finset.prod_range_succ]
  ring_nf

/-- By summing with telescoping, we get a recurrence formlua for $Γ$

$$ Γ_{k} = 1 - x^{2N + 3} - x^{3N + 5}Γ_{k + 1} $$
-/
theorem γ_rec [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k : ℕ) {x : R} (hx : IsTopologicallyNilpotent x) (hγ : ∀ k, Summable (γ k · x))
    (h : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1))) :
    ∑' n, γ k n x = 1 - x ^ (2 * k + 3) - x ^ (3 * k + 5) * ∑' n, γ (k + 1) n x := by
  rw [eq_sub_iff_add_eq]
  rw [show 1 - x ^ (2 * k + 3) = 0 - ψ k 0 x by simp [ψ]]
  rw [← (hγ _).tsum_mul_left]
  rw [← (hγ _).tsum_add ((hγ _).mul_left _)]
  apply HasSum.tsum_eq
  rw [((hγ _).add ((hγ _).mul_left _)).hasSum_iff_tendsto_nat]
  simp_rw [ψ_sub_ψ, Finset.sum_range_sub (ψ k · x)]
  apply Tendsto.sub_const
  unfold ψ
  rw [show nhds 0 = nhds (0 * (0 - 1) * ∏' i, (1 - x ^ (k + i + 2))) by simp]
  refine (Tendsto.mul ?_ ?_).mul ?_
  · exact hx.comp (strictMono_mul_left_of_pos (by simp)).tendsto_atTop
  · refine Tendsto.sub_const (hx.comp (StrictMono.tendsto_atTop ?_)) _
    exact add_right_strictMono.add_monotone monotone_const
  · apply Multipliable.tendsto_prod_tprod_nat
    convert h (k + 1) using 4
    ring

/-- The Euler function is related to $Γ$ by

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} = 1 - x - x^2 Γ_0 $$ -/
theorem pentagonalLhs_γ0 [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {x : R}
    (hγ : ∀ k, Summable (γ k · x)) (h : ∀ k, Multipliable fun n ↦ 1 - x ^ (n + k + 1)) :
    ∏' n, (1 - x ^ (n + 1)) = 1 - x - x ^ 2 * ∑' n, γ 0 n x := by
  obtain hsum := hγ 0
  unfold γ at hsum
  simp_rw [zero_add, one_mul] at hsum
  have hsum' : Summable fun i ↦ x ^ (i + 1) * ∏ n ∈ Finset.range i, (1 - x ^ (n + 1)) := by
    apply Summable.comp_nat_add (k := 1)
    conv in fun k ↦ _ =>
      ext k
      rw [pow_add, pow_add, mul_assoc (x ^ k), mul_comm (x ^ k), mul_assoc (x ^ 1 * x ^ 1)]
    apply Summable.mul_left _ hsum
  rw [tprod_one_sub_ordererd (by simpa [Nat.Iio_eq_range] using hsum') (by simpa using h 0)]
  simp_rw [Nat.Iio_eq_range, sub_sub, sub_right_inj, Summable.tsum_eq_zero_add hsum']
  conv in fun k ↦ x ^ (k + 1 + 1) * _ =>
    ext k
    rw [pow_add, pow_add, mul_assoc (x ^ k), mul_comm (x ^ k),
      ← pow_add x 1 1, one_add_one_eq_two, mul_assoc (x ^ 2)]
  rw [Summable.tsum_mul_left _ hsum]
  simp [γ]

/-- Applying the recurrence formula repeatedly, we get

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} =
\left(\sum_{k=0}^{k} (-1)^k \left(x^{k(3k+1)/2} + x^{(k+1)(3k+2)/2}\right) \right) +
(-1)^{k+1}x^{(k+1)(3N + 4)/2}Γ_N $$ -/
theorem pentagonalLhs_γ [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (k : ℕ) {x : R}
    (hx : IsTopologicallyNilpotent x)
    (hγ : ∀ k, Summable (γ k · x)) (h : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1)))
    : ∏' n, (1 - x ^ (n + 1)) =
    ∑ k ∈ Finset.range (k + 1), (-1) ^ k *
      (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2))
      + (-1) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) * ∑' n, γ k n x := by
  induction k with
  | zero => simp [pentagonalLhs_γ0 hγ h, γ, ← sub_eq_add_neg]
  | succ n ih =>
    rw [ih, γ_rec _ hx hγ h , Finset.sum_range_succ _ (n + 1)]
    have h (n) : (n + 1 + 1) * (3 * (n + 1) + 2) / 2 =
        (n + 1) * (3 * n + 4) / 2 + (2 * n + 3) := by
      rw [← Nat.add_mul_div_left _ _ (by simp)]
      ring_nf
    simp_rw [h]
    have h (n) : (n + 1 + 1) * (3 * (n + 1) + 4) / 2 =
        (n + 1) * (3 * n + 4) / 2 + (3 * n + 5) := by
      rw [← Nat.add_mul_div_left _ _ (by simp)]
      ring_nf
    simp_rw [h]
    ring_nf

end Pentagonal

/-- Taking $k \to \infty$, we get the pentagonal number theorem in the generic form

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} =
\sum_{k=0}^{\infty} (-1)^k \left(x^{k(3k+1)/2} + x^{(k+1)(3k+2)/2}\right) $$ -/
theorem pentagonalNumberTheorem_generic [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {x : R} (hx : IsTopologicallyNilpotent x)
    (hγ : ∀ k, Summable (Pentagonal.γ k · x))
    (hlhs : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1)))
    (hrhs : Summable fun (k : ℕ) ↦
      (-1) ^ k * (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2)))
    (htail : Tendsto (fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' (n : ℕ), Pentagonal.γ k n x) atTop (nhds 0)) :
    ∏' n, (1 - x ^ (n + 1)) =
    ∑' k, (-1) ^ k * (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2)) := by
  refine (HasSum.tsum_eq ?_).symm
  rw [hrhs.hasSum_iff_tendsto_nat, (map_add_atTop_eq_nat 1).symm]
  apply tendsto_map'
  change Tendsto
    (fun n ↦ ∑ i ∈ Finset.range (n + 1), (-1) ^ i *
      (x ^ (i * (3 * i + 1) / 2) - x ^ ((i + 1) * (3 * i + 2) / 2)))
    atTop (nhds (∏' (n : ℕ), (1 - x ^ (n + 1))))
  obtain h := fun n ↦ Pentagonal.pentagonalLhs_γ n hx hγ hlhs
  simp_rw [← sub_eq_iff_eq_add] at h
  simp_rw [← h]
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [sub_sub_cancel_left]
  rw [show (nhds (0 : R)) = (nhds (-0)) by simp]
  apply Filter.Tendsto.neg
  apply htail

/-!

# Pentagonal number theorem for real/complex numbers

This file proves the
[pentagonal number theorem](https://en.wikipedia.org/wiki/Pentagonal_number_theorem)
for real/complex numbers.

-/

open Filter
variable {K : Type*} [RCLike K]

namespace Pentagonal

theorem γ_bound (k n : ℕ) {x : K} (hx : ‖x‖ < 1) :
    ‖γ k n x‖ ≤ ‖x‖ ^ ((k + 1) * n) * ∏' i, (1 + ‖x‖ ^ i) := by
  unfold γ
  rw [norm_mul, norm_prod, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  trans ∏ i ∈ Finset.Ico (k + 1) (n + 1 + (k + 1)), (1 + ‖x‖ ^ i)
  · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    apply Finset.prod_le_prod (by simp) fun _ _ ↦ (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_pow]
    ring
  have : Multipliable (1 + ‖x‖ ^ ·) := multipliable_one_add_of_summable (by simpa using hx)
  apply ge_of_tendsto (this.tendsto_prod_tprod_nat)
  rw [eventually_atTop]
  refine ⟨n + 1 + (k + 1), fun a ha ↦ ?_⟩
  have : Finset.Ico (k + 1) (n + 1 + (k + 1)) ⊆ Finset.range a := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_subset_Ico (by simp) ha
  rw [← Finset.prod_sdiff this]
  apply le_mul_of_one_le_left (Finset.prod_nonneg (fun _ _ ↦ by trans 1 <;> simp))
  generalize Finset.range a \ Finset.Ico (k + 1) (n + 1 + (k + 1)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (by simp) ih

theorem summable_γ_complex (k : ℕ) {x : K} (hx : ‖x‖ < 1) : Summable (γ k · x) := by
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (by simp) (γ_bound k · hx) <| Summable.mul_right _ ?_
  simp_rw [pow_mul]
  apply summable_geometric_of_lt_one (by simp)
  exact (pow_lt_one_iff_of_nonneg (by simp) (by simp)).mpr hx

theorem tsum_γ_bound (k : ℕ) {x : K} (hx : ‖x‖ < 1) :
    ‖∑' n, γ k n x‖ ≤ (1 - ‖x‖)⁻¹ * ∏' i, (1 + ‖x‖ ^ i) := by
  obtain hsum := (summable_γ_complex k hx).norm
  have hx' : ‖x‖ ^ (k + 1) < 1 := (pow_lt_one_iff_of_nonneg (by simp) (by simp)).mpr hx
  apply (norm_tsum_le_tsum_norm hsum).trans
  refine (Summable.tsum_le_tsum (γ_bound k · hx) hsum ?_).trans ?_
  · simp_rw [pow_mul]
    exact Summable.mul_right _ <| summable_geometric_of_lt_one (by simp) hx'
  rw [tsum_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · simp_rw [pow_mul]
    rw [tsum_geometric_of_lt_one (by simp) hx']
    rw [inv_le_inv₀ (by simpa using hx') (by simpa using hx), sub_le_sub_iff_left]
    exact pow_le_of_le_one (by simp) hx.le (by simp)
  -- hx : ‖x‖ < 1
  -- ⊢ 0 ≤ ∏' (i : ℕ), (1 + ‖x‖ ^ i)
  rw [← Real.rexp_tsum_eq_tprod (fun _ ↦ (show (0 : ℝ) < 1 by simp).trans_le (by simp)) (
    Real.summable_log_one_add_of_summable <| by simpa using hx)]
  apply Real.exp_nonneg

theorem multipliable_pentagonalLhs_complex' (k : ℕ) {x : K} (hx : ‖x‖ < 1) :
    Multipliable (fun n ↦ 1 - x ^ (n + k + 1)) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp_rw [norm_neg, norm_pow, pow_add]
  apply ((summable_geometric_of_lt_one (by simp) hx).mul_right _).mul_right

end Pentagonal

open Pentagonal

theorem multipliable_pentagonalLhs_complex {x : K} (hx : ‖x‖ < 1) :
    Multipliable (fun n ↦ 1 - x ^ (n + 1)) := by
  simpa using multipliable_pentagonalLhs_complex' 0 hx

theorem summable_pentagonalRhs_complex {x : K} (hx : ‖x‖ < 1) :
    Summable (fun (k : ℕ) ↦
    ((-1) ^ k * (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2)))) := by
  simp_rw [mul_sub]
  refine Summable.sub ?_ ?_
  <;> rw [← summable_norm_iff]
  <;> simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  <;> refine Summable.of_nonneg_of_le (by simp) ?_ (summable_geometric_of_lt_one (by simp) hx)
  <;> refine fun k ↦ pow_le_pow_of_le_one (by simp) (hx.le) ?_
  · obtain rfl | h0 := Nat.eq_zero_or_pos k
    · simp
    rw [Nat.le_div_iff_mul_le (by simp)]
    exact Nat.mul_le_mul_left _ (by linarith)
  · rw [Nat.le_div_iff_mul_le (by simp)]
    exact Nat.mul_le_mul (by simp) (by simp)

/-- **Pentagonal number theorem** for real/complex numbers, summation over natural numbers.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} =
\sum_{k=0}^{\infty} (-1)^k \left(x^{k(3k+1)/2} + x^{(k+1)(3k+2)/2}\right) $$ -/
theorem pentagonalNumberTheorem_complex {x : K} (hx : ‖x‖ < 1) :
    ∏' n, (1 - x ^ (n + 1)) =
    ∑' k, (-1) ^ k * (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2)) := by
  refine pentagonalNumberTheorem_generic ?_ ?_ ?_ ?_ ?_
  · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  · exact (summable_γ_complex · hx)
  · exact (multipliable_pentagonalLhs_complex' · hx)
  · exact summable_pentagonalRhs_complex hx
  · apply Filter.Tendsto.zero_mul_isBoundedUnder_le
    · apply Filter.isBoundedUnder_le_mul_tendsto_zero ⟨1, by simp⟩
      apply (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      rw [Filter.tendsto_atTop_atTop]
      refine fun k ↦ ⟨k, fun n hn ↦ hn.trans ?_⟩
      rw [Nat.le_div_iff_mul_le (by simp)]
      exact Nat.mul_le_mul (by simp) (by simp)
    · use (1 - ‖x‖)⁻¹ * ∏' i, (1 + ‖x‖ ^ i)
      simp_rw [eventually_map, Function.comp_apply, eventually_atTop]
      exact ⟨0, fun k _ ↦ tsum_γ_bound k hx⟩

theorem summable_pentagonalRhs_intNeg_complex {x : K} (hx : ‖x‖ < 1) :
    Summable (fun (k : ℤ) ↦ (-1) ^ k * x ^ (k * (3 * k + 1) / 2)) := by
  apply Summable.of_add_one_of_neg_add_one
  all_goals
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  refine Summable.of_nonneg_of_le (fun k ↦ by apply zpow_nonneg (by simp)) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by simp) hx)
  rw [← zpow_natCast]
  obtain h0 | h0 := eq_or_lt_of_le (norm_nonneg x)
  · simp_rw [← h0]
    obtain rfl | hk0 := eq_or_ne k 0
    · norm_num
    rw [zero_zpow _ ?_, zero_zpow _ (by simpa using hk0)]
    grind
  apply zpow_le_zpow_right_of_le_one₀ h0 hx.le
  grind

/-- **Pentagonal number theorem** for real/complex numbers, summation over integers, opposite order.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} = \sum_{k=-\infty}^{\infty} (-1)^k x^{k(3k + 1)/2} $$ -/
theorem pentagonalNumberTheorem_intNeg_complex {x : K} (hx : ‖x‖ < 1) :
    ∏' n, (1 - x ^ (n + 1)) =
    ∑' (k : ℤ), (-1) ^ k * x ^ (k * (3 * k + 1) / 2) := by
  rw [← tsum_nat_add_neg_add_one (summable_pentagonalRhs_intNeg_complex hx),
    pentagonalNumberTheorem_complex hx]
  refine tsum_congr fun k ↦ ?_
  rw [sub_eq_add_neg _ (x ^ _), mul_add, ← neg_mul_comm]
  congrm $(by norm_cast) * $(by norm_cast) + ?_ * ?_
  · trans (-1) ^ (k + 1)
    · ring
    · rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      norm_cast
  · rw [← zpow_natCast]
    congr

theorem summable_pentagonalRhs_intPos_complex {x : K} (hx : ‖x‖ < 1) :
    Summable (fun (k : ℤ) ↦ (-1) ^ k * x ^ (k * (3 * k - 1) / 2)) := by
  rw [← neg_injective.summable_iff (by intro x hx; contrapose! hx; use -x; simp)]
  convert summable_pentagonalRhs_intNeg_complex hx
  rw [Function.comp_apply]
  congrm ?_ * x ^ ($(by ring_nf) / 2)
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- **Pentagonal number theorem** for real/complex numbers, summation over integers, classic order.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} = \sum_{k=-\infty}^{\infty} (-1)^k x^{k(3k - 1)/2} $$ -/
theorem pentagonalNumberTheorem_intPos_complex {x : K} (hx : ‖x‖ < 1) :
    ∏' n, (1 - x ^ (n + 1)) =
    ∑' (k : ℤ), (-1) ^ k * x ^ (k * (3 * k - 1) / 2) := by
  rw [pentagonalNumberTheorem_intNeg_complex hx, ← neg_injective.tsum_eq (by simp)]
  refine tsum_congr fun k ↦ ?_
  congrm ?_ * x ^ ($(by ring_nf) / 2)
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-!

# Pentagonal number theorem for power series

This file proves the
[pentagonal number theorem](https://en.wikipedia.org/wiki/Pentagonal_number_theorem)
for power series.


-/

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology


variable (R : Type*) [CommRing R]

namespace Pentagonal

theorem summable_γ_powerSeries [TopologicalSpace R] (k : ℕ) :
    Summable (γ k · (X : R⟦X⟧)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  refine fun n ↦ summable_of_finite_support <| Set.Finite.subset (Set.finite_Iic n) ?_
  simp_rw [Function.support_subset_iff, Set.mem_Iic]
  intro i h
  contrapose! h
  unfold γ
  have : ¬ (k + 1) * i ≤ n := by
    rw [not_le]
    exact h.trans_le <| Nat.le_mul_of_pos_left i (by simp)
  simp [PowerSeries.coeff_X_pow_mul', this]

theorem multipliable_pentagonalLhs_powerSeries' [Nontrivial R] [TopologicalSpace R] (k : ℕ) :
    Multipliable (fun n ↦ (1 : R⟦X⟧) - X ^ (n + k + 1)) := by
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n ↦ eventually_atTop.mpr ⟨n, ?_⟩)
  intro m hm
  rw [PowerSeries.order_neg]
  refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow _ _)
  rw [PowerSeries.order_X, nsmul_one]
  norm_cast
  linarith

end Pentagonal

open Pentagonal

theorem summable_pentagonalRhs_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    Summable (fun (k : ℕ) ↦
    ((-1) ^ k * (X ^ (k * (3 * k + 1) / 2) - X ^ ((k + 1) * (3 * k + 2) / 2)) : R⟦X⟧)) := by
  apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  refine fun n ↦ eventually_atTop.mpr ⟨n + 1, fun k hk ↦ ?_⟩
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_le (lt_add_of_nonneg_of_lt (by simp) ?_) (PowerSeries.le_order_mul _ _)
  apply lt_of_lt_of_le ?_ (PowerSeries.min_order_le_order_add _ _)
  simp_rw [order_neg, order_X_pow]
  rw [min_eq_left (by gcongr <;> simp)]
  rw [Nat.cast_lt, ← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by simp)]
  exact Nat.mul_le_mul hk (by linarith)

/-- **Pentagonal number theorem** for formal power series, summation over natural numbers.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} =
\sum_{k=0}^{\infty} (-1)^k \left(x^{k(3k+1)/2} + x^{(k+1)(3k+2)/2}\right) $$ -/
theorem pentagonalNumberTheorem_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1) : R⟦X⟧) =
    ∑' k, (-1) ^ k * (X ^ (k * (3 * k + 1) / 2) - X ^ ((k + 1) * (3 * k + 2) / 2)) := by
  refine pentagonalNumberTheorem_generic ?_ ?_ ?_ ?_ ?_
  · rw [IsTopologicallyNilpotent, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    refine fun d ↦ tendsto_atTop_of_eventually_const fun i (hi : i ≥ d + 1) ↦ ?_
    simp_rw [coeff_X_pow]
    aesop
  · apply summable_γ_powerSeries
  · apply multipliable_pentagonalLhs_powerSeries'
  · apply summable_pentagonalRhs_powerSeries
  · rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    refine fun n ↦ tendsto_atTop_of_eventually_const fun k (hk : k ≥ n) ↦ ?_
    rw [map_zero]
    apply PowerSeries.coeff_of_lt_order
    refine lt_of_lt_of_le (lt_add_of_lt_of_nonneg ?_ (by simp)) (PowerSeries.le_order_mul _ _)
    refine lt_of_lt_of_le (lt_add_of_nonneg_of_lt (by simp) ?_) (PowerSeries.le_order_mul _ _)
    rw [order_X_pow, Nat.cast_lt, ← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by simp)]
    apply Nat.mul_le_mul <;> linarith

theorem summable_pentagonalRhs_intNeg_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    Summable (fun (k : ℤ) ↦ (Int.negOnePow k : R⟦X⟧) * X ^ (k * (3 * k + 1) / 2).toNat) := by
  apply Summable.of_add_one_of_neg_add_one
  all_goals
  apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  refine fun n ↦ eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
  refine lt_of_lt_of_le (lt_add_of_nonneg_of_lt (by simp) ?_) (PowerSeries.le_order_mul _ _)
  rw [order_X_pow, Nat.cast_lt, Int.lt_toNat, ← Int.add_one_le_iff]
  rw [Int.le_ediv_iff_mul_le (by simp)]
  nlinarith

/-- **Pentagonal number theorem** for formal power series, summation over integers, opposite order.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} = \sum_{k=-\infty}^{\infty} (-1)^k x^{k(3k + 1)/2} $$ -/
theorem pentagonalNumberTheorem_intNeg_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1)) =
    ∑' (k : ℤ), (Int.negOnePow k : R⟦X⟧) * X ^ (k * (3 * k + 1) / 2).toNat := by
  rw [← tsum_nat_add_neg_add_one (summable_pentagonalRhs_intNeg_powerSeries R),
    pentagonalNumberTheorem_powerSeries]
  refine tsum_congr fun k ↦ ?_
  rw [sub_eq_add_neg _ (X ^ _), mul_add, ← neg_mul_comm]
  congrm ($(by norm_cast) * X ^ $(by norm_cast) + ?_ * X ^ $(by norm_cast))
  trans (-1) ^ (k + 1)
  · ring
  · norm_cast

theorem summable_pentagonalRhs_intPos_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    Summable (fun (k : ℤ) ↦ (Int.negOnePow k : R⟦X⟧) * X ^ (k * (3 * k - 1) / 2).toNat) := by
  rw [← neg_injective.summable_iff (by intro x hx; contrapose! hx; use -x; simp)]
  convert summable_pentagonalRhs_intNeg_powerSeries R
  rw [Function.comp_apply]
  exact congr($(by simp) * X ^ (Int.toNat ($(by ring_nf) / 2)))

/-- **Pentagonal number theorem** for formal power series, summation over integers, classic order.

$$ \prod_{n = 0}^{\infty} 1 - x^{n + 1} = \sum_{k=-\infty}^{\infty} (-1)^k x^{k(3k - 1)/2} $$ -/
theorem pentagonalNumberTheorem_intPos_powerSeries
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1)) =
    ∑' (k : ℤ), (Int.negOnePow k : R⟦X⟧) * X ^ (k * (3 * k - 1) / 2).toNat := by
  rw [pentagonalNumberTheorem_intNeg_powerSeries, ← neg_injective.tsum_eq (by simp)]
  exact tsum_congr fun k ↦ congr($(by simp) * X ^ (Int.toNat ($(by ring_nf) / 2)))

lemma nt0057_euler_differentiableOn_radius (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun x : ℂ => ∏' n : ℕ, (1 - x ^ (n + 1)))
      (Metric.ball 0 r) := by
  have hu : Summable (fun n : ℕ => r ^ (n + 1)) := by
    simpa only [summable_nat_add_iff 1] using
      (summable_geometric_of_lt_one hr0 hr1)
  have hprod : HasProdLocallyUniformlyOn
      (fun n : ℕ => fun x : ℂ => (1 - x ^ (n + 1)))
      (fun x : ℂ => ∏' n : ℕ, (1 - x ^ (n + 1)))
      (Metric.ball 0 r) := by
    simpa only [sub_eq_add_neg] using
      (Summable.hasProdLocallyUniformlyOn_nat_one_add
        (f := fun (n : ℕ) (x : ℂ) => -(x ^ (n + 1))) Metric.isOpen_ball hu
        (by
          filter_upwards with n x hx
          simp only [norm_neg, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg x) (le_of_lt (by simpa using hx)) _)
        (by intro n; fun_prop))
  apply hprod.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
  · filter_upwards with n
    fun_prop
  · exact Metric.isOpen_ball

lemma nt0057_euler_differentiableOn :
    DifferentiableOn ℂ (fun x : ℂ => ∏' n : ℕ, (1 - x ^ (n + 1)))
      (Metric.ball 0 1) := by
  intro x hx
  have hxnorm : ‖x‖ < 1 := by simpa using hx
  obtain ⟨r, hrlo, hrhi⟩ := exists_between hxnorm
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) hrlo.le
  have hxr : x ∈ Metric.ball (0 : ℂ) r := by simpa using hrlo
  exact ((nt0057_euler_differentiableOn_radius r hr0 hrhi).differentiableAt
    (Metric.isOpen_ball.mem_nhds hxr)).differentiableWithinAt

lemma nt0057_partition_card_le (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  calc
    Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
      Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
        Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)

lemma nt0057_partition_series_summable_local {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    Summable (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℂ) * x ^ n) := by
  rw [← summable_norm_iff]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖x‖) (by linarith : 2 * ‖x‖ < 1))
  simp only [norm_mul, norm_natCast, norm_pow]
  rw [mul_pow]
  gcongr
  exact_mod_cast nt0057_partition_card_le n

lemma nt0057_powerSeries_coeff_unique (a b : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x : ℂ, ‖x‖ < R → Summable (fun n => a n * x ^ n))
    (hb : ∀ x : ℂ, ‖x‖ < R → Summable (fun n => b n * x ^ n))
    (heq : ∀ x : ℂ, ‖x‖ < R →
      (∑' n : ℕ, a n * x ^ n) = ∑' n : ℕ, b n * x ^ n) : a = b := by
  let fa : ℂ → ℂ := fun x => ∑' n, a n * x ^ n
  let pa := FormalMultilinearSeries.ofScalars ℂ a
  let pb := FormalMultilinearSeries.ofScalars ℂ b
  have hA : HasFPowerSeriesAt fa pa 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with x hx
    have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    simpa [fa, pa, smul_eq_mul, mul_comm] using (ha x hx').hasSum
  have hB : HasFPowerSeriesAt fa pb 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with x hx
    have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    simpa [fa, pb, heq x hx', smul_eq_mul, mul_comm] using (hb x hx').hasSum
  have hp := hA.eq_formalMultilinearSeries hB
  funext n
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hp
  simpa [pa, pb] using hn

set_option maxHeartbeats 800000

lemma nt0057_powerSeries_mul_eval (a b : ℕ → ℂ) (x : ℂ)
    (ha : Summable (fun n => a n * x ^ n))
    (hb : Summable (fun n => b n * x ^ n)) :
    (∑' n : ℕ, a n * x ^ n) * (∑' n : ℕ, b n * x ^ n) =
      ∑' n : ℕ, (PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)) * x ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_iff.mpr ha) (summable_norm_iff.mpr hb)]
  apply tsum_congr
  intro n
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  calc
    a ij.1 * x ^ ij.1 * (b ij.2 * x ^ ij.2) =
        a ij.1 * b ij.2 * x ^ (ij.1 + ij.2) := by rw [pow_add]; ring
    _ = a ij.1 * b ij.2 * x ^ n := by rw [hn]

lemma nt0057_powerSeries_mul_summable (a b : ℕ → ℂ) (x : ℂ)
    (ha : Summable (fun n => a n * x ^ n))
    (hb : Summable (fun n => b n * x ^ n)) :
    Summable (fun n : ℕ =>
      PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) * x ^ n) := by
  have hs := summable_sum_mul_antidiagonal_of_summable_norm'
    (summable_norm_iff.mpr ha) ha (summable_norm_iff.mpr hb) hb
  apply hs.congr
  intro n
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [← hn, pow_add]
  ring

lemma nt0057_powerSeries_mul_eval_general (P Q : PowerSeries ℂ) (x : ℂ)
    (hP : Summable (fun n => PowerSeries.coeff n P * x ^ n))
    (hQ : Summable (fun n => PowerSeries.coeff n Q * x ^ n)) :
    Summable (fun n => PowerSeries.coeff n (P * Q) * x ^ n) ∧
      (∑' n : ℕ, PowerSeries.coeff n (P * Q) * x ^ n) =
        (∑' n : ℕ, PowerSeries.coeff n P * x ^ n) *
          (∑' n : ℕ, PowerSeries.coeff n Q * x ^ n) := by
  have hPM : PowerSeries.mk (fun n => PowerSeries.coeff n P) = P := by
    ext n
    simp
  have hQM : PowerSeries.mk (fun n => PowerSeries.coeff n Q) = Q := by
    ext n
    simp
  constructor
  · simpa only [hPM, hQM] using
      nt0057_powerSeries_mul_summable
        (fun n => PowerSeries.coeff n P) (fun n => PowerSeries.coeff n Q) x hP hQ
  · simpa only [hPM, hQM] using
      (nt0057_powerSeries_mul_eval
        (fun n => PowerSeries.coeff n P) (fun n => PowerSeries.coeff n Q) x hP hQ).symm

lemma nt0057_finprod_powerSeries_eval (s : Finset ℕ) (f : ℕ → PowerSeries ℂ) (x : ℂ)
    (hf : ∀ h ∈ s, Summable (fun n => PowerSeries.coeff n (f h) * x ^ n)) :
    Summable (fun n => PowerSeries.coeff n (∏ h ∈ s, f h) * x ^ n) ∧
      (∑' n : ℕ, PowerSeries.coeff n (∏ h ∈ s, f h) * x ^ n) =
        ∏ h ∈ s, (∑' n : ℕ, PowerSeries.coeff n (f h) * x ^ n) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
      exact summable_of_ne_finset_zero (s := {0}) (by
        intro n hn
        simp only [Finset.mem_singleton] at hn
        simp [PowerSeries.coeff_one, hn])
  | @insert h s hnot ih =>
      have hh := hf h (Finset.mem_insert_self h s)
      have hs := ih (by intro k hk; exact hf k (Finset.mem_insert_of_mem hk))
      simp only [Finset.prod_insert hnot]
      have hm := nt0057_powerSeries_mul_eval_general (f h) (∏ k ∈ s, f k) x hh hs.1
      exact ⟨hm.1, hm.2.trans (by rw [hs.2])⟩

lemma nt0057_component_factor_eval (I₀ I₁ I₂ : ℕ → ℂ) (x ζ : ℂ) (h : ℕ)
    (h₀ : Summable (fun n => I₀ n * x ^ n))
    (h₁ : Summable (fun n => I₁ n * x ^ n))
    (h₂ : Summable (fun n => I₂ n * x ^ n)) :
    Summable (fun n => PowerSeries.coeff n
      (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
        PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂) * x ^ n) ∧
    (∑' n : ℕ, PowerSeries.coeff n
      (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
        PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂) * x ^ n) =
      (∑' n : ℕ, I₀ n * x ^ n) + (∑' n : ℕ, I₁ n * x ^ n) * ζ ^ h +
        (∑' n : ℕ, I₂ n * x ^ n) * ζ ^ (2 * h) := by
  have ht (n : ℕ) :
      PowerSeries.coeff n
        (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
          PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂) * x ^ n =
      I₀ n * x ^ n + (I₁ n * x ^ n) * ζ ^ h +
        (I₂ n * x ^ n) * ζ ^ (2 * h) := by
    simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    ring
  have hs := (h₀.add (h₁.mul_right (ζ ^ h))).add (h₂.mul_right (ζ ^ (2 * h)))
  constructor
  · exact hs.congr (fun n => (ht n).symm)
  · rw [tsum_congr ht, (h₀.add (h₁.mul_right _)).tsum_add (h₂.mul_right _),
      h₀.tsum_add (h₁.mul_right _), tsum_mul_right, tsum_mul_right]

lemma nt0057_component_product_eval (I₀ I₁ I₂ : ℕ → ℂ) (x ζ : ℂ)
    (h₀ : Summable (fun n => I₀ n * x ^ n))
    (h₁ : Summable (fun n => I₁ n * x ^ n))
    (h₂ : Summable (fun n => I₂ n * x ^ n)) :
    Summable (fun n => PowerSeries.coeff n
      (∏ h ∈ Finset.Icc 1 4,
        (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
          PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂)) * x ^ n) ∧
    (∑' n : ℕ, PowerSeries.coeff n
      (∏ h ∈ Finset.Icc 1 4,
        (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
          PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂)) * x ^ n) =
      ∏ h ∈ Finset.Icc 1 4,
        ((∑' n : ℕ, I₀ n * x ^ n) +
          (∑' n : ℕ, I₁ n * x ^ n) * ζ ^ h +
          (∑' n : ℕ, I₂ n * x ^ n) * ζ ^ (2 * h)) := by
  have hh := nt0057_finprod_powerSeries_eval (Finset.Icc 1 4)
    (fun h => PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
      PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂) x
    (by intro h _; exact (nt0057_component_factor_eval I₀ I₁ I₂ x ζ h h₀ h₁ h₂).1)
  constructor
  · exact hh.1
  · calc
      _ = ∏ h ∈ Finset.Icc 1 4,
          (∑' n : ℕ, PowerSeries.coeff n
            (PowerSeries.mk I₀ + PowerSeries.C (ζ ^ h) * PowerSeries.mk I₁ +
              PowerSeries.C (ζ ^ (2 * h)) * PowerSeries.mk I₂) * x ^ n) := hh.2
      _ = _ := by
        apply Finset.prod_congr rfl
        intro h _
        exact (nt0057_component_factor_eval I₀ I₁ I₂ x ζ h h₀ h₁ h₂).2

open scoped PowerSeries.WithPiTopology

def nt0057_pentA (k : ℕ) := k * (3 * k + 1) / 2
def nt0057_pentB (k : ℕ) := (k + 1) * (3 * k + 2) / 2
noncomputable def nt0057_pentCoeffA (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // nt0057_pentA k = n}, (-1 : ℂ) ^ (k : ℕ)
noncomputable def nt0057_pentCoeffB (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // nt0057_pentB k = n}, (-1 : ℂ) ^ (k : ℕ)

lemma nt0057_formal_euler_coeff (n : ℕ) :
    PowerSeries.coeff n
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) =
      ∑' k : ℕ, (-1 : ℂ) ^ k *
        ((if n = k * (3 * k + 1) / 2 then 1 else 0) -
          (if n = (k + 1) * (3 * k + 2) / 2 then 1 else 0)) := by
  rw [pentagonalNumberTheorem_powerSeries]
  rw [(summable_pentagonalRhs_powerSeries ℂ).map_tsum
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff _ _)]
  apply tsum_congr
  intro k
  simp only [mul_sub, map_sub]
  have hscalar : ((-1 : PowerSeries ℂ) ^ k) = PowerSeries.C ((-1 : ℂ) ^ k) := by
    simp
  rw [hscalar, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_X_pow, mul_ite]

lemma nt0057_formal_euler_coeff_eq_pent (n : ℕ) :
    PowerSeries.coeff n
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) =
      nt0057_pentCoeffA n - nt0057_pentCoeffB n := by
  rw [nt0057_formal_euler_coeff]
  have hA : (∑' k : ℕ, (-1 : ℂ) ^ k *
      (if n = nt0057_pentA k then (1 : ℂ) else 0)) = nt0057_pentCoeffA n := by
    calc
      _ = ∑' k : ℕ, ({k | nt0057_pentA k = n} : Set ℕ).indicator
          (fun k => (-1 : ℂ) ^ k) k := by
            apply tsum_congr
            intro k
            by_cases hk : nt0057_pentA k = n <;> simp [Set.indicator, hk, eq_comm]
      _ = nt0057_pentCoeffA n := by
        exact (tsum_subtype {k | nt0057_pentA k = n} (fun k => (-1 : ℂ) ^ k)).symm
  have hB : (∑' k : ℕ, (-1 : ℂ) ^ k *
      (if n = nt0057_pentB k then (1 : ℂ) else 0)) = nt0057_pentCoeffB n := by
    calc
      _ = ∑' k : ℕ, ({k | nt0057_pentB k = n} : Set ℕ).indicator
          (fun k => (-1 : ℂ) ^ k) k := by
            apply tsum_congr
            intro k
            by_cases hk : nt0057_pentB k = n <;> simp [Set.indicator, hk, eq_comm]
      _ = nt0057_pentCoeffB n := by
        exact (tsum_subtype {k | nt0057_pentB k = n} (fun k => (-1 : ℂ) ^ k)).symm
  have hsA : Summable (fun k : ℕ => (-1 : ℂ) ^ k *
      (if n = nt0057_pentA k then (1 : ℂ) else 0)) := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_Iic n)
    intro k hk
    simp only [Function.mem_support] at hk
    have heq : n = nt0057_pentA k := by
      by_contra hne
      simp [hne] at hk
    subst n
    change k ≤ k * (3 * k + 1) / 2
    by_cases hz : k = 0
    · simp [hz]
    · apply (Nat.le_div_iff_mul_le (by norm_num)).2
      nlinarith [Nat.zero_lt_of_ne_zero hz]
  have hsB : Summable (fun k : ℕ => (-1 : ℂ) ^ k *
      (if n = nt0057_pentB k then (1 : ℂ) else 0)) := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_Iic n)
    intro k hk
    simp only [Function.mem_support] at hk
    have heq : n = nt0057_pentB k := by
      by_contra hne
      simp [hne] at hk
    subst n
    change k ≤ (k + 1) * (3 * k + 2) / 2
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    nlinarith
  calc
    (∑' k : ℕ, (-1 : ℂ) ^ k *
      ((if n = k * (3 * k + 1) / 2 then 1 else 0) -
        (if n = (k + 1) * (3 * k + 2) / 2 then 1 else 0))) =
        (∑' k : ℕ, (-1 : ℂ) ^ k * (if n = nt0057_pentA k then 1 else 0)) -
          (∑' k : ℕ, (-1 : ℂ) ^ k * (if n = nt0057_pentB k then 1 else 0)) := by
            simpa only [nt0057_pentA, nt0057_pentB, mul_sub] using (hsA.tsum_sub hsB)
    _ = nt0057_pentCoeffA n - nt0057_pentCoeffB n := by rw [hA, hB]

set_option maxHeartbeats 800000
open scoped PowerSeries.WithPiTopology

private lemma nt0057_pentA_summable {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ k * x ^ nt0057_pentA k) := by
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (norm_nonneg x) _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  apply pow_le_pow_of_le_one (norm_nonneg x) hx.le
  unfold nt0057_pentA
  by_cases hk : k = 0
  · subst k; simp
  · rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith [Nat.zero_lt_of_ne_zero hk]

private lemma nt0057_pentB_summable {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ k * x ^ nt0057_pentB k) := by
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (norm_nonneg x) _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  apply pow_le_pow_of_le_one (norm_nonneg x) hx.le
  unfold nt0057_pentB
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

private lemma nt0057_pentCoeffA_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => nt0057_pentCoeffA n * x ^ n)
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ nt0057_pentA k) := by
  have hf := (nt0057_pentA_summable hx).hasSum.tsum_fiberwise nt0057_pentA
  have hinner (n : ℕ) :
      (∑' k : {k : ℕ // nt0057_pentA k ∈ ({n} : Set ℕ)},
          (-1 : ℂ) ^ (k : ℕ) * x ^ nt0057_pentA k) = nt0057_pentCoeffA n * x ^ n := by
    simp only [Set.mem_singleton_iff] at *
    simp_rw [show ∀ k : {k : ℕ // nt0057_pentA k = n},
      (-1 : ℂ) ^ (k : ℕ) * x ^ nt0057_pentA k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
        fun k => by rw [k.property]]
    change (∑' k : {k : ℕ // nt0057_pentA k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n) =
      (∑' k : {k : ℕ // nt0057_pentA k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n
    exact tsum_mul_right
  exact hf.congr_fun (fun n => (hinner n).symm)

private lemma nt0057_pentCoeffB_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => nt0057_pentCoeffB n * x ^ n)
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ nt0057_pentB k) := by
  have hf := (nt0057_pentB_summable hx).hasSum.tsum_fiberwise nt0057_pentB
  have hinner (n : ℕ) :
      (∑' k : {k : ℕ // nt0057_pentB k ∈ ({n} : Set ℕ)},
          (-1 : ℂ) ^ (k : ℕ) * x ^ nt0057_pentB k) = nt0057_pentCoeffB n * x ^ n := by
    simp only [Set.mem_singleton_iff] at *
    simp_rw [show ∀ k : {k : ℕ // nt0057_pentB k = n},
      (-1 : ℂ) ^ (k : ℕ) * x ^ nt0057_pentB k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
        fun k => by rw [k.property]]
    change (∑' k : {k : ℕ // nt0057_pentB k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n) =
      (∑' k : {k : ℕ // nt0057_pentB k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n
    exact tsum_mul_right
  exact hf.congr_fun (fun n => (hinner n).symm)

private lemma nt0057_euler_eq_coeff {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) =
      ∑' n : ℕ, (nt0057_pentCoeffA n - nt0057_pentCoeffB n) * x ^ n := by
  have ha := nt0057_pentCoeffA_hasSum hx
  have hb := nt0057_pentCoeffB_hasSum hx
  calc
    (∏' n : ℕ, (1 - x ^ (n + 1))) =
        ∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ nt0057_pentA k - x ^ nt0057_pentB k) := by
          simpa only [nt0057_pentA, nt0057_pentB] using pentagonalNumberTheorem_complex hx
    _ = (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ nt0057_pentA k) -
        (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ nt0057_pentB k) := by
          simp_rw [mul_sub]
          exact (nt0057_pentA_summable hx).tsum_sub (nt0057_pentB_summable hx)
    _ = (∑' n : ℕ, nt0057_pentCoeffA n * x ^ n) -
        (∑' n : ℕ, nt0057_pentCoeffB n * x ^ n) := by rw [ha.tsum_eq, hb.tsum_eq]
    _ = ∑' n : ℕ, (nt0057_pentCoeffA n - nt0057_pentCoeffB n) * x ^ n := by
          rw [← ha.summable.tsum_sub hb.summable]
          apply tsum_congr
          intro n
          ring

private lemma nt0057_partition_series_mul_euler :
    (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)) *
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) = 1 := by
  open scoped PowerSeries.WithPiTopology in
  have hprod : HasProd
      (fun i : ℕ => ∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j))
      (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)) := by
    convert Nat.Partition.hasProd_powerSeriesMk_card_restricted ℂ (fun _ => True) using 1
    simp [Nat.Partition.restricted]
  open scoped PowerSeries.WithPiTopology in
  rw [← hprod.tprod_eq]
  open scoped PowerSeries.WithPiTopology in
  rw [← hprod.multipliable.tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ)]
  simp [pow_mul, PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero]

private lemma nt0057_partition_series_local_eq_inv {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * x ^ n) =
      (∏' n : ℕ, (1 - x ^ (n + 1)))⁻¹ := by
  let C : ℕ → ℂ := fun n => nt0057_pentCoeffA n - nt0057_pentCoeffB n
  have hx1 : ‖x‖ < 1 := by linarith
  have hp := nt0057_partition_series_summable_local hx
  have ha := nt0057_pentCoeffA_hasSum hx1
  have hb := nt0057_pentCoeffB_hasSum hx1
  have hc : Summable (fun n => C n * x ^ n) := by
    simpa [C, sub_mul] using ha.summable.sub hb.summable
  have hformal : PowerSeries.mk C =
      ∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ) := by
    apply PowerSeries.ext
    intro n
    simpa [C] using (nt0057_formal_euler_coeff_eq_pent n).symm
  have hmul := nt0057_powerSeries_mul_eval
    (fun n => (Fintype.card (Nat.Partition n) : ℂ)) C x hp hc
  rw [hformal, nt0057_partition_series_mul_euler] at hmul
  have hEuler : (∑' n : ℕ, C n * x ^ n) =
      ∏' n : ℕ, (1 - x ^ (n + 1)) := (nt0057_euler_eq_coeff hx1).symm
  rw [hEuler] at hmul
  simpa only [PowerSeries.coeff_one, ite_mul, zero_mul, tsum_ite_eq, pow_zero, mul_one] using
    (eq_inv_of_mul_eq_one_left (by simpa using hmul))

private lemma nt0057_euler_ne_zero {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -x ^ (n + 1))
  · intro n
    have hp : ‖x ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
    intro heq
    have heq' : x ^ (n + 1) = 1 := by
      have hsub : 1 - x ^ (n + 1) = 0 := by simpa only [sub_eq_add_neg] using heq
      exact (sub_eq_zero.mp hsub).symm
    have := congrArg norm heq'
    simp only [norm_one] at this
    exact (ne_of_lt hp) this
  · simpa [norm_neg, norm_pow, summable_nat_add_iff 1] using
      (summable_geometric_of_lt_one (norm_nonneg x) hx)

lemma nt0057_partition_series_eq_inv {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℂ) * x ^ n) ∧
      (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * x ^ n) =
        (∏' n : ℕ, (1 - x ^ (n + 1)))⁻¹ := by
  let f : ℂ → ℂ := fun z => (∏' n : ℕ, (1 - z ^ (n + 1)))⁻¹
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    apply nt0057_euler_differentiableOn.inv
    intro z hz
    exact nt0057_euler_ne_zero (by simpa using hz)
  let t : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have ht (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n : ℕ => t n * z ^ n) (f z) := by
    have h := Complex.hasSum_taylorSeries_on_ball hf (by simpa using hz : z ∈ Metric.ball 0 1)
    convert h using 1
    · ext n
      simp [t, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  have heq : (fun n => (Fintype.card (Nat.Partition n) : ℂ)) = t := by
    apply nt0057_powerSeries_coeff_unique _ _ (1 / 2) (by norm_num)
    · intro z hz
      exact nt0057_partition_series_summable_local hz
    · intro z hz
      exact (ht z (by linarith)).summable
    · intro z hz
      rw [(nt0057_partition_series_local_eq_inv hz)]
      exact (ht z (by linarith)).tsum_eq.symm
  constructor
  · have hh := (ht x hx).summable
    rw [← heq] at hh
    exact hh
  · have hh := (ht x hx).tsum_eq
    rw [← heq] at hh
    exact hh

set_option maxHeartbeats 800000

lemma nt0057_fifth_cyclotomic_factor (ζ t : ℂ) (hprim : IsPrimitiveRoot ζ 5) :
    (1 - t) * (∏ h ∈ Finset.Icc 1 4, (1 - t * ζ ^ h)) = 1 - t ^ 5 := by
  have hgeom := hprim.geom_sum_eq_zero (by norm_num : 1 < 5)
  have h5 : ζ ^ 5 = 1 := hprim.pow_eq_one
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hgeom
  calc
    (1 - t) * (∏ h ∈ Finset.Icc 1 4, (1 - t * ζ ^ h)) =
        ∏ h ∈ Finset.range 5, (1 - t * ζ ^ h) := by
          norm_num [Finset.prod_Icc_succ_top, Finset.prod_range_succ]
          ring
    _ = ∏ ξ ∈ Polynomial.nthRootsFinset 5 (1 : ℂ), (1 - ξ * t) := by
      apply Finset.prod_bij (fun h _ => ζ ^ h)
      · intro h hh
        rw [Polynomial.mem_nthRootsFinset (by norm_num : 0 < 5)]
        rw [← pow_mul, mul_comm h 5, pow_mul, h5, one_pow]
      · intro a ha b hb hab
        exact hprim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
      · intro ξ hξ
        rw [Polynomial.mem_nthRootsFinset (by norm_num : 0 < 5)] at hξ
        obtain ⟨i, hi, hei⟩ := hprim.eq_pow_of_pow_eq_one hξ
        exact ⟨i, Finset.mem_range.mpr hi, hei⟩
      · intro h hh
        ring
    _ = 1 - t ^ 5 := by
      simpa [mul_comm] using (hprim.pow_sub_pow_eq_prod_sub_mul (x := 1) (y := t)
        (by norm_num : 0 < 5)).symm

lemma nt0057_root_factor_by_residue (ζ x : ℂ) (hprim : IsPrimitiveRoot ζ 5)
    (n : ℕ) (hx : ‖x‖ < 1) :
    (∏ h ∈ Finset.Icc 1 4, (1 - x ^ n * ζ ^ (n * h))) =
      if 5 ∣ n then (1 - x ^ n) ^ 4 else (1 - x ^ (5 * n)) / (1 - x ^ n) := by
  by_cases hn : 5 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    have hz : ζ ^ (5 * k) = 1 := by rw [pow_mul, hprim.pow_eq_one, one_pow]
    simp [Finset.prod_Icc_succ_top, mul_assoc, pow_mul, hprim.pow_eq_one]
  · have hc : n.Coprime 5 := by
      exact ((Nat.prime_five.coprime_iff_not_dvd).2 hn).symm
    have hp : IsPrimitiveRoot (ζ ^ n) 5 := hprim.pow_of_coprime n hc
    have hid := nt0057_fifth_cyclotomic_factor (ζ ^ n) (x ^ n) hp
    have hne : 1 - x ^ n ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have heqnorm := congrArg norm heq
      have hpowlt : ‖x ^ n‖ < 1 := by
        rw [norm_pow]
        have hnpos : 0 < n := Nat.pos_of_ne_zero (by intro hz; apply hn; simp [hz])
        exact pow_lt_one₀ (norm_nonneg x) hx hnpos.ne'
      simp only [norm_one] at heqnorm
      exact (ne_of_lt hpowlt) heqnorm.symm
    rw [if_neg hn]
    apply (eq_div_iff hne).2
    calc
      (∏ h ∈ Finset.Icc 1 4, (1 - x ^ n * ζ ^ (n * h))) * (1 - x ^ n) =
          (1 - x ^ n) * (∏ h ∈ Finset.Icc 1 4, (1 - x ^ n * (ζ ^ n) ^ h)) := by
            rw [mul_comm]
            apply congrArg
            apply Finset.prod_congr rfl
            intro h hh
            rw [pow_mul]
      _ = 1 - (x ^ n) ^ 5 := hid
      _ = 1 - x ^ (5 * n) := by rw [mul_comm 5 n, pow_mul]

lemma nt0057_tprod_divisible_five (f : ℕ → ℂ) :
    (∏' n : ℕ, if 5 ∣ n + 1 then f (n + 1) else 1) =
      ∏' k : ℕ, f (5 * (k + 1)) := by
  let g : ℕ → ℂ := fun k => f (5 * (k + 1))
  let a : ℕ → ℂ := fun n => if 5 ∣ n + 1 then f (n + 1) else 1
  change (∏' n, a n) = ∏' k, g k
  refine tprod_eq_tprod_of_ne_one_bij
    (fun k : Function.mulSupport g => 5 * (k.1 + 1) - 1) ?_ ?_ ?_
  · intro k l heq
    apply Subtype.ext
    dsimp at heq
    have hk : 0 < 5 * (k.1 + 1) := by omega
    have hl : 0 < 5 * (l.1 + 1) := by omega
    omega
  · intro n hn
    simp only [Set.mem_range]
    have hdiv : 5 ∣ n + 1 := by
      by_contra h
      have : a n = 1 := by simp [a, h]
      exact hn this
    obtain ⟨j, hj⟩ := hdiv
    have hjpos : 0 < j := by omega
    refine ⟨⟨j - 1, ?_⟩, ?_⟩
    · change g (j - 1) ≠ 1
      have hj1 : j - 1 + 1 = j := by omega
      have hn1 : n + 1 = 5 * j := by simpa [mul_comm] using hj
      have hdiv' : 5 ∣ n + 1 := ⟨j, hj⟩
      simpa [g, hj1, a, hdiv', hn1] using hn
    · have hn1 : n + 1 = 5 * j := by simpa [mul_comm] using hj
      have hj1 : j - 1 + 1 = j := by omega
      dsimp
      omega
  · intro k
    have hk : 5 * (k.1 + 1) - 1 + 1 = 5 * (k.1 + 1) := by omega
    simp [a, g, hk]

lemma nt0057_euler_multipliable {x : ℂ} (hx : ‖x‖ < 1) :
    Multipliable (fun n : ℕ => 1 - x ^ (n + 1)) := by
  have hs : Summable (fun n : ℕ => ‖-x ^ (n + 1)‖) := by
    simpa [norm_pow, norm_neg, summable_nat_add_iff 1] using
      (summable_geometric_of_lt_one (norm_nonneg x) hx)
  simpa only [sub_eq_add_neg] using (multipliable_one_add_of_summable hs)

lemma nt0057_euler_filtered_multipliable {x : ℂ} (hx : ‖x‖ < 1)
    (P : ℕ → Prop) [DecidablePred P] :
    Multipliable (fun n : ℕ => if P n then 1 - x ^ (n + 1) else 1) := by
  classical
  have hs : Summable (fun n : ℕ => ‖if P n then -x ^ (n + 1) else (0 : ℂ)‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (show Summable (fun n : ℕ => ‖x‖ ^ (n + 1)) by
        simpa only [summable_nat_add_iff 1] using
          (summable_geometric_of_lt_one (norm_nonneg x) hx))
    by_cases hn : P n <;> simp [hn, norm_pow]
  have hm := multipliable_one_add_of_summable hs
  simpa only [show (fun n : ℕ => 1 + (if P n then -x ^ (n + 1) else (0 : ℂ))) =
      (fun n : ℕ => if P n then 1 - x ^ (n + 1) else 1) from by
        funext n
        by_cases hn : P n <;> simp [hn, sub_eq_add_neg]] using hm

lemma nt0057_tprod_split_five (f : ℕ → ℂ)
    (hyes : Multipliable (fun n : ℕ => if 5 ∣ n + 1 then f n else 1))
    (hno : Multipliable (fun n : ℕ => if ¬5 ∣ n + 1 then f n else 1)) :
    (∏' n : ℕ, f n) =
      (∏' n : ℕ, if 5 ∣ n + 1 then f n else 1) *
        (∏' n : ℕ, if ¬5 ∣ n + 1 then f n else 1) := by
  rw [← hyes.tprod_mul hno]
  apply tprod_congr
  intro n
  by_cases hn : 5 ∣ n + 1 <;> simp [hn]

lemma nt0057_finprod_multipliable (s : Finset ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ h ∈ s, Multipliable (f h)) :
    Multipliable (fun n : ℕ => ∏ h ∈ s, f h n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih (by intro h hh; exact hf h (Finset.mem_insert_of_mem hh)))

lemma nt0057_finprod_tprod (s : Finset ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ h ∈ s, Multipliable (f h)) :
    (∏ h ∈ s, ∏' n : ℕ, f h n) =
      ∏' n : ℕ, ∏ h ∈ s, f h n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hrest : Multipliable (fun n : ℕ => ∏ h ∈ s, f h n) :=
        nt0057_finprod_multipliable s f
          (by intro h hh; exact hf h (Finset.mem_insert_of_mem hh))
      simp only [Finset.prod_insert ha]
      rw [ih (by intro h hh; exact hf h (Finset.mem_insert_of_mem hh))]
      exact (hf a (Finset.mem_insert_self a s)).tprod_mul hrest |>.symm

lemma nt0057_root_factor_combined (ζ x : ℂ) (hprim : IsPrimitiveRoot ζ 5)
    (n : ℕ) :
    (1 - x ^ n) * (∏ h ∈ Finset.Icc 1 4, (1 - x ^ n * ζ ^ (n * h))) =
      if 5 ∣ n then (1 - x ^ n) ^ 5 else 1 - x ^ (5 * n) := by
  by_cases hn : 5 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    have hz : ζ ^ (5 * k) = 1 := by rw [pow_mul, hprim.pow_eq_one, one_pow]
    simp [Finset.prod_Icc_succ_top, mul_assoc, pow_mul, hprim.pow_eq_one]
    ring
  · have hc : n.Coprime 5 := ((Nat.prime_five.coprime_iff_not_dvd).2 hn).symm
    have hp : IsPrimitiveRoot (ζ ^ n) 5 := hprim.pow_of_coprime n hc
    rw [if_neg hn]
    convert nt0057_fifth_cyclotomic_factor (ζ ^ n) (x ^ n) hp using 1
    · apply congrArg
      apply Finset.prod_congr rfl
      intro h hh
      rw [pow_mul]
    · rw [mul_comm 5 n, pow_mul]

lemma nt0057_euler_root_product (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) *
      (∏ h ∈ Finset.Icc 1 4,
        ∏' n : ℕ, (1 - x ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I / 5) ^ ((n + 1) * h))) =
      ∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5
        else 1 - x ^ (5 * (n + 1)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hp : IsPrimitiveRoot ζ 5 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hζnorm : ‖ζ‖ = 1 := by
    have hn := congrArg norm hp.pow_eq_one
    simp only [norm_pow, norm_one] at hn
    exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by simpa using hn)
  let s := Finset.Icc 1 4
  let f : ℕ → ℕ → ℂ := fun h n => 1 - x ^ (n + 1) * ζ ^ ((n + 1) * h)
  have hfm (h : ℕ) : Multipliable (f h) := by
    have hxn : ‖x * ζ ^ h‖ < 1 := by simpa [norm_mul, hζnorm] using hx
    have ht : (fun n : ℕ => f h n) =
        (fun n : ℕ => 1 - (x * ζ ^ h) ^ (n + 1)) := by
      funext n
      simp only [f, mul_pow, ← pow_mul]
      rw [Nat.mul_comm h (n + 1)]
    change Multipliable (fun n => f h n)
    rw [ht]
    exact nt0057_euler_multipliable hxn
  have hgm : Multipliable (fun n : ℕ => ∏ h ∈ s, f h n) :=
    nt0057_finprod_multipliable s f (by intro h hh; exact hfm h)
  calc
    (∏' n : ℕ, (1 - x ^ (n + 1))) *
        (∏ h ∈ Finset.Icc 1 4, ∏' n : ℕ, (1 - x ^ (n + 1) * ζ ^ ((n + 1) * h))) =
        ∏' n : ℕ, (1 - x ^ (n + 1)) * (∏ h ∈ s, f h n) := by
          rw [nt0057_finprod_tprod s f (by intro h hh; exact hfm h)]
          exact (nt0057_euler_multipliable hx).tprod_mul hgm |>.symm
    _ = ∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5
          else 1 - x ^ (5 * (n + 1)) := by
          apply tprod_congr
          intro n
          exact nt0057_root_factor_combined ζ x hp (n + 1)

lemma nt0057_euler_root_product_cross (x : ℂ) (hx : ‖x‖ < 1) :
    ((∏' n : ℕ, (1 - x ^ (n + 1))) *
      (∏ h ∈ Finset.Icc 1 4,
        ∏' n : ℕ, (1 - x ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I / 5) ^ ((n + 1) * h)))) *
      (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6 := by
  have hx5 : ‖x ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hx25 : ‖x ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  let fy : ℕ → ℂ := fun n => 1 - (x ^ 5) ^ (n + 1)
  let y : ℕ → ℂ := fun n => if 5 ∣ n + 1 then fy n else 1
  let z : ℕ → ℂ := fun n => if ¬5 ∣ n + 1 then fy n else 1
  have hym : Multipliable y := nt0057_euler_filtered_multipliable hx5 _
  have hzm : Multipliable z := nt0057_euler_filtered_multipliable hx5 _
  have hy : (∏' n, y n) = ∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1)) := by
    change (∏' n : ℕ, if 5 ∣ n + 1 then 1 - (x ^ 5) ^ (n + 1) else 1) = _
    rw [nt0057_tprod_divisible_five (fun j => 1 - (x ^ 5) ^ j)]
    exact tprod_congr (fun n => by
      congr 1
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega)
  have hsplit : (∏' n : ℕ, fy n) = (∏' n, y n) * (∏' n, z n) :=
    nt0057_tprod_split_five fy hym hzm
  let a : ℕ → ℂ := fun n => if 5 ∣ n + 1 then 1 - x ^ (n + 1) else 1
  have ham : Multipliable a := nt0057_euler_filtered_multipliable hx _
  have ha :
      (∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5 else 1) =
        (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 := by
    have ht :
        (fun n : ℕ => if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5 else 1) =
          (fun n => a n ^ 5) := by
      funext n
      by_cases hn : 5 ∣ n + 1 <;> simp [a, hn]
    rw [ht, ham.tprod_pow]
    congr 1
    change (∏' n : ℕ, if 5 ∣ n + 1 then 1 - x ^ (n + 1) else 1) = _
    rw [nt0057_tprod_divisible_five (fun j => 1 - x ^ j)]
    exact tprod_congr (fun n => by
      congr 1
      rw [← pow_mul])
  have hcombined :
      (∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5
        else 1 - x ^ (5 * (n + 1))) =
      (∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5 else 1) *
        (∏' n, z n) := by
    have hm : Multipliable
        (fun n : ℕ => if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5 else 1) := by
      convert ham.pow 5 using 1
      funext n
      by_cases hn : 5 ∣ n + 1 <;> simp [a, hn]
    rw [← hm.tprod_mul hzm]
    apply tprod_congr
    intro n
    by_cases hn : 5 ∣ n + 1 <;> simp [hn, z, fy, pow_mul]
  have hroot := nt0057_euler_root_product x hx
  calc
    _ = (∏' n : ℕ, if 5 ∣ n + 1 then (1 - x ^ (n + 1)) ^ 5
        else 1 - x ^ (5 * (n + 1))) *
        (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) := by
          exact congrArg (fun v : ℂ => v * (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1)))) hroot
    _ = (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 *
        ((∏' n, z n) * (∏' n, y n)) := by rw [hcombined, ha, ← hy]; ring
    _ = _ := by
      rw [mul_comm (∏' n, z n) (∏' n, y n), ← hsplit]
      change (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 *
        (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) =
          (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6
      ring

lemma nt0057_root_filter (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (n : ℕ) :
    (∑ j ∈ Finset.range 5, ζ ^ (j * (n + 1))) =
      if n % 5 = 4 then (5 : ℂ) else 0 := by
  by_cases hn : 5 ∣ n + 1
  · have hz : ζ ^ (n + 1) = 1 := by
      obtain ⟨k, hk⟩ := hn
      rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
    have hr : n % 5 = 4 := by omega
    rw [if_pos hr]
    calc
      _ = ∑ j ∈ Finset.range 5, (ζ ^ (n + 1)) ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul, mul_comm]
      _ = 5 := by simp [hz]
  · have hc : (n + 1).Coprime 5 :=
      ((Nat.prime_five.coprime_iff_not_dvd).2 hn).symm
    have hp : IsPrimitiveRoot (ζ ^ (n + 1)) 5 := hζ.pow_of_coprime (n + 1) hc
    have hr : n % 5 ≠ 4 := by omega
    rw [if_neg hr]
    simpa only [← pow_mul, mul_comm] using hp.geom_sum_eq_zero (by norm_num : 1 < 5)

lemma nt0057_series_filter (a : ℕ → ℂ) (x ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ 5)
    (ha : ∀ j ∈ Finset.range 5, Summable (fun n => a n * (ζ ^ j * x) ^ n)) :
    (∑ j ∈ Finset.range 5, ζ ^ j *
      (∑' n : ℕ, a n * (ζ ^ j * x) ^ n)) =
      5 * (∑' n : ℕ, (if n % 5 = 4 then a n else 0) * x ^ n) := by
  have hs (j : ℕ) (hj : j ∈ Finset.range 5) :
      Summable (fun n => ζ ^ j * (a n * (ζ ^ j * x) ^ n)) :=
    (ha j hj).mul_left _
  calc
    _ = ∑ j ∈ Finset.range 5,
        (∑' n : ℕ, ζ ^ j * (a n * (ζ ^ j * x) ^ n)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [tsum_mul_left]
    _ = ∑' n : ℕ, ∑ j ∈ Finset.range 5,
        ζ ^ j * (a n * (ζ ^ j * x) ^ n) := by
          rw [Summable.tsum_finsetSum (fun j hj => hs j hj)]
    _ = ∑' n : ℕ, (5 : ℂ) * ((if n % 5 = 4 then a n else 0) * x ^ n) := by
          apply tsum_congr
          intro n
          calc
            (∑ j ∈ Finset.range 5, ζ ^ j * (a n * (ζ ^ j * x) ^ n)) =
                a n * x ^ n * (∑ j ∈ Finset.range 5, ζ ^ (j * (n + 1))) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [mul_pow]
                  ring_nf
            _ = _ := by rw [nt0057_root_filter ζ hζ n]; split_ifs <;> ring
    _ = _ := by rw [tsum_mul_left]

lemma nt0057_series_residue_four (a : ℕ → ℂ) (x : ℂ) :
    (∑' n : ℕ, (if n % 5 = 4 then a n else 0) * x ^ n) =
      ∑' m : ℕ, a (5 * m + 4) * x ^ (5 * m + 4) := by
  let f : ℕ → ℂ := fun n => (if n % 5 = 4 then a n else 0) * x ^ n
  let g : ℕ → ℂ := fun m => a (5 * m + 4) * x ^ (5 * m + 4)
  change (∑' n, f n) = ∑' m, g m
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun m : Function.support g => 5 * m.1 + 4) ?_ ?_ ?_
  · intro m k hmk
    apply Subtype.ext
    dsimp at hmk
    omega
  · intro n hn
    have hr : n % 5 = 4 := by
      by_contra hh
      exact hn (by simp [f, hh])
    refine ⟨⟨n / 5, ?_⟩, ?_⟩
    · change g (n / 5) ≠ 0
      have heq : 5 * (n / 5) + 4 = n := by omega
      simpa [g, heq, f, hr] using hn
    · dsimp
      omega
  · intro m
    simp [f, g]








open scoped BigOperators
open scoped PowerSeries.WithPiTopology

/-! ### Exercise 14.13 -/
namespace Apostol_Ch14_Ex13

/-- The unrestricted partition function `p(n) = #(Nat.Partition n)`. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private def pentA (k : ℕ) := k * (3 * k + 1) / 2
private def pentB (k : ℕ) := (k + 1) * (3 * k + 2) / 2

private lemma pentA_residue (k : ℕ) :
    pentA k % 5 = 0 ∨ pentA k % 5 = 1 ∨ pentA k % 5 = 2 := by
  have hpar : (k * (3 * k + 1)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod]
    have hk : k % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases hv : k % 2 <;> simp_all [Nat.mul_mod]
  have hdouble : 2 * pentA k = k * (3 * k + 1) := by
    unfold pentA
    omega
  have hmod := congrArg (fun z : ℕ => z % 5) hdouble
  dsimp only at hmod
  rw [Nat.mul_mod 2 (pentA k) 5, Nat.mul_mod k (3 * k + 1) 5,
    Nat.add_mod, Nat.mul_mod 3 k 5] at hmod
  have hk : k % 5 < 5 := Nat.mod_lt _ (by omega)
  interval_cases hv : k % 5 <;> norm_num at hmod ⊢ <;> omega

private lemma pentB_residue (k : ℕ) :
    pentB k % 5 = 0 ∨ pentB k % 5 = 1 ∨ pentB k % 5 = 2 := by
  have hpar : ((k + 1) * (3 * k + 2)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod, Nat.mul_mod]
    have hk : k % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases hv : k % 2 <;> simp_all [Nat.mul_mod]
  have hdouble : 2 * pentB k = (k + 1) * (3 * k + 2) := by
    unfold pentB
    omega
  have hmod := congrArg (fun z : ℕ => z % 5) hdouble
  dsimp only at hmod
  rw [Nat.mul_mod 2 (pentB k) 5, Nat.mul_mod (k + 1) (3 * k + 2) 5,
    Nat.add_mod k 1 5, Nat.add_mod (3 * k) 2 5, Nat.mul_mod 3 k 5] at hmod
  have hk : k % 5 < 5 := Nat.mod_lt _ (by omega)
  interval_cases hv : k % 5 <;> norm_num at hmod ⊢ <;> omega

private noncomputable def pentCoeffA (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ)

private noncomputable def pentCoeffB (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ)

private lemma pentCoeffA_support (n : ℕ)
    (hn : n % 5 ≠ 0 ∧ n % 5 ≠ 1 ∧ n % 5 ≠ 2) : pentCoeffA n = 0 := by
  have hEmpty : IsEmpty {k : ℕ // pentA k = n} := ⟨fun k => by
    rcases pentA_residue k with h | h | h
    · exact hn.1 (k.property ▸ h)
    · exact hn.2.1 (k.property ▸ h)
    · exact hn.2.2 (k.property ▸ h)⟩
  simp [pentCoeffA]

private lemma pentCoeffB_support (n : ℕ)
    (hn : n % 5 ≠ 0 ∧ n % 5 ≠ 1 ∧ n % 5 ≠ 2) : pentCoeffB n = 0 := by
  have hEmpty : IsEmpty {k : ℕ // pentB k = n} := ⟨fun k => by
    rcases pentB_residue k with h | h | h
    · exact hn.1 (k.property ▸ h)
    · exact hn.2.1 (k.property ▸ h)
    · exact hn.2.2 (k.property ▸ h)⟩
  simp [pentCoeffB]

private lemma pentA_summable {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ k * x ^ pentA k) := by
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (norm_nonneg x) _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  apply pow_le_pow_of_le_one (norm_nonneg x) hx.le
  unfold pentA
  by_cases hk : k = 0
  · subst k; simp
  · rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith [Nat.zero_lt_of_ne_zero hk]

private lemma pentB_summable {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ k * x ^ pentB k) := by
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (norm_nonneg x) _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  apply pow_le_pow_of_le_one (norm_nonneg x) hx.le
  unfold pentB
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

private lemma pentCoeffA_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => pentCoeffA n * x ^ n)
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentA k) := by
  have hf := (pentA_summable hx).hasSum.tsum_fiberwise pentA
  have hinner (n : ℕ) :
      (∑' k : {k : ℕ // pentA k ∈ ({n} : Set ℕ)},
          (-1 : ℂ) ^ (k : ℕ) * x ^ pentA k) = pentCoeffA n * x ^ n := by
    simp only [Set.mem_singleton_iff] at *
    simp_rw [show ∀ k : {k : ℕ // pentA k = n},
      (-1 : ℂ) ^ (k : ℕ) * x ^ pentA k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
        fun k => by rw [k.property]]
    change (∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n) =
      (∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n
    exact tsum_mul_right
  exact hf.congr_fun (fun n => (hinner n).symm)

private lemma pentCoeffB_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => pentCoeffB n * x ^ n)
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentB k) := by
  have hf := (pentB_summable hx).hasSum.tsum_fiberwise pentB
  have hinner (n : ℕ) :
      (∑' k : {k : ℕ // pentB k ∈ ({n} : Set ℕ)},
          (-1 : ℂ) ^ (k : ℕ) * x ^ pentB k) = pentCoeffB n * x ^ n := by
    simp only [Set.mem_singleton_iff] at *
    simp_rw [show ∀ k : {k : ℕ // pentB k = n},
      (-1 : ℂ) ^ (k : ℕ) * x ^ pentB k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
        fun k => by rw [k.property]]
    change (∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n) =
      (∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n
    exact tsum_mul_right
  exact hf.congr_fun (fun n => (hinner n).symm)

/-- Exercise 13(a).  Using Euler's pentagonal number theorem, `φ(x) = ∏(1-xⁿ)`
is a sum of three power series `φ = I₀ + I₁ + I₂`, where `Iₖ` is of *type `k`
mod `5`* (only exponents `≡ k (mod 5)` carry nonzero coefficients).

We state the existence of such coefficient sequences `I₀, I₁, I₂` whose support
lies in the respective residue classes mod `5` and whose pointwise sum is the
coefficient sequence of `φ(x) = ∏_{n=1}^∞ (1 - xⁿ)`.

In LaTeX:
`\varphi(x)=\prod_{n=1}^{\infty}(1-x^{n}) = I_{0}+I_{1}+I_{2}`,
with `I_{k}` of type `k` mod `5`.

(Apostol Ch.14, Ex. 13a) -/
theorem statement_a :
    ∃ I₀ I₁ I₂ : ℕ → ℂ,
      (∀ n, n % 5 ≠ 0 → I₀ n = 0) ∧
      (∀ n, n % 5 ≠ 1 → I₁ n = 0) ∧
      (∀ n, n % 5 ≠ 2 → I₂ n = 0) ∧
      (∀ x : ℂ, ‖x‖ < 1 →
        (∏' n : ℕ, (1 - x ^ (n + 1))) =
          ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) := by
  let C : ℕ → ℂ := fun n => pentCoeffA n - pentCoeffB n
  refine ⟨(fun n => if n % 5 = 0 then C n else 0),
    (fun n => if n % 5 = 1 then C n else 0),
    (fun n => if n % 5 = 2 then C n else 0), ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp [hn]
  · intro n hn
    simp [hn]
  · intro n hn
    simp [hn]
  · intro x hx
    have hmask (n : ℕ) :
        (if n % 5 = 0 then C n else 0) +
        (if n % 5 = 1 then C n else 0) +
        (if n % 5 = 2 then C n else 0) = C n := by
      by_cases h0 : n % 5 = 0
      · have h1 : n % 5 ≠ 1 := by omega
        have h2 : n % 5 ≠ 2 := by omega
        simp [h0, h1, h2]
      by_cases h1 : n % 5 = 1
      · have h2 : n % 5 ≠ 2 := by omega
        simp [h0, h1, h2]
      by_cases h2 : n % 5 = 2
      · simp [h0, h1, h2]
      · have ha := pentCoeffA_support n ⟨h0, h1, h2⟩
        have hb := pentCoeffB_support n ⟨h0, h1, h2⟩
        simp [h0, h1, h2, C, ha, hb]
    have ha := pentCoeffA_hasSum hx
    have hb := pentCoeffB_hasSum hx
    calc
      (∏' n : ℕ, (1 - x ^ (n + 1))) =
          ∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ pentA k - x ^ pentB k) := by
            simpa only [pentA, pentB] using pentagonalNumberTheorem_complex hx
      _ = (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentA k) -
          (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentB k) := by
            simp_rw [mul_sub]
            exact (pentA_summable hx).tsum_sub (pentB_summable hx)
      _ = (∑' n : ℕ, pentCoeffA n * x ^ n) -
          (∑' n : ℕ, pentCoeffB n * x ^ n) := by rw [ha.tsum_eq, hb.tsum_eq]
      _ = ∑' n : ℕ, (pentCoeffA n - pentCoeffB n) * x ^ n := by
            rw [← ha.summable.tsum_sub hb.summable]
            apply tsum_congr
            intro n
            ring
      _ = ∑' n : ℕ,
          ((if n % 5 = 0 then C n else 0) +
            (if n % 5 = 1 then C n else 0) +
            (if n % 5 = 2 then C n else 0)) * x ^ n := by
              apply tsum_congr
              intro n
              rw [hmask]

private lemma euler_ne_zero {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -x ^ (n + 1))
  · intro n
    have hp : ‖x ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
    intro heq
    have heq' : x ^ (n + 1) = 1 := by
      have hsub : 1 - x ^ (n + 1) = 0 := by simpa only [sub_eq_add_neg] using heq
      exact (sub_eq_zero.mp hsub).symm
    have := congrArg norm heq'
    simp only [norm_one] at this
    exact (ne_of_lt hp) this
  · simpa [norm_neg, norm_pow, summable_nat_add_iff 1] using
      (summable_geometric_of_lt_one (norm_nonneg x) hx)

private lemma summable_decomposition (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n)
    {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n => I₀ n * x ^ n) ∧
    Summable (fun n => I₁ n * x ^ n) ∧
    Summable (fun n => I₂ n * x ^ n) := by
  have hs : Summable (fun n : ℕ => (I₀ n + I₁ n + I₂ n) * x ^ n) := by
    by_contra hn
    have hh := h x hx
    rw [tsum_eq_zero_of_not_summable hn] at hh
    exact euler_ne_zero hx hh
  constructor
  · have heq : (fun n : ℕ => I₀ n * x ^ n) =
        {n : ℕ | n % 5 = 0}.indicator
          (fun n => (I₀ n + I₁ n + I₂ n) * x ^ n) := by
      funext n
      by_cases hn : n % 5 = 0
      · have h1 : n % 5 ≠ 1 := by omega
        have h2 : n % 5 ≠ 2 := by omega
        simp [Set.indicator, hn, hI₁ n h1, hI₂ n h2]
      · simp [Set.indicator, hn, hI₀ n hn]
    rw [heq]
    exact hs.indicator _
  constructor
  · have heq : (fun n : ℕ => I₁ n * x ^ n) =
        {n : ℕ | n % 5 = 1}.indicator
          (fun n => (I₀ n + I₁ n + I₂ n) * x ^ n) := by
      funext n
      by_cases hn : n % 5 = 1
      · have h0 : n % 5 ≠ 0 := by omega
        have h2 : n % 5 ≠ 2 := by omega
        simp [Set.indicator, hn, hI₀ n h0, hI₂ n h2]
      · simp [Set.indicator, hn, hI₁ n hn]
    rw [heq]
    exact hs.indicator _
  · have heq : (fun n : ℕ => I₂ n * x ^ n) =
        {n : ℕ | n % 5 = 2}.indicator
          (fun n => (I₀ n + I₁ n + I₂ n) * x ^ n) := by
      funext n
      by_cases hn : n % 5 = 2
      · have h0 : n % 5 ≠ 0 := by omega
        have h1 : n % 5 ≠ 1 := by omega
        simp [Set.indicator, hn, hI₀ n h0, hI₁ n h1]
      · simp [Set.indicator, hn, hI₂ n hn]
    rw [heq]
    exact hs.indicator _

private lemma fifth_root_pow_five :
    Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 = 1 := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 1 <;> push_cast <;> ring

private lemma fifth_root_norm :
    ‖Complex.exp (2 * Real.pi * Complex.I / 5)‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 5) using 1 <;> push_cast <;> ring

private lemma fifth_root_pow_mod (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / 5) ^ n =
      Complex.exp (2 * Real.pi * Complex.I / 5) ^ (n % 5) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ : ζ ^ 5 = 1 := fifth_root_pow_five
  calc
    ζ ^ n = ζ ^ (n % 5 + 5 * (n / 5)) := by congr 1; omega
    _ = ζ ^ (n % 5) := by rw [pow_add, pow_mul, hζ]; simp

/- The next identity follows the proof in Weiyi Wang's
   PentagonalNumberTheorem/Partition.lean (Apache License 2.0). -/
private lemma partition_series_mul_euler :
    (PowerSeries.mk fun n => (p n : ℂ)) *
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) = 1 := by
  open scoped PowerSeries.WithPiTopology in
  have hprod : HasProd
      (fun i : ℕ => ∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j))
      (PowerSeries.mk fun n => (p n : ℂ)) := by
    convert Nat.Partition.hasProd_powerSeriesMk_card_restricted ℂ (fun _ => True) using 1
    simp [Nat.Partition.restricted, p]
  open scoped PowerSeries.WithPiTopology in
  rw [← hprod.tprod_eq]
  open scoped PowerSeries.WithPiTopology in
  rw [← hprod.multipliable.tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ)]
  simp [pow_mul, PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero]

/-- Exercise 13(b).  Let `α = e^{2πi/5}`.  Then
`∏_{h=1}^4 ∏_{n=1}^∞ (1 - xⁿ α^{nh}) = ∏_{h=1}^4 (I₀ + I₁ αʰ + I₂ α^{2h})`,
where `I₀, I₁, I₂` are the type-`k`-mod-`5` series of part (a) (so `∑ Iₖ n xⁿ`
is the `k`-component of `φ(x)`).

In LaTeX (with `α = e^{2πi/5}`):
`\prod_{h=1}^{4}\prod_{n=1}^{\infty}(1-x^{n}\alpha^{nh})
   = \prod_{h=1}^{4}(I_{0}+I_{1}\alpha^{h}+I_{2}\alpha^{2h})`,

read as the identity of analytic functions of `x` (`|x|<1`), where on the right
each `Iₖ` denotes the power series `∑_{n} Iₖ(n) xⁿ`.

(Apostol Ch.14, Ex. 13b) -/
theorem statement_b (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) :
    ∀ x : ℂ, ‖x‖ < 1 →
      (∏ h ∈ Finset.Icc 1 4,
          ∏' n : ℕ, (1 - x ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I / 5) ^ ((n + 1) * h))) =
        ∏ h ∈ Finset.Icc 1 4,
          ((∑' n : ℕ, I₀ n * x ^ n) +
            (∑' n : ℕ, I₁ n * x ^ n) * Complex.exp (2 * Real.pi * Complex.I / 5) ^ h +
            (∑' n : ℕ, I₂ n * x ^ n) * Complex.exp (2 * Real.pi * Complex.I / 5) ^ (2 * h)) := by
  intro x hx
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζnorm : ‖ζ‖ = 1 := fifth_root_norm
  obtain ⟨hs₀, hs₁, hs₂⟩ := summable_decomposition I₀ I₁ I₂ hI₀ hI₁ hI₂ h hx
  apply Finset.prod_congr rfl
  intro j hj
  have hy : ‖x * ζ ^ j‖ < 1 := by simpa [norm_mul, hζnorm] using hx
  have hpow (n : ℕ) : ζ ^ (n * j) = ζ ^ ((n % 5) * j) := by
    calc
      ζ ^ (n * j) = (ζ ^ n) ^ j := pow_mul ζ n j
      _ = (ζ ^ (n % 5)) ^ j := by rw [fifth_root_pow_mod]
      _ = ζ ^ ((n % 5) * j) := (pow_mul ζ (n % 5) j).symm
  have hterm (n : ℕ) :
      (I₀ n + I₁ n + I₂ n) * (x * ζ ^ j) ^ n =
        I₀ n * x ^ n + (I₁ n * x ^ n) * ζ ^ j +
          (I₂ n * x ^ n) * ζ ^ (2 * j) := by
    rw [mul_pow, ← pow_mul, hpow]
    have hn : n % 5 < 5 := Nat.mod_lt _ (by omega)
    interval_cases hr : n % 5 <;>
      simp_all [hI₀ n, hI₁ n, hI₂ n, mul_assoc, mul_left_comm, mul_comm]
  calc
    (∏' n : ℕ, (1 - x ^ (n + 1) * ζ ^ ((n + 1) * j))) =
        ∏' n : ℕ, (1 - (x * ζ ^ j) ^ (n + 1)) := by
          apply tprod_congr
          intro n
          rw [mul_pow, ← pow_mul, Nat.mul_comm j (n + 1)]
    _ = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * (x * ζ ^ j) ^ n := h _ hy
    _ = ∑' n : ℕ, (I₀ n * x ^ n + (I₁ n * x ^ n) * ζ ^ j +
          (I₂ n * x ^ n) * ζ ^ (2 * j)) := tsum_congr hterm
    _ = (∑' n : ℕ, I₀ n * x ^ n) +
          (∑' n : ℕ, I₁ n * x ^ n) * ζ ^ j +
          (∑' n : ℕ, I₂ n * x ^ n) * ζ ^ (2 * j) := by
            rw [(hs₀.add (hs₁.mul_right _)).tsum_add (hs₂.mul_right _),
              hs₀.tsum_add (hs₁.mul_right _), tsum_mul_right, tsum_mul_right]

/-- The formal power series product on the right side of part (b). -/
noncomputable def componentProduct (I₀ I₁ I₂ : ℕ → ℂ) : PowerSeries ℂ :=
  ∏ h ∈ Finset.Icc 1 4,
    (PowerSeries.mk I₀ +
      PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I / 5) ^ h) * PowerSeries.mk I₁ +
      PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I / 5) ^ (2 * h)) * PowerSeries.mk I₂)

/-- The type-4 component of precisely the product in part (b). -/
noncomputable def V4 (I₀ I₁ I₂ : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n % 5 = 4 then PowerSeries.coeff n (componentProduct I₀ I₁ I₂) else 0

/-- Exercise 13(c), Apostol p.328. The generating function of p(5m+4)
is V₄(x) φ(x²⁵)/φ(x⁵)⁶, with V₄ the type-4 component of the product from (b).
The input series are exactly an Euler-product decomposition from (a), and V₄
is constructed from their actual formal-series product, not freely chosen. -/
theorem statement_c (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) = ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n) :
    (∀ n, n % 5 ≠ 4 → V4 I₀ I₁ I₂ n = 0) ∧
    (∀ x : ℂ, ‖x‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        (∑' n : ℕ, V4 I₀ I₁ I₂ n * x ^ n) *
          ((∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) /
            (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6)) := by
  constructor
  · intro n hn
    simp [V4, hn]
  · intro x hx
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let φ : ℂ → ℂ := fun y => ∏' n : ℕ, (1 - y ^ (n + 1))
    let F : ℂ → ℂ := fun y =>
      ∑' n : ℕ, PowerSeries.coeff n (componentProduct I₀ I₁ I₂) * y ^ n
    let R : ℂ → ℂ := fun y => φ (y ^ 25) / φ (y ^ 5) ^ 6
    have hprim : IsPrimitiveRoot ζ 5 := by
      simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
    have hznorm : ‖ζ‖ = 1 := by
      simpa [ζ] using fifth_root_norm
    have hpoint (y : ℂ) (hy : ‖y‖ < 1) :
        (∑' n : ℕ, (p n : ℂ) * y ^ n) = F y * R y := by
      have hy5 : ‖y ^ 5‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
      have hA : φ y ≠ 0 := euler_ne_zero hy
      have hB : φ (y ^ 5) ≠ 0 := euler_ne_zero hy5
      have hs := summable_decomposition I₀ I₁ I₂ hI₀ hI₁ hI₂ h hy
      have hF := nt0057_component_product_eval I₀ I₁ I₂ y ζ hs.1 hs.2.1 hs.2.2
      have hQ := statement_b I₀ I₁ I₂ hI₀ hI₁ hI₂ h y hy
      have hcross := nt0057_euler_root_product_cross y hy
      have hp := (nt0057_partition_series_eq_inv hy).2
      change (∑' n : ℕ, (p n : ℂ) * y ^ n) = _ at hp
      change _ = (φ y)⁻¹ at hp
      rw [hp]
      have hFQ : F y = ∏ j ∈ Finset.Icc 1 4,
          ∏' n : ℕ, (1 - y ^ (n + 1) * ζ ^ ((n + 1) * j)) := by
        exact hF.2.trans hQ.symm
      rw [hFQ]
      change (φ y)⁻¹ =
        (∏ j ∈ Finset.Icc 1 4, ∏' n : ℕ,
            (1 - y ^ (n + 1) * ζ ^ ((n + 1) * j))) *
          (φ (y ^ 25) / φ (y ^ 5) ^ 6)
      change φ y *
        (∏ j ∈ Finset.Icc 1 4, ∏' n : ℕ,
          (1 - y ^ (n + 1) * ζ ^ ((n + 1) * j))) * φ (y ^ 25) =
          φ (y ^ 5) ^ 6 at hcross
      rw [← mul_div_assoc, div_eq_mul_inv]
      apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 6 hB)).2
      rw [inv_mul_eq_div, div_eq_iff hA]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hcross.symm
    have hrot (j : ℕ) : ‖ζ ^ j * x‖ < 1 := by
      simpa [norm_mul, hznorm] using hx
    have hRrot (j : ℕ) : R (ζ ^ j * x) = R x := by
      have h5 : (ζ ^ j * x) ^ 5 = x ^ 5 := by
        rw [mul_pow, ← pow_mul, mul_comm j 5, pow_mul, hprim.pow_eq_one]
        simp
      have h25 : (ζ ^ j * x) ^ 25 = x ^ 25 := by
        have hh : 25 = 5 * 5 := by norm_num
        rw [hh, pow_mul, h5, ← pow_mul, ← hh]
      simp only [R, h5, h25]
    have hPsum (j : ℕ) (hj : j ∈ Finset.range 5) :
        Summable (fun n : ℕ => (p n : ℂ) * (ζ ^ j * x) ^ n) := by
      simpa [p] using (nt0057_partition_series_eq_inv (hrot j)).1
    have hFsum (j : ℕ) (hj : j ∈ Finset.range 5) :
        Summable (fun n : ℕ =>
          PowerSeries.coeff n (componentProduct I₀ I₁ I₂) * (ζ ^ j * x) ^ n) := by
      have hs := summable_decomposition I₀ I₁ I₂ hI₀ hI₁ hI₂ h (hrot j)
      simpa only [componentProduct, ζ] using
        (nt0057_component_product_eval I₀ I₁ I₂ (ζ ^ j * x) ζ
          hs.1 hs.2.1 hs.2.2).1
    have havg :
        (∑ j ∈ Finset.range 5, ζ ^ j *
          (∑' n : ℕ, (p n : ℂ) * (ζ ^ j * x) ^ n)) =
        (∑ j ∈ Finset.range 5, ζ ^ j *
          (∑' n : ℕ, PowerSeries.coeff n (componentProduct I₀ I₁ I₂) *
            (ζ ^ j * x) ^ n)) * R x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hpoint (ζ ^ j * x) (hrot j), hRrot]
      simp only [F]
      ring
    have hPf := nt0057_series_filter (fun n => (p n : ℂ)) x ζ hprim hPsum
    have hFf := nt0057_series_filter
      (fun n => PowerSeries.coeff n (componentProduct I₀ I₁ I₂)) x ζ hprim hFsum
    rw [hPf, hFf] at havg
    have hcancel :
        (∑' n : ℕ, (if n % 5 = 4 then (p n : ℂ) else 0) * x ^ n) =
          (∑' n : ℕ, (if n % 5 = 4 then
            PowerSeries.coeff n (componentProduct I₀ I₁ I₂) else 0) * x ^ n) * R x := by
      apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
      simpa only [mul_assoc] using havg
    rw [nt0057_series_residue_four (fun n => (p n : ℂ)) x] at hcancel
    simpa only [V4, R, φ] using hcancel

end Apostol_Ch14_Ex13

#print axioms Apostol_Ch14_Ex13.statement_a
#print axioms Apostol_Ch14_Ex13.statement_b
#print axioms Apostol_Ch14_Ex13.statement_c
