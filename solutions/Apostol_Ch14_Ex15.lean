/- @problem
id:          NT-0058
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex15.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/67
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-! ### Exercise 14.15 -/


/- Source: .workspace/tmp/NT0058-AtlasDeps/NT0058PentagonalBasic.lean -/

/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/


/-!
# Pentagonal numbers

This file introduces (generalized) pentagonal numbers $k(3k-1)/2$ for integer $k$.

Some sources, such as A001318 in the OEIS, order generalized pentagonal numbers by indices
$k = 0, 1, -1, 2, -2, \cdots$ to form a strictly monotone sequence. This file doesn't follow this
convention, but implicitly shows the monotonicity in `pentagonal_lt_pentagonal_neg` and
`pentagonal_neg_lt_pentagonal_add_one`.

## Main definitions

* `pentagonal`: pentagonal numbers as a function `ℤ → ℕ`.

## References

* https://en.wikipedia.org/wiki/Pentagonal_number
-/

public section

/-- Pentagonal numbers $k(3k-1)/2$ for integer $k$. -/
def pentagonal (k : ℤ) : ℕ := (k * (3 * k - 1) / 2).toNat

theorem pentagonal_def (k : ℤ) : pentagonal k = (k * (3 * k - 1) / 2).toNat := by rfl

theorem pentagonal_neg (k : ℤ) : pentagonal (-k) = (k * (3 * k + 1) / 2).toNat := by
  grind [pentagonal_def]

theorem natCast_pentagonal (k : ℤ) : (pentagonal k : ℤ) = k * (3 * k - 1) / 2 := by
  rcases k with (_ | _) | _ <;> grind [pentagonal_def]

theorem two_mul_natCast_pentagonal (k : ℤ) : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := by
  rw [natCast_pentagonal]
  exact Int.two_mul_ediv_two_of_even (by grind)

theorem two_mul_natCast_pentagonal_neg (k : ℤ) : 2 * (pentagonal (-k) : ℤ) = k * (3 * k + 1) := by
  grind [two_mul_natCast_pentagonal]

theorem pentagonal_injective : Function.Injective pentagonal := by
  intro x y h
  replace h : (3 * (x + y) - 1) * (x - y) = 0 := by grind [two_mul_natCast_pentagonal]
  cases mul_eq_zero.mp h <;> grind

@[simp]
theorem pentagonal_inj {x y : ℤ} : pentagonal x = pentagonal y ↔ x = y :=
  pentagonal_injective.eq_iff

theorem pentagonal_lt_pentagonal_neg {k : ℤ} (h : 0 < k) : pentagonal k < pentagonal (-k) := by
  grind [natCast_pentagonal]

theorem pentagonal_neg_lt_pentagonal_add_one {k : ℤ} (h : 0 ≤ k) :
    pentagonal (-k) < pentagonal (k + 1) := by
  grind [natCast_pentagonal]

theorem pentagonal_strictMonoOn : StrictMonoOn pentagonal (Set.Ici 0) := by
  apply strictMonoOn_of_lt_add_one Set.ordConnected_Ici
  grind [natCast_pentagonal]

theorem pentagonal_strictAntiOn : StrictAntiOn pentagonal (Set.Iic 0) := by
  apply strictAntiOn_of_add_one_lt Set.ordConnected_Iic
  grind [natCast_pentagonal]


end


/- Source: .workspace/tmp/NT0058-AtlasDeps/NT0058PentagonalRing.lean -/

/-
Copyright (c) 2025 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/


/-!
# Pentagonal number theorem

This is an intermediate file that proves the pentagonal number theorem in a general topological ring
modulo summability and multipliability. The complete proof for formal power series is in
`Mathlib/RingTheory/PowerSeries/Pentagonal.lean`. For normed ring, the proof is in
`Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean`. For a normed ring, the proof is in
`Mathlib/Combinatorics/Enumerative/Pentagonal/EulerFunction.lean`.

## Declarations

* `Pentagonal.tprod_one_sub_pow`: pentagonal number theorem with a few summability and
  multipliability assumptions.

## References

https://math.stackexchange.com/questions/55738/how-to-prove-eulers-pentagonal-theorem-some-hints-will-help

-/

namespace Pentagonal
open Filter

open scoped Topology
variable {R : Type*} [CommRing R]

/--
We define an auxiliary sequence

$$ a_{k, n} = x^{(k+1)n} \prod_{i=0}^{n} (1 - x^{k + i + 1}) $$

We will also use its sum

$$ A_k = \sum_{n=0}^{\infty} a_{k, n} $$ -/
def powMulProdOneSubPow (k n : ℕ) (x : R) : R :=
  x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))

/-- And a second auxiliary sequence

$$ b_{k, n} = x^{(k+1)n} (x^{2k + n + 3} - 1) \prod_{i=0}^{n-1} (1 - x^{k + i + 2}) $$ -/
def aux (k n : ℕ) (x : R) : R :=
  x ^ ((k + 1) * n) * (x ^ (2 * k + n + 3) - 1) * ∏ i ∈ Finset.range n, (1 - x ^ (k + i + 2))

/-- `powMulProdOneSubPow` and `aux` have relation

$$ a_{k,n} + x^{3k + 5}a_{k + 1, n} = b_{k, n+1} - b_{k, n} $$ -/
theorem aux_sub_aux (k n : ℕ) (x : R) :
    powMulProdOneSubPow k n x + x ^ (3 * k + 5) * powMulProdOneSubPow (k + 1) n x =
    aux k (n + 1) x - aux k n x := by
  simp_rw [aux, Finset.prod_range_succ, powMulProdOneSubPow]
  rw [Finset.prod_range_succ', Finset.prod_range_succ]
  ring_nf

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- By summing with telescoping, we get a recurrence formula for $A$

$$ A_k = 1 - x^{2k + 3} - x^{3k + 5}A_{k + 1} $$
-/
theorem tsum_powMulProdOneSubPow (k : ℕ) {x : R} (hx : IsTopologicallyNilpotent x)
    (hsum : ∀ k, Summable (powMulProdOneSubPow k · x))
    (h : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1))) :
    ∑' n, powMulProdOneSubPow k n x =
      1 - x ^ (2 * k + 3) - x ^ (3 * k + 5) * ∑' n, powMulProdOneSubPow (k + 1) n x := by
  rw [eq_sub_iff_add_eq, show 1 - x ^ (2 * k + 3) = 0 - aux k 0 x by simp [aux]]
  rw [← (hsum _).tsum_mul_left, ← (hsum _).tsum_add ((hsum _).mul_left _)]
  apply HasSum.tsum_eq
  rw [((hsum _).add ((hsum _).mul_left _)).hasSum_iff_tendsto_nat]
  simp_rw [aux_sub_aux, Finset.sum_range_sub (aux k · x)]
  apply Tendsto.sub_const
  rw [show 𝓝 0 = 𝓝 (0 * (0 - 1) * ∏' i, (1 - x ^ (k + i + 2))) by simp]
  refine (Tendsto.mul ?_ ?_).mul ?_
  · exact hx.comp (strictMono_mul_left_of_pos (by simp)).tendsto_atTop
  · exact (hx.comp (add_right_strictMono.add_monotone monotone_const).tendsto_atTop).sub_const _
  · apply Multipliable.tendsto_prod_tprod_nat
    convert h (k + 1) using 4
    ring

/-- The Euler function is related to $A_0$ by

$$ \prod_{n = 0}^{\infty} (1 - x^{n + 1}) = 1 - x - x^2 A_0 $$ -/
theorem tprod_one_sub_pow_eq_powMulProdOneSubPow_zero {x : R}
    (hsum : ∀ k, Summable (powMulProdOneSubPow k · x))
    (h : ∀ k, Multipliable fun n ↦ 1 - x ^ (n + k + 1)) :
    ∏' n, (1 - x ^ (n + 1)) = 1 - x - x ^ 2 * ∑' n, powMulProdOneSubPow 0 n x := by
  have hsum := hsum 0
  simp_rw [powMulProdOneSubPow, zero_add, one_mul] at hsum
  have hsum' : Summable fun i ↦ x ^ (i + 1) * ∏ n ∈ Finset.range i, (1 - x ^ (n + 1)) := by
    apply Summable.comp_nat_add (k := 1)
    conv in fun k ↦ _ =>
      ext k
      rw [pow_add, pow_add, mul_assoc (x ^ k), mul_comm (x ^ k), mul_assoc (x ^ 1 * x ^ 1)]
    exact hsum.mul_left _
  rw [tprod_one_sub_ordered (by simpa [Nat.Iio_eq_range] using hsum') (by simpa using h 0)]
  simp_rw [Nat.Iio_eq_range, sub_sub, sub_right_inj, hsum'.tsum_eq_zero_add]
  conv in fun k ↦ x ^ (k + 1 + 1) * _ =>
    ext k
    rw [pow_add, pow_add, mul_assoc (x ^ k), mul_comm (x ^ k),
      ← pow_add x 1 1, one_add_one_eq_two, mul_assoc (x ^ 2)]
  simp [hsum.tsum_mul_left, powMulProdOneSubPow]

/-- Applying the recurrence formula repeatedly, we get

$$ \prod_{n = 0}^{\infty} (1 - x^{n + 1}) =
\left(\sum_{k=0}^{j} (-1)^k \left(x^{k(3k+1)/2} - x^{(k+1)(3k+2)/2}\right) \right) +
(-1)^{j+1}x^{(j+1)(3j+4)/2}A_j $$ -/
theorem tprod_one_sub_pow_eq_powMulProdOneSubPow (j : ℕ) {x : R} (hx : IsTopologicallyNilpotent x)
    (hsum : ∀ k, Summable (powMulProdOneSubPow k · x))
    (h : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1))) :
    ∏' n, (1 - x ^ (n + 1)) = ∑ k ∈ Finset.range (j + 1),
      (-1) ^ k * (x ^ (k * (3 * k + 1) / 2) - x ^ ((k + 1) * (3 * k + 2) / 2))
      + (-1) ^ (j + 1) * x ^ ((j + 1) * (3 * j + 4) / 2) * ∑' n, powMulProdOneSubPow j n x := by
  induction j with
  | zero =>
    simp [tprod_one_sub_pow_eq_powMulProdOneSubPow_zero hsum h, powMulProdOneSubPow,
      ← sub_eq_add_neg]
  | succ n ih =>
    rw [ih, tsum_powMulProdOneSubPow _ hx hsum h, Finset.sum_range_succ _ (n + 1)]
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

/-- **Pentagonal number theorem**, assuming appropriate multipliability and summability.

$$ \prod_{n = 0}^{\infty} (1 - x^{n + 1}) =
\sum_{k=0}^{\infty} (-1)^k \left(x^{k(3k+1)/2} - x^{(k+1)(3k+2)/2}\right) $$ -/
public theorem tprod_one_sub_pow {x : R} (hx : IsTopologicallyNilpotent x)
    (hsum : ∀ k, Summable
      (fun n ↦ x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))))
    (hlhs : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1)))
    (hrhs : Summable fun k : ℕ ↦
      (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)))
    (htail : Tendsto (fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' (n : ℕ), x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1)))
      atTop (𝓝 0)) :
    ∏' n, (1 - x ^ (n + 1)) =
      ∑' (k : ℕ), (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) := by
  have h := fun n ↦ tprod_one_sub_pow_eq_powMulProdOneSubPow n hx hsum hlhs
  simp_rw [← sub_eq_iff_eq_add] at h
  refine (HasSum.tsum_eq ?_).symm
  rw [hrhs.hasSum_iff_tendsto_nat, (map_add_atTop_eq_nat 1).symm]
  apply tendsto_map'
  have h1 (k : ℕ) : pentagonal (k + 1) = ((k + 1) * (3 * k + 2) / 2) := by grind [pentagonal_def]
  have h2 (k : ℕ) : pentagonal (-k) = (k * (3 * k + 1) / 2) := by grind [pentagonal_neg]
  simp_rw [h1, h2, Function.comp_def, ← h]
  rw [← tendsto_sub_nhds_zero_iff]
  simpa [powMulProdOneSubPow] using htail.neg

end Pentagonal


/- Source: .workspace/tmp/NT0058-AtlasDeps/NT0058PentagonalPowerSeries.lean -/

/-
Copyright (c) 2025 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/



/-!
# Pentagonal number theorem for power series

This file proves the pentagonal number theorem for power series:

$$ \prod_{n = 0}^{\infty} (1 - x^{n + 1}) = \sum_{k=-\infty}^{\infty} (-1)^k x^{a_k} $$

where $a_k = k(3k - 1)/2$ are the pentagonal numbers. We state the theorem in two parts by
introducing the intermediate power series `PowerSeries.pentagonalSeries`, whose coefficients are
defined using pentagonal numbers. We then show that this series is equal to both sides.

## Main theorems

* `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`: `PowerSeries.pentagonalSeries` is equal to
  infinite product on the left-hand side of the formula.
* `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq` restates the left-hand side without requiring
  topology.
* `PowerSeries.WithPiTopology.hasSum_pentagonalSeries`: `PowerSeries.pentagonalSeries` is equal to
  the infinite sum on the right-hand side of the formula.
* `PowerSeries.coeff_pentagonalSeries` restates the right-hand side without requiring topology.
-/

open Filter PowerSeries WithPiTopology

open scoped Topology
variable (R : Type*) [CommRing R]

namespace Pentagonal
-- private auxiliary lemma

theorem tendsto_order_pow_mul_prod_one_sub_pow (k : ℕ) :
    Tendsto (fun n ↦ (X ^ ((k + 1) * n) *
      ∏ i ∈ Finset.range (n + 1), (1 - X ^ (k + i + 1)) : R⟦X⟧).order) atTop (𝓝 ⊤) := by
  nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro m hm
  grw [← le_order_mul, order_X_pow]
  refine lt_add_of_lt_of_nonneg ?_ (by simp)
  norm_cast
  grind

theorem tendsto_order_neg_X_pow (k : ℕ) :
    Tendsto (fun i ↦ (-(X : R⟦X⟧) ^ (i + k + 1)).order) atTop (𝓝 ⊤) := by
  nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
  simp_rw [order_neg, order_X_pow, add_assoc]
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm
  exact_mod_cast (lt_add_of_le_of_pos hm (by omega : 0 < k + 1))

variable [TopologicalSpace R]

theorem summable_pow_mul_prod_one_sub_pow (k : ℕ) :
    Summable
      fun n ↦ (X ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - X ^ (k + i + 1)) : R⟦X⟧) :=
  summable_of_tendsto_order_atTop_nhds_top R (tendsto_order_pow_mul_prod_one_sub_pow R k)

theorem multipliable_one_sub_X_pow (k : ℕ) : Multipliable fun n ↦ (1 : R⟦X⟧) - X ^ (n + k + 1) := by
  simpa [sub_eq_add_neg] using
    multipliable_one_add_of_tendsto_order_atTop_nhds_top R (tendsto_order_neg_X_pow R k)

end Pentagonal

public section Public
namespace PowerSeries

open Classical in
/-- The power series $\sum_{k=-\infty}^{\infty}(-1)^k x^{k * (3k - 1) / 2}$. -/
noncomputable
def pentagonalSeries : R⟦X⟧ :=
  .mk fun n ↦ if h : ∃ k, pentagonal k = n then
    Int.negOnePow h.choose
  else
    0

theorem coeff_pentagonalSeries_eq_zero {n : ℕ} (h : n ∉ Set.range pentagonal) :
    (pentagonalSeries R).coeff n = 0 := by
  simp [pentagonalSeries, show ¬ ∃ k, pentagonal k = n from h]

@[simp]
theorem coeff_pentagonalSeries_pentagonal (k : ℤ) :
    (pentagonalSeries R).coeff (pentagonal k) = Int.negOnePow k := by
  simp [pentagonalSeries]

@[simp]
theorem coeff_pentagonalSeries_eq_zero_iff [Nontrivial R] {n : ℕ} :
    (pentagonalSeries R).coeff n = 0 ↔ n ∉ Set.range pentagonal := by
  constructor
  · intro h hn
    obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal] at h
    rw [Int.coe_negOnePow] at h
    exact (isUnit_neg_one.pow k.natAbs).ne_zero h
  · exact coeff_pentagonalSeries_eq_zero R

theorem coeff_pentagonalSeries_mul_eq_extend (n : ℕ) (f : ℕ → R) :
    (pentagonalSeries R).coeff n * f n =
      Function.extend pentagonal (fun k ↦ k.negOnePow * f (pentagonal k)) 0 n := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [pentagonal_injective.extend_apply, -Int.coe_negOnePow]
  · rw [Function.extend_apply' _ _ _ (by simpa using hn)]
    simp [coeff_pentagonalSeries_eq_zero R hn]

namespace WithPiTopology
variable [TopologicalSpace R]

/-- `PowerSeries.pentagonalSeries` as an infinite sum over integers -/
theorem hasSum_pentagonalSeries :
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal k) (pentagonalSeries R) := by
  suffices HasSum ((fun n ↦ C ((pentagonalSeries R).coeff n) * X ^ n) ∘ pentagonal)
      (pentagonalSeries R) by
    convert this
    simp
  rw [pentagonal_injective.hasSum_iff fun n hn ↦ by simp [coeff_pentagonalSeries_eq_zero R hn]]
  simpa [monomial_eq_C_mul_X_pow] using (pentagonalSeries R).hasSum_of_monomials_self

theorem pentagonalSeries_eq_tsum [T2Space R] :
    pentagonalSeries R = ∑' k, (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal k :=
  (hasSum_pentagonalSeries R).tsum_eq.symm

/-- `PowerSeries.pentagonalSeries` as an infinite sum over natural numbers. In this version, terms
are ordered by strictly increasing exponent `pentagonal k` for `k = 0, 1, -1, 2, -2, 3, ...`,
and every two terms are grouped together. -/
theorem hasSum_pow_pentagonal_sub_pentagonalSeries :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (X ^ pentagonal (-k) - X ^ pentagonal (k + 1)))
      (pentagonalSeries R) := by
  have h := hasSum_pentagonalSeries R
  rw [← neg_injective.hasSum_iff (fun x hx ↦ by absurd hx; use -x; simp)] at h
  convert h.nat_add_neg_add_one using 2 with k
  simp_rw [Function.comp_apply, neg_neg, Int.negOnePow_add]
  simp
  ring

theorem pentagonalSeries_eq_tsum_pow_pentagonal_sub [T2Space R] :
    pentagonalSeries R = ∑' (k : ℕ), (-1) ^ k * (X ^ pentagonal (-k) - X ^ pentagonal (k + 1)) :=
  (hasSum_pow_pentagonal_sub_pentagonalSeries R).tsum_eq.symm

/-- See the public version `PowerSeries.WithPiTopology.tprod_one_sub_X_pow` that removes
`IsTopologicalRing`. -/
private theorem tprod_one_sub_X_pow' [IsTopologicalRing R] [T2Space R] :
    ∏' n, (1 - X ^ (n + 1) : R⟦X⟧) = pentagonalSeries R := by
  nontriviality R
  rw [pentagonalSeries_eq_tsum_pow_pentagonal_sub]
  refine Pentagonal.tprod_one_sub_pow ?_ ?_ ?_ ?_ ?_
  · rw [IsTopologicallyNilpotent, tendsto_iff_coeff_tendsto]
    refine fun d ↦ tendsto_atTop_of_eventually_const fun i (hi : i ≥ d + 1) ↦ ?_
    rw [coeff_X_pow]
    simp [show d ≠ i from by omega]
  · exact Pentagonal.summable_pow_mul_prod_one_sub_pow R
  · exact Pentagonal.multipliable_one_sub_X_pow R
  · exact (hasSum_pow_pentagonal_sub_pentagonalSeries R).summable
  · rw [tendsto_iff_coeff_tendsto]
    refine fun n ↦ tendsto_atTop_of_eventually_const fun k (hk : k ≥ n) ↦ ?_
    rw [map_zero]
    apply coeff_of_lt_order
    grw [← le_order_mul, ← le_order_mul]
    refine (lt_add_of_lt_of_nonneg (lt_add_of_nonneg_of_lt (by simp) ?_) (by simp))
    rw [order_X_pow, Nat.cast_lt, ← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by simp)]
    apply Nat.mul_le_mul <;> linarith

end WithPiTopology

/-- **Pentagonal number theorem** for power series, expressed as the statement that the coefficients
of the product `∏ n, 1 - X ^ (n + 1)` are eventually constants as `(pentagonalSeries R).coeff`. -/
theorem coeff_prod_one_sub_X_pow_eventually_eq (n : ℕ) :
    ∀ᶠ s in atTop, (∏ n ∈ s, (1 - X ^ (n + 1) : R⟦X⟧)).coeff n = (pentagonalSeries R).coeff n := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h := (multipliable_one_sub_X_pow R).hasProd
  rw [tprod_one_sub_X_pow' R, HasProd, tendsto_iff_coeff_tendsto] at h
  simpa using h n

namespace WithPiTopology
variable [TopologicalSpace R]

/-- **Pentagonal number theorem** for power series, expressed as an infinite product. See also
`PowerSeries.WithPiTopology.hasSum_pentagonalSeries` that expresses `pentagonalSeries` as an
infinite sum. -/
theorem hasProd_one_sub_X_pow :
    HasProd (fun n ↦ (1 - X ^ (n + 1) : R⟦X⟧)) (pentagonalSeries R) := by
  rw [HasProd, tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_nhds_of_eventually_eq
  simpa using coeff_prod_one_sub_X_pow_eventually_eq R n

theorem tprod_one_sub_X_pow [T2Space R] : ∏' n, (1 - X ^ (n + 1) : R⟦X⟧) = pentagonalSeries R :=
  (hasProd_one_sub_X_pow R).tprod_eq

end WithPiTopology
end PowerSeries
end Public


/- Source: .workspace/tmp/NT0058-AtlasDeps/MathlibExt/Combinatorics/Enumerative/GaussianBinomial.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



@[expose] public section

section
/-!
# Gaussian binomial coefficients and finite q-Pochhammer symbols

Shared finite q-series layer: the Gaussian binomial coefficient `gaussBinom`,
defined by the Pascal recursion in `M`, the finite q-Pochhammer symbol
`qPochFin`, and the product formula relating them.
-/

namespace MathlibExt

/-- Gaussian binomial coefficient `G_Q(M, k)`: `G(M, 0) = 1`, `G(0, k+1) = 0`,
and `G(M+1, k+1) = G(M, k) + Q^(k+1) * G(M, k+1)`. -/
def gaussBinom {R : Type*} [Semiring R] (Q : R) (M : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 =>
      match M with
      | 0 => 0
      | M + 1 => gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1)

/-- The `k = 0` case: `G(M, 0) = 1`. -/
@[simp]
theorem gaussBinom_zero_right {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M 0 = 1 := by
  simp [gaussBinom]

/-- The `M = 0` case: `G(0, k+1) = 0`. -/
@[simp]
theorem gaussBinom_zero_succ {R : Type*} [Semiring R] (Q : R) (k : ℕ) :
    gaussBinom Q 0 (k + 1) = 0 := by
  simp [gaussBinom]

/-- The Pascal recursion for `G`. -/
theorem gaussBinom_succ_succ {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) :
    gaussBinom Q (M + 1) (k + 1)
      = gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1) := by
  simp [gaussBinom]

/-- Vanishing when `M < k`. -/
theorem gaussBinom_eq_zero_of_lt {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) (h : M < k) : gaussBinom Q M k = 0 := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => exact gaussBinom_zero_succ Q k
  | succ M ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [gaussBinom_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
          simp

/-- The diagonal case: `G(M, M) = 1`. -/
@[simp]
theorem gaussBinom_self {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M M = 1 := by
  induction M with
  | zero => exact gaussBinom_zero_right Q 0
  | succ M ih =>
      rw [gaussBinom_succ_succ, ih,
        gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
      simp

/-- Finite q-Pochhammer symbol `P_Q(m) = ∏_{i < m} (1 - Q^(i+1))`. -/
def qPochFin {R : Type*} [CommRing R] (Q : R) (m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - Q ^ (i + 1))

/-- The empty product: `P_Q(0) = 1`. -/
@[simp]
theorem qPochFin_zero {R : Type*} [CommRing R] (Q : R) :
    qPochFin Q 0 = 1 := by
  simp [qPochFin]

/-- Peeling off the last factor of `P_Q`. -/
theorem qPochFin_succ {R : Type*} [CommRing R] (Q : R) (m : ℕ) :
    qPochFin Q (m + 1) = qPochFin Q m * (1 - Q ^ (m + 1)) := by
  simp [qPochFin, Finset.prod_range_succ]

/-- Product formula: for `k ≤ M`,
`gaussBinom Q M k * qPochFin Q k * qPochFin Q (M - k) = qPochFin Q M`. -/
theorem gaussBinom_mul_qPochFin_mul_qPochFin {R : Type*}
    [CommRing R] (Q : R) (M k : ℕ) (h : k ≤ M) :
    gaussBinom Q M k * qPochFin Q k * qPochFin Q (M - k)
      = qPochFin Q M := by
  induction M generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      simp
  | succ M ih =>
      cases k with
      | zero =>
          simp
      | succ k =>
          by_cases hjk : k = M
          · rw [hjk]
            rw [gaussBinom_self]
            have hsub0 : M + 1 - (M + 1) = 0 := by omega
            rw [hsub0]
            simp
          · have h1 : k ≤ M := by omega
            have h2 : k + 1 ≤ M := by omega
            have hsub : M + 1 - (k + 1) = M - k := by omega
            rw [hsub, gaussBinom_succ_succ]
            have hPk : qPochFin Q (k + 1)
                = qPochFin Q k * (1 - Q ^ (k + 1)) :=
              qPochFin_succ Q k
            have hMj : M - k = (M - (k + 1)) + 1 := by omega
            have hMj' : (M - (k + 1)) + 1 = M - k := by omega
            have hPm : qPochFin Q (M - k)
                = qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)) := by
              conv_lhs => rw [hMj]
              rw [qPochFin_succ, hMj']
            have hQ : Q ^ (M + 1) = Q ^ (k + 1) * Q ^ (M - k) := by
              rw [← pow_add]
              congr 1
              omega
            have ih1 := ih k h1
            have ih2 := ih (k + 1) h2
            have e1 : gaussBinom Q M k * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (k + 1)) * qPochFin Q M := by
              rw [hPk]
              have hexp : gaussBinom Q M k
                    * (qPochFin Q k * (1 - Q ^ (k + 1)))
                    * qPochFin Q (M - k)
                  = (1 - Q ^ (k + 1))
                    * (gaussBinom Q M k * qPochFin Q k
                      * qPochFin Q (M - k)) := by
                ring
              rw [hexp, ih1]
            have e2 : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (M - k)) * qPochFin Q M := by
              rw [hPm]
              have hexp : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                    * (qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)))
                  = (1 - Q ^ (M - k))
                    * (gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                      * qPochFin Q (M - (k + 1))) := by
                ring
              rw [hexp, ih2]
            have hPM : qPochFin Q (M + 1)
                = qPochFin Q M * (1 - Q ^ (M + 1)) :=
              qPochFin_succ Q M
            have hexpand : (gaussBinom Q M k + Q ^ (k + 1)
                  * gaussBinom Q M (k + 1)) * qPochFin Q (k + 1)
                  * qPochFin Q (M - k)
                = gaussBinom Q M k * qPochFin Q (k + 1)
                    * qPochFin Q (M - k)
                  + Q ^ (k + 1) * (gaussBinom Q M (k + 1)
                    * qPochFin Q (k + 1) * qPochFin Q (M - k)) := by
              ring
            rw [hexpand, e1, e2, hPM, hQ]
            ring

end MathlibExt

end


/- Source: .workspace/tmp/NT0058-AtlasDeps/NT0058AtlasCompat.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



@[expose] public section

section
/-!
# Ramanujan's partition congruences

Source: Hartosh Singh Bal and Gaurav Bhatnagar, "Glaisher's Divisors and
Infinite Products", Journal of Integer Sequences 27 (2024), Article 24.1.6,
proposition at lines 801–804.
Live TeX: https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.tex

The source proposition is Ramanujan's partition congruence `p(5m + 4) ≡ 0`
(mod 5), where `p(n)` is the number of unordered integer partitions of `n`.
It holds also at `m = 0`, so quantifying over all `m : ℕ` is faithful.
It also proves the mod-7 congruence `p(7m + 5) ≡ 0` (mod 7), following
S. Ramanujan, "Some properties of p(n), the number of partitions of n",
Proceedings of the Cambridge Philosophical Society 19 (1919), 207–210.
-/

namespace MetaMathlibExt
open MathlibExt

private theorem map_gaussBinom {R S : Type*} [CommRing R] [CommRing S]
    (Q : R) (f : R →+* S) (M k : ℕ) :
    f (gaussBinom Q M k) = gaussBinom (f Q) M k := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => simp [map_one]
      | succ k => simp [map_zero]
  | succ M ih =>
      cases k with
      | zero => simp [map_one]
      | succ k =>
          rw [gaussBinom_succ_succ, gaussBinom_succ_succ, map_add, map_mul,
            map_pow, ih, ih]

/-- Rothe's finite q-binomial theorem. -/
private theorem prod_one_add_mul_pow_eq_sum_gaussBinom {R : Type*}
    [CommRing R] (Q x : R) (M : ℕ) :
    ∏ j ∈ Finset.range M, (1 + x * Q ^ j)
      = ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M k * Q ^ (k.choose 2) * x ^ k := by
  induction M generalizing x with
  | zero =>
      have hc0 : (0 : ℕ).choose 2 = 0 := by decide
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.prod_range_zero,
        Finset.sum_range_one, gaussBinom_zero_right, hc0]
      simp
  | succ M ih =>
      have hchoose : ∀ k : ℕ, k.choose 2 + k = (k + 1).choose 2 := by
        intro k
        have h := Nat.choose_succ_succ' k 1
        rw [Nat.choose_one_right] at h
        have h2 : (1 : ℕ) + 1 = 2 := rfl
        rw [h2] at h
        omega
      have hterm : ∀ k : ℕ, gaussBinom Q M k * Q ^ (k.choose 2)
            * (x * Q) ^ k
          = gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k := by
        intro k
        have hQQ : Q ^ (k.choose 2) * Q ^ k = Q ^ ((k + 1).choose 2) := by
          rw [← pow_add, hchoose k]
        calc gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k
            = (Q ^ (k.choose 2) * Q ^ k)
              * (gaussBinom Q M k * x ^ k) := by
                rw [mul_pow]
                ring
          _ = gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k := by
                rw [hQQ]
                ring
      have hterm2 : ∀ k : ℕ, gaussBinom Q (M + 1) (k + 1)
            * Q ^ ((k + 1).choose 2) * x ^ (k + 1)
          = x * (gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            + gaussBinom Q M (k + 1) * Q ^ ((k + 1 + 1).choose 2)
              * x ^ (k + 1) := by
        intro k
        rw [gaussBinom_succ_succ]
        have hQQ2 : Q ^ (k + 1) * Q ^ ((k + 1).choose 2)
            = Q ^ ((k + 1 + 1).choose 2) := by
          rw [← pow_add]
          congr 1
          have h := hchoose (k + 1)
          omega
        rw [pow_succ' x k, ← hQQ2]
        ring
      set S : R := ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k with hS
      set T : R := ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M (k + 1) * Q ^ ((k + 1 + 1).choose 2) * x ^ (k + 1)
        with hT
      have hLHS : ∏ j ∈ Finset.range (M + 1), (1 + x * Q ^ j)
          = S * (1 + x) := by
        rw [Finset.prod_range_succ']
        have hprod : (∏ k ∈ Finset.range M, (1 + x * Q ^ (k + 1)))
            = ∑ k ∈ Finset.range (M + 1),
              gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k := by
          rw [← ih (x * Q)]
          apply Finset.prod_congr rfl
          intro j _
          rw [pow_succ']
          ring
        rw [hprod]
        have hsum : (∑ k ∈ Finset.range (M + 1),
            gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k) = S :=
          Finset.sum_congr rfl (fun k _ => hterm k)
        rw [hsum]
        simp
      have hRHS : ∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q (M + 1) k * Q ^ (k.choose 2) * x ^ k
          = (x * S + T) + 1 := by
        rw [Finset.sum_range_succ']
        have h0 : gaussBinom Q (M + 1) 0 * Q ^ ((0 : ℕ).choose 2)
            * x ^ (0 : ℕ) = 1 := by
          have hc0 : (0 : ℕ).choose 2 = 0 := by decide
          rw [gaussBinom_zero_right, hc0]
          simp
        have hrest : (∑ k ∈ Finset.range (M + 1),
            gaussBinom Q (M + 1) (k + 1) * Q ^ ((k + 1).choose 2)
              * x ^ (k + 1)) = x * S + T := by
          have hcongr : (∑ k ∈ Finset.range (M + 1),
              gaussBinom Q (M + 1) (k + 1) * Q ^ ((k + 1).choose 2)
                * x ^ (k + 1))
              = ∑ k ∈ Finset.range (M + 1),
                (x * (gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
                  + gaussBinom Q M (k + 1)
                    * Q ^ ((k + 1 + 1).choose 2) * x ^ (k + 1)) :=
            Finset.sum_congr rfl (fun k _ => hterm2 k)
          rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS,
            ← hT]
        rw [hrest, h0]
      have hTS : T + 1 = S := by
        have hU1 : (∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            = S + gaussBinom Q M (M + 1)
              * Q ^ ((M + 1 + 1).choose 2) * x ^ (M + 1) :=
          Finset.sum_range_succ _ _
        have hU2 : (∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            = T + gaussBinom Q M 0 * Q ^ ((0 + 1).choose 2)
              * x ^ (0 : ℕ) :=
          Finset.sum_range_succ' _ _
        have hM1 : gaussBinom Q M (M + 1) * Q ^ ((M + 1 + 1).choose 2)
            * x ^ (M + 1) = 0 := by
          rw [gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
          simp
        have h00 : gaussBinom Q M 0 * Q ^ ((0 + 1).choose 2)
            * x ^ (0 : ℕ) = 1 := by
          have hc1 : (0 + 1 : ℕ).choose 2 = 0 := by decide
          rw [gaussBinom_zero_right, hc1]
          simp
        rw [hM1] at hU1
        rw [h00] at hU2
        linear_combination hU1 - hU2
      calc ∏ j ∈ Finset.range (M + 1), (1 + x * Q ^ j)
          = S * (1 + x) := hLHS
        _ = (x * S + T) + 1 := by linear_combination -hTS
        _ = ∑ k ∈ Finset.range (M + 1 + 1),
              gaussBinom Q (M + 1) k * Q ^ (k.choose 2) * x ^ k :=
            hRHS.symm

/-- Twice the triangular number `(a + 1).choose 2` is `a * (a + 1)`. -/
theorem two_mul_choose_two_succ (a : ℕ) : 2 * (a + 1).choose 2 = a * (a + 1) := by
  have h := Nat.choose_two_right (a + 1)
  have hpred : (a + 1) - 1 = a := Nat.add_sub_cancel a 1
  rw [hpred] at h
  have hev : Even ((a + 1) * ((a + 1) - 1)) := Nat.even_mul_pred_self (a + 1)
  rw [hpred] at hev
  have heven : 2 ∣ (a + 1) * a := Even.two_dvd hev
  have hcancel : (a + 1) * a / 2 * 2 = (a + 1) * a := Nat.div_mul_cancel heven
  calc 2 * (a + 1).choose 2
      = 2 * ((a + 1) * a / 2) := by rw [h]
    _ = (a + 1) * a / 2 * 2 := Nat.mul_comm _ _
    _ = (a + 1) * a := hcancel
    _ = a * (a + 1) := Nat.mul_comm _ _

private theorem five_dvd_two_mul_add_one_of_pentagonal_add_triangle
    (k : ℤ) (t : ℕ)
    (h : 5 ∣ pentagonal k + (t + 1).choose 2 + 1) :
    5 ∣ 2 * t + 1 := by
  have hcast : (((pentagonal k + (t + 1).choose 2 + 1 : ℕ)) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : (2 : ZMod 5) * (((pentagonal k + (t + 1).choose 2 + 1 : ℕ)) : ZMod 5) = 0 := by
    rw [hcast, mul_zero]
  push_cast at h2
  have hpent : (2 : ZMod 5) * (((pentagonal k : ℕ)) : ZMod 5)
      = ((k * (3 * k - 1) : ℤ) : ZMod 5) := by
    have hpk := two_mul_natCast_pentagonal k
    have hcc : (((2 * (pentagonal k : ℤ) : ℤ)) : ZMod 5) = (((k * (3 * k - 1) : ℤ)) : ZMod 5) := by
      rw [hpk]
    push_cast at hcc
    simpa using hcc
  have htri : (2 : ZMod 5) * ((((t + 1).choose 2 : ℕ)) : ZMod 5)
      = (t : ZMod 5) * ((t : ZMod 5) + 1) := by
    have h2T := two_mul_choose_two_succ t
    have hcc : ((((2 * (t + 1).choose 2 : ℕ))) : ZMod 5) = ((((t * (t + 1) : ℕ))) : ZMod 5) := by
      rw [h2T]
    push_cast at hcc ⊢
    simpa [Nat.cast_mul, Nat.cast_add] using hcc
  have h2dist : (2 : ZMod 5) * ((pentagonal k : ℕ) : ZMod 5)
      + (2 : ZMod 5) * ((((t + 1).choose 2 : ℕ)) : ZMod 5) + 2 = 0 := by
    have h2copy := h2
    rw [mul_add, mul_add, mul_one] at h2copy
    exact h2copy
  rw [hpent, htri] at h2dist
  have key : ∀ x y : ZMod 5, x * (3 * x - 1) + y * (y + 1) + 2 = 0 → 2 * y + 1 = 0 := by
    decide
  have hcast2 : (((k * (3 * k - 1) : ℤ)) : ZMod 5)
      = (k : ZMod 5) * (3 * (k : ZMod 5) - 1) := by push_cast; ring
  rw [hcast2] at h2dist
  have hfin : (2 * (t : ZMod 5) + 1) = 0 := key _ _ h2dist
  have hzero : ((((2 * t + 1 : ℕ))) : ZMod 5) = 0 := by
    push_cast
    simpa using hfin
  rwa [ZMod.natCast_eq_zero_iff] at hzero

/-- Jacobi's cube series in `ℤ⟦X⟧`, with `(-1) ^ t * (2 * t + 1)` at index
`(t + 1).choose 2` and `0` elsewhere. -/
noncomputable def jacobiCubeSeries : PowerSeries ℤ :=
  PowerSeries.mk fun b =>
    ∑ t ∈ Finset.range (b + 1),
      (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * t + 1) else 0)

/-- The coefficient of `jacobiCubeSeries` at the triangular index `(t + 1).choose 2`
is `(-1) ^ t * (2 * t + 1)`. -/
theorem coeff_jacobiCubeSeries_triangle (t : ℕ) :
    PowerSeries.coeff ((t + 1).choose 2) jacobiCubeSeries = (-1 : ℤ) ^ t * (2 * t + 1) := by
  unfold jacobiCubeSeries
  rw [PowerSeries.coeff_mk]
  have hmono : StrictMono (fun t : ℕ => (t + 1).choose 2) := by
    intro a b hab
    simp only
    have h2a := two_mul_choose_two_succ a
    have h2b := two_mul_choose_two_succ b
    nlinarith [h2a, h2b]
  have hsum : (∑ s ∈ Finset.range ((t + 1).choose 2 + 1),
      (if (s + 1).choose 2 = (t + 1).choose 2 then (-1 : ℤ) ^ s * (2 * s + 1) else 0))
      = (if (t + 1).choose 2 = (t + 1).choose 2 then (-1 : ℤ) ^ t * (2 * t + 1) else 0) := by
    apply Finset.sum_eq_single t
    · intro s _ hst
      by_cases hss : (s + 1).choose 2 = (t + 1).choose 2
      · exfalso; exact hst (hmono.injective hss)
      · rw [if_neg hss]
    · intro ht
      have hle : t ≤ (t + 1).choose 2 := by
        rcases Nat.eq_zero_or_pos t with rfl | hp
        · simp
        · have h2 := two_mul_choose_two_succ t
          nlinarith
      simp [Finset.mem_range] at ht
      omega
  rw [hsum, if_pos rfl]

/-- Coefficients of `jacobiCubeSeries` vanish away from triangular indices `(t + 1).choose 2`. -/
theorem coeff_jacobiCubeSeries_eq_zero {b : ℕ} (hb : ∀ t : ℕ, (t + 1).choose 2 ≠ b) :
    PowerSeries.coeff b jacobiCubeSeries = 0 := by
  unfold jacobiCubeSeries
  rw [PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg (hb t)]

private theorem tri_ge (t : ℕ) : t ≤ (t + 1).choose 2 ∨ t = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · exact Or.inr rfl
  · left
    have h2 := two_mul_choose_two_succ t
    nlinarith

private theorem X_pow_succ_dvd_jacobiCubeSeries_sub_sum (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ (jacobiCubeSeries -
      ∑ t ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
          * PowerSeries.X ^ ((t + 1).choose 2)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro b hb
  have hb_le : b ≤ n := Nat.lt_succ_iff.mp hb
  have hJ : PowerSeries.coeff b jacobiCubeSeries
      = ∑ t ∈ Finset.range (b + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0) := by
    unfold jacobiCubeSeries
    rw [PowerSeries.coeff_mk]
  have hP : PowerSeries.coeff b
        (∑ t ∈ Finset.range (n + 1),
          PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
            * PowerSeries.X ^ ((t + 1).choose 2))
      = ∑ t ∈ Finset.range (n + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases htb : (t + 1).choose 2 = b
    · have h2 : b = (t + 1).choose 2 := htb.symm
      rw [if_pos h2, if_pos htb]
    · have h2 : ¬ (b = (t + 1).choose 2) := fun h => htb h.symm
      rw [if_neg h2, if_neg htb]
  have hsub : PowerSeries.coeff b
        (jacobiCubeSeries -
          ∑ t ∈ Finset.range (n + 1),
            PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
              * PowerSeries.X ^ ((t + 1).choose 2))
      = PowerSeries.coeff b jacobiCubeSeries
        - PowerSeries.coeff b
          (∑ t ∈ Finset.range (n + 1),
            PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
              * PowerSeries.X ^ ((t + 1).choose 2)) := by
    rw [map_sub]
  rw [hsub, hJ, hP]
  have hsub2 : Finset.range (b + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
  have heq : (∑ t ∈ Finset.range (b + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0))
      = (∑ t ∈ Finset.range (n + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0)) := by
    apply Finset.sum_subset hsub2
    intro t ht_mem ht_not
    have hlt : t < n + 1 := Finset.mem_range.mp ht_mem
    have hnb : ¬ t < b + 1 := fun h => ht_not (Finset.mem_range.mpr h)
    rw [if_neg]
    intro hTb
    have hle : t ≤ (t + 1).choose 2 := by
      rcases tri_ge t with h | h
      · exact h
      · omega
    omega
  rw [heq, sub_self]

private theorem coeff_qPochFin_succ_sub (M : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) (M + 1)
      = qPochFin (PowerSeries.X : PowerSeries ℤ) M
        - PowerSeries.X ^ (M + 1)
          * qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
  rw [qPochFin_succ]
  ring

private theorem coeff_qPochFin_stable_aux (d M k : ℕ) (hdM : d ≤ M) :
    PowerSeries.coeff d (qPochFin (PowerSeries.X : PowerSeries ℤ) (M + k))
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hMk : M + (k + 1) = (M + k) + 1 := by omega
      have hle : ¬ (M + k) + 1 ≤ d := by omega
      rw [hMk, coeff_qPochFin_succ_sub, map_sub,
        PowerSeries.coeff_X_pow_mul', if_neg hle, sub_zero]
      exact ih

private theorem coeff_qPochFin_stable (d M M' : ℕ) (hdM : d ≤ M)
    (hMM' : M ≤ M') :
    PowerSeries.coeff d (qPochFin (PowerSeries.X : PowerSeries ℤ) M')
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMM'
  exact coeff_qPochFin_stable_aux d M k hdM

/-- Truncation: `X^(M+1)` divides `E - P_M` in `ℤ⟦X⟧`. -/
private theorem X_pow_succ_dvd_pentagonalSeries_sub_qPochFin (M : ℕ) :
    PowerSeries.X ^ (M + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ
        - qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  have hdM : d ≤ M := by omega
  rw [map_sub]
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)).coeff d
        = (PowerSeries.pentagonalSeries ℤ).coeff d :=
    PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s0, hs0⟩ := hev
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s0
  have hsub : s0 ⊆ Finset.range (N + M) :=
    hN.trans (Finset.range_subset_range.mpr (Nat.le_add_right N M))
  have hcoeff := hs0 (Finset.range (N + M)) hsub
  have hstab := coeff_qPochFin_stable d M (N + M) hdM (Nat.le_add_left M N)
  have hPE : qPochFin (PowerSeries.X : PowerSeries ℤ) (N + M)
      = ∏ n ∈ Finset.range (N + M),
        (1 - PowerSeries.X ^ (n + 1)) := rfl
  rw [hPE] at hstab
  have heq : (PowerSeries.pentagonalSeries ℤ).coeff d
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) :=
    hcoeff.symm.trans hstab
  rw [heq, sub_self]

private theorem qPochFin_X_ne_zero (m : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) m ≠ 0 := by
  unfold qPochFin
  rw [Finset.prod_ne_zero_iff]
  intro i _ hcon
  have hX : PowerSeries.coeff 0
      ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 0 := by
    rw [PowerSeries.coeff_X_pow]
    exact if_neg (by omega : ¬ (0 : ℕ) = i + 1)
  have h1 : PowerSeries.coeff 0
      (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) = 1 := by
    rw [map_sub, hX, sub_zero, PowerSeries.coeff_one]
    exact if_pos rfl
  rw [hcon] at h1
  simp at h1

private theorem gaussBinom_symm (M k : ℕ) (h : k ≤ M) :
    gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k) := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M k h
  have hkM : M - (M - k) = k := Nat.sub_sub_self h
  have h2 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M (M - k) (Nat.sub_le M k)
  rw [hkM] at h2
  have hW : qPochFin (PowerSeries.X : PowerSeries ℤ) k
      * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) ≠ 0 :=
    mul_ne_zero (qPochFin_X_ne_zero k) (qPochFin_X_ne_zero (M - k))
  have heq : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
        * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)) := by
    have e1 : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        = qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
      have hexp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
            * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
              * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
          = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) := by
        ring
      rw [hexp, h1]
    have e2 : gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
          * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        = qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
      have hexp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
            * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
              * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
          = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
            * qPochFin (PowerSeries.X : PowerSeries ℤ) k := by
        ring
      rw [hexp, h2]
    rw [e1, e2]
  exact mul_right_cancel₀ hW heq

private theorem gaussBinom_mul_qPochFin_eq_prod (M k : ℕ) (h : k ≤ M) :
    gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
      * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
      = ∏ i ∈ Finset.range (M - k),
        (1 - PowerSeries.X ^ (k + 1 + i)) := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M k h
  have hsplit : qPochFin (PowerSeries.X : PowerSeries ℤ) M
      = qPochFin (PowerSeries.X : PowerSeries ℤ) k
        * ∏ i ∈ Finset.range (M - k),
          (1 - PowerSeries.X ^ (k + 1 + i)) := by
    have hMk : M = k + (M - k) := (Nat.add_sub_cancel' h).symm
    unfold qPochFin
    conv_lhs => rw [hMk]
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have he : (k + i) + 1 = k + 1 + i := by omega
    change (1 : PowerSeries ℤ) - PowerSeries.X ^ ((k + i) + 1)
      = 1 - PowerSeries.X ^ (k + 1 + i)
    rw [he]
  have key : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
        * qPochFin (PowerSeries.X : PowerSeries ℤ) k
      = (∏ i ∈ Finset.range (M - k),
          (1 - PowerSeries.X ^ (k + 1 + i)))
        * qPochFin (PowerSeries.X : PowerSeries ℤ) k := by
    have hcomm : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
          * qPochFin (PowerSeries.X : PowerSeries ℤ) k
        = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) := by
      ring
    rw [hcomm, h1, hsplit]
    ring
  exact mul_right_cancel₀ (qPochFin_X_ne_zero k) key

private theorem X_pow_succ_dvd_prod_sub_one (k K : ℕ) :
    PowerSeries.X ^ (k + 1)
      ∣ ((∏ i ∈ Finset.range K,
          (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ)) - 1) := by
  induction K with
  | zero =>
      rw [Finset.prod_range_zero, sub_self]
      exact dvd_zero _
  | succ K ih =>
      rw [Finset.prod_range_succ]
      have hexp : ∀ A t : PowerSeries ℤ, A * (1 - t) - 1
          = (A - 1) - A * t := by
        intro A t
        ring
      rw [hexp]
      have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (k + 1 + K)
          = PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K := by
        rw [← pow_add]
      rw [hpow]
      have hdiv : PowerSeries.X ^ (k + 1)
          ∣ (∏ i ∈ Finset.range K,
              (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
            * (PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K) := by
        have hrw : (∏ i ∈ Finset.range K,
                (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
              * (PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K)
            = ((∏ i ∈ Finset.range K,
                (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
              * PowerSeries.X ^ K) * PowerSeries.X ^ (k + 1) := by
          ring
        rw [hrw]
        exact dvd_mul_left _ _
      exact dvd_sub ih hdiv

/-- Gaussian binomials tend to `1 / E`: if `2 * k ≤ M` then
`X^(k+1)` divides `G(M, k) * E - 1`. -/
private theorem X_pow_succ_dvd_gaussBinom_mul_pentagonalSeries_sub_one
    (M k : ℕ) (h : 2 * k ≤ M) :
    PowerSeries.X ^ (k + 1)
      ∣ (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * PowerSeries.pentagonalSeries ℤ - 1) := by
  have hle : k ≤ M - k := by omega
  have hN4 := X_pow_succ_dvd_pentagonalSeries_sub_qPochFin (M - k)
  have hpow_le : k + 1 ≤ (M - k) + 1 := by omega
  have hfirst : PowerSeries.X ^ (k + 1)
      ∣ gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)) :=
    (pow_dvd_pow _ hpow_le).trans (hN4.mul_left _)
  have hGP := gaussBinom_mul_qPochFin_eq_prod M k (by omega : k ≤ M)
  have hsecond : PowerSeries.X ^ (k + 1)
      ∣ (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) - 1) := by
    rw [hGP]
    exact X_pow_succ_dvd_prod_sub_one k (M - k)
  have hdecomp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * PowerSeries.pentagonalSeries ℤ - 1
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        + (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) - 1) := by
    ring
  rw [hdecomp]
  exact dvd_add hfirst hsecond

private noncomputable def finiteJacobiU (n : ℕ) :
    Polynomial (PowerSeries ℤ) :=
  ∏ i ∈ Finset.range n,
    ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
      * Polynomial.X)
      * (Polynomial.X
        - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))))

private noncomputable def finiteJacobiPoly (n : ℕ) :
    Polynomial (PowerSeries ℤ) :=
  (1 - Polynomial.X) * finiteJacobiU n

private theorem finiteJacobiPoly_comp_C_mul_X (n : ℕ) :
    (finiteJacobiPoly n).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n) * Polynomial.X)
      = Polynomial.C ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2))
        * ∏ j ∈ Finset.range (2 * n + 1),
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
            * Polynomial.X) := by
  set q : Polynomial (PowerSeries ℤ) :=
    Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n) * Polynomial.X
    with hq
  have hF1 : ∀ i : ℕ, ((1 - Polynomial.C
      ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) * Polynomial.X)).comp q
      = 1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
        * Polynomial.X := by
    intro i
    rw [hq, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)
          * (PowerSeries.X : PowerSeries ℤ) ^ n
        = (PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i) := by
      rw [← pow_add]
      congr 1
      omega
    have hC : Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
          * (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
            * Polynomial.X)
        = Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
          * Polynomial.X := by
      rw [← mul_assoc, ← Polynomial.C_mul, hpow]
    rw [hC]
  have hF2 : ∀ i : ℕ, i < n →
      ((Polynomial.X - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q
      = -(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
          * Polynomial.X) := by
    intro i hi
    rw [hq, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ n
        = (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)
          * (PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, Polynomial.C_mul]
    ring
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i + 1)
      = (m + 1).choose 2 := by
    intro m
    induction m with
    | zero =>
        rw [Finset.sum_range_zero]
        decide
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h := Nat.choose_succ_succ' (m + 1) 1
        rw [Nat.choose_one_right] at h
        have h2 : (1 : ℕ) + 1 = 2 := rfl
        rw [h2] at h
        omega
  have hscalar : ∏ i ∈ Finset.range n,
        (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))))
      = Polynomial.C
        ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2)) := by
    have hC : ∀ i : ℕ, -(Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        = Polynomial.C (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) := by
      intro i
      simp
    have hZ : ∏ i ∈ Finset.range n,
          (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        = (-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2) := by
      have hneg : ∀ i : ℕ, (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          = (-1) * (PowerSeries.X : PowerSeries ℤ) ^ (i + 1) := by
        intro i
        ring
      simp only [hneg, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, Finset.prod_pow_eq_pow_sum, hsum n]
    simp only [hC, ← map_prod]
    rw [hZ]
  have hreflect : ∏ i ∈ Finset.range n,
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
          * Polynomial.X)
      = ∏ i ∈ Finset.range n,
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ i)
          * Polynomial.X) := by
    have h := Finset.prod_range_reflect
      (fun j : ℕ => 1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ j) * Polynomial.X) n
    exact h
  have hsplit : ∏ j ∈ Finset.range (2 * n + 1),
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
          * Polynomial.X)
      = (∏ i ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ i)
            * Polynomial.X))
        * ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
            * Polynomial.X)
          * ∏ i ∈ Finset.range n,
            (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
              * Polynomial.X)) := by
    have h2n : 2 * n + 1 = n + (n + 1) := by omega
    rw [h2n, Finset.prod_range_add]
    congr 1
    rw [Finset.prod_range_succ']
    have hg0 : (1 - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (n + 0)) * Polynomial.X)
        = 1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X := by
      rw [Nat.add_zero]
    have hcongr : (∏ j ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + (j + 1)))
            * Polynomial.X))
        = ∏ j ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + j))
            * Polynomial.X) := by
      apply Finset.prod_congr rfl
      intro j _
      have he : n + (j + 1) = n + 1 + j := by omega
      rw [he]
    rw [hcongr, hg0]
    ring
  unfold finiteJacobiPoly finiteJacobiU
  rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.prod_comp]
  have hinner : ∀ i ∈ Finset.range n,
      ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
        * Polynomial.X)
        * (Polynomial.X - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q
      = (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
          * Polynomial.X)
        * (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X)) := by
    intro i hi
    rw [Polynomial.mul_comp, hF1 i, hF2 i (Finset.mem_range.mp hi)]
  have hprod : (∏ i ∈ Finset.range n,
        ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
          * Polynomial.X)
          * (Polynomial.X - Polynomial.C
            ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q)
      = ∏ i ∈ Finset.range n,
        ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
            * Polynomial.X)
          * (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
            * (1 - Polynomial.C
              ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
              * Polynomial.X))) :=
    Finset.prod_congr rfl hinner
  rw [hprod, Finset.prod_mul_distrib]
  have hF2split : (∏ i ∈ Finset.range n,
        (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X)))
      = (∏ i ∈ Finset.range n,
          (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))))
        * ∏ i ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X) :=
    Finset.prod_mul_distrib
  rw [hF2split, hscalar, hreflect, hsplit, hq]
  ring

private def jacobiExponent (n k : ℕ) : ℕ :=
  (n + 1 - k).choose 2 + (k - n).choose 2

private theorem jacobiExponent_add_mul (n k : ℕ) :
    jacobiExponent n k + n * k
      = (n + 1).choose 2 + k.choose 2 := by
  have h2c : ∀ a : ℕ, 2 * a.choose 2 = a * (a - 1) := by
    intro a
    cases a with
    | zero => decide
    | succ a =>
        have h := two_mul_choose_two_succ a
        have hs : (a + 1) - 1 = a := Nat.add_sub_cancel a 1
        rw [hs, h]
        ring
  suffices h : 2 * ((n + 1 - k).choose 2) + 2 * ((k - n).choose 2)
      + 2 * (n * k)
      = 2 * ((n + 1).choose 2) + 2 * (k.choose 2) by
    unfold jacobiExponent
    omega
  rw [h2c, h2c, h2c, h2c]
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    cases k with
    | zero =>
        have s1 : 0 + d + 1 - 0 = d + 1 := by omega
        have s2 : d + 1 - 1 = d := by omega
        have s3 : 0 - (0 + d) = 0 := by omega
        have s4 : (0 + d + 1) - 1 = 0 + d := by omega
        have s5 : (0 : ℕ) - 1 = 0 := by omega
        rw [s1, s2, s3, s4, s5]
        ring
    | succ k =>
        have t1 : k + 1 + d + 1 - (k + 1) = d + 1 := by omega
        have t2 : d + 1 - 1 = d := by omega
        have t3 : (k + 1) - (k + 1 + d) = 0 := by omega
        have t4 : (k + 1 + d + 1) - 1 = k + 1 + d := by omega
        have t5 : (k + 1) - 1 = k := by omega
        rw [t1, t2, t3, t4, t5]
        ring
  · have hnk : n + 1 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have u1 : n + 1 - (n + 1 + d) = 0 := by omega
    have u2 : (n + 1 + d) - n = d + 1 := by omega
    have u3 : d + 1 - 1 = d := by omega
    have u4 : (n + 1) - 1 = n := by omega
    have u5 : (n + 1 + d) - 1 = n + d := by omega
    rw [u1, u2, u3, u4, u5]
    ring

private theorem jacobiExponent_symm (n k : ℕ) (h : k ≤ 2 * n + 1) :
    jacobiExponent n (2 * n + 1 - k) = jacobiExponent n k := by
  unfold jacobiExponent
  have e1 : n + 1 - (2 * n + 1 - k) = k - n := by omega
  have e2 : (2 * n + 1 - k) - n = n + 1 - k := by omega
  rw [e1, e2]
  exact add_comm _ _

private theorem jacobiExponent_sub (n m : ℕ) (h : m ≤ n) :
    jacobiExponent n (n - m) = (m + 1).choose 2 := by
  unfold jacobiExponent
  have e1 : n + 1 - (n - m) = m + 1 := by omega
  have e2 : (n - m) - n = 0 := by omega
  have hc0 : (0 : ℕ).choose 2 = 0 := by decide
  rw [e1, e2, hc0, add_zero]

private noncomputable def jacobiCoeff (n k : ℕ) : PowerSeries ℤ :=
  (-1) ^ (n + k) * PowerSeries.X ^ (jacobiExponent n k)
    * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k

private theorem finiteJacobiPoly_eq_sum (n : ℕ) :
    finiteJacobiPoly n
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k := by
  have hr : (PowerSeries.X : PowerSeries ℤ) ^ n
      ∈ nonZeroDivisors (PowerSeries ℤ) :=
    mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero n PowerSeries.X_ne_zero)
  have hsign2 : ∀ k : ℕ, (-1 : PowerSeries ℤ) ^ n
        * (-1 : PowerSeries ℤ) ^ k = (-1 : PowerSeries ℤ) ^ (n + k) := by
    intro k
    rw [← pow_add]
  have hexp : ∀ k : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1).choose 2)
        * PowerSeries.X ^ (k.choose 2)
      = PowerSeries.X ^ (jacobiExponent n k)
        * PowerSeries.X ^ (n * k) := by
    intro k
    rw [← pow_add, ← pow_add, jacobiExponent_add_mul n k]
  have hSterm : ∀ k : ℕ, (Polynomial.C (jacobiCoeff n k)
        * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = Polynomial.C (jacobiCoeff n k
        * (PowerSeries.X : PowerSeries ℤ) ^ (n * k))
        * Polynomial.X ^ k := by
    intro k
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← pow_mul,
      ← mul_assoc, ← Polynomial.C_mul]
  have hRothe := prod_one_add_mul_pow_eq_sum_gaussBinom
    (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
    (-Polynomial.X) (2 * n + 1)
  have hfactor : ∀ j : ℕ, (1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ j) * Polynomial.X)
      = 1 + (-Polynomial.X)
        * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ j := by
    intro j
    rw [← Polynomial.C_pow]
    ring
  have hprod : ∏ j ∈ Finset.range (2 * n + 1),
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
          * Polynomial.X)
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        gaussBinom (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
          (2 * n + 1) k
          * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ (k.choose 2)
          * (-Polynomial.X) ^ k := by
    have hcongr : (∏ j ∈ Finset.range (2 * n + 1),
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
            * Polynomial.X))
        = ∏ j ∈ Finset.range (2 * n + 1),
          (1 + (-Polynomial.X)
            * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ j) :=
      Finset.prod_congr rfl (fun j _ => hfactor j)
    rw [hcongr]
    exact hRothe
  have hGmap : ∀ k : ℕ, gaussBinom
        (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) (2 * n + 1) k
      = Polynomial.C (gaussBinom (PowerSeries.X : PowerSeries ℤ)
        (2 * n + 1) k) := by
    intro k
    exact (map_gaussBinom _ _ _ _).symm
  have htermV : ∀ k : ℕ, Polynomial.C
        ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2))
        * (gaussBinom (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
          (2 * n + 1) k
          * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ (k.choose 2)
          * (-Polynomial.X) ^ k)
      = Polynomial.C (jacobiCoeff n k
        * (PowerSeries.X : PowerSeries ℤ) ^ (n * k))
        * Polynomial.X ^ k := by
    intro k
    rw [hGmap k, ← Polynomial.C_pow]
    have hneg : (-Polynomial.X) ^ k
        = ((-1 : Polynomial (PowerSeries ℤ))) ^ k * Polynomial.X ^ k := by
      have hbase : (-Polynomial.X : Polynomial (PowerSeries ℤ))
          = (-1) * Polynomial.X := by ring
      rw [hbase, mul_pow]
    rw [hneg]
    have hC1 : ((-1 : Polynomial (PowerSeries ℤ))) ^ k
        = Polynomial.C (((-1 : PowerSeries ℤ)) ^ k) := by
      have h1 : (-1 : Polynomial (PowerSeries ℤ))
          = Polynomial.C (-1 : PowerSeries ℤ) := by simp
      rw [h1, ← Polynomial.C_pow]
    rw [hC1, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 1
    congr 1
    unfold jacobiCoeff
    have hsplit : (((-1 : PowerSeries ℤ) ^ n
          * PowerSeries.X ^ ((n + 1).choose 2))
          * (gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k
            * PowerSeries.X ^ (k.choose 2)))
          * (-1 : PowerSeries ℤ) ^ k
        = (((-1 : PowerSeries ℤ) ^ n * (-1 : PowerSeries ℤ) ^ k)
          * (PowerSeries.X ^ ((n + 1).choose 2)
            * PowerSeries.X ^ (k.choose 2)))
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k := by
      ring
    rw [hsplit, hsign2 k, hexp k]
    ring
  have hVS : (finiteJacobiPoly n).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = (∑ k ∈ Finset.range (2 * n + 1 + 1),
        Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X) := by
    rw [finiteJacobiPoly_comp_C_mul_X n, hprod, Finset.mul_sum,
      Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [hSterm k]
    exact htermV k
  have hcomp : (finiteJacobiPoly n
        - ∑ k ∈ Finset.range (2 * n + 1 + 1),
          Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = 0 := by
    rw [Polynomial.sub_comp, hVS, sub_self]
  have heq := (Polynomial.comp_C_mul_X_eq_zero_iff hr).mp hcomp
  exact sub_eq_zero.mp heq

private theorem neg_one_pow_succ_two_mul (t : ℕ) :
    (-1 : PowerSeries ℤ) ^ (2 * t + 1) = -1 := by
  have hsq : (-1 : PowerSeries ℤ) ^ 2 = 1 := by ring
  rw [pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]

private theorem neg_one_pow_two_mul (t : ℕ) :
    (-1 : PowerSeries ℤ) ^ (2 * t) = 1 := by
  have hsq : (-1 : PowerSeries ℤ) ^ 2 = 1 := by ring
  rw [pow_mul, hsq, one_pow]

/-- Finite Jacobi identity: `P_n^2` as a weighted Gaussian binomial sum. -/
private theorem qPochFin_sq_eq_sum_gaussBinom (n : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2
      = ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
  have hfac : ∀ i : ℕ, (((1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) * Polynomial.X)
        * (Polynomial.X - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).eval 1)
      = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
        * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) := by
    intro i
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one]
  have hU1 : (finiteJacobiU n).eval 1
      = qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2 := by
    unfold finiteJacobiU
    rw [Polynomial.eval_prod]
    have hprod : (∏ i ∈ Finset.range n,
          (((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
            * Polynomial.X)
            * (Polynomial.X - Polynomial.C
              ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).eval 1))
        = ∏ i ∈ Finset.range n,
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
            * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
      Finset.prod_congr rfl (fun i _ => hfac i)
    rw [hprod, Finset.prod_mul_distrib]
    have hP : qPochFin (PowerSeries.X : PowerSeries ℤ) n
        = ∏ i ∈ Finset.range n, (1 - PowerSeries.X ^ (i + 1)) := rfl
    rw [hP, pow_two]
  have hVL : Polynomial.derivative (finiteJacobiPoly n)
      = Polynomial.derivative (1 - Polynomial.X) * finiteJacobiU n
        + (1 - Polynomial.X)
          * Polynomial.derivative (finiteJacobiU n) := by
    unfold finiteJacobiPoly
    rw [Polynomial.derivative_mul]
  have hVeval : (Polynomial.derivative (finiteJacobiPoly n)).eval 1
      = -(qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2) := by
    rw [hVL]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, hU1]
    simp
  have hVR : (Polynomial.derivative (finiteJacobiPoly n)).eval 1
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ) := by
    rw [finiteJacobiPoly_eq_sum n, Polynomial.derivative_sum,
      Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp
  have hkey : (∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ))
      = -(qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2) :=
    hVR.symm.trans hVeval
  have hsplit : ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ)
      = (∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n i * (i : PowerSeries ℤ))
        + ∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + i)
            * (((n + 1 + i : ℕ)) : PowerSeries ℤ) := by
    have h2n : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by omega
    rw [h2n, Finset.sum_range_add]
  have hrefl : (∑ i ∈ Finset.range (n + 1),
        jacobiCoeff n (n + 1 + i)
          * (((n + 1 + i : ℕ)) : PowerSeries ℤ))
      = ∑ j ∈ Finset.range (n + 1),
        jacobiCoeff n (2 * n + 1 - j)
          * ((((2 * n + 1 - j : ℕ))) : PowerSeries ℤ) := by
    have h2 : (∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + (n + 1 - 1 - j))
            * ((((n + 1 + (n + 1 - 1 - j) : ℕ))) : PowerSeries ℤ))
        = ∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (2 * n + 1 - j)
            * ((((2 * n + 1 - j : ℕ))) : PowerSeries ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have e1 : n + 1 + (n + 1 - 1 - j) = 2 * n + 1 - j := by omega
      rw [e1]
    have h3 : (∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + i)
            * ((((n + 1 + i : ℕ))) : PowerSeries ℤ))
        = ∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + (n + 1 - 1 - j))
            * ((((n + 1 + (n + 1 - 1 - j) : ℕ))) : PowerSeries ℤ) := by
      have h := Finset.sum_range_reflect
        (fun i : ℕ => jacobiCoeff n (n + 1 + i)
          * ((((n + 1 + i : ℕ))) : PowerSeries ℤ)) (n + 1)
      exact h.symm
    exact h3.trans h2
  have hpair : ∀ i : ℕ, i ≤ n →
      jacobiCoeff n i * (i : PowerSeries ℤ)
        + jacobiCoeff n (2 * n + 1 - i)
          * ((((2 * n + 1 - i : ℕ))) : PowerSeries ℤ)
      = -((((2 * (n - i) + 1 : ℕ)) : PowerSeries ℤ)
        * jacobiCoeff n i) := by
    intro i hi
    have hG : gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
          (2 * n + 1 - i)
        = gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) i := by
      have h1 : 2 * n + 1 - i ≤ 2 * n + 1 := Nat.sub_le _ _
      have h2 := gaussBinom_symm (2 * n + 1) (2 * n + 1 - i) h1
      have h3 : 2 * n + 1 - (2 * n + 1 - i) = i := by omega
      rw [h3] at h2
      exact h2
    have he : jacobiExponent n (2 * n + 1 - i)
        = jacobiExponent n i :=
      jacobiExponent_symm n i (by omega : i ≤ 2 * n + 1)
    have hsignexp : n + (2 * n + 1 - i)
        = (n + i) + (2 * (n - i) + 1) := by omega
    have hsign : (-1 : PowerSeries ℤ) ^ (n + (2 * n + 1 - i))
        = -(-1 : PowerSeries ℤ) ^ (n + i) := by
      rw [hsignexp, pow_add, neg_one_pow_succ_two_mul, mul_neg, mul_one]
    have ha : jacobiCoeff n (2 * n + 1 - i)
        = -jacobiCoeff n i := by
      unfold jacobiCoeff
      rw [he, hG, hsign]
      ring
    rw [ha]
    have hNat : i + (2 * (n - i) + 1) = 2 * n + 1 - i := by omega
    have hAB : (i : PowerSeries ℤ)
          + ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
        = ((((2 * n + 1 - i : ℕ))) : PowerSeries ℤ) := by
      rw [← Nat.cast_add, hNat]
    linear_combination (jacobiCoeff n i) * hAB
  have hpair_sum : ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ)
      = -(∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i) := by
    rw [hsplit, hrefl, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i ≤ n := by
      have hlt : i < n + 1 := Finset.mem_range.mp hi
      omega
    exact hpair i hiN
  have hsum_eq : (∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i)
      = qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2 := by
    have h := hkey.symm.trans hpair_sum
    exact neg_injective h.symm
  have hrefl2 : (∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i)
      = ∑ m ∈ Finset.range (n + 1),
        ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n (n - m) := by
    have h2 : (∑ j ∈ Finset.range (n + 1),
          ((((2 * (n - (n - j)) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - j))
        = ∑ m ∈ Finset.range (n + 1),
          ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - m) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have e : n - (n - j) = j := by omega
      rw [e]
    have h3 : (∑ i ∈ Finset.range (n + 1),
          ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n i)
        = ∑ j ∈ Finset.range (n + 1),
          ((((2 * (n - (n - j)) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - j) := by
      have h := Finset.sum_range_reflect
        (fun i : ℕ => ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i) (n + 1)
      have e : ∀ j : ℕ, n + 1 - 1 - j = n - j := fun j => by omega
      simp only [e] at h
      exact h.symm
    exact h3.trans h2
  have htermC : ∀ m : ℕ, m ≤ n →
      ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
        * jacobiCoeff n (n - m)
      = PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
        * PowerSeries.X ^ ((m + 1).choose 2)
        * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
          (n - m) := by
    intro m hm
    have hsign : (-1 : PowerSeries ℤ) ^ (n + (n - m))
        = (-1 : PowerSeries ℤ) ^ m := by
      have he : n + (n - m) = m + 2 * (n - m) := by omega
      rw [he, pow_add, neg_one_pow_two_mul, mul_one]
    have hexp : jacobiExponent n (n - m) = (m + 1).choose 2 :=
      jacobiExponent_sub n m hm
    have ha : jacobiCoeff n (n - m)
        = (-1 : PowerSeries ℤ) ^ m
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
      unfold jacobiCoeff
      rw [hsign, hexp]
    rw [ha]
    have hCval : PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
        = ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * (-1 : PowerSeries ℤ) ^ m := by
      have e1 : PowerSeries.C (((-1 : ℤ) ^ m : ℤ))
          = (-1 : PowerSeries ℤ) ^ m := by
        have h1 : PowerSeries.C (-1 : ℤ)
            = (-1 : PowerSeries ℤ) := by simp
        rw [← h1, ← map_pow]
      have e2 : PowerSeries.C ((2 * (m : ℤ) + 1 : ℤ))
          = ((((2 * m + 1 : ℕ))) : PowerSeries ℤ) := by
        have h2 : ((2 * (m : ℤ) + 1 : ℤ))
            = ((((2 * m + 1 : ℕ))) : ℤ) := by
          push_cast
          ring
        rw [h2, map_natCast]
      have e3 := map_mul (PowerSeries.C)
        (((-1 : ℤ) ^ m : ℤ)) ((2 * (m : ℤ) + 1 : ℤ))
      rw [e3, e1, e2]
      ring
    rw [hCval]
    ring
  calc qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2
      = ∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i := hsum_eq.symm
    _ = ∑ m ∈ Finset.range (n + 1),
        ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n (n - m) := hrefl2
    _ = ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact htermC m (by
          have hlt : m < n + 1 := Finset.mem_range.mp hm
          omega)

/-- Jacobi's cube identity, formal: `E^3 = J` in `ℤ⟦X⟧`. -/
theorem pentagonalSeries_pow_three :
    PowerSeries.pentagonalSeries ℤ ^ 3 = jacobiCubeSeries := by
  ext d
  set S : PowerSeries ℤ := ∑ m ∈ Finset.range (d + 1),
    PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
      * PowerSeries.X ^ ((m + 1).choose 2) with hS
  have hdecomp : PowerSeries.pentagonalSeries ℤ ^ 3 - jacobiCubeSeries
      = PowerSeries.pentagonalSeries ℤ
          * (PowerSeries.pentagonalSeries ℤ ^ 2
            - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2)
        + (PowerSeries.pentagonalSeries ℤ
            * qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2 - S)
        + (S - jacobiCubeSeries) := by
    ring
  have hterm1 : PowerSeries.X ^ (d + 1)
      ∣ PowerSeries.pentagonalSeries ℤ
        * (PowerSeries.pentagonalSeries ℤ ^ 2
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2) := by
    have hsq : PowerSeries.pentagonalSeries ℤ ^ 2
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2
        = (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d)
          * (PowerSeries.pentagonalSeries ℤ
            + qPochFin (PowerSeries.X : PowerSeries ℤ) d) := by
      ring
    rw [hsq]
    have hN4 := X_pow_succ_dvd_pentagonalSeries_sub_qPochFin d
    exact (hN4.mul_right _).mul_left _
  have hterm2 : PowerSeries.X ^ (d + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ
        * qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2 - S) := by
    have hN8 := qPochFin_sq_eq_sum_gaussBinom d
    rw [hS, hN8, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro m hm
    have hmN : m ≤ d := by
      have hlt : m < d + 1 := Finset.mem_range.mp hm
      omega
    have hterm : PowerSeries.pentagonalSeries ℤ
          * (PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2)
            * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * d + 1)
              (d - m))
          - PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2)
        = (PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2))
          * (gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * d + 1)
              (d - m)
            * PowerSeries.pentagonalSeries ℤ - 1) := by
      ring
    rw [hterm]
    have hNd := X_pow_succ_dvd_gaussBinom_mul_pentagonalSeries_sub_one
      (2 * d + 1) (d - m) (by omega : 2 * (d - m) ≤ 2 * d + 1)
    have hXpow : PowerSeries.X ^ ((m + 1).choose 2)
        ∣ PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2) :=
      dvd_mul_left _ _
    have hmul := mul_dvd_mul hXpow hNd
    have htri : m ≤ (m + 1).choose 2 := by
      rcases tri_ge m with h | h
      · exact h
      · omega
    have hle : d + 1 ≤ ((m + 1).choose 2) + ((d - m) + 1) := by omega
    have hXle : (PowerSeries.X : PowerSeries ℤ) ^ (d + 1)
        ∣ PowerSeries.X ^ (((m + 1).choose 2) + ((d - m) + 1)) :=
      pow_dvd_pow _ hle
    have hpow : (PowerSeries.X : PowerSeries ℤ)
          ^ (((m + 1).choose 2) + ((d - m) + 1))
        = PowerSeries.X ^ ((m + 1).choose 2)
          * PowerSeries.X ^ ((d - m) + 1) := pow_add _ _ _
    rw [hpow] at hXle
    exact hXle.trans hmul
  have hterm3 : PowerSeries.X ^ (d + 1) ∣ (S - jacobiCubeSeries) := by
    have hN9 := X_pow_succ_dvd_jacobiCubeSeries_sub_sum d
    rw [← hS] at hN9
    have hneg : S - jacobiCubeSeries
        = -(jacobiCubeSeries - S) := by
      rw [neg_sub]
    rw [hneg]
    exact dvd_neg.mpr hN9
  have hdiv : PowerSeries.X ^ (d + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ ^ 3 - jacobiCubeSeries) := by
    rw [hdecomp]
    exact dvd_add (dvd_add hterm1 hterm2) hterm3
  rw [PowerSeries.X_pow_dvd_iff] at hdiv
  have h0 := hdiv d (Nat.lt_succ_self d)
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0


end MetaMathlibExt
end


/- Source: solutions/Apostol_Ch14_Ex13.lean -/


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



/- Source: .workspace/tmp/NT0058-cube-bridge.lean -/


namespace NT0058CubeBridge

private lemma triangle_mod_five_ne_two (t : ℕ) :
    (t + 1).choose 2 % 5 ≠ 2 := by
  intro hbad
  have htwo := MetaMathlibExt.two_mul_choose_two_succ t
  have hmod := congrArg (fun n : ℕ => n % 5) htwo
  change (2 * (t + 1).choose 2) % 5 = (t * (t + 1)) % 5 at hmod
  simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, hbad] at hmod
  have htbound : t % 5 ≤ 4 := by omega
  interval_cases ht : t % 5 <;> simp [ht] at hmod <;> omega

private lemma cube_coeff_mod_five_two (n : ℕ) (hn : n % 5 = 2) :
    PowerSeries.coeff n (MetaMathlibExt.jacobiCubeSeries) = 0 := by
  apply MetaMathlibExt.coeff_jacobiCubeSeries_eq_zero
  intro t heq
  apply triangle_mod_five_ne_two t
  rw [heq]
  exact hn

private lemma pentagonal_map :
    PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℂ := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_map, PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]

lemma complex_cube_coeff_mod_five_two (n : ℕ) (hn : n % 5 = 2) :
    PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℂ) ^ 3) = 0 := by
  rw [← pentagonal_map, ← map_pow, MetaMathlibExt.pentagonalSeries_pow_three,
    PowerSeries.coeff_map, cube_coeff_mod_five_two n hn, map_zero]

lemma pentagonal_mod_five (k : ℤ) :
    pentagonal k % 5 = 0 ∨ pentagonal k % 5 = 1 ∨ pentagonal k % 5 = 2 := by
  have h := two_mul_natCast_pentagonal k
  have hz : (2 : ZMod 5) * (pentagonal k : ZMod 5) =
      (k : ZMod 5) * (3 * (k : ZMod 5) - 1) := by
    have h' := congrArg (fun z : ℤ => (z : ZMod 5)) h
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] using h'
  have aux : ∀ a b : ZMod 5,
      2 * b = a * (3 * a - 1) → b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have hb := aux (k : ZMod 5) (pentagonal k : ZMod 5) hz
  rcases hb with h0 | h1 | h2
  · exact Or.inl (by simpa [ZMod.val_natCast] using congrArg ZMod.val h0)
  · exact Or.inr (Or.inl (by simpa [ZMod.val_natCast] using congrArg ZMod.val h1))
  · exact Or.inr (Or.inr (by simpa [ZMod.val_natCast] using congrArg ZMod.val h2))

end NT0058CubeBridge


/- Source: .workspace/tmp/NT0058-quartic.lean -/


namespace NT0058Quartic

private lemma root_sum {z : ℂ} (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
  have h : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4) = z ^ 5 - 1 := by ring
  rw [hz5, sub_self, mul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.mpr hz1)

private lemma root_uv {z : ℂ} (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    (z + z ^ 4) + (z ^ 2 + z ^ 3) = -1 ∧
      (z + z ^ 4) * (z ^ 2 + z ^ 3) = -1 := by
  have hs := root_sum hz5 hz1
  constructor
  · linear_combination hs
  · have hpow : z ^ 6 = z ∧ z ^ 7 = z ^ 2 := by
      constructor
      · calc
          _ = z ^ 5 * z := by ring
          _ = z := by rw [hz5]; ring
      · calc
          _ = z ^ 5 * z ^ 2 := by ring
          _ = z ^ 2 := by rw [hz5]; ring
    calc
      (z + z ^ 4) * (z ^ 2 + z ^ 3) = z + z ^ 2 + z ^ 3 + z ^ 4 := by
        calc
          _ = z ^ 3 + z ^ 4 + z ^ 6 + z ^ 7 := by ring
          _ = _ := by rw [hpow.1, hpow.2]; ring
      _ = -1 := by linear_combination hs

lemma root_quartic (A B C z : ℂ) (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    (A + z * B + z ^ 2 * C) * (A + z ^ 2 * B + z ^ 4 * C) *
      (A + z ^ 3 * B + z ^ 6 * C) * (A + z ^ 4 * B + z ^ 8 * C) =
    A ^ 4 - A ^ 3 * B - A ^ 3 * C + A ^ 2 * B ^ 2 +
      2 * A ^ 2 * B * C + A ^ 2 * C ^ 2 - A * B ^ 3 -
      3 * A * B ^ 2 * C + 2 * A * B * C ^ 2 - A * C ^ 3 +
      B ^ 4 - B ^ 3 * C + B ^ 2 * C ^ 2 - B * C ^ 3 + C ^ 4 := by
  let u := z + z ^ 4
  let v := z ^ 2 + z ^ 3
  have huv := root_uv hz5 hz1
  have hu : u + v = -1 := huv.1
  have hv : u * v = -1 := huv.2
  have hz6 : z ^ 6 = z := by
    calc
      _ = z ^ 5 * z := by ring
      _ = z := by rw [hz5]; ring
  have hz8 : z ^ 8 = z ^ 3 := by
    calc
      _ = z ^ 5 * z ^ 3 := by ring
      _ = z ^ 3 := by rw [hz5]; ring
  have hz10 : z ^ 10 = 1 := by rw [show 10 = 5 * 2 by norm_num, pow_mul, hz5, one_pow]
  have hz7 : z ^ 7 = z ^ 2 := by
    calc
      _ = z ^ 5 * z ^ 2 := by ring
      _ = z ^ 2 := by rw [hz5]; ring
  have hpair1 : (A + z * B + z ^ 2 * C) *
      (A + z ^ 4 * B + z ^ 8 * C) =
        A ^ 2 + B ^ 2 + C ^ 2 + u * (A * B + B * C) + v * (A * C) := by
    dsimp [u, v]
    rw [hz8]
    calc
      _ = A ^ 2 + z ^ 5 * B ^ 2 + z ^ 5 * C ^ 2 +
          (z + z ^ 4) * (A * B + B * C) +
          (z ^ 2 + z ^ 3) * (A * C) := by
            linear_combination B * C * hz6
      _ = _ := by rw [hz5]; ring
  have hpair2 : (A + z ^ 2 * B + z ^ 4 * C) *
      (A + z ^ 3 * B + z ^ 6 * C) =
        A ^ 2 + B ^ 2 + C ^ 2 + v * (A * B + B * C) + u * (A * C) := by
    dsimp [u, v]
    rw [hz6]
    calc
      _ = A ^ 2 + z ^ 5 * B ^ 2 + z ^ 5 * C ^ 2 +
          (z ^ 2 + z ^ 3) * (A * B + B * C) +
          (z + z ^ 4) * (A * C) := by
            linear_combination B * C * hz7
      _ = _ := by rw [hz5]; ring
  calc
    _ = ((A + z * B + z ^ 2 * C) * (A + z ^ 4 * B + z ^ 8 * C)) *
        ((A + z ^ 2 * B + z ^ 4 * C) * (A + z ^ 3 * B + z ^ 6 * C)) := by ring
    _ = (A ^ 2 + B ^ 2 + C ^ 2 + u * (A * B + B * C) + v * (A * C)) *
        (A ^ 2 + B ^ 2 + C ^ 2 + v * (A * B + B * C) + u * (A * C)) := by
      rw [hpair1, hpair2]
    _ = _ := by
      have hsq : u ^ 2 + v ^ 2 = 3 := by
        calc
          _ = (u + v) ^ 2 - 2 * (u * v) := by ring
          _ = 3 := by rw [hu, hv]; ring
      linear_combination
        (A ^ 2 + B ^ 2 + C ^ 2) * (A * B + B * C + A * C) * hu +
        ((A * B + B * C) ^ 2 + (A * C) ^ 2) * hv +
        (A * B + B * C) * (A * C) * hsq

end NT0058Quartic


/- Source: .workspace/tmp/NT0058-reduction.lean -/


set_option maxHeartbeats 800000

open scoped BigOperators

namespace Apostol_Ch14_Ex15

open scoped PowerSeries.WithPiTopology

noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/- Adapted from Weiyi Wang's PentagonalNumberTheorem/Partition.lean,
   Apache License 2.0; the argument also appears in NT0057's scratch proof. -/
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

private lemma cyclotomic_five_sum {z : ℂ} (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
  have hmul : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4) = z ^ 5 - 1 := by ring
  rw [hz5, sub_self, mul_eq_zero] at hmul
  exact hmul.resolve_left (sub_ne_zero.mpr hz1)

private lemma weighted_four_collapse (A B C : ℂ) (hAC : A * C = -B ^ 2) :
    B ^ 4 - 3 * A * B ^ 2 * C + A ^ 2 * C ^ 2 = 5 * B ^ 4 := by
  calc
    B ^ 4 - 3 * A * B ^ 2 * C + A ^ 2 * C ^ 2 =
        B ^ 4 - 3 * (A * C) * B ^ 2 + (A * C) ^ 2 := by ring
    _ = 5 * B ^ 4 := by rw [hAC]; ring

private lemma weighted_four_root_sum (A B C z : ℂ)
    (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    B ^ 4 + 3 * (z + z ^ 2 + z ^ 3 + z ^ 4) * A * B ^ 2 * C +
        (2 + z + z ^ 2 + z ^ 3 + z ^ 4) * A ^ 2 * C ^ 2 =
      B ^ 4 - 3 * A * B ^ 2 * C + A ^ 2 * C ^ 2 := by
  have hz := cyclotomic_five_sum hz5 hz1
  linear_combination (3 * A * B ^ 2 * C + A ^ 2 * C ^ 2) * hz

private def pentA (k : ℕ) : ℕ := k * (3 * k + 1) / 2
private def pentB (k : ℕ) : ℕ := (k + 1) * (3 * k + 2) / 2

private lemma pentA_double (k : ℕ) : 2 * pentA k = k * (3 * k + 1) := by
  have hpar : (k * (3 * k + 1)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod]
    have hk : k % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases hv : k % 2 <;> simp_all [Nat.mul_mod]
  unfold pentA
  omega

private lemma pentB_double (k : ℕ) : 2 * pentB k = (k + 1) * (3 * k + 2) := by
  have hpar : ((k + 1) * (3 * k + 2)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod, Nat.mul_mod]
    have hk : k % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases hv : k % 2 <;> simp_all [Nat.mul_mod]
  unfold pentB
  omega

private lemma pentA_residue_one (k : ℕ) : pentA k % 5 = 1 ↔ k % 5 = 4 := by
  have hmod := congrArg (fun z : ℕ => z % 5) (pentA_double k)
  dsimp only at hmod
  rw [Nat.mul_mod 2 (pentA k) 5, Nat.mul_mod k (3 * k + 1) 5,
    Nat.add_mod, Nat.mul_mod 3 k 5] at hmod
  have hk : k % 5 < 5 := Nat.mod_lt _ (by omega)
  interval_cases hv : k % 5 <;> norm_num at hmod ⊢ <;> omega

private lemma pentB_residue_one (k : ℕ) : pentB k % 5 = 1 ↔ k % 5 = 0 := by
  have hmod := congrArg (fun z : ℕ => z % 5) (pentB_double k)
  dsimp only at hmod
  rw [Nat.mul_mod 2 (pentB k) 5, Nat.mul_mod (k + 1) (3 * k + 2) 5,
    Nat.add_mod k 1 5, Nat.add_mod (3 * k) 2 5, Nat.mul_mod 3 k 5] at hmod
  have hk : k % 5 < 5 := Nat.mod_lt _ (by omega)
  interval_cases hv : k % 5 <;> norm_num at hmod ⊢ <;> omega

private lemma pentA_five_four (m : ℕ) :
    pentA (5 * m + 4) = 1 + 25 * pentB m := by
  have hA := pentA_double (5 * m + 4)
  have hB := pentB_double m
  nlinarith

private lemma pentB_five_zero (m : ℕ) :
    pentB (5 * m) = 1 + 25 * pentA m := by
  have hB := pentB_double (5 * m)
  have hA := pentA_double m
  nlinarith

private def modFourEquiv : ℕ ≃ {k : ℕ // k % 5 = 4} where
  toFun m := ⟨5 * m + 4, by omega⟩
  invFun k := k.1 / 5
  left_inv m := by change (5 * m + 4) / 5 = m; omega
  right_inv k := Subtype.ext (by change 5 * (k.1 / 5) + 4 = k.1; have := k.2; omega)

private def modZeroEquiv : ℕ ≃ {k : ℕ // k % 5 = 0} where
  toFun m := ⟨5 * m, by omega⟩
  invFun k := k.1 / 5
  left_inv m := by simp
  right_inv k := Subtype.ext (by change 5 * (k.1 / 5) = k.1; have := k.2; omega)

private lemma tsum_filter_mod_four (f : ℕ → ℂ) :
    (∑' k : ℕ, if k % 5 = 4 then f k else 0) = ∑' m : ℕ, f (5 * m + 4) := by
  calc
    _ = ∑' k : {k : ℕ // k % 5 = 4}, f k.1 := by
      convert (tsum_subtype {k : ℕ | k % 5 = 4} f).symm using 1
      apply tsum_congr
      intro k
      by_cases hk : k % 5 = 4 <;> simp [Set.indicator, hk]
    _ = ∑' m : ℕ, f (5 * m + 4) := by
      simpa only using (modFourEquiv.tsum_eq (fun k : {k : ℕ // k % 5 = 4} => f k.1)).symm

private lemma tsum_filter_mod_zero (f : ℕ → ℂ) :
    (∑' k : ℕ, if k % 5 = 0 then f k else 0) = ∑' m : ℕ, f (5 * m) := by
  calc
    _ = ∑' k : {k : ℕ // k % 5 = 0}, f k.1 := by
      convert (tsum_subtype {k : ℕ | k % 5 = 0} f).symm using 1
      apply tsum_congr
      intro k
      by_cases hk : k % 5 = 0 <;> simp [Set.indicator, hk]
    _ = ∑' m : ℕ, f (5 * m) := by
      simpa only using (modZeroEquiv.tsum_eq (fun k : {k : ℕ // k % 5 = 0} => f k.1)).symm

/- The following geometric domination follows Weiyi Wang's
   PentagonalNumberTheorem/Complex.lean (Apache License 2.0). -/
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

private noncomputable def pentCoeffA (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ)

private noncomputable def pentCoeffB (n : ℕ) : ℂ :=
  ∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ)

private lemma pentCoeffA_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => pentCoeffA n * x ^ n)
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentA k) := by
  have hf := (pentA_summable hx).hasSum.tsum_fiberwise pentA
  have hinner (n : ℕ) :
      (∑' k : {k : ℕ // pentA k ∈ ({n} : Set ℕ)},
          (-1 : ℂ) ^ (k : ℕ) * x ^ pentA k) = pentCoeffA n * x ^ n := by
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
    simp_rw [show ∀ k : {k : ℕ // pentB k = n},
      (-1 : ℂ) ^ (k : ℕ) * x ^ pentB k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
        fun k => by rw [k.property]]
    change (∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n) =
      (∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n
    exact tsum_mul_right
  exact hf.congr_fun (fun n => (hinner n).symm)

private noncomputable def I1coeff (n : ℕ) : ℂ :=
  if n % 5 = 1 then pentCoeffA n - pentCoeffB n else 0

private noncomputable def typeOnePentagonal (x : ℂ) : ℂ :=
    (∑' k : ℕ, if pentA k % 5 = 1 then (-1 : ℂ) ^ k * x ^ pentA k else 0) -
      (∑' k : ℕ, if pentB k % 5 = 1 then (-1 : ℂ) ^ k * x ^ pentB k else 0)

private lemma filtered_fiber_hasSum (e : ℕ → ℕ) (f : ℕ → ℂ) (hf : Summable f) :
    HasSum (fun n : ℕ => if n % 5 = 1 then
        (∑' k : {k : ℕ // e k = n}, f k.1) else 0)
      (∑' k : ℕ, if e k % 5 = 1 then f k else 0) := by
  have hfilt : Summable (fun k : ℕ => if e k % 5 = 1 then f k else 0) := by
    convert hf.indicator {k : ℕ | e k % 5 = 1} using 1
    funext k
    by_cases hk : e k % 5 = 1 <;> simp [Set.indicator, hk]
  have h := hfilt.hasSum.tsum_fiberwise e
  apply h.congr_fun
  intro n
  by_cases hn : n % 5 = 1
  · simp only [if_pos hn]
    apply tsum_congr
    intro k
    simp [k.property, hn]
  · simp only [if_neg hn]
    have hzero : ∀ k : {k : ℕ // e k = n},
        (if e k.1 % 5 = 1 then f k.1 else 0) = 0 := by
      intro k
      simp [k.property, hn]
    simp [hzero]

private lemma I1coeff_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => I1coeff n * x ^ n) (typeOnePentagonal x) := by
  have ha0 := filtered_fiber_hasSum pentA
    (fun k : ℕ => (-1 : ℂ) ^ k * x ^ pentA k) (pentA_summable hx)
  have hb0 := filtered_fiber_hasSum pentB
    (fun k : ℕ => (-1 : ℂ) ^ k * x ^ pentB k) (pentB_summable hx)
  have ha : HasSum (fun n : ℕ =>
      if n % 5 = 1 then pentCoeffA n * x ^ n else 0)
      (∑' k : ℕ, if pentA k % 5 = 1 then (-1 : ℂ) ^ k * x ^ pentA k else 0) := by
    apply ha0.congr_fun
    intro n
    by_cases hn : n % 5 = 1
    · simp only [if_pos hn]
      simp_rw [show ∀ k : {k : ℕ // pentA k = n},
        (-1 : ℂ) ^ (k : ℕ) * x ^ pentA k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
          fun k => by rw [k.property]]
      change (∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n =
        ∑' k : {k : ℕ // pentA k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n
      exact tsum_mul_right.symm
    · simp [hn]
  have hb : HasSum (fun n : ℕ =>
      if n % 5 = 1 then pentCoeffB n * x ^ n else 0)
      (∑' k : ℕ, if pentB k % 5 = 1 then (-1 : ℂ) ^ k * x ^ pentB k else 0) := by
    apply hb0.congr_fun
    intro n
    by_cases hn : n % 5 = 1
    · simp only [if_pos hn]
      simp_rw [show ∀ k : {k : ℕ // pentB k = n},
        (-1 : ℂ) ^ (k : ℕ) * x ^ pentB k = (-1 : ℂ) ^ (k : ℕ) * x ^ n from
          fun k => by rw [k.property]]
      change (∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ)) * x ^ n =
        ∑' k : {k : ℕ // pentB k = n}, (-1 : ℂ) ^ (k : ℕ) * x ^ n
      exact tsum_mul_right.symm
    · simp [hn]
  apply (ha.sub hb).congr_fun
  intro n
  unfold I1coeff
  by_cases hn : n % 5 = 1 <;> simp [hn, sub_mul]

private lemma typeOnePentagonal_eq (x : ℂ) (hx : ‖x‖ < 1) :
    typeOnePentagonal x = -x * (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) := by
  have hx25 : ‖x ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hAterm (m : ℕ) :
      (-1 : ℂ) ^ (5 * m + 4) * x ^ pentA (5 * m + 4) =
        x * ((-1 : ℂ) ^ m * (x ^ 25) ^ pentB m) := by
    rw [pentA_five_four, pow_add, pow_mul, pow_add, pow_mul]
    norm_num
    ring
  have hBterm (m : ℕ) :
      (-1 : ℂ) ^ (5 * m) * x ^ pentB (5 * m) =
        x * ((-1 : ℂ) ^ m * (x ^ 25) ^ pentA m) := by
    rw [pentB_five_zero, pow_add, pow_mul, pow_mul]
    norm_num
    ring
  unfold typeOnePentagonal
  simp_rw [pentA_residue_one, pentB_residue_one]
  rw [tsum_filter_mod_four, tsum_filter_mod_zero]
  simp_rw [hAterm, hBterm]
  rw [tsum_mul_left, tsum_mul_left]
  rw [pentagonalNumberTheorem_complex hx25]
  change x * (∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ 25) ^ pentB k) -
      x * (∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ 25) ^ pentA k) =
        -x * (∑' k : ℕ, (-1 : ℂ) ^ k * ((x ^ 25) ^ pentA k - (x ^ 25) ^ pentB k))
  simp_rw [mul_sub]
  rw [(pentA_summable hx25).tsum_sub (pentB_summable hx25)]
  ring

private lemma I1coeff_eq (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, I1coeff n * x ^ n) =
      -x * (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) :=
  (I1coeff_hasSum hx).tsum_eq.trans (typeOnePentagonal_eq x hx)

private def HasType (r : ℕ) (f : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, n % 5 ≠ r % 5 → PowerSeries.coeff n f = 0

private lemma hasType_mul {r s : ℕ} {f g : PowerSeries ℂ}
    (hf : HasType r f) (hg : HasType s g) : HasType (r + s) (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
  by_cases hi : i % 5 = r % 5
  · have hj : j % 5 ≠ s % 5 := by omega
    rw [hg j hj]
    simp
  · rw [hf i hi]
    simp

private lemma hasType_pow {r : ℕ} {f : PowerSeries ℂ}
    (hf : HasType r f) (k : ℕ) : HasType (r * k) (f ^ k) := by
  induction k with
  | zero =>
      intro n hn
      simp only [pow_zero, PowerSeries.coeff_one]
      split_ifs with h
      · subst n; omega
      · rfl
  | succ k ih =>
      rw [pow_succ]
      simpa [Nat.mul_succ] using hasType_mul ih hf

private noncomputable def typeProj (r : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n % 5 = r % 5 then PowerSeries.coeff n f else 0

private lemma typeProj_eq_self {r : ℕ} {f : PowerSeries ℂ}
    (hf : HasType r f) : typeProj r f = f := by
  apply PowerSeries.ext
  intro n
  simp only [typeProj, PowerSeries.coeff_mk]
  by_cases hn : n % 5 = r % 5
  · simp [hn]
  · simp [hn, hf n hn]

private lemma typeProj_eq_zero {r s : ℕ} {f : PowerSeries ℂ}
    (hf : HasType s f) (hrs : r % 5 ≠ s % 5) : typeProj r f = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [typeProj, PowerSeries.coeff_mk, map_zero]
  by_cases hn : n % 5 = r % 5
  · simp [hn, hf n (by omega)]
  · simp [hn]

private lemma typeProj_add (r : ℕ) (f g : PowerSeries ℂ) :
    typeProj r (f + g) = typeProj r f + typeProj r g := by
  apply PowerSeries.ext
  intro n
  simp only [typeProj, PowerSeries.coeff_mk, map_add]
  by_cases hn : n % 5 = r % 5 <;> simp [hn]

private lemma typeProj_natCast_mul (r k : ℕ) (f : PowerSeries ℂ) :
    typeProj r ((k : PowerSeries ℂ) * f) = k * typeProj r f := by
  change typeProj r (PowerSeries.C (k : ℂ) * f) =
    PowerSeries.C (k : ℂ) * typeProj r f
  apply PowerSeries.ext
  intro n
  simp only [typeProj, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  by_cases hn : n % 5 = r % 5 <;> simp [hn]

private lemma hasType_zero {f : PowerSeries ℂ} (hf : HasType 0 f) :
    typeProj 2 f = 0 := typeProj_eq_zero hf (by norm_num)

private lemma hasType_one {f : PowerSeries ℂ} (hf : HasType 1 f) :
    typeProj 2 f = 0 := typeProj_eq_zero hf (by norm_num)

private lemma hasType_three {f : PowerSeries ℂ} (hf : HasType 3 f) :
    typeProj 2 f = 0 := typeProj_eq_zero hf (by norm_num)

private lemma hasType_four {f : PowerSeries ℂ} (hf : HasType 4 f) :
    typeProj 2 f = 0 := typeProj_eq_zero hf (by norm_num)

private lemma hasType_add {r : ℕ} {f g : PowerSeries ℂ}
    (hf : HasType r f) (hg : HasType r g) : HasType r (f + g) := by
  intro n hn
  simp [hf n hn, hg n hn]

private lemma component_AC_eq_neg_Bsq
    (A B C : PowerSeries ℂ)
    (hA : HasType 0 A) (hB : HasType 1 B) (hC : HasType 2 C)
    (hA0 : PowerSeries.coeff 0 A = 1)
    (hCube : typeProj 2 ((A + B + C) ^ 3) = 0) :
    A * C = -(B ^ 2) := by
  have hA3 : typeProj 2 (A ^ 3) = 0 :=
    typeProj_eq_zero (hasType_pow hA 3) (by norm_num)
  have hB3 : typeProj 2 (B ^ 3) = 0 :=
    typeProj_eq_zero (hasType_pow hB 3) (by norm_num)
  have hC3 : typeProj 2 (C ^ 3) = 0 :=
    typeProj_eq_zero (hasType_pow hC 3) (by norm_num)
  have hA2B : typeProj 2 (A ^ 2 * B) = 0 :=
    typeProj_eq_zero (hasType_mul (hasType_pow hA 2) hB) (by norm_num)
  have hB2C : typeProj 2 (B ^ 2 * C) = 0 :=
    typeProj_eq_zero (hasType_mul (hasType_pow hB 2) hC) (by norm_num)
  have hAC2 : typeProj 2 (A * C ^ 2) = 0 :=
    typeProj_eq_zero (hasType_mul hA (hasType_pow hC 2)) (by norm_num)
  have hBC2 : typeProj 2 (B * C ^ 2) = 0 :=
    typeProj_eq_zero (hasType_mul hB (hasType_pow hC 2)) (by norm_num)
  have hABC : typeProj 2 ((A * B) * C) = 0 :=
    typeProj_eq_zero (hasType_mul (hasType_mul hA hB) hC) (by norm_num)
  have htype2 : HasType 2 (A ^ 2 * C + A * B ^ 2) := by
    apply hasType_add
    · convert hasType_mul (hasType_pow hA 2) hC using 1 <;> norm_num
    · convert hasType_mul hA (hasType_pow hB 2) using 1 <;> norm_num
  have hproj2 : typeProj 2 (A ^ 2 * C + A * B ^ 2) =
      A ^ 2 * C + A * B ^ 2 := typeProj_eq_self htype2
  have hdecomp : (A + B + C) ^ 3 =
      3 * (A ^ 2 * C + A * B ^ 2) +
        (A ^ 3 + B ^ 3 + C ^ 3 + 3 * (A ^ 2 * B) + 3 * (B ^ 2 * C) +
          3 * (A * C ^ 2) + 3 * (B * C ^ 2) + 6 * ((A * B) * C)) := by ring
  rw [hdecomp] at hCube
  have hscale (k : ℕ) (f : PowerSeries ℂ) :
      typeProj 2 (k * f) = k * typeProj 2 f := by
    exact typeProj_natCast_mul 2 k f
  have h3 (f : PowerSeries ℂ) : typeProj 2 (3 * f) = 3 * typeProj 2 f := by
    simpa using hscale 3 f
  have h6 (f : PowerSeries ℂ) : typeProj 2 (6 * f) = 6 * typeProj 2 f := by
    simpa using hscale 6 f
  simp only [typeProj_add, h3, h6, hproj2, hA3, hB3, hC3,
    hA2B, hB2C, hAC2, hBC2, hABC, mul_zero, add_zero] at hCube
  have hAne : A ≠ 0 := by
    intro hzero
    have := congrArg (PowerSeries.coeff 0) hzero
    simp [hA0] at this
  have hAC : A * (A * C + B ^ 2) = 0 := by
    have hthree : (3 : PowerSeries ℂ) ≠ 0 := by
      intro h
      have hc := congrArg (PowerSeries.coeff 0) h
      norm_num [map_ofNat] at hc
    have hzero : A ^ 2 * C + A * B ^ 2 = 0 := by
      exact (mul_eq_zero.mp hCube).resolve_left hthree
    calc
      A * (A * C + B ^ 2) = A ^ 2 * C + A * B ^ 2 := by ring
      _ = 0 := hzero
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hAC).resolve_left hAne)

private lemma pentagonal_components_AC :
    typeProj 0 (PowerSeries.pentagonalSeries ℂ) *
        typeProj 2 (PowerSeries.pentagonalSeries ℂ) =
      -(typeProj 1 (PowerSeries.pentagonalSeries ℂ)) ^ 2 := by
  let E : PowerSeries ℂ := PowerSeries.pentagonalSeries ℂ
  let A := typeProj 0 E
  let B := typeProj 1 E
  let C := typeProj 2 E
  have hA : HasType 0 A := by
    intro n hn
    simp [A, typeProj, hn]
  have hB : HasType 1 B := by
    intro n hn
    simp [B, typeProj, hn]
  have hC : HasType 2 C := by
    intro n hn
    simp [C, typeProj, hn]
  have hE : E = A + B + C := by
    apply PowerSeries.ext
    intro n
    simp only [A, B, C, typeProj, PowerSeries.coeff_mk, map_add]
    by_cases h0 : n % 5 = 0
    · simp [h0]
    by_cases h1 : n % 5 = 1
    · simp [h0, h1]
    by_cases h2 : n % 5 = 2
    · simp [h0, h1, h2]
    have hz : PowerSeries.coeff n E = 0 := by
      by_cases hr : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hr
        rcases NT0058CubeBridge.pentagonal_mod_five k with hk | hk | hk <;>
          omega
      · exact PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hr
    simp [h0, h1, h2, hz]
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    have he0 : PowerSeries.coeff 0 E = 1 := by
      simpa [E, pentagonal] using
        (PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℂ) (0 : ℤ))
    simpa [A, typeProj] using he0
  have hCube : typeProj 2 ((A + B + C) ^ 3) = 0 := by
    rw [← hE]
    apply PowerSeries.ext
    intro n
    by_cases hn : n % 5 = 2
    · simp [typeProj, hn, E, NT0058CubeBridge.complex_cube_coeff_mod_five_two n hn]
    · simp [typeProj, hn]
  exact component_AC_eq_neg_Bsq A B C hA hB hC hA0 hCube

private lemma pentagonal_coeff_norm_le_one (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ)‖ ≤ 1 := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_negOnePow]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn]
    simp

private lemma pentagonal_eval_summable {x : ℂ} (hx : ‖x‖ < 1) (r : ℕ) :
    Summable (fun n : ℕ => PowerSeries.coeff n
      (typeProj r (PowerSeries.pentagonalSeries ℂ)) * x ^ n) := by
  rw [← summable_norm_iff]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  rw [norm_mul, norm_pow]
  have hb : ‖PowerSeries.coeff n (typeProj r (PowerSeries.pentagonalSeries ℂ))‖ ≤ 1 := by
    by_cases hn : n % 5 = r % 5
    · simpa [typeProj, hn] using pentagonal_coeff_norm_le_one n
    · simp [typeProj, hn]
  calc
    _ ≤ 1 * ‖x‖ ^ n := mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg x) _)
    _ = _ := by ring

private lemma powerSeries_mul_eval (a b : ℕ → ℂ) (x : ℂ)
    (ha : Summable (fun n => a n * x ^ n))
    (hb : Summable (fun n => b n * x ^ n)) :
    (∑' n : ℕ, a n * x ^ n) * (∑' n : ℕ, b n * x ^ n) =
      ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) * x ^ n := by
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

private noncomputable def pentagonalComponentEval (r : ℕ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n
    (typeProj r (PowerSeries.pentagonalSeries ℂ)) * x ^ n

private lemma pentagonal_component_eval_AC {x : ℂ} (hx : ‖x‖ < 1) :
    pentagonalComponentEval 0 x * pentagonalComponentEval 2 x =
      -(pentagonalComponentEval 1 x) ^ 2 := by
  let E : PowerSeries ℂ := PowerSeries.pentagonalSeries ℂ
  let A := typeProj 0 E
  let B := typeProj 1 E
  let C := typeProj 2 E
  have hA := pentagonal_eval_summable hx 0
  have hB := pentagonal_eval_summable hx 1
  have hC := pentagonal_eval_summable hx 2
  have hAC := powerSeries_mul_eval (fun n => PowerSeries.coeff n A)
    (fun n => PowerSeries.coeff n C) x hA hC
  have hBB := powerSeries_mul_eval (fun n => PowerSeries.coeff n B)
    (fun n => PowerSeries.coeff n B) x hB hB
  have hmk (f : PowerSeries ℂ) :
      PowerSeries.mk (fun n => PowerSeries.coeff n f) = f := by
    apply PowerSeries.ext
    intro n
    simp
  simp only [hmk] at hAC hBB
  change pentagonalComponentEval 0 x * pentagonalComponentEval 2 x =
    -(pentagonalComponentEval 1 x) ^ 2
  unfold pentagonalComponentEval
  rw [hAC, pow_two, hBB]
  change (∑' n : ℕ, PowerSeries.coeff n
      (typeProj 0 (PowerSeries.pentagonalSeries ℂ) *
        typeProj 2 (PowerSeries.pentagonalSeries ℂ)) * x ^ n) =
    -(∑' n : ℕ, PowerSeries.coeff n
      (typeProj 1 (PowerSeries.pentagonalSeries ℂ) *
        typeProj 1 (PowerSeries.pentagonalSeries ℂ)) * x ^ n)
  rw [pentagonal_components_AC]
  simp only [map_neg, neg_mul, tsum_neg, pow_two]

private lemma pentA_eq_pentagonal_neg (k : ℕ) :
    pentA k = pentagonal (-(k : ℤ)) := by
  have hp := two_mul_natCast_pentagonal_neg (k : ℤ)
  have ha := pentA_double k
  have hpn : 2 * pentagonal (-(k : ℤ)) = k * (3 * k + 1) := by
    exact_mod_cast hp
  omega

private lemma pentB_eq_pentagonal_succ (k : ℕ) :
    pentB k = pentagonal ((k : ℤ) + 1) := by
  have hp := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have hb := pentB_double k
  have hpn : 2 * pentagonal ((k : ℤ) + 1) = (k + 1) * (3 * k + 2) := by
    have hp' : (2 * pentagonal ((k : ℤ) + 1) : ℤ) =
        ((k + 1) * (3 * k + 2) : ℕ) := by
      convert hp using 1 <;> push_cast <;> ring
    exact_mod_cast hp'
  omega

private lemma pentagonal_coeff_eq_fibers (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) =
      pentCoeffA n - pentCoeffB n := by
  have hs := (PowerSeries.WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℂ).map
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℂ n)
  rw [← hs.tsum_eq]
  simp only [Function.comp_apply]
  have ht (k : ℕ) :
      PowerSeries.coeff n ((-1 : PowerSeries ℂ) ^ k *
          (PowerSeries.X ^ pentagonal (-(k : ℤ)) -
            PowerSeries.X ^ pentagonal ((k : ℤ) + 1))) =
        (if pentA k = n then (-1 : ℂ) ^ k else 0) -
          (if pentB k = n then (-1 : ℂ) ^ k else 0) := by
    rw [← pentA_eq_pentagonal_neg, ← pentB_eq_pentagonal_succ]
    rw [mul_sub, map_sub]
    have hpow : ((-1 : PowerSeries ℂ) ^ k) = PowerSeries.C ((-1 : ℂ) ^ k) := by
      have hneg : (-1 : PowerSeries ℂ) = PowerSeries.C (-1 : ℂ) := by simp
      rw [hneg]
      exact (map_pow (PowerSeries.C : ℂ →+* PowerSeries ℂ) (-1) k).symm
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    by_cases ha : n = pentA k <;> by_cases hb : n = pentB k <;> simp [ha, hb, eq_comm]
  simp_rw [ht]
  have hsumA : Summable (fun k : ℕ => if pentA k = n then (-1 : ℂ) ^ k else 0) := by
    have hinjA : Function.Injective pentA := by
      intro a b h
      have ha := pentA_double a
      have hb := pentA_double b
      rw [h] at ha
      nlinarith
    have hfA : ({k : ℕ | pentA k = n} : Set ℕ).Finite :=
      (Set.finite_singleton n).preimage (fun _ _ _ _ h => hinjA h)
    exact summable_of_hasFiniteSupport
      (hfA.subset (by
        intro k hk
        by_contra hnot
        have hn : pentA k ≠ n := hnot
        simp [hn] at hk))
  have hsumB : Summable (fun k : ℕ => if pentB k = n then (-1 : ℂ) ^ k else 0) := by
    have hinjB : Function.Injective pentB := by
      intro a b h
      have ha := pentB_double a
      have hb := pentB_double b
      rw [h] at ha
      nlinarith
    have hfB : ({k : ℕ | pentB k = n} : Set ℕ).Finite :=
      (Set.finite_singleton n).preimage (fun _ _ _ _ h => hinjB h)
    exact summable_of_hasFiniteSupport
      (hfB.subset (by
        intro k hk
        by_contra hnot
        have hn : pentB k ≠ n := hnot
        simp [hn] at hk))
  rw [hsumA.tsum_sub hsumB]
  · have ha : (∑' k : ℕ, if pentA k = n then (-1 : ℂ) ^ k else 0) =
        pentCoeffA n := by
      unfold pentCoeffA
      convert (tsum_subtype {k : ℕ | pentA k = n} (fun k => (-1 : ℂ) ^ k)).symm using 1
      apply tsum_congr
      intro k
      by_cases hk : pentA k = n <;> simp [Set.indicator, hk]
    have hb : (∑' k : ℕ, if pentB k = n then (-1 : ℂ) ^ k else 0) =
        pentCoeffB n := by
      unfold pentCoeffB
      convert (tsum_subtype {k : ℕ | pentB k = n} (fun k => (-1 : ℂ) ^ k)).symm using 1
      apply tsum_congr
      intro k
      by_cases hk : pentB k = n <;> simp [Set.indicator, hk]
    rw [ha, hb]

private lemma pentagonal_component_one_eval_eq {x : ℂ} (hx : ‖x‖ < 1) :
    pentagonalComponentEval 1 x = ∑' n : ℕ, I1coeff n * x ^ n := by
  unfold pentagonalComponentEval
  apply tsum_congr
  intro n
  unfold I1coeff
  by_cases hn : n % 5 = 1
  · simp only [typeProj, PowerSeries.coeff_mk, hn, if_pos]
    rw [pentagonal_coeff_eq_fibers]
  · simp [typeProj, hn]

private lemma pentagonal_component_one_eval_eq_product {x : ℂ} (hx : ‖x‖ < 1) :
    pentagonalComponentEval 1 x =
      -x * (∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) := by
  rw [pentagonal_component_one_eval_eq hx, I1coeff_eq x hx]

private lemma ofReal_tprod (f : ℕ → ℝ) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  exact Complex.isometry_ofReal.isClosedEmbedding.map_tprod
    (g := algebraMap ℝ ℂ) f

private lemma statement_b_of_complex_identity
    (h : ∀ y : ℂ, ‖y‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * y ^ m) =
        5 * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1))) ^ 5 /
          (∏' n : ℕ, (1 - y ^ (n + 1))) ^ 6)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    ∑' m : ℕ, (p (5 * m + 4) : ℝ) * x ^ m =
      5 * (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 /
        (∏' n : ℕ, (1 - x ^ (n + 1))) ^ 6 := by
  have hxc : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, abs_of_nonneg hx] using hx1
  have heq := h (x : ℂ) hxc
  have hcast : ((∑' m : ℕ, (p (5 * m + 4) : ℝ) * x ^ m : ℝ) : ℂ) =
      ∑' m : ℕ, (p (5 * m + 4) : ℂ) * (x : ℂ) ^ m := by
    rw [Complex.ofReal_tsum]
    congr 1
    ext m
    norm_cast
  apply Complex.ofReal_injective
  calc
    ((∑' m : ℕ, (p (5 * m + 4) : ℝ) * x ^ m : ℝ) : ℂ) =
        ∑' m : ℕ, (p (5 * m + 4) : ℂ) * (x : ℂ) ^ m := hcast
    _ = 5 * (∏' n : ℕ, (1 - ((x : ℂ) ^ 5) ^ (n + 1))) ^ 5 /
          (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) ^ 6 := heq
    _ = ((5 * (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 /
          (∏' n : ℕ, (1 - x ^ (n + 1))) ^ 6 : ℝ) : ℂ) := by
      push_cast
      rw [ofReal_tprod, ofReal_tprod]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]

private lemma statement_a_of_complex_identity
    (h : ∀ y : ℂ, ‖y‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * y ^ m) =
        5 * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1))) ^ 5 /
          (∏' n : ℕ, (1 - y ^ (n + 1))) ^ 6) :
    ∃ c : ℂ, ∀ x : ℂ, ‖x‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        c * x ^ 4 *
          ((∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) ^ 5 /
            (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6) := by
  refine ⟨5, fun x hx => ?_⟩
  have hx5 : ‖x ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have heq := h (x ^ 5) hx5
  have hsum : (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
      x ^ 4 * ∑' m : ℕ, (p (5 * m + 4) : ℂ) * (x ^ 5) ^ m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [← pow_mul, pow_add]
    ring
  rw [hsum, heq]
  simp only [← pow_mul]
  ring

end Apostol_Ch14_Ex15

/- Source: .workspace/tmp/NT0058-v4.lean -/

set_option maxHeartbeats 800000

open scoped BigOperators

namespace NT0058V4

open Apostol_Ch14_Ex13

lemma type_component_eval_rotation (I : ℕ → ℂ) (r : ℕ)
    (hI : ∀ n, n % 5 ≠ r % 5 → I n = 0)
    (x ζ : ℂ) (hζ : ζ ^ 5 = 1) (j : ℕ)
    (hs : Summable (fun n => I n * x ^ n)) :
    (∑' n : ℕ, I n * (ζ ^ j * x) ^ n) =
      (∑' n : ℕ, I n * x ^ n) * ζ ^ (r * j) := by
  have hpow (k : ℕ) : ζ ^ k = ζ ^ (k % 5) := by
    conv_lhs => rw [show k = k % 5 + 5 * (k / 5) by omega]
    rw [pow_add, pow_mul, hζ, one_pow, mul_one]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [mul_pow]
  by_cases hn : n % 5 = r % 5
  · have hp : ζ ^ (n * j) = ζ ^ (r * j) := by
      rw [pow_mul, pow_mul, hpow n, hpow r, hn]
    rw [← pow_mul, mul_comm j n, hp]
    ring
  · rw [hI n hn]
    simp

lemma type_component_summable_rotation (I : ℕ → ℂ) (r : ℕ)
    (hI : ∀ n, n % 5 ≠ r % 5 → I n = 0)
    (x ζ : ℂ) (hζ : ζ ^ 5 = 1) (j : ℕ)
    (hs : Summable (fun n => I n * x ^ n)) :
    Summable (fun n => I n * (ζ ^ j * x) ^ n) := by
  have hpow (k : ℕ) : ζ ^ k = ζ ^ (k % 5) := by
    conv_lhs => rw [show k = k % 5 + 5 * (k / 5) by omega]
    rw [pow_add, pow_mul, hζ, one_pow, mul_one]
  have ht (n : ℕ) : I n * (ζ ^ j * x) ^ n = (I n * x ^ n) * ζ ^ (r * j) := by
    rw [mul_pow]
    by_cases hn : n % 5 = r % 5
    · have hp : ζ ^ (n * j) = ζ ^ (r * j) := by
        rw [pow_mul, pow_mul, hpow n, hpow r, hn]
      rw [← pow_mul, mul_comm j n, hp]
      ring
    · rw [hI n hn]
      simp
  exact (hs.mul_right _).congr (fun n => (ht n).symm)

private lemma root_sum (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  simpa [Finset.sum_range_succ, add_assoc] using
    hζ.geom_sum_eq_zero (by norm_num : 1 < 5)

private def quarticPolynomial (A B C : ℂ) : ℂ :=
    A ^ 4 - A ^ 3 * B - A ^ 3 * C + A ^ 2 * B ^ 2 +
      2 * A ^ 2 * B * C + A ^ 2 * C ^ 2 - A * B ^ 3 -
      3 * A * B ^ 2 * C + 2 * A * B * C ^ 2 - A * C ^ 3 +
      B ^ 4 - B ^ 3 * C + B ^ 2 * C ^ 2 - B * C ^ 3 + C ^ 4

private lemma quartic_product (A B C ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    (∏ h ∈ Finset.Icc 1 4,
        (A + ζ ^ h * B + ζ ^ (2 * h) * C)) = quarticPolynomial A B C := by
  have hne : ζ ≠ 1 := hζ.ne_one (by norm_num : 1 < 5)
  have h := NT0058Quartic.root_quartic A B C ζ hζ.pow_eq_one hne
  norm_num [Finset.prod_Icc_succ_top, quarticPolynomial] at *
  convert h using 1 <;> ring

private def q0 (A B C : ℂ) : ℂ := A ^ 4 + 2 * A * B * C ^ 2 - B ^ 3 * C
private def q1 (A B C : ℂ) : ℂ := -A ^ 3 * B - A * C ^ 3 + B ^ 2 * C ^ 2
private def q2 (A B C : ℂ) : ℂ := -A ^ 3 * C + A ^ 2 * B ^ 2 - B * C ^ 3
private def q3 (A B C : ℂ) : ℂ := 2 * A ^ 2 * B * C - A * B ^ 3 + C ^ 4
private def q4 (A B C : ℂ) : ℂ := A ^ 2 * C ^ 2 - 3 * A * B ^ 2 * C + B ^ 4

private lemma quartic_split (A B C z : ℂ) (hz : z ^ 5 = 1) :
    quarticPolynomial A (z * B) (z ^ 2 * C) =
      q0 A B C + z * q1 A B C + z ^ 2 * q2 A B C +
        z ^ 3 * q3 A B C + z ^ 4 * q4 A B C := by
  dsimp [quarticPolynomial, q0, q1, q2, q3, q4]
  have hz6 : z ^ 6 = z := by calc
    _ = z ^ 5 * z := by ring
    _ = z := by rw [hz]; ring
  have hz7 : z ^ 7 = z ^ 2 := by calc
    _ = z ^ 5 * z ^ 2 := by ring
    _ = z ^ 2 := by rw [hz]; ring
  have hz8 : z ^ 8 = z ^ 3 := by calc
    _ = z ^ 5 * z ^ 3 := by ring
    _ = z ^ 3 := by rw [hz]; ring
  have hz10 : z ^ 10 = 1 := by rw [show 10 = 5 * 2 by norm_num, pow_mul, hz, one_pow]
  ring_nf
  simp only [hz, hz6, hz7, hz8, hz10]
  ring

private lemma quartic_average (A B C ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    (∑ j ∈ Finset.range 5, ζ ^ j *
      quarticPolynomial A (ζ ^ j * B) ((ζ ^ j) ^ 2 * C)) =
        5 * q4 A B C := by
  have ht (j : ℕ) :
      ζ ^ j * quarticPolynomial A (ζ ^ j * B) ((ζ ^ j) ^ 2 * C) =
        q0 A B C * ζ ^ (j * 1) + q1 A B C * ζ ^ (j * 2) +
          q2 A B C * ζ ^ (j * 3) + q3 A B C * ζ ^ (j * 4) +
          q4 A B C * ζ ^ (j * 5) := by
    rw [quartic_split A B C (ζ ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one]; simp)]
    ring_nf
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [show (∑ j ∈ Finset.range 5, ζ ^ (j * 1)) = (0 : ℂ) from by
      simpa using nt0057_root_filter ζ hζ 0,
    show (∑ j ∈ Finset.range 5, ζ ^ (j * 2)) = (0 : ℂ) from by
      simpa using nt0057_root_filter ζ hζ 1,
    show (∑ j ∈ Finset.range 5, ζ ^ (j * 3)) = (0 : ℂ) from by
      simpa using nt0057_root_filter ζ hζ 2,
    show (∑ j ∈ Finset.range 5, ζ ^ (j * 4)) = (0 : ℂ) from by
      simpa using nt0057_root_filter ζ hζ 3,
    show (∑ j ∈ Finset.range 5, ζ ^ (j * 5)) = (5 : ℂ) from by
      simpa using nt0057_root_filter ζ hζ 4]
  ring

lemma v4_eval (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (x : ℂ) (hx : ‖x‖ < 1)
    (hs₀ : Summable (fun n => I₀ n * x ^ n))
    (hs₁ : Summable (fun n => I₁ n * x ^ n))
    (hs₂ : Summable (fun n => I₂ n * x ^ n))
    (hAC : (∑' n, I₀ n * x ^ n) * (∑' n, I₂ n * x ^ n) =
      -(∑' n, I₁ n * x ^ n) ^ 2) :
    (∑' n : ℕ, V4 I₀ I₁ I₂ n * x ^ n) =
      5 * (∑' n : ℕ, I₁ n * x ^ n) ^ 4 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hp : IsPrimitiveRoot ζ 5 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hnorm : ‖ζ‖ = 1 := by
    have hn := congrArg norm hp.pow_eq_one
    simp only [norm_pow, norm_one] at hn
    exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by simpa using hn)
  let A : ℂ := ∑' n : ℕ, I₀ n * x ^ n
  let B : ℂ := ∑' n : ℕ, I₁ n * x ^ n
  let C : ℂ := ∑' n : ℕ, I₂ n * x ^ n
  let F : ℂ → ℂ := fun y =>
    ∑' n : ℕ, PowerSeries.coeff n (componentProduct I₀ I₁ I₂) * y ^ n
  have hsrot (j : ℕ) :
      Summable (fun n => I₀ n * (ζ ^ j * x) ^ n) ∧
      Summable (fun n => I₁ n * (ζ ^ j * x) ^ n) ∧
      Summable (fun n => I₂ n * (ζ ^ j * x) ^ n) :=
    ⟨type_component_summable_rotation I₀ 0 hI₀ x ζ hp.pow_eq_one j hs₀,
      type_component_summable_rotation I₁ 1 hI₁ x ζ hp.pow_eq_one j hs₁,
      type_component_summable_rotation I₂ 2 hI₂ x ζ hp.pow_eq_one j hs₂⟩
  have hFsum (j : ℕ) (hj : j ∈ Finset.range 5) :
      Summable (fun n : ℕ => PowerSeries.coeff n (componentProduct I₀ I₁ I₂) *
        (ζ ^ j * x) ^ n) := by
    have hs := hsrot j
    simpa only [componentProduct, ζ] using
      (nt0057_component_product_eval I₀ I₁ I₂ (ζ ^ j * x) ζ
        hs.1 hs.2.1 hs.2.2).1
  have hFval (j : ℕ) : F (ζ ^ j * x) =
      quarticPolynomial A (ζ ^ j * B) ((ζ ^ j) ^ 2 * C) := by
    have hs := hsrot j
    have heval := (nt0057_component_product_eval I₀ I₁ I₂ (ζ ^ j * x) ζ
      hs.1 hs.2.1 hs.2.2).2
    have h0 := type_component_eval_rotation I₀ 0 hI₀ x ζ hp.pow_eq_one j hs₀
    have h1 := type_component_eval_rotation I₁ 1 hI₁ x ζ hp.pow_eq_one j hs₁
    have h2 := type_component_eval_rotation I₂ 2 hI₂ x ζ hp.pow_eq_one j hs₂
    change F (ζ ^ j * x) = _ at heval
    rw [heval]
    simp_rw [h0, h1, h2]
    have hproduct := quartic_product A (ζ ^ j * B) ((ζ ^ j) ^ 2 * C) ζ hp
    calc
      _ = ∏ h ∈ Finset.Icc 1 4,
          (A + ζ ^ h * (ζ ^ j * B) + ζ ^ (2 * h) * ((ζ ^ j) ^ 2 * C)) := by
            apply Finset.prod_congr rfl
            intro h _
            simp [A, B, C, pow_mul]
            ring
      _ = _ := hproduct
  have hfilter := nt0057_series_filter
    (fun n => PowerSeries.coeff n (componentProduct I₀ I₁ I₂)) x ζ hp hFsum
  have havg :
      (∑ j ∈ Finset.range 5, ζ ^ j * F (ζ ^ j * x)) = 5 * q4 A B C := by
    simp_rw [hFval]
    exact quartic_average A B C ζ hp
  have hmasked :
      (∑' n : ℕ, (if n % 5 = 4 then
        PowerSeries.coeff n (componentProduct I₀ I₁ I₂) else 0) * x ^ n) =
          q4 A B C := by
    rw [havg] at hfilter
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    simpa only [mul_assoc] using hfilter.symm
  change (∑' n : ℕ, (if n % 5 = 4 then
    PowerSeries.coeff n (componentProduct I₀ I₁ I₂) else 0) * x ^ n) = _
  rw [hmasked]
  change q4 A B C = 5 * B ^ 4
  dsimp [q4]
  have hac : A * C = -B ^ 2 := hAC
  calc
    A ^ 2 * C ^ 2 - 3 * A * B ^ 2 * C + B ^ 4 =
        (A * C) ^ 2 - 3 * (A * C) * B ^ 2 + B ^ 4 := by ring
    _ = 5 * B ^ 4 := by rw [hac]; ring

private lemma partition_series_mul_euler :
    (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)) *
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) = 1 := by
  have hprod : HasProd
      (fun i : ℕ => ∑' j : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ ((i + 1) * j))
      (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)) := by
    convert Nat.Partition.hasProd_powerSeriesMk_card_restricted ℂ (fun _ => True) using 1
    simp [Nat.Partition.restricted]
  rw [← hprod.tprod_eq]
  rw [← hprod.multipliable.tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ)]
  simp [pow_mul, PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero]

private lemma euler_coeff_small (n : ℕ) (hn : n ≤ 4) :
    PowerSeries.coeff n
      (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) =
      if n = 0 then 1 else if n = 1 ∨ n = 2 then -1 else 0 := by
  rw [nt0057_formal_euler_coeff]
  rw [tsum_eq_sum (s := Finset.range 2) (by
    intro k hk
    have hk2 : 2 ≤ k := by simpa using hk
    have ha : n ≠ k * (3 * k + 1) / 2 := by
      have : 4 < k * (3 * k + 1) / 2 := by
        have h3 : 7 ≤ 3 * k + 1 := by omega
        have hprod : 14 ≤ k * (3 * k + 1) := by
          calc 14 = 2 * 7 := by norm_num
            _ ≤ k * (3 * k + 1) := Nat.mul_le_mul hk2 h3
        omega
      omega
    have hb : n ≠ (k + 1) * (3 * k + 2) / 2 := by
      have : 4 < (k + 1) * (3 * k + 2) / 2 := by
        have h3 : 8 ≤ 3 * k + 2 := by omega
        have hprod : 24 ≤ (k + 1) * (3 * k + 2) := by
          calc 24 = 3 * 8 := by norm_num
            _ ≤ (k + 1) * (3 * k + 2) := Nat.mul_le_mul (by omega) h3
        omega
      omega
    simp [ha, hb])]
  interval_cases n <;> norm_num [Finset.sum_range_succ] at *

private lemma partition_recurrence (n : ℕ) (hn : n ≤ 4) :
    (∑ k ∈ Finset.range (n + 1),
      (Fintype.card (Nat.Partition k) : ℂ) *
        (if n - k = 0 then 1 else if n - k = 1 ∨ n - k = 2 then -1 else 0)) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) partition_series_mul_euler
  have heq :
      (∑ k ∈ Finset.range (n + 1),
        (Fintype.card (Nat.Partition k) : ℂ) *
          PowerSeries.coeff (n - k)
            (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ))) =
        if n = 0 then 1 else 0 := by
    simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one] using h
  calc
    _ = ∑ k ∈ Finset.range (n + 1),
        (Fintype.card (Nat.Partition k) : ℂ) *
          PowerSeries.coeff (n - k)
            (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [euler_coeff_small _ (by omega)]
    _ = _ := heq

private lemma nt0058_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have h0 := partition_recurrence 0 (by norm_num)
  have h1 := partition_recurrence 1 (by norm_num)
  have h2 := partition_recurrence 2 (by norm_num)
  have h3 := partition_recurrence 3 (by norm_num)
  have h4 := partition_recurrence 4 (by norm_num)
  norm_num [Finset.sum_range_succ] at h0 h1 h2 h3 h4
  exact_mod_cast (show (Fintype.card (Nat.Partition 4) : ℂ) = 5 by
    linear_combination 2 * h2 + h3 + h4)

lemma ex13_reuse_complex_identity (I₀ I₁ I₂ : ℕ → ℂ)
    (hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0)
    (hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0)
    (hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0)
    (h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) =
        ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n)
    (hs : ∀ x : ℂ, ‖x‖ < 1 →
      Summable (fun n => I₀ n * x ^ n) ∧
      Summable (fun n => I₁ n * x ^ n) ∧
      Summable (fun n => I₂ n * x ^ n))
    (hB : ∀ x : ℂ, ‖x‖ < 1 →
      (∑' n : ℕ, I₁ n * x ^ n) =
        -x * ∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1)))
    (hAC : ∀ x : ℂ, ‖x‖ < 1 →
      (∑' n, I₀ n * x ^ n) * (∑' n, I₂ n * x ^ n) =
        -(∑' n, I₁ n * x ^ n) ^ 2) :
    ∀ y : ℂ, ‖y‖ < 1 →
      (∑' m : ℕ, (Apostol_Ch14_Ex13.p (5 * m + 4) : ℂ) * y ^ m) =
        5 * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1))) ^ 5 /
          (∏' n : ℕ, (1 - y ^ (n + 1))) ^ 6 := by
  intro y hy
  by_cases hy0 : y = 0
  · subst y
    have hp4 : Apostol_Ch14_Ex13.p 4 = 5 := nt0058_partition_four
    have hsum :
        (∑' m : ℕ, (Apostol_Ch14_Ex13.p (5 * m + 4) : ℂ) * 0 ^ m) =
          (Apostol_Ch14_Ex13.p 4 : ℂ) := by
      rw [tsum_eq_single 0]
      · norm_num
      · intro m hm
        simp [hm]
    rw [hsum, hp4]
    simp
  have hy0 : y ≠ 0 := hy0
  obtain ⟨x, hxpow⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 5)
  have hx : ‖x‖ < 1 := by
    apply (pow_lt_one_iff_of_nonneg (norm_nonneg x) (by norm_num : (5 : ℕ) ≠ 0)).mp
    rw [← norm_pow, hxpow]
    exact hy
  have hxsum := hs x hx
  have hv := v4_eval I₀ I₁ I₂ hI₀ hI₁ hI₂ x hx hxsum.1 hxsum.2.1 hxsum.2.2 (hAC x hx)
  have hc := (statement_c I₀ I₁ I₂ hI₀ hI₁ hI₂ h).2 x hx
  rw [hv, hB x hx] at hc
  have hleft :
      (∑' m : ℕ, (Apostol_Ch14_Ex13.p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        x ^ 4 * (∑' m : ℕ, (Apostol_Ch14_Ex13.p (5 * m + 4) : ℂ) * y ^ m) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [← hxpow, ← pow_mul, pow_add]
    ring
  rw [hleft] at hc
  have hx0 : x ≠ 0 := by intro hh; apply hy0; rw [← hxpow, hh]; simp
  apply (mul_left_cancel₀ (pow_ne_zero 4 hx0))
  have hx25 : x ^ 25 = y ^ 5 := by
    rw [show 25 = 5 * 5 by norm_num, pow_mul, hxpow]
  rw [hx25, hxpow] at hc
  have hneg :
      (-x * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1)))) ^ 4 =
        x ^ 4 * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1))) ^ 4 := by ring
  rw [hneg] at hc
  rw [hc]
  ring

end NT0058V4

namespace Apostol_Ch14_Ex15

private lemma pentagonal_coeff_eval (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) * x ^ n) =
      ∏' n : ℕ, (1 - x ^ (n + 1)) := by
  have ha := pentCoeffA_hasSum hx
  have hb := pentCoeffB_hasSum hx
  have hseries :
      (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) * x ^ n) =
        (∑' n : ℕ, pentCoeffA n * x ^ n) -
          (∑' n : ℕ, pentCoeffB n * x ^ n) := by
    rw [← ha.summable.tsum_sub hb.summable]
    apply tsum_congr
    intro n
    rw [pentagonal_coeff_eq_fibers]
    ring
  rw [hseries, ha.tsum_eq, hb.tsum_eq]
  rw [← (pentA_summable hx).tsum_sub (pentB_summable hx)]
  conv_lhs => arg 1; ext n; rw [← mul_sub]
  exact (pentagonalNumberTheorem_complex hx).symm

private lemma pentagonal_component_decomposition (n : ℕ) :
    (PowerSeries.coeff n (typeProj 0 (PowerSeries.pentagonalSeries ℂ)) +
      PowerSeries.coeff n (typeProj 1 (PowerSeries.pentagonalSeries ℂ)) +
      PowerSeries.coeff n (typeProj 2 (PowerSeries.pentagonalSeries ℂ))) =
        PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) := by
  by_cases h0 : n % 5 = 0
  · have h1 : n % 5 ≠ 1 := by omega
    have h2 : n % 5 ≠ 2 := by omega
    simp [typeProj, h0, h1, h2]
  by_cases h1 : n % 5 = 1
  · have h2 : n % 5 ≠ 2 := by omega
    simp [typeProj, h0, h1, h2]
  by_cases h2 : n % 5 = 2
  · simp [typeProj, h0, h1, h2]
  have hz : PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ) = 0 := by
    by_cases hr : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hr
      rcases NT0058CubeBridge.pentagonal_mod_five k with hk | hk | hk <;> omega
    · exact PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hr
  simp [typeProj, h0, h1, h2, hz]

private lemma canonical_euler (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (n + 1))) =
      ∑' n : ℕ,
        (PowerSeries.coeff n (typeProj 0 (PowerSeries.pentagonalSeries ℂ)) +
          PowerSeries.coeff n (typeProj 1 (PowerSeries.pentagonalSeries ℂ)) +
          PowerSeries.coeff n (typeProj 2 (PowerSeries.pentagonalSeries ℂ))) * x ^ n := by
  rw [← pentagonal_coeff_eval x hx]
  exact tsum_congr (fun n => by rw [pentagonal_component_decomposition])

private lemma ramanujan_complex (y : ℂ) (hy : ‖y‖ < 1) :
    (∑' m : ℕ, (p (5 * m + 4) : ℂ) * y ^ m) =
      5 * (∏' n : ℕ, (1 - (y ^ 5) ^ (n + 1))) ^ 5 /
        (∏' n : ℕ, (1 - y ^ (n + 1))) ^ 6 := by
  let I₀ : ℕ → ℂ := fun n => PowerSeries.coeff n
    (typeProj 0 (PowerSeries.pentagonalSeries ℂ))
  let I₁ : ℕ → ℂ := fun n => PowerSeries.coeff n
    (typeProj 1 (PowerSeries.pentagonalSeries ℂ))
  let I₂ : ℕ → ℂ := fun n => PowerSeries.coeff n
    (typeProj 2 (PowerSeries.pentagonalSeries ℂ))
  have hI₀ : ∀ n, n % 5 ≠ 0 → I₀ n = 0 := by
    intro n hn
    simp [I₀, typeProj, hn]
  have hI₁ : ∀ n, n % 5 ≠ 1 → I₁ n = 0 := by
    intro n hn
    simp [I₁, typeProj, hn]
  have hI₂ : ∀ n, n % 5 ≠ 2 → I₂ n = 0 := by
    intro n hn
    simp [I₂, typeProj, hn]
  have h : ∀ x : ℂ, ‖x‖ < 1 →
      (∏' n : ℕ, (1 - x ^ (n + 1))) =
        ∑' n : ℕ, (I₀ n + I₁ n + I₂ n) * x ^ n := by
    intro x hx
    exact canonical_euler x hx
  have hs : ∀ x : ℂ, ‖x‖ < 1 →
      Summable (fun n => I₀ n * x ^ n) ∧
      Summable (fun n => I₁ n * x ^ n) ∧
      Summable (fun n => I₂ n * x ^ n) := by
    intro x hx
    exact ⟨pentagonal_eval_summable hx 0,
      pentagonal_eval_summable hx 1, pentagonal_eval_summable hx 2⟩
  have hB : ∀ x : ℂ, ‖x‖ < 1 →
      (∑' n : ℕ, I₁ n * x ^ n) =
        -x * ∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1)) := by
    intro x hx
    exact pentagonal_component_one_eval_eq_product hx
  have hAC : ∀ x : ℂ, ‖x‖ < 1 →
      (∑' n, I₀ n * x ^ n) * (∑' n, I₂ n * x ^ n) =
        -(∑' n, I₁ n * x ^ n) ^ 2 := by
    intro x hx
    exact pentagonal_component_eval_AC hx
  exact NT0058V4.ex13_reuse_complex_identity I₀ I₁ I₂
    hI₀ hI₁ hI₂ h hs hB hAC y hy

/-- Ramanujan's partition identity after extracting the residue-four component. -/
theorem statement_a :
    ∃ c : ℂ, ∀ x : ℂ, ‖x‖ < 1 →
      (∑' m : ℕ, (p (5 * m + 4) : ℂ) * x ^ (5 * m + 4)) =
        c * x ^ 4 *
          ((∏' n : ℕ, (1 - (x ^ 25) ^ (n + 1))) ^ 5 /
            (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 6) := by
  exact statement_a_of_complex_identity ramanujan_complex

/-- Ramanujan's identity for real `0 ≤ x < 1`. -/
theorem statement_b (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    ∑' m : ℕ, (p (5 * m + 4) : ℝ) * x ^ m =
      5 * (∏' n : ℕ, (1 - (x ^ 5) ^ (n + 1))) ^ 5 /
        (∏' n : ℕ, (1 - x ^ (n + 1))) ^ 6 := by
  exact statement_b_of_complex_identity ramanujan_complex x hx hx1

end Apostol_Ch14_Ex15



