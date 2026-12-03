/- @problem
id:          NT-0059
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Apostol_Ch14_Ex7.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/68
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# q-Pochhammer symbol and Gaussian binomial coefficient

This file defines the finite q-Pochhammer symbol $(a;q)_n$ and the Gaussian
binomial coefficient $\binom{n}{k}_q$, together with their basic properties.

## Main definitions

* `qSeries.qPochhammer a q n` — the finite q-Pochhammer symbol
  $(a;q)_n = \prod_{k=0}^{n-1}(1 - a q^k)$.
* `qSeries.qBinom n k q` — the Gaussian binomial coefficient $\binom{n}{k}_q$,
  defined via the q-Pascal recurrence.

## Main results

* `qSeries.qPochhammer_succ` — the recurrence $(a;q)_{n+1} = (a;q)_n (1 - aq^n)$.
* `qSeries.qBinom_succ_succ` — the q-Pascal recurrence.
* `qSeries.qBinom_eq_zero_of_lt` — vanishing above the diagonal.
* `qSeries.qBinom_self` — diagonal value is 1.
* `qSeries.qBinom_mul_qPochhammer_mul_qPochhammer` — closed-form identity
  $\binom{n}{k}_q (q;q)_k (q;q)_{n-k} = (q;q)_n$.
-/

open Finset Filter
open scoped Topology

namespace qSeries

variable {R : Type*}

/-- **Finite q-Pochhammer symbol.**
$(a;q)_n = \prod_{k=0}^{n-1} (1 - a q^k)$. -/
def qPochhammer [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ k ∈ range n, (1 - a * q ^ k)

/-- The empty q-Pochhammer product $(a;q)_0 = 1$. -/
@[simp]
theorem qPochhammer_zero [CommRing R] (a q : R) : qPochhammer a q 0 = 1 := by
  simp [qPochhammer]

/-- **Recurrence for q-Pochhammer.** $(a;q)_{n+1} = (a;q)_n \cdot (1 - a q^n)$. -/
theorem qPochhammer_succ [CommRing R] (a q : R) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
  simp [qPochhammer, prod_range_succ]

/-- **Gaussian binomial coefficient** $\binom{n}{k}_q$.

Defined by the q-Pascal recurrence so that the result is always a polynomial
in $q$ (no division). The boundary cases are
$\binom{0}{0}_q = 1$, $\binom{0}{k+1}_q = 0$, $\binom{n+1}{0}_q = 1$. -/
def qBinom [CommRing R] : ℕ → ℕ → R → R
  | 0,     0,     _ => 1
  | 0,     _ + 1, _ => 0
  | _ + 1, 0,     _ => 1
  | n + 1, k + 1, q => qBinom n (k + 1) q + q ^ (n - k) * qBinom n k q

/-- The Gaussian binomial coefficient $\binom{0}{0}_q = 1$. -/
@[simp] theorem qBinom_zero_zero [CommRing R] (q : R) : qBinom 0 0 q = 1 := rfl

/-- The Gaussian binomial coefficient $\binom{0}{k+1}_q = 0$. -/
@[simp] theorem qBinom_zero_succ [CommRing R] (k : ℕ) (q : R) :
    qBinom 0 (k + 1) q = 0 := rfl

/-- The Gaussian binomial coefficient $\binom{n+1}{0}_q = 1$. -/
@[simp] theorem qBinom_succ_zero [CommRing R] (n : ℕ) (q : R) :
    qBinom (n + 1) 0 q = 1 := rfl

/-- The Gaussian binomial coefficient $\binom{n}{0}_q = 1$ for all $n$. -/
@[simp] theorem qBinom_zero_right [CommRing R] (n : ℕ) (q : R) :
    qBinom n 0 q = 1 := by cases n <;> rfl

/-- The q-Pascal recurrence $\binom{n+1}{k+1}_q = \binom{n}{k+1}_q + q^{n-k}\binom{n}{k}_q$. -/
theorem qBinom_succ_succ [CommRing R] (n k : ℕ) (q : R) :
    qBinom (n + 1) (k + 1) q
      = qBinom n (k + 1) q + q ^ (n - k) * qBinom n k q := rfl

/-- $\binom{n}{k}_q = 0$ whenever $k > n$. -/
theorem qBinom_eq_zero_of_lt [CommRing R] (q : R) :
    ∀ {n k : ℕ}, n < k → qBinom n k q = 0
  | 0,     0,     h => absurd h (Nat.lt_irrefl _)
  | 0,     _ + 1, _ => rfl
  | _ + 1, 0,     h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [qBinom_succ_succ,
        qBinom_eq_zero_of_lt q (show n < k + 1 by omega),
        qBinom_eq_zero_of_lt q (show n < k by omega)]
    ring

/-- $\binom{n}{n}_q = 1$. -/
theorem qBinom_self [CommRing R] (q : R) : ∀ n : ℕ, qBinom n n q = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        qBinom_self q n, Nat.sub_self, pow_zero]
    ring

/-- **Closed-form identity.**
For $k \leq n$: $\binom{n}{k}_q (q;q)_k (q;q)_{n-k} = (q;q)_n$. -/
theorem qBinom_mul_qPochhammer_mul_qPochhammer [CommRing R] (q : R) :
    ∀ {n k : ℕ}, k ≤ n →
      qBinom n k q * qPochhammer q q k * qPochhammer q q (n - k)
        = qPochhammer q q n := by
  intro n
  induction n with
  | zero =>
      intro k hk
      interval_cases k
      simp [ qBinom, qPochhammer ]
  | succ n ih =>
      intro k hk
      rcases k with _ | k
      · simp [ qBinom_succ_zero ]
      · rcases lt_or_eq_of_le hk with hlt | heq
        · have hk1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
          have hk2 : k ≤ n := by omega
          have ih1 := ih hk1
          have ih2 := ih hk2
          have hpow1 : q * q ^ (n - (k + 1)) = q ^ (n - k) := by
            rw [show (n - k : ℕ) = (n - (k + 1)) + 1 from by omega, pow_succ']
          have hpow2 : q ^ (n - k) * (q * q ^ k) = q * q ^ n := by
            rw [show q ^ (n - k) * (q * q ^ k) = q * (q ^ (n - k) * q ^ k)
                  from by ring, ← pow_add, Nat.sub_add_cancel hk2]
          have hnk_split :
              qPochhammer q q (n - k)
                = qPochhammer q q (n - (k + 1)) * (1 - q * q ^ (n - (k + 1))) := by
            rw [show (n - k : ℕ) = (n - (k + 1)) + 1 from by omega,
                qPochhammer_succ]
          have ih1' :
              qBinom n (k + 1) q * (qPochhammer q q k * (1 - q * q ^ k))
                  * qPochhammer q q (n - (k + 1))
                = qPochhammer q q n := by
            rw [← qPochhammer_succ]; exact ih1
          have ih2_split :
              qBinom n k q * qPochhammer q q k
                  * (qPochhammer q q (n - (k + 1)) * (1 - q * q ^ (n - (k + 1))))
                = qPochhammer q q n := by
            rw [← hnk_split]; exact ih2
          have h_rhs_pow :
              q * q ^ n = q * q ^ (n - (k + 1)) * (q * q ^ k) := by
            rw [← hpow2, ← hpow1]
          rw [qBinom_succ_succ,
              show (n + 1) - (k + 1) = n - k from by omega,
              hnk_split, qPochhammer_succ q q k, qPochhammer_succ q q n,
              ← hpow1, h_rhs_pow]
          linear_combination
            (1 - q * q ^ (n - (k + 1))) * ih1'
              + q * q ^ (n - (k + 1)) * (1 - q * q ^ k) * ih2_split
        · have hkn : k = n := by omega
          rw [hkn, qBinom_succ_succ,
              qBinom_eq_zero_of_lt q (Nat.lt_succ_self _),
              qBinom_self, Nat.sub_self, pow_zero,
              show (n + 1) - (n + 1) = 0 from by omega,
              qPochhammer_zero]
          ring

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Finite q-binomial theorem

This file proves the finite q-binomial theorem:
$$\prod_{k=0}^{n-1}(1 + z q^k) = \sum_{k=0}^{n} q^{\binom{k}{2}} \binom{n}{k}_q z^k.$$

## Main results

* `qSeries.qBinom_finite_thm` — the finite q-binomial theorem.
-/

open Finset Filter
open scoped Topology

namespace qSeries

variable {R : Type*}

/-- Helper: $(k+1).choose\, 2 = k.choose\, 2 + k$. -/
private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- **Finite q-binomial theorem.**
$$\prod_{k=0}^{n-1}(1 + z q^k) = \sum_{k=0}^{n} q^{\binom{k}{2}} \binom{n}{k}_q z^k.$$ -/
theorem qBinom_finite_thm [CommRing R] (q z : R) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + z * q ^ k)
      = ∑ k ∈ Finset.range (n + 1), q ^ k.choose 2 * qBinom n k q * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      rw [Finset.sum_range_succ'
            (fun k => q ^ k.choose 2 * qBinom (n + 1) k q * z ^ k) (n + 1)]
      simp only [Nat.choose_zero_succ, pow_zero, qBinom_succ_zero, mul_one]
      have stepB :
          (∑ k ∈ Finset.range (n + 1),
              q ^ (k + 1).choose 2 * qBinom (n + 1) (k + 1) q * z ^ (k + 1))
            = (∑ k ∈ Finset.range (n + 1),
                  q ^ (k + 1).choose 2 * qBinom n (k + 1) q * z ^ (k + 1))
              + ∑ k ∈ Finset.range (n + 1),
                  q ^ (k + 1).choose 2 * q ^ (n - k) * qBinom n k q
                    * z ^ (k + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [qBinom_succ_succ]
        ring
      rw [stepB]
      have stepC :
          (∑ k ∈ Finset.range (n + 1),
              q ^ (k + 1).choose 2 * q ^ (n - k) * qBinom n k q * z ^ (k + 1))
            = z * q ^ n *
                ∑ k ∈ Finset.range (n + 1),
                    q ^ k.choose 2 * qBinom n k q * z ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [choose_two_succ k, pow_add q (k.choose 2) k,
            mul_assoc (q ^ k.choose 2) (q ^ k) (q ^ (n - k)),
            ← pow_add q k (n - k),
            show k + (n - k) = n from by omega,
            pow_succ z k]
        ring
      rw [stepC]
      have stepD :
          (∑ k ∈ Finset.range (n + 1), q ^ k.choose 2 * qBinom n k q * z ^ k)
            = (∑ k ∈ Finset.range (n + 1),
                  q ^ (k + 1).choose 2 * qBinom n (k + 1) q * z ^ (k + 1)) + 1 := by
        have h := Finset.sum_range_succ'
          (fun k => q ^ k.choose 2 * qBinom n k q * z ^ k) (n + 1)
        simp only [Nat.choose_zero_succ, pow_zero, qBinom_zero_right, mul_one] at h
        rw [Finset.sum_range_succ
              (f := fun k => q ^ k.choose 2 * qBinom n k q * z ^ k) (n := n + 1),
            qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)] at h
        simp only [mul_zero, zero_mul, add_zero] at h
        exact h
      linear_combination stepD

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Infinite q-Pochhammer symbol

Under $\|q\| < 1$, the infinite product $(a;q)_\infty = \prod_{k \geq 0}(1 - aq^k)$
converges. We define it via `tprod` and prove convergence, non-vanishing, and
partial-product convergence.

## Main definitions

* `qSeries.qPochhammerInf a q` — the infinite q-Pochhammer symbol $(a;q)_\infty$.

## Main results

* `qSeries.multipliable_one_sub_smul_qpow` — multipliability for $\|q\| < 1$.
* `qSeries.tendsto_qPochhammer` — partial products converge to $(a;q)_\infty$.
* `qSeries.qPochhammerInf_z_q_ne_zero` — non-vanishing for $\|z\| < 1$, $\|q\| < 1$.
* `qSeries.qPochhammerInf_recursion` — telescoping $(z;q)_\infty = (1-z)(zq;q)_\infty$.
-/

open Finset Filter
open scoped Topology

namespace qSeries

/-- **Infinite q-Pochhammer symbol** $(a;q)_\infty = \prod_{k=0}^{\infty}(1 - aq^k)$.

Defined unconditionally as a `tprod`; convergence (under $\|q\| < 1$) is provided
by `multipliable_one_sub_smul_qpow`. -/
noncomputable def qPochhammerInf (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a * q ^ k)

/-- For $\|q\| < 1$, the product $\prod_{k \geq 0}(1 - aq^k)$ is multipliable. -/
theorem multipliable_one_sub_smul_qpow {a q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => 1 - a * q ^ k) := by
  have h_geom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have h_summ : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    have eq : (fun n : ℕ => ‖-(a * q ^ n)‖) = (fun n => ‖a‖ * ‖q‖ ^ n) := by
      ext n; rw [norm_neg, norm_mul, norm_pow]
    rw [eq]
    exact h_geom.mul_left ‖a‖
  have key : Multipliable (fun k : ℕ => 1 + -(a * q ^ k)) :=
    multipliable_one_add_of_summable h_summ
  simpa [sub_eq_add_neg] using key

/-- **Non-vanishing of $(q;q)_n$ for $\|q\| < 1$.** -/
theorem qPochhammer_q_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q q n ≠ 0 := by
  rw [qPochhammer, Finset.prod_ne_zero_iff]
  intro k _ h
  rw [show (1 : ℂ) - q * q ^ k = 1 - q ^ (k + 1) from by ring] at h
  have h1 : q ^ (k + 1) = 1 := by linear_combination -h
  have hn1 : ‖q ^ (k + 1)‖ = 1 := by rw [h1]; simp
  rw [norm_pow] at hn1
  have hqp : ‖q‖ ^ (k + 1) < 1 :=
    pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
  linarith

/-- **Non-vanishing of $(z;q)_n$ when $\|z\| < 1$ and $\|q\| \le 1$.** -/
theorem qPochhammer_z_q_ne_zero {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ ≤ 1)
    (n : ℕ) : qPochhammer z q n ≠ 0 := by
  rw [qPochhammer, Finset.prod_ne_zero_iff]
  intro k _ h
  have h1 : z * q ^ k = 1 := by linear_combination -h
  have hnorm : ‖z * q ^ k‖ = 1 := by rw [h1]; simp
  rw [norm_mul, norm_pow] at hnorm
  have hqkle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  nlinarith [norm_nonneg z, norm_nonneg q, pow_nonneg (norm_nonneg q) k]

/-- Helper: $(a;q)_\infty \neq 0$ when every factor is nonzero. -/
theorem qPochhammerInf_ne_zero_of_factors {a q : ℂ} (hq : ‖q‖ < 1)
    (hfac : ∀ k : ℕ, (1 : ℂ) - a * q ^ k ≠ 0) :
    qPochhammerInf a q ≠ 0 := by
  have h_geom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have h_summ : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    have eq : (fun n : ℕ => ‖-(a * q ^ n)‖) = (fun n => ‖a‖ * ‖q‖ ^ n) := by
      ext n; rw [norm_neg, norm_mul, norm_pow]
    rw [eq]
    exact h_geom.mul_left ‖a‖
  have h_ne : ∀ i, (1 : ℂ) + -(a * q ^ i) ≠ 0 := by
    intro i
    rw [show (1 : ℂ) + -(a * q ^ i) = 1 - a * q ^ i from by ring]
    exact hfac i
  have h_main : (∏' k : ℕ, ((1 : ℂ) + -(a * q ^ k))) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable h_ne h_summ
  unfold qPochhammerInf
  have h_eq : (fun k : ℕ => (1 : ℂ) - a * q ^ k)
                = (fun k => (1 : ℂ) + -(a * q ^ k)) := by
    ext k; ring
  rw [h_eq]
  exact h_main

/-- **Non-vanishing of $(z;q)_\infty$ for $\|z\| < 1, \|q\| < 1$.** -/
theorem qPochhammerInf_z_q_ne_zero {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    qPochhammerInf z q ≠ 0 := by
  apply qPochhammerInf_ne_zero_of_factors hq
  intro k h
  have h1 : z * q ^ k = 1 := by linear_combination -h
  have hnorm : ‖z * q ^ k‖ = 1 := by rw [h1]; simp
  rw [norm_mul, norm_pow] at hnorm
  have hqkle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  nlinarith [norm_nonneg z, norm_nonneg q, pow_nonneg (norm_nonneg q) k]

/-- **Partial products converge to $(a;q)_\infty$.** -/
theorem tendsto_qPochhammer {a q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n => qPochhammer a q n) atTop (𝓝 (qPochhammerInf a q)) := by
  have hmul : Multipliable (fun k : ℕ => 1 - a * q ^ k) :=
    multipliable_one_sub_smul_qpow hq
  simpa [qPochhammer, qPochhammerInf] using hmul.hasProd.tendsto_prod_nat

/-- **Telescoping recursion for $(z;q)_\infty$.**
$(z;q)_\infty = (1 - z) \cdot (zq;q)_\infty$. -/
theorem qPochhammerInf_recursion {z q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf z q = (1 - z) * qPochhammerInf (z * q) q := by
  have h_fin : ∀ n : ℕ,
      qPochhammer z q (n + 1) = (1 - z) * qPochhammer (z * q) q n := by
    intro n
    induction n with
    | zero => simp [qPochhammer_succ, qPochhammer_zero]
    | succ n ih =>
        rw [qPochhammer_succ z q (n + 1), ih, qPochhammer_succ (z * q) q n,
            show (z * q) * q ^ n = z * q ^ (n + 1) from by ring]
        ring
  have hLHS : Tendsto (fun n => qPochhammer z q (n + 1)) atTop
                (𝓝 (qPochhammerInf z q)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_qPochhammer hq)
  have hRHS : Tendsto (fun n => (1 - z) * qPochhammer (z * q) q n) atTop
                (𝓝 ((1 - z) * qPochhammerInf (z * q) q)) :=
    (tendsto_qPochhammer (a := z * q) hq).const_mul (1 - z)
  have heq : (fun n => qPochhammer z q (n + 1))
              = (fun n => (1 - z) * qPochhammer (z * q) q n) := funext h_fin
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# The Cauchy identity (infinite q-binomial theorem)

This file proves the **infinite q-binomial / Cauchy identity**:
for $\|q\| < 1$ and $\|z\| < 1$,
$$\sum_{n=0}^{\infty} \frac{(a;q)_n}{(q;q)_n} z^n = \frac{(az;q)_\infty}{(z;q)_\infty}.$$

The proof follows Heine's classical functional-equation argument.

## Main results

* `qSeries.qBinom_infinite_thm` — the Cauchy identity.
-/

open Finset Filter
open scoped Topology

namespace qSeries

section CauchyIdentity

/-- The coefficient sequence $c_n = (a;q)_n / (q;q)_n$. -/
noncomputable def cauchyCoeff (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer a q n / qPochhammer q q n

/-- The zeroth Cauchy coefficient $c_0 = 1$. -/
@[simp] theorem cauchyCoeff_zero (a q : ℂ) : cauchyCoeff a q 0 = 1 := by
  simp [cauchyCoeff]

/-- **Coefficient recurrence.** $c_{n+1}(1 - q^{n+1}) = c_n(1 - aq^n)$. -/
theorem cauchyCoeff_succ_mul {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    cauchyCoeff a q (n + 1) * (1 - q ^ (n + 1))
      = cauchyCoeff a q n * (1 - a * q ^ n) := by
  unfold cauchyCoeff
  have hqn : qPochhammer q q n ≠ 0 := qPochhammer_q_q_ne_zero hq n
  have hqn1 : qPochhammer q q (n + 1) ≠ 0 := qPochhammer_q_q_ne_zero hq (n + 1)
  rw [qPochhammer_succ a q n, qPochhammer_succ q q n,
      show (1 : ℂ) - q * q ^ n = 1 - q ^ (n + 1) from by ring]
  have hq_ne : (1 : ℂ) - q ^ (n + 1) ≠ 0 := by
    intro habs
    apply hqn1
    rw [qPochhammer_succ q q n,
        show (1 : ℂ) - q * q ^ n = 1 - q ^ (n + 1) from by ring,
        habs, mul_zero]
  field_simp

/-- **Boundedness of the coefficients.** -/
theorem cauchyCoeff_bounded {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    ∃ C, ∀ n, ‖cauchyCoeff a q n‖ ≤ C := by
  have hnum : Tendsto (fun n => ‖qPochhammer a q n‖) atTop
      (𝓝 ‖qPochhammerInf a q‖) := (tendsto_qPochhammer hq).norm
  have hden : Tendsto (fun n => ‖qPochhammer q q n‖) atTop
      (𝓝 ‖qPochhammerInf q q‖) := (tendsto_qPochhammer hq).norm
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖qPochhammer a q n‖ ≤ M := by
    rcases hnum.bddAbove_range with ⟨M, hM⟩
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  have hden_ne : qPochhammerInf q q ≠ 0 := by
    apply qPochhammerInf_ne_zero_of_factors hq
    intro k h
    rw [show (1 : ℂ) - q * q ^ k = 1 - q ^ (k + 1) from by ring] at h
    have h1 : q ^ (k + 1) = 1 := by linear_combination -h
    have hn1 : ‖q ^ (k + 1)‖ = 1 := by rw [h1]; simp
    rw [norm_pow] at hn1
    have : ‖q‖ ^ (k + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
    linarith
  have hden_pos : 0 < ‖qPochhammerInf q q‖ := norm_pos_iff.mpr hden_ne
  set ε : ℝ := ‖qPochhammerInf q q‖ / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  have hev : ∀ᶠ n in atTop, ε < ‖qPochhammer q q n‖ := by
    have := hden.eventually (eventually_gt_nhds (half_lt_self hden_pos))
    simpa [hε_def] using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max (M / ε) ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
              (fun k => ‖cauchyCoeff a q k‖)), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hd_lt : ε < ‖qPochhammer q q n‖ := hN n hn
    unfold cauchyCoeff
    rw [norm_div]
    have hineq : ‖qPochhammer a q n‖ / ‖qPochhammer q q n‖ ≤ M / ε := by
      apply div_le_div₀ (le_trans (norm_nonneg _) (hM n)) (hM n) hε_pos hd_lt.le
    exact le_trans hineq (le_max_left _ _)
  · have hn' : n < N := Nat.lt_of_not_le hn
    apply le_trans _ (le_max_right (M / ε) _)
    exact Finset.le_sup' (fun k => ‖cauchyCoeff a q k‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn'))

/-- The series $\sum_n c_n z^n$ is summable for $\|z\| < 1$. -/
theorem cauchy_summable {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => cauchyCoeff a q n * z ^ n) := by
  obtain ⟨C, hC⟩ := cauchyCoeff_bounded hq a
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  apply Summable.of_norm_bounded (g := fun n => C * ‖z‖ ^ n)
  · exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  · intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hC n) le_rfl (pow_nonneg (norm_nonneg z) n) hCnn

/-- **Functional equation for $G$.**
$(1-z)\, G(z) = (1 - az)\, G(qz)$. -/
theorem cauchy_functional_eq_G (a z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * (qPochhammerInf (a * z) q / qPochhammerInf z q)
      = (1 - a * z) *
          (qPochhammerInf (a * z * q) q / qPochhammerInf (z * q) q) := by
  have hzq : ‖z * q‖ < 1 := by
    rw [norm_mul]
    by_cases hzz : z = 0
    · simp [hzz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzz
      calc ‖z‖ * ‖q‖ < ‖z‖ * 1 :=
              mul_lt_mul_of_pos_left hq hz_pos
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
  have hz_ne : qPochhammerInf z q ≠ 0 := qPochhammerInf_z_q_ne_zero hz hq
  have hzq_ne : qPochhammerInf (z * q) q ≠ 0 :=
    qPochhammerInf_z_q_ne_zero hzq hq
  have hGz : qPochhammerInf z q = (1 - z) * qPochhammerInf (z * q) q :=
    qPochhammerInf_recursion hq
  have hGaz : qPochhammerInf (a * z) q
                = (1 - a * z) * qPochhammerInf (a * z * q) q :=
    qPochhammerInf_recursion hq
  rw [hGz, hGaz]
  have hone_sub_z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h; have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hz; norm_num at hz
  field_simp

private theorem hasSum_one_sub_mul_F {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if n = 0 then (1 : ℂ)
                          else (cauchyCoeff a q n - cauchyCoeff a q (n - 1)) * z ^ n)
      ((1 - z) * ∑' n, cauchyCoeff a q n * z ^ n) := by
  set F := ∑' n, cauchyCoeff a q n * z ^ n
  have hSum : Summable (fun n : ℕ => cauchyCoeff a q n * z ^ n) :=
    cauchy_summable hq hz
  have hF : HasSum (fun n => cauchyCoeff a q n * z ^ n) F := hSum.hasSum
  have hshifted : HasSum (fun n => cauchyCoeff a q n * z ^ (n + 1)) (z * F) := by
    have h := hF.mul_left z
    convert h using 1; ext n; ring
  let g : ℕ → ℂ := fun n => if n = 0 then 0 else cauchyCoeff a q (n - 1) * z ^ n
  have hg_succ_eq : (fun n => g (n + 1))
                = (fun n => cauchyCoeff a q n * z ^ (n + 1)) := by
    funext n; simp [g]
  have hg_zero : g 0 = 0 := by simp [g]
  have hg : HasSum g (z * F) := by
    have h1 : HasSum (fun n => g (n + 1)) (z * F) := by
      rw [hg_succ_eq]; exact hshifted
    have h2 : (z * F) = (z * F) - ∑ i ∈ Finset.range 1, g i := by
      simp [hg_zero]
    rw [h2] at h1
    exact (hasSum_nat_add_iff' (f := g) 1).mp h1
  have hdiff : HasSum (fun n => cauchyCoeff a q n * z ^ n - g n) (F - z * F) :=
    hF.sub hg
  have hfunc : (fun n : ℕ => if n = 0 then (1 : ℂ)
                              else (cauchyCoeff a q n - cauchyCoeff a q (n - 1)) * z ^ n)
                = (fun n : ℕ => cauchyCoeff a q n * z ^ n - g n) := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [g, cauchyCoeff_zero]
    · simp only [if_neg hn, g]; ring
  rw [hfunc]
  have h_target : (1 - z) * F = F - z * F := by ring
  rw [h_target]
  exact hdiff

private theorem hasSum_one_sub_az_mul_F_qz {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if n = 0 then (1 : ℂ)
                          else (cauchyCoeff a q n * q ^ n
                                  - a * cauchyCoeff a q (n - 1) * q ^ (n - 1)) * z ^ n)
      ((1 - a * z) * ∑' n, cauchyCoeff a q n * (q * z) ^ n) := by
  set Fqz := ∑' n, cauchyCoeff a q n * (q * z) ^ n
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    by_cases hzz : z = 0
    · simp [hzz]
    · have : 0 < ‖z‖ := norm_pos_iff.mpr hzz
      calc ‖q‖ * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hq this
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
  have hF : HasSum (fun n => cauchyCoeff a q n * (q * z) ^ n) Fqz :=
    (cauchy_summable hq hqz).hasSum
  have hF' : HasSum (fun n => cauchyCoeff a q n * q ^ n * z ^ n) Fqz := by
    convert hF using 1; ext n; rw [mul_pow]; ring
  have hshifted : HasSum (fun n => a * cauchyCoeff a q n * q ^ n * z ^ (n + 1))
                          (a * z * Fqz) := by
    have h := hF'.mul_left (a * z)
    convert h using 1; ext n; ring
  let g : ℕ → ℂ := fun n => if n = 0 then 0
                              else a * cauchyCoeff a q (n - 1) * q ^ (n - 1) * z ^ n
  have hg_succ_eq : (fun n => g (n + 1))
                = (fun n => a * cauchyCoeff a q n * q ^ n * z ^ (n + 1)) := by
    funext n; simp [g]
  have hg_zero : g 0 = 0 := by simp [g]
  have hg : HasSum g (a * z * Fqz) := by
    have h1 : HasSum (fun n => g (n + 1)) (a * z * Fqz) := by
      rw [hg_succ_eq]; exact hshifted
    have h2 : (a * z * Fqz) = (a * z * Fqz) - ∑ i ∈ Finset.range 1, g i := by
      simp [hg_zero]
    rw [h2] at h1
    exact (hasSum_nat_add_iff' (f := g) 1).mp h1
  have hdiff : HasSum (fun n => cauchyCoeff a q n * q ^ n * z ^ n - g n)
                (Fqz - a * z * Fqz) := hF'.sub hg
  have hfunc : (fun n : ℕ => if n = 0 then (1 : ℂ)
                              else (cauchyCoeff a q n * q ^ n
                                      - a * cauchyCoeff a q (n - 1) * q ^ (n - 1)) * z ^ n)
                = (fun n : ℕ => cauchyCoeff a q n * q ^ n * z ^ n - g n) := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [g, cauchyCoeff_zero]
    · simp only [if_neg hn, g]; ring
  rw [hfunc]
  have h_target : (1 - a * z) * Fqz = Fqz - a * z * Fqz := by ring
  rw [h_target]
  exact hdiff

/-- **Functional equation for $F$.**
$(1-z)\, F(z) = (1 - az)\, F(qz)$. -/
theorem cauchy_functional_eq_F {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * ∑' n, cauchyCoeff a q n * z ^ n
      = (1 - a * z) * ∑' n, cauchyCoeff a q n * (q * z) ^ n := by
  have hL := hasSum_one_sub_mul_F (a := a) (q := q) (z := z) hq hz
  have hR := hasSum_one_sub_az_mul_F_qz (a := a) (q := q) (z := z) hq hz
  have hfunc : (fun n : ℕ => if n = 0 then (1 : ℂ)
                  else (cauchyCoeff a q n - cauchyCoeff a q (n - 1)) * z ^ n)
              = (fun n : ℕ => if n = 0 then (1 : ℂ)
                  else (cauchyCoeff a q n * q ^ n
                          - a * cauchyCoeff a q (n - 1) * q ^ (n - 1)) * z ^ n) := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Nat.succ_sub_one]
      have hrec := cauchyCoeff_succ_mul (a := a) hq m
      have hcoef : cauchyCoeff a q (m + 1) - cauchyCoeff a q m
                    = cauchyCoeff a q (m + 1) * q ^ (m + 1)
                        - a * cauchyCoeff a q m * q ^ m := by
        linear_combination hrec
      rw [hcoef]
  rw [hfunc] at hL
  exact hL.unique hR

/-- **Iterated functional equation.** -/
theorem iterated_functional_eq_disc {H : ℂ → ℂ} {a q : ℂ} (hq : ‖q‖ < 1)
    (hH : ∀ w, ‖w‖ < 1 → (1 - w) * H w = (1 - a * w) * H (q * w))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ n : ℕ, H z * qPochhammer z q n
              = H (q ^ n * z) * qPochhammer (a * z) q n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hqnz : ‖q ^ n * z‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖q‖ ^ n * ‖z‖
            ≤ 1 * ‖z‖ := by
              apply mul_le_mul_of_nonneg_right
                (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ = ‖z‖ := one_mul _
          _ < 1 := hz
      have key : (1 - q ^ n * z) * H (q ^ n * z)
                  = (1 - a * (q ^ n * z)) * H (q * (q ^ n * z)) := hH _ hqnz
      have hqq : q * (q ^ n * z) = q ^ (n + 1) * z := by ring
      rw [hqq] at key
      rw [qPochhammer_succ z q n, qPochhammer_succ (a * z) q n]
      have hzqn : (1 : ℂ) - z * q ^ n = 1 - q ^ n * z := by ring
      have hazqn : (1 : ℂ) - a * z * q ^ n = 1 - a * (q ^ n * z) := by ring
      rw [hzqn, hazqn]
      calc H z * (qPochhammer z q n * (1 - q ^ n * z))
          = (H z * qPochhammer z q n) * (1 - q ^ n * z) := by ring
        _ = (H (q ^ n * z) * qPochhammer (a * z) q n) * (1 - q ^ n * z) := by rw [ih]
        _ = qPochhammer (a * z) q n * ((1 - q ^ n * z) * H (q ^ n * z)) := by ring
        _ = qPochhammer (a * z) q n *
              ((1 - a * (q ^ n * z)) * H (q ^ (n + 1) * z)) := by rw [key]
        _ = H (q ^ (n + 1) * z) *
              (qPochhammer (a * z) q n * (1 - a * (q ^ n * z))) := by ring

/-- **$F(q^n z) \to 1$ as $n \to \infty$**, by Tannery's theorem. -/
theorem tendsto_F_qpow {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => ∑' k, cauchyCoeff a q k * (q ^ n * z) ^ k)
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := cauchyCoeff_bounded hq a
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  let g : ℕ → ℂ := fun k => if k = 0 then 1 else 0
  let bound : ℕ → ℝ := fun k => C * ‖z‖ ^ k
  have h_sum : Summable bound :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  have hab : ∀ k : ℕ, Tendsto (fun n : ℕ => cauchyCoeff a q k * (q ^ n * z) ^ k)
                              atTop (𝓝 (g k)) := by
    intro k
    by_cases hk : k = 0
    · simp [g, hk]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hpow : ∀ n : ℕ, cauchyCoeff a q (m + 1) * (q ^ n * z) ^ (m + 1)
                            = cauchyCoeff a q (m + 1) * z ^ (m + 1) * (q ^ (m + 1)) ^ n := by
        intro n
        rw [mul_pow, ← pow_mul, mul_comm n (m + 1), pow_mul]
        ring
      simp only [g, if_neg (Nat.succ_ne_zero m)]
      have hqpow : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero m)
      have htend : Tendsto (fun n : ℕ => (q ^ (m + 1)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow
      have hmul := htend.const_mul (cauchyCoeff a q (m + 1) * z ^ (m + 1))
      simp only [mul_zero] at hmul
      exact hmul.congr (fun n => (hpow n).symm)
  have h_bound : ∀ᶠ n in atTop, ∀ k : ℕ,
                    ‖cauchyCoeff a q k * (q ^ n * z) ^ k‖ ≤ bound k := by
    apply Filter.Eventually.of_forall
    intro n k
    simp only [bound]
    rw [norm_mul, norm_pow, norm_mul, norm_pow, mul_pow]
    calc ‖cauchyCoeff a q k‖ * ((‖q‖ ^ n) ^ k * ‖z‖ ^ k)
        = ‖cauchyCoeff a q k‖ * (‖q‖ ^ n) ^ k * ‖z‖ ^ k := by ring
      _ ≤ C * 1 * ‖z‖ ^ k := by
          gcongr
          · exact hC k
          · exact pow_le_one₀ (pow_nonneg (norm_nonneg _) n)
              (pow_le_one₀ (norm_nonneg _) hq.le)
      _ = C * ‖z‖ ^ k := by ring
  have h := tendsto_tsum_of_dominated_convergence h_sum hab h_bound
  have hgsum : (∑' k : ℕ, g k) = 1 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [g, hk])]
    simp [g]
  rw [hgsum] at h
  exact h

/-- **Infinite q-binomial / Cauchy identity.**

For $\|q\| < 1$ and $\|z\| < 1$,
$$\sum_{n=0}^{\infty} \frac{(a;q)_n}{(q;q)_n} z^n = \frac{(az;q)_\infty}{(z;q)_\infty}.$$ -/
theorem qBinom_infinite_thm (a z q : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => qPochhammer a q n / qPochhammer q q n * z ^ n)
      (qPochhammerInf (a * z) q / qPochhammerInf z q) := by
  change HasSum (fun n => cauchyCoeff a q n * z ^ n) _
  have hF_summable : Summable (fun n : ℕ => cauchyCoeff a q n * z ^ n) :=
    cauchy_summable hq hz
  set F : ℂ := ∑' n, cauchyCoeff a q n * z ^ n
  have hden_ne : qPochhammerInf z q ≠ 0 := qPochhammerInf_z_q_ne_zero hz hq
  suffices hFG : F * qPochhammerInf z q = qPochhammerInf (a * z) q by
    have : F = qPochhammerInf (a * z) q / qPochhammerInf z q := by
      field_simp
      exact hFG
    rw [← this]
    exact hF_summable.hasSum
  let H : ℂ → ℂ := fun w => if ‖w‖ < 1 then ∑' k, cauchyCoeff a q k * w ^ k else 0
  have hH_disc : ∀ w, ‖w‖ < 1 → H w = ∑' k, cauchyCoeff a q k * w ^ k := by
    intro w hw; simp [H, hw]
  have hH_fe : ∀ w, ‖w‖ < 1 → (1 - w) * H w = (1 - a * w) * H (q * w) := by
    intro w hw
    rw [hH_disc w hw]
    have hqw : ‖q * w‖ < 1 := by
      rw [norm_mul]
      by_cases hww : w = 0
      · simp [hww]
      · have : 0 < ‖w‖ := norm_pos_iff.mpr hww
        calc ‖q‖ * ‖w‖ < 1 * ‖w‖ :=
            mul_lt_mul_of_pos_right hq this
          _ = ‖w‖ := one_mul _
          _ < 1 := hw
    rw [hH_disc _ hqw]
    exact cauchy_functional_eq_F hq hw
  have hiter := iterated_functional_eq_disc hq hH_fe hz
  have hF_eq_Hz : F = H z := (hH_disc z hz).symm
  have key : ∀ n : ℕ,
      F * qPochhammer z q n = H (q ^ n * z) * qPochhammer (a * z) q n := by
    intro n
    rw [hF_eq_Hz]; exact hiter n
  have hLHS_lim : Tendsto (fun n => F * qPochhammer z q n) atTop
      (𝓝 (F * qPochhammerInf z q)) :=
    (tendsto_qPochhammer hq).const_mul F
  have hqnz : ∀ n : ℕ, ‖q ^ n * z‖ < 1 := by
    intro n
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖z‖
        ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hH_eq : (fun n => H (q ^ n * z))
                = (fun n => ∑' k, cauchyCoeff a q k * (q ^ n * z) ^ k) := by
    ext n; exact hH_disc _ (hqnz n)
  have hH_lim : Tendsto (fun n => H (q ^ n * z)) atTop (𝓝 1) := by
    rw [hH_eq]; exact tendsto_F_qpow hq hz
  have hRHS_lim : Tendsto (fun n => H (q ^ n * z) * qPochhammer (a * z) q n)
      atTop (𝓝 (1 * qPochhammerInf (a * z) q)) :=
    hH_lim.mul (tendsto_qPochhammer hq)
  rw [one_mul] at hRHS_lim
  exact tendsto_nhds_unique (by simpa [key] using hLHS_lim) hRHS_lim

end CauchyIdentity

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Euler's q-exponential identities

Two classical specializations of the Cauchy identity:

1. **First Euler identity** ($a = 0$):
   $$\frac{1}{(z;q)_\infty} = \sum_{n \geq 0} \frac{z^n}{(q;q)_n}.$$

2. **Second Euler identity** (limit of the finite q-binomial theorem):
   $$(-z;q)_\infty = \sum_{n \geq 0} \frac{q^{\binom{n}{2}}}{(q;q)_n} z^n.$$

## Main results

* `qSeries.euler_first_identity` — the first Euler identity.
* `qSeries.euler_second_identity` — the second Euler identity.
-/

open Finset Filter
open scoped Topology

namespace qSeries

variable {R : Type*}

/-- $(0;q)_n = 1$ for all $n$. -/
@[simp]
theorem qPochhammer_zero_left [CommRing R] (q : R) (n : ℕ) :
    qPochhammer 0 q n = 1 := by
  simp [qPochhammer]

/-- $(0;q)_\infty = 1$. -/
@[simp]
theorem qPochhammerInf_zero_left (q : ℂ) : qPochhammerInf 0 q = 1 := by
  simp [qPochhammerInf]

/-- **First Euler identity.**
$$\sum_{n=0}^{\infty} \frac{z^n}{(q;q)_n} = \frac{1}{(z;q)_\infty}$$
for $\|q\| < 1$ and $\|z\| < 1$. -/
theorem euler_first_identity {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / qPochhammer q q n)
      (1 / qPochhammerInf z q) := by
  have h := qBinom_infinite_thm 0 z q hq hz
  simp only [qPochhammer_zero_left, one_div] at h
  convert h using 1
  · ext n; ring
  · simp [zero_mul]

section SecondEuler

/-- The finite q-binomial theorem specialised to $z = -1$ gives a vanishing alternating sum
for every positive $n$. -/
theorem qBinom_finite_at_neg_one [CommRing R] (q : R) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), q ^ k.choose 2 * qBinom n k q * (-1) ^ k = 0 := by
  rw [ ← qBinom_finite_thm ]
  exact Finset.prod_eq_zero ( Finset.mem_range.mpr hn ) ( by ring )

/-- The series $\sum_{n \geq 0} q^{\binom{n}{2}} z^n / (q;q)_n$ is summable for $\|q\| < 1$
and $\|z\| < 1$. -/
theorem euler_second_summable {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n / qPochhammer q q n) := by
  have h_const_mul : Summable (fun n => z ^ n / qPochhammer q q n) := by
    convert euler_first_identity hq hz |> HasSum.summable using 1
  rw [ ← summable_norm_iff ] at *
  simp_all +decide [ mul_div_assoc ]
  exact Summable.of_nonneg_of_le ( fun n => by positivity ) ( fun n => mul_le_of_le_one_left ( by positivity ) ( pow_le_one₀ ( by positivity ) hq.le ) ) h_const_mul

/-- **Second Euler identity**: for $\|q\|, \|z\| < 1$, the infinite product $(-z;q)_\infty$
equals the series $\sum_{n \geq 0} q^{\binom{n}{2}} z^n / (q;q)_n$. -/
theorem euler_second_identity {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => q ^ n.choose 2 * z ^ n / qPochhammer q q n)
      (qPochhammerInf (-z) q) := by
  have h_finite : ∀ N : ℕ, ∏ k ∈ Finset.range N, (1 + z * q ^ k) = ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * qBinom N k q * z ^ k := by
    exact fun N => qBinom_finite_thm q z N
  have h_limit : Filter.Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * qBinom N k q * z ^ k) Filter.atTop (nhds (qPochhammerInf (-z) q)) := by
    have h_limit : Filter.Tendsto (fun N => ∏ k ∈ Finset.range N, (1 + z * q ^ k)) Filter.atTop (nhds (qPochhammerInf (-z) q)) := by
      convert tendsto_qPochhammer ( show ‖q‖ < 1 from hq ) using 1
      exact funext fun n => Finset.prod_congr rfl fun _ _ => by ring
    aesop
  have h_rewrite : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * qBinom N k q * z ^ k = ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * z ^ k / qPochhammer q q k * qPochhammer q q N / qPochhammer q q (N - k) := by
    intro N
    apply Finset.sum_congr rfl
    intro k hk
    have h_eq : qBinom N k q = qPochhammer q q N / (qPochhammer q q k * qPochhammer q q (N - k)) := by
      have := qBinom_mul_qPochhammer_mul_qPochhammer q ( show k ≤ N from Finset.mem_range_succ_iff.mp hk )
      rw [ eq_div_iff ]
      · rw [ ← mul_assoc, this ]
      · exact mul_ne_zero ( qPochhammer_q_q_ne_zero hq k ) ( qPochhammer_q_q_ne_zero hq ( N - k ) )
    rw [h_eq]
    field_simp [mul_comm, mul_assoc, mul_left_comm]
  have h_limit_rewrite : Filter.Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * z ^ k / qPochhammer q q k * (qPochhammer q q N / qPochhammer q q (N - k))) Filter.atTop (nhds (∑' k, q ^ k.choose 2 * z ^ k / qPochhammer q q k)) := by
    have h_limit_rewrite : ∀ k : ℕ, Filter.Tendsto (fun N => qPochhammer q q N / qPochhammer q q (N - k)) Filter.atTop (nhds 1) := by
      intro k
      have h_limit_rewrite : Filter.Tendsto (fun N => qPochhammer q q (N + k) / qPochhammer q q N) Filter.atTop (nhds 1) := by
        have h_limit_rewrite : Filter.Tendsto (fun N => qPochhammer q q (N + k)) Filter.atTop (nhds (qPochhammerInf q q)) ∧ Filter.Tendsto (fun N => qPochhammer q q N) Filter.atTop (nhds (qPochhammerInf q q)) := by
          exact ⟨ tendsto_qPochhammer hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat k, tendsto_qPochhammer hq ⟩
        convert h_limit_rewrite.1.div h_limit_rewrite.2 _ using 1 <;> norm_num [ qPochhammerInf_zero_left ]
        · rw [ div_self ]
          convert qPochhammerInf_z_q_ne_zero hq hq using 1
        · exact qPochhammerInf_z_q_ne_zero ( by simpa ) hq
      rw [ ← Filter.tendsto_add_atTop_iff_nat k ] ; aesop
    have h_limit_rewrite : Filter.Tendsto (fun N => ∑' k, (if k < N + 1 then q ^ k.choose 2 * z ^ k / qPochhammer q q k * (qPochhammer q q N / qPochhammer q q (N - k)) else 0)) Filter.atTop (nhds (∑' k, q ^ k.choose 2 * z ^ k / qPochhammer q q k)) := by
      refine' ( tendsto_tsum_of_dominated_convergence _ _ _ )
      use fun k => ‖q ^ k.choose 2 * z ^ k / qPochhammer q q k‖ * ( SupSet.sSup ( Set.range ( fun N => ‖qPochhammer q q N / qPochhammer q q ( N - k )‖ ) ) )
      · have h_bounded : ∃ C, ∀ k : ℕ, sSup (Set.range (fun N => ‖qPochhammer q q N / qPochhammer q q (N - k)‖)) ≤ C := by
          have h_bounded : ∃ C, ∀ k : ℕ, ∀ N : ℕ, ‖qPochhammer q q N / qPochhammer q q (N - k)‖ ≤ C := by
            have h_bounded : ∃ C, ∀ N : ℕ, ‖qPochhammer q q N‖ ≤ C := by
              have h_bounded : Filter.Tendsto (fun N => ‖qPochhammer q q N‖) Filter.atTop (nhds (‖qPochhammerInf q q‖)) := by
                convert Filter.Tendsto.norm ( tendsto_qPochhammer hq ) using 1
              exact ⟨ _, fun N => le_csSup ( h_bounded.bddAbove_range ) ⟨ N, rfl ⟩ ⟩
            have h_bounded : ∃ C, ∀ N : ℕ, ‖1 / qPochhammer q q N‖ ≤ C := by
              have h_bounded : Filter.Tendsto (fun N => ‖1 / qPochhammer q q N‖) Filter.atTop (nhds (‖1 / qPochhammerInf q q‖)) := by
                convert Filter.Tendsto.norm ( tendsto_const_nhds.div ( tendsto_qPochhammer hq ) _ ) using 2 ; norm_num
                exact qPochhammerInf_z_q_ne_zero ( by simpa ) hq
              exact ⟨ _, fun N => le_csSup ( h_bounded.bddAbove_range ) ⟨ N, rfl ⟩ ⟩
            obtain ⟨ C, hC ⟩ := h_bounded
            use h_bounded.choose * C
            intro k N; specialize hC ( N - k ) ; simp_all +decide [ div_eq_mul_inv ] 
            exact mul_le_mul ( h_bounded.choose_spec N ) hC ( by positivity ) ( by exact le_trans ( by positivity ) ( h_bounded.choose_spec 0 ) )
          exact ⟨ h_bounded.choose, fun k => csSup_le ( Set.range_nonempty _ ) ( Set.forall_mem_range.mpr fun N => h_bounded.choose_spec k N ) ⟩
        obtain ⟨ C, hC ⟩ := h_bounded
        refine Summable.of_nonneg_of_le ( fun k => mul_nonneg ( norm_nonneg _ ) ( by apply_rules [ Real.sSup_nonneg ] ; rintro x ⟨ N, rfl ⟩ ; positivity ) ) ( fun k => mul_le_mul_of_nonneg_left ( hC k ) ( norm_nonneg _ ) ) ?_
        refine Summable.mul_right _ ?_
        convert euler_second_summable hq hz |> Summable.norm using 1
      · intro k
        rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop k ] with N hN using if_pos <| by omega ) ] ; simpa using tendsto_const_nhds.mul ( h_limit_rewrite k ) 
      · filter_upwards [ Filter.eventually_gt_atTop 0 ] with N hN
        intro k; split_ifs <;> norm_num
        · gcongr
          refine le_csSup ?_ ?_
          · have := h_limit_rewrite k
            exact Filter.Tendsto.bddAbove_range ( by simpa using this.norm )
          · exact ⟨ N, rfl ⟩
        · exact mul_nonneg ( div_nonneg ( mul_nonneg ( pow_nonneg ( norm_nonneg _ ) _ ) ( pow_nonneg ( norm_nonneg _ ) _ ) ) ( norm_nonneg _ ) ) ( by apply_rules [ Real.sSup_nonneg ] ; rintro x ⟨ N, rfl ⟩ ; positivity )
    convert h_limit_rewrite using 2
    rw [ tsum_eq_sum ]
    exacts [ Finset.sum_congr rfl fun i hi => by rw [ if_pos ( Finset.mem_range.mp hi ) ], fun i hi => if_neg ( by simpa using hi ) ]
  convert tendsto_nhds_unique h_limit_rewrite ( h_limit.congr fun N => by rw [ h_rewrite N ] ; exact Finset.sum_congr rfl fun _ _ => by ring ) using 1
  constructor <;> intro h <;> rw [ Summable.tsum_eq_zero_add ] at * <;> norm_num at *
  any_goals exact euler_second_summable hq hz
  · convert tendsto_nhds_unique h_limit_rewrite ( h_limit.congr fun N => by rw [ h_rewrite N ] ; exact Finset.sum_congr rfl fun _ _ => by ring ) using 1
  · convert Summable.hasSum _ using 1
    · rw [ ← h, eq_comm, Summable.tsum_eq_zero_add ]
      · norm_num [ qPochhammer ]
      · convert euler_second_summable hq hz using 1
    · convert euler_second_summable hq hz using 1

end SecondEuler

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Key identity for the Jacobi triple product

We prove that for ‖q‖ < 1 and all k ≥ 0:

$$S_k(q) := \sum_{m=0}^{\infty} \frac{q^{m(m+k)}}{(q;q)_m (q;q)_{m+k}} = \frac{1}{(q;q)_\infty}$$

The proof uses a recurrence:
  S_k - S_{k+1} = q^{k+1} (S_{k+2} - S_{k+1})

This forces all differences to be zero (since S_k → 1/(q;q)_∞),
so all S_k are equal to 1/(q;q)_∞.
-/

open Finset Filter
open scoped Topology

namespace qSeries

noncomputable section

/-- The key sum S_k(q) = Σ_{m≥0} q^{m(m+k)} / ((q;q)_m (q;q)_{m+k}). -/
def S_sum (q : ℂ) (k : ℕ) : ℂ :=
  ∑' m : ℕ, q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))

/-- The summand of S_k. -/
def S_summand (q : ℂ) (k : ℕ) (m : ℕ) : ℂ :=
  q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))

/-- Unfolds `S_sum` as the tsum of `S_summand`. -/
theorem S_sum_eq_tsum (q : ℂ) (k : ℕ) :
    S_sum q k = ∑' m, S_summand q k m := rfl

/-- The series defining $S_k(q)$ is summable for $\|q\| < 1$. -/
theorem summable_S_summand {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (S_summand q k) := by
  have h_summable : Summable (fun m : ℕ => (q ^ (m * (m + k))) / (qPochhammer q q m * qPochhammer q q (m + k))) := by
    have h_bound : ∃ C > 0, ∀ m : ℕ, ‖qPochhammer q q m * qPochhammer q q (m + k)‖ ≥ C := by
      have h_prod_nonzero : ∃ C > 0, ∀ m : ℕ, ‖qPochhammer q q m‖ ≥ C := by
        have h_prod_conv : Summable (fun j : ℕ => ‖q ^ j‖) := by
          simpa using summable_geometric_of_lt_one ( norm_nonneg q ) hq
        have h_prod_conv : ∃ C > 0, ∀ m : ℕ, ‖∏ j ∈ Finset.range m, (1 - q ^ (j + 1))‖ ≥ C := by
          have h_prod_conv : ∃ C > 0, ∀ m : ℕ, ‖∏ j ∈ Finset.range m, (1 - q ^ (j + 1))‖ ≥ Real.exp (-∑ j ∈ Finset.range m, ‖q ^ (j + 1)‖ / (1 - ‖q ^ (j + 1)‖)) := by
            have h_prod_conv : ∀ m : ℕ, ‖∏ j ∈ Finset.range m, (1 - q ^ (j + 1))‖ ≥ Real.exp (-∑ j ∈ Finset.range m, ‖q ^ (j + 1)‖ / (1 - ‖q ^ (j + 1)‖)) := by
              intros m
              have h_prod_conv : ∀ j ∈ Finset.range m, ‖1 - q ^ (j + 1)‖ ≥ Real.exp (-‖q ^ (j + 1)‖ / (1 - ‖q ^ (j + 1)‖)) := by
                intros j hj
                have h_exp : ‖1 - q ^ (j + 1)‖ ≥ 1 - ‖q ^ (j + 1)‖ := by
                  simpa using norm_sub_norm_le ( 1 : ℂ ) ( q ^ ( j + 1 ) )
                have h_exp : ∀ x : ℝ, 0 ≤ x ∧ x < 1 → 1 - x ≥ Real.exp (-x / (1 - x)) := by
                  intros x hx
                  have h_exp : Real.exp (-x / (1 - x)) ≤ 1 - x := by
                    rw [ neg_div, Real.exp_neg ]
                    rw [ inv_eq_one_div, div_le_iff₀ ] <;> nlinarith [ Real.add_one_le_exp ( x / ( 1 - x ) ), mul_div_cancel₀ x ( by linarith [hx.2] : ( 1 - x ) ≠ 0 ) ]
                  exact h_exp
                exact le_trans ( h_exp _ ⟨ by positivity, by simpa using pow_lt_one₀ ( by positivity ) hq ( by omega ) ⟩ ) ‹‖1 - q ^ ( j + 1 )‖ ≥ 1 - ‖q ^ ( j + 1 )‖›
              simpa [ neg_div, Real.exp_neg, Real.exp_sum ] using Finset.prod_le_prod ( fun _ _ => by positivity ) h_prod_conv
            exact ⟨ 1, zero_lt_one, h_prod_conv ⟩
          have h_prod_conv : Summable (fun j : ℕ => ‖q ^ (j + 1)‖ / (1 - ‖q ^ (j + 1)‖)) := by
            have h_prod_conv : Summable (fun j : ℕ => ‖q ^ (j + 1)‖ / (1 - ‖q‖)) := by
              exact Summable.mul_right _ ( by simpa using summable_nat_add_iff 1 |>.2 ‹Summable fun j : ℕ => ‖q ^ j‖› )
            refine .of_nonneg_of_le ( fun j => div_nonneg ( norm_nonneg _ ) ( sub_nonneg.mpr ( by simpa using pow_le_one₀ ( norm_nonneg q ) hq.le ) ) ) ( fun j => ?_ ) h_prod_conv
            gcongr
            · linarith
            · simpa using pow_le_of_le_one ( norm_nonneg q ) hq.le ( by norm_num )
          have h_prod_conv : ∃ C > 0, ∀ m : ℕ, Real.exp (-∑ j ∈ Finset.range m, ‖q ^ (j + 1)‖ / (1 - ‖q ^ (j + 1)‖)) ≥ C := by
            exact ⟨ Real.exp ( -∑' j : ℕ, ‖q ^ ( j + 1 )‖ / ( 1 - ‖q ^ ( j + 1 )‖ ) ), Real.exp_pos _, fun m => Real.exp_le_exp.mpr <| neg_le_neg <| Summable.sum_le_tsum ( Finset.range m ) ( fun _ _ => div_nonneg ( norm_nonneg _ ) <| sub_nonneg.mpr <| by simpa using pow_le_one₀ ( norm_nonneg _ ) hq.le ) h_prod_conv ⟩
          grind
        obtain ⟨ C, hC₀, hC ⟩ := h_prod_conv; use C, hC₀; intro m; specialize hC m; simp_all +decide [ qPochhammer ] 
        simpa only [ pow_succ' ] using hC
      obtain ⟨ C, hC₀, hC ⟩ := h_prod_nonzero; exact ⟨ C ^ 2, sq_pos_of_pos hC₀, fun m => by simpa only [ sq, norm_mul ] using mul_le_mul ( hC m ) ( hC ( m + k ) ) ( by positivity ) ( by positivity ) ⟩ 
    have h_summable : Summable (fun m : ℕ => ‖q ^ (m * (m + k))‖ / h_bound.choose) := by
      refine Summable.mul_right _ ?_
      have h_summable : Summable (fun m : ℕ => ‖q‖ ^ (m ^ 2)) := by
        exact Summable.comp_injective ( summable_geometric_of_lt_one ( norm_nonneg q ) hq ) fun a b h => by simpa using h
      exact Summable.of_nonneg_of_le ( fun m => by positivity ) ( fun m => by simpa using pow_le_pow_of_le_one ( by positivity ) hq.le ( by nlinarith ) ) h_summable
    refine .of_norm <| h_summable.of_nonneg_of_le ( fun m => by positivity ) ( fun m => ?_ )
    simpa using div_le_div_of_nonneg_left ( by positivity ) ( by linarith [ h_bound.choose_spec.1 ] ) ( h_bound.choose_spec.2 m )
  convert h_summable using 1

/-- As $k \to \infty$, $S_k(q)$ converges to $1/(q;q)_\infty$. -/
theorem S_sum_tendsto {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (S_sum q) atTop (𝓝 (1 / qPochhammerInf q q)) := by
  have h_m_zero : Filter.Tendsto (fun k => 1 / qPochhammer q q k) Filter.atTop (nhds (1 / qPochhammerInf q q)) := by
    convert tendsto_const_nhds.div ( tendsto_qPochhammer hq ) _ using 1 ; norm_num
    convert qPochhammerInf_z_q_ne_zero hq hq using 1
  have h_bound : ∃ C > 0, ∀ m ≥ 1, ∀ k : ℕ, ‖qPochhammer q q m * qPochhammer q q (m + k)‖ ≥ C := by
    have h_qPochhammer_bound : ∃ C > 0, ∀ m ≥ 1, ‖qPochhammer q q m‖ ≥ C := by
      have h_bound : Filter.Tendsto (fun m => ‖qPochhammer q q m‖) Filter.atTop (nhds (‖qPochhammerInf q q‖)) := by
        convert Filter.Tendsto.norm ( tendsto_qPochhammer hq ) using 1
      have h_bound : ‖qPochhammerInf q q‖ > 0 := by
        exact norm_pos_iff.mpr ( qPochhammerInf_z_q_ne_zero hq hq )
      have := Metric.tendsto_atTop.mp ‹_› ( ‖qPochhammerInf q q‖ / 2 ) ( half_pos h_bound )
      obtain ⟨ N, hN ⟩ := this
      use min (‖qPochhammerInf q q‖ / 2) (Finset.min' (Finset.image (fun m => ‖qPochhammer q q m‖) (Finset.range (N + 1))) (by
      exact ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩))
      generalize_proofs at *
      simp_all +decide [ Finset.min' ]
      refine ⟨ ?_, ?_ ⟩
      · intro i hi; exact qPochhammer_q_q_ne_zero hq i
      · exact fun m hm => if hm' : m ≤ N then Or.inr ⟨ m, hm', le_rfl ⟩ else Or.inl <| by linarith [ abs_lt.mp ( hN m ( le_of_not_ge hm' ) ) ] 
    obtain ⟨ C, hC₀, hC ⟩ := h_qPochhammer_bound; use C * C; exact ⟨ mul_pos hC₀ hC₀, fun m hm k => by simpa [ mul_assoc ] using mul_le_mul ( hC m hm ) ( hC ( m + k ) ( by omega ) ) ( by positivity ) ( by positivity ) ⟩ 
  have h_sum_zero : Filter.Tendsto (fun k => ∑' m : ℕ, (if m = 0 then 0 else q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)))) Filter.atTop (nhds 0) := by
    have h_dominated : ∀ m ≥ 1, Filter.Tendsto (fun k => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))) Filter.atTop (nhds 0) := by
      intro m hm
      have h_lim : Filter.Tendsto (fun k => q ^ (m * (m + k))) Filter.atTop (nhds 0) := by
        exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun k => by nlinarith ) tendsto_natCast_atTop_atTop
      rw [ tendsto_zero_iff_norm_tendsto_zero ] at *
      exact squeeze_zero ( fun _ => by positivity ) ( fun k => by simpa using div_le_div_of_nonneg_left ( by positivity ) ( by linarith [ h_bound.choose_spec.1 ] ) ( h_bound.choose_spec.2 m hm k ) ) ( by simpa using h_lim.div_const h_bound.choose )
    have h_dominated_convergence : Filter.Tendsto (fun k => ∑' m : ℕ, (if m = 0 then 0 else q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)))) Filter.atTop (nhds (∑' m : ℕ, (if m = 0 then 0 else 0))) := by
      refine' ( tendsto_tsum_of_dominated_convergence _ _ _ )
      use fun k => if k = 0 then 0 else ‖q‖ ^ ( k * k ) / h_bound.choose
      · rw [ ← summable_nat_add_iff 1 ]
        exact Summable.mul_right _ <| Summable.of_nonneg_of_le ( fun n => by positivity ) ( fun n => by exact pow_le_pow_of_le_one ( by positivity ) hq.le <| by nlinarith ) <| summable_geometric_of_lt_one ( by positivity ) hq
      · intro k; by_cases hk : k = 0 <;> simp +decide [ hk, h_dominated ] 
        exact h_dominated k ( Nat.pos_of_ne_zero hk )
      · refine Filter.Eventually.of_forall fun n k => ?_
        split_ifs <;> simp_all +decide [ div_eq_mul_inv ]
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact pow_le_pow_of_le_one ( norm_nonneg _ ) hq.le ( by nlinarith )
        · have := h_bound.choose_spec.2 k ( Nat.pos_of_ne_zero ‹_› ) n
          simpa [ mul_comm ] using inv_anti₀ ( h_bound.choose_spec.1 ) this
        · positivity
        · positivity
    aesop
  convert h_m_zero.add h_sum_zero using 2 <;> norm_num [ S_sum ]
  rw [ Summable.tsum_eq_add_tsum_ite ]
  any_goals exact Nat.zero
  · norm_num [ qPochhammer ]
  · convert summable_S_summand hq _ using 1

set_option maxHeartbeats 400000 in
/-- The recurrence $S_k - S_{k+1} = q^{k+1}(S_{k+2} - S_{k+1})$ satisfied by $S_k(q)$. -/
theorem S_sum_recurrence {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    S_sum q k - S_sum q (k + 1) = q ^ (k + 1) * (S_sum q (k + 2) - S_sum q (k + 1)) := by
  have h_split : ∑' m : ℕ, (q ^ (m * (m + k)) * (1 - q ^ m - q ^ (m + k + 1))) / (qPochhammer q q m * qPochhammer q q (m + k + 1)) = q ^ (k + 1) * (S_sum q (k + 2) - S_sum q (k + 1)) := by
    have h_split : ∑' m : ℕ, q ^ (m * (m + k)) * (1 - q ^ m) / (qPochhammer q q m * qPochhammer q q (m + k + 1)) = ∑' m : ℕ, q ^ ((m + 1) * (m + 1 + k)) / (qPochhammer q q m * qPochhammer q q (m + k + 2)) := by
      rw [ Summable.tsum_eq_zero_add ]
      · norm_num [ qPochhammer_succ ]
        refine tsum_congr fun m => ?_
        convert mul_div_mul_right _ _ ( show ( 1 - q ^ ( m + 1 ) ) ≠ 0 from sub_ne_zero_of_ne <| Ne.symm <| by exact ne_of_apply_ne Norm.norm <| by norm_num; exact ne_of_lt <| pow_lt_one₀ ( by positivity ) hq <| by positivity ) using 1 ; ring
        rw [ show 1 + m + k = m + k + 1 by ring ] ; rw [ qPochhammer_succ ] ; ring
      · have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k + 1))) := by
          have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))) := by
            convert summable_S_summand hq k using 1
          have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)) * (1 / (1 - q ^ (m + k + 1)))) := by
            have h_summable : ∃ C > 0, ∀ m : ℕ, ‖1 / (1 - q ^ (m + k + 1))‖ ≤ C := by
              have h_summable : ∃ C > 0, ∀ m : ℕ, ‖1 - q ^ (m + k + 1)‖ ≥ C := by
                have h_lim : Filter.Tendsto (fun m : ℕ => ‖1 - q ^ (m + k + 1)‖) Filter.atTop (nhds 1) := by
                  exact le_trans ( Filter.Tendsto.norm ( tendsto_const_nhds.sub ( tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat _ |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat _ ) ) ) ( by norm_num )
                have := h_lim.eventually ( lt_mem_nhds <| show 1 > 1 / 2 by norm_num )
                obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp this
                use min (1 / 2) (Finset.min' (Finset.image (fun m => ‖1 - q ^ (m + k + 1)‖) (Finset.range (N + 1))) (by
                exact ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩))
                generalize_proofs at *
                simp +zetaDelta at *
                exact ⟨ fun m hm => sub_ne_zero_of_ne <| ne_of_apply_ne Norm.norm <| by norm_num; exact ne_of_gt <| pow_lt_one₀ ( norm_nonneg q ) hq <| by omega, fun m => if hm : m ≤ N then Or.inr <| Finset.min'_le _ _ <| Finset.mem_image_of_mem _ <| Finset.mem_range.mpr <| by omega else Or.inl <| le_of_lt <| hN m <| le_of_not_ge hm ⟩
              exact ⟨ 1 / h_summable.choose, one_div_pos.mpr h_summable.choose_spec.1, fun m => by simpa using inv_anti₀ h_summable.choose_spec.1 ( h_summable.choose_spec.2 m ) ⟩
            obtain ⟨ C, hC₀, hC ⟩ := h_summable
            have h_prod_summable : Summable (fun m : ℕ => ‖q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))‖ * C) := by
              exact Summable.mul_right _ ( h_summable.norm )
            have h_comparison : ∀ m : ℕ, ‖q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)) * (1 / (1 - q ^ (m + k + 1)))‖ ≤ ‖q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))‖ * C := by
              exact fun m => by rw [ norm_mul ] ; exact mul_le_mul_of_nonneg_left ( hC m ) ( norm_nonneg _ ) 
            have h_comparison_test : Summable (fun m : ℕ => ‖q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)) * (1 / (1 - q ^ (m + k + 1)))‖) := by
              exact Summable.of_nonneg_of_le ( fun m => norm_nonneg _ ) h_comparison h_prod_summable
            exact h_comparison_test.of_norm
          convert h_summable using 2 ; norm_num [ qPochhammer_succ ] ; ring
          grind
        convert h_summable.sub ( show Summable fun m : ℕ => q ^ ( m * ( m + k ) ) * q ^ m / ( qPochhammer q q m * qPochhammer q q ( m + k + 1 ) ) from ?_ ) using 2 ; ring
        have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k + 1)) * q ^ m) := by
          exact Summable.of_norm <| by simpa using h_summable.norm.of_nonneg_of_le ( fun m => by positivity ) fun m => by simpa using mul_le_mul_of_nonneg_left ( pow_le_one₀ ( by positivity ) hq.le ) ( by positivity ) 
        exact h_summable.congr fun m => by ring
    convert congr_arg₂ ( · + · ) h_split ( show ∑' m : ℕ, - ( q ^ ( m * ( m + k ) ) * q ^ ( m + k + 1 ) ) / ( qPochhammer q q m * qPochhammer q q ( m + k + 1 ) ) = -q ^ ( k + 1 ) * S_sum q ( k + 1 ) from ?_ ) using 1
    · rw [ ← Summable.tsum_add ] ; congr ; ext m ; ring
      · have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k + 1))) := by
          have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))) := by
            convert summable_S_summand hq k using 1
          have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k)) * (1 / (1 - q ^ (m + k + 1)))) := by
            refine .of_norm ?_
            have h_summable : ∃ C > 0, ∀ m : ℕ, ‖1 / (1 - q ^ (m + k + 1))‖ ≤ C := by
              have h_summable : ∃ C > 0, ∀ m : ℕ, ‖1 - q ^ (m + k + 1)‖ ≥ C := by
                have h_lim : Filter.Tendsto (fun m : ℕ => ‖1 - q ^ (m + k + 1)‖) Filter.atTop (nhds 1) := by
                  exact le_trans ( Filter.Tendsto.norm ( tendsto_const_nhds.sub ( tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat _ |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat _ ) ) ) ( by norm_num )
                have := h_lim.eventually ( lt_mem_nhds <| show 1 > 1 / 2 by norm_num )
                obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp this
                use min (1 / 2) (Finset.min' (Finset.image (fun m => ‖1 - q ^ (m + k + 1)‖) (Finset.range (N + 1))) (by
                exact ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩))
                generalize_proofs at *
                simp +zetaDelta at *
                exact ⟨ fun m hm => sub_ne_zero_of_ne <| ne_of_apply_ne Norm.norm <| by norm_num; exact ne_of_gt <| pow_lt_one₀ ( norm_nonneg q ) hq <| by omega, fun m => if hm : m ≤ N then Or.inr <| Finset.min'_le _ _ <| Finset.mem_image_of_mem _ <| Finset.mem_range.mpr <| by omega else Or.inl <| le_of_lt <| hN m <| le_of_not_ge hm ⟩
              exact ⟨ 1 / h_summable.choose, one_div_pos.mpr h_summable.choose_spec.1, fun m => by simpa using inv_anti₀ h_summable.choose_spec.1 ( h_summable.choose_spec.2 m ) ⟩
            obtain ⟨ C, hC₀, hC ⟩ := h_summable
            exact Summable.of_nonneg_of_le ( fun m => norm_nonneg _ ) ( fun m => by simpa [ abs_mul, abs_div ] using mul_le_mul_of_nonneg_left ( hC m ) ( by positivity ) ) ( h_summable.norm.mul_right C )
          convert h_summable using 2 ; norm_num [ qPochhammer_succ ] ; ring
          grind
        convert h_summable.sub ( show Summable fun m : ℕ => q ^ ( m * ( m + k ) ) * q ^ m / ( qPochhammer q q m * qPochhammer q q ( m + k + 1 ) ) from ?_ ) using 2 ; ring
        have h_summable : Summable (fun m : ℕ => q ^ m * (q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k + 1)))) := by
          exact Summable.of_norm <| by simpa using Summable.of_nonneg_of_le ( fun m => by positivity ) ( fun m => mul_le_of_le_one_left ( by positivity ) <| pow_le_one₀ ( by positivity ) hq.le ) <| h_summable.norm
        grind +locals
      · have h_summable : Summable (fun m : ℕ => q ^ (m * (m + k + 1)) / (qPochhammer q q m * qPochhammer q q (m + k + 1))) := by
          have := summable_S_summand hq (k + 1)
          convert this using 1
        convert h_summable.mul_left ( -q ^ ( k + 1 ) ) using 2 ; ring
    · unfold S_sum; ring
      norm_num [ mul_assoc, mul_comm, mul_left_comm, ← tsum_mul_left ] ; ring
    · unfold S_sum; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, ← tsum_mul_left ] 
      exact tsum_congr fun n => by ring
  rw [ ← h_split, S_sum, S_sum, ← Summable.tsum_sub ]
  · refine tsum_congr fun m => ?_
    rw [ div_sub_div, div_eq_div_iff ]
    · rw [ show m + ( k + 1 ) = m + k + 1 by ring, qPochhammer_succ ] ; ring
    · simp_all +decide [ qPochhammer_q_q_ne_zero ]
    · exact mul_ne_zero ( qPochhammer_q_q_ne_zero hq m ) ( qPochhammer_q_q_ne_zero hq ( m + k + 1 ) )
    · exact mul_ne_zero ( qPochhammer_q_q_ne_zero hq m ) ( qPochhammer_q_q_ne_zero hq ( m + k ) )
    · exact mul_ne_zero ( qPochhammer_q_q_ne_zero hq _ ) ( qPochhammer_q_q_ne_zero hq _ )
  · convert summable_S_summand hq k using 1
  · convert summable_S_summand hq ( k + 1 ) using 1

/-- All $S_k(q)$ are equal to $1/(q;q)_\infty$ for $\|q\| < 1$. -/
theorem S_sum_eq {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    S_sum q k = 1 / qPochhammerInf q q := by
  have h_ind : ∀ k : ℕ, S_sum q k - S_sum q (k + 1) = 0 := by
    intro k
    have h_induction : ∀ n : ℕ, ‖S_sum q k - S_sum q (k + 1)‖ ≤ ‖q‖ ^ (n * (2 * k + n + 1) / 2) * ‖S_sum q (k + n) - S_sum q (k + n + 1)‖ := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
          have h_induction_step : ‖S_sum q (k + n) - S_sum q (k + n + 1)‖ ≤ ‖q‖ ^ (k + n + 1) * ‖S_sum q (k + n + 1) - S_sum q (k + n + 2)‖ := by
            have := S_sum_recurrence hq ( k + n )
            rw [ this, norm_mul, norm_pow, norm_sub_rev ]
          convert le_trans ih ( mul_le_mul_of_nonneg_left h_induction_step <| by positivity ) using 1 ; ring
          rw [ show ( 2 + n * 3 + n * k * 2 + n ^ 2 + k * 2 ) / 2 = n + k + ( n + n * k * 2 + n ^ 2 ) / 2 + 1 by exact Nat.div_eq_of_eq_mul_left zero_lt_two <| by linarith [ Nat.div_mul_cancel ( show 2 ∣ n + n * k * 2 + n ^ 2 from even_iff_two_dvd.mp <| by simp +arith +decide [ parity_simps ] ) ] ] ; ring
    have h_diff_zero : Filter.Tendsto (fun n => S_sum q (k + n) - S_sum q (k + n + 1)) Filter.atTop (nhds 0) := by
      convert Filter.Tendsto.sub ( S_sum_tendsto hq |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun n => Nat.le_add_left _ _ ) Filter.tendsto_id ) ( S_sum_tendsto hq |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun n => Nat.le_succ_of_le <| Nat.le_add_left _ _ ) Filter.tendsto_id ) using 2 ; norm_num
    have h_exp_zero : Filter.Tendsto (fun n => ‖q‖ ^ (n * (2 * k + n + 1) / 2)) Filter.atTop (nhds 0) := by
      exact tendsto_pow_atTop_nhds_zero_of_lt_one ( norm_nonneg q ) hq |> Filter.Tendsto.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ 2 * x + 1, fun n hn => Nat.le_div_iff_mul_le zero_lt_two |>.2 <| by nlinarith ⟩
    exact norm_le_zero_iff.mp ( le_of_tendsto_of_tendsto' tendsto_const_nhds ( by simpa using h_exp_zero.mul ( h_diff_zero.norm ) ) h_induction )
  have h_const : ∀ k : ℕ, S_sum q k = S_sum q 0 := by
    exact fun n => Nat.recOn n rfl fun n ih => by linear_combination' ih - h_ind n
  convert tendsto_nhds_unique ( tendsto_const_nhds.congr ( by aesop ) ) ( S_sum_tendsto hq ) using 1
  exact h_const k

private lemma choose2_step (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Key arithmetic: C(m+k,2) + C(m,2) + m = C(k,2) + m*(m+k). -/
lemma choose2_add (m k : ℕ) :
    (m + k).choose 2 + m.choose 2 + m = k.choose 2 + m * (m + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 from by omega, choose2_step, choose2_step]
    nlinarith [ih]

/-- Variant: C(n,2) + C(n+l+1,2) + n+l+1 = C(l+2,2) + n*(n+l+1). -/
lemma choose2_add' (n l : ℕ) :
    n.choose 2 + (n + (l + 1)).choose 2 + (n + (l + 1)) = (l + 2).choose 2 + n * (n + (l + 1)) := by
  induction n with
  | zero =>
    simp only [zero_add, Nat.zero_mul, add_zero, Nat.choose_zero_succ]
    have : (l + 2).choose 2 = (l + 1).choose 2 + (l + 1) := by
      rw [show l + 2 = (l + 1) + 1 from by omega]; exact choose2_step (l+1)
    omega
  | succ n ih =>
    rw [choose2_step, show n + 1 + (l + 1) = (n + (l + 1)) + 1 from by omega, choose2_step]
    nlinarith [ih]

/-- Telescoping: (q;q)_∞ = (q;q)_n * (q^{n+1};q)_∞. -/
private lemma qPochhammerInf_eq_mul' {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf q q = qPochhammer q q n * qPochhammerInf (q * q ^ n) q := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [ih, qPochhammer_succ, mul_assoc]
    congr 1
    rw [qPochhammerInf_recursion hq]
    ring

/-- qPochhammerInf (q * q^n) q = (q;q)_∞ / (q;q)_n -/
lemma qPochhammerInf_shift_div {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf (q * q ^ n) q = qPochhammerInf q q / qPochhammer q q n := by
  rw [eq_div_iff (qPochhammer_q_q_ne_zero hq n), mul_comm]
  exact (qPochhammerInf_eq_mul' hq n).symm

/-- The sum over $m$ of the $z^k$ cross-terms in the JTP double product has sum $q^{\binom{k}{2}}$. -/
theorem cauchy_coeff_nonneg {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ =>
      q ^ (m + k).choose 2 * qPochhammerInf (q * q ^ (m + k)) q *
      (q ^ m.choose 2 * q ^ m / qPochhammer q q m))
      (q ^ k.choose 2) := by
  have h_sum : HasSum (fun m => q ^ ((m + k).choose 2 + m.choose 2 + m) * qPochhammerInf q q / (qPochhammer q q (m + k) * qPochhammer q q m)) (q ^ k.choose 2) := by
    have h_sum : HasSum (fun m => q ^ (k.choose 2 + m * (m + k)) * qPochhammerInf q q / (qPochhammer q q (m + k) * qPochhammer q q m)) (q ^ k.choose 2) := by
      have h_sum : HasSum (fun m => q ^ (m * (m + k)) / (qPochhammer q q m * qPochhammer q q (m + k))) (1 / qPochhammerInf q q) := by
        convert S_sum_eq hq k using 1
        exact ⟨ fun h => h.tsum_eq, fun h => h ▸ Summable.hasSum ( summable_S_summand hq k ) ⟩
      convert h_sum.mul_left ( q ^ k.choose 2 * qPochhammerInf q q ) using 1 <;> ring
      · ac_rfl
      · rw [ mul_assoc, mul_inv_cancel₀ ( qPochhammerInf_z_q_ne_zero hq hq ), mul_one ]
    convert h_sum using 3 ; rw [ choose2_add ]
  convert h_sum using 2 ; push_cast [ qPochhammerInf_shift_div hq ] ; ring

/-- The sum over $n$ of the $z^{-(l+1)}$ cross-terms in the JTP double product has sum $q^{\binom{l+2}{2}}$. -/
theorem cauchy_coeff_neg {q : ℂ} (hq : ‖q‖ < 1) (l : ℕ) :
    HasSum (fun n : ℕ =>
      q ^ n.choose 2 * qPochhammerInf (q * q ^ n) q *
      (q ^ (n + (l + 1)).choose 2 * q ^ (n + (l + 1)) / qPochhammer q q (n + (l + 1))))
      (q ^ (l + 2).choose 2) := by
  have h_simp : HasSum (fun n : ℕ => q ^ (n.choose 2 + (n + (l + 1)).choose 2 + (n + (l + 1))) * qPochhammerInf q q / (qPochhammer q q n * qPochhammer q q (n + (l + 1)))) (q ^ (l + 2).choose 2) := by
    convert HasSum.mul_left ( q ^ ( l + 2 ).choose 2 * qPochhammerInf q q ) ( summable_S_summand hq ( l + 1 ) |> Summable.hasSum ) using 1
    · ext; rw [ S_summand ] ; rw [ choose2_add' ] ; ring
    · rw [ show ( ∑' n : ℕ, S_summand q ( l + 1 ) n ) = 1 / qPochhammerInf q q from ?_ ]
      · rw [ mul_assoc, mul_one_div_cancel ( qPochhammerInf_z_q_ne_zero hq hq ), mul_one ]
      · convert S_sum_eq hq ( l + 1 ) using 1
  convert h_simp using 2 ; rw [ qPochhammerInf_shift_div hq ] ; ring

end

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Core lemmas for the Jacobi triple product proof

The proof strategy: Show $(q;q)_∞ (-z;q)_∞ (-q/z;q)_∞ = g(z)$ by:
1. Dividing both sides by $(-q/z;q)_∞$ (nonzero for ‖q/z‖ < 1)
2. Showing $g(z) / (-q/z;q)_∞ = (q;q)_∞ (-z;q)_∞$
3. This follows from the Cauchy product and the Euler 2nd identity

Key identity: $(q;q)_∞ / (q;q)_n = (q^{n+1};q)_∞$ (telescoping)
-/

open Finset Filter
open scoped Topology

namespace qSeries

noncomputable section

/-- Telescoping factorisation: $(q;q)_\infty = (q;q)_n \cdot (q \cdot q^n; q)_\infty$. -/
theorem qPochhammerInf_eq_mul {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf q q = qPochhammer q q n * qPochhammerInf (q * q ^ n) q := by
  induction n with
  | zero => norm_num [ qPochhammer ]
  | succ n ih =>
      rw [ ih, qPochhammer_succ ]
      rw [ mul_assoc, qPochhammerInf_recursion ] ; ring
      grind

/-- Euler's second identity evaluated at $z = -q^{n+1}$, giving $(q^{n+1}; q)_\infty$. -/
theorem euler_second_at_neg_qpow {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    HasSum (fun m : ℕ => q ^ m.choose 2 * (-q ^ (n + 1)) ^ m / qPochhammer q q m)
      (qPochhammerInf (q ^ (n + 1)) q) := by
  convert euler_second_identity hq _ using 1
  · norm_num
  · simpa using pow_lt_one₀ ( norm_nonneg q ) hq ( by omega )

/-- The product $(q;q)_\infty (-z;q)_\infty$ equals $\sum_n q^{\binom{n}{2}} z^n (q^{n+1};q)_\infty$, via Euler's second identity. -/
theorem qPochhammerInf_prod_hasSum {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q)
      (qPochhammerInf q q * qPochhammerInf (-z) q) := by
  convert HasSum.mul_left ( qPochhammerInf q q ) ( euler_second_identity hq hz ) using 1
  ext n; rw [ qPochhammerInf_eq_mul hq n ] ; ring
  grind +suggestions

/-- Key identity: the n-th coefficient of the product (q;q)_∞ (-z;q)_∞
expanded using Euler 2nd, multiplied by (q;q)_∞, gives the JTP coefficient.
Specifically: qPochhammerInf (q * q^n) q = qPochhammerInf (q^(n+1)) q. -/
theorem qPochhammerInf_shift {q : ℂ} (n : ℕ) :
    qPochhammerInf (q * q ^ n) q = qPochhammerInf (q ^ (n + 1)) q := by
  congr 1; ring

/-- The Jacobi triple product identity at $q = 0$, verified directly. -/
theorem jacobiTripleProduct_zero {z : ℂ} (hz : ‖z‖ < 1) (hz' : z ≠ 0) :
    qPochhammerInf 0 0 * qPochhammerInf (-z) 0 * qPochhammerInf (-0 / z) 0 =
    (∑' k : ℕ, z ^ k * (0 : ℂ) ^ k.choose 2) +
    (∑' m : ℕ, z⁻¹ ^ (m + 1) * (0 : ℂ) ^ (m + 2).choose 2) := by
  norm_num [ qPochhammerInf ]
  rw [ tprod_eq_prod ]
  any_goals exact { 0 }
  · rw [ tsum_eq_sum, tsum_eq_single 0 ] <;> norm_num
    any_goals exact { 0, 1 }
    · norm_num [ Finset.sum_pair ]
    · exact fun n hn => Or.inr <| Nat.ne_of_gt <| Nat.choose_pos <| by omega
    · intro b hb; rcases b with ( _ | _ | b ) <;> simp_all +decide [ Nat.choose ] 
  · aesop

/-- Euler's second identity evaluated at $z = -q/z$, giving $(-q/z; q)_\infty$. -/
theorem euler_second_at_qoz {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖q‖ < ‖z‖)
    (hz' : z ≠ 0) :
    HasSum (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m)
      (qPochhammerInf (-q / z) q) := by
  convert euler_second_identity hq _ using 1
  rotate_left
  rw [ neg_div ]
  · simpa [ hz' ] using div_lt_one ( norm_pos_iff.mpr hz' ) |>.2 hzq
  · exact funext fun n => by ring

set_option maxHeartbeats 800000 in
/-- The Jacobi triple product identity in the annulus $\|q\| < \|z\| < 1$. -/
theorem jacobiTripleProduct_annulus {q z : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) (hz' : z ≠ 0) :
    qPochhammerInf q q * qPochhammerInf (-z) q * qPochhammerInf (-q / z) q =
    (∑' k : ℕ, z ^ k * q ^ k.choose 2) +
    (∑' m : ℕ, z⁻¹ ^ (m + 1) * q ^ (m + 2).choose 2) := by
  have hPQ : (qPochhammerInf q q * qPochhammerInf (-z) q) * qPochhammerInf (-q / z) q =
    (∑' n : ℕ, q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) *
    (∑' m : ℕ, q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
      congr 1
      · exact HasSum.tsum_eq ( qPochhammerInf_prod_hasSum hq hz ) ▸ rfl
      · convert ( euler_second_at_qoz hq hzq hz' ).tsum_eq.symm using 1
  have h_fubini : (∑' (n : ℕ), q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) *
    (∑' (m : ℕ), q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) = ∑' (p : ℕ × ℕ), q ^ p.1.choose 2 * z ^ p.1 * qPochhammerInf (q * q ^ p.1) q * (q ^ p.2.choose 2 * q ^ p.2 * z⁻¹ ^ p.2 / qPochhammer q q p.2) := by
      rw [ Summable.tsum_prod ]
      · simp +decide only [tsum_mul_left, tsum_mul_right]
      · have h_summable : Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) ∧ Summable (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
          constructor
          · convert qPochhammerInf_prod_hasSum hq hz |> HasSum.summable using 1
          · convert euler_second_at_qoz hq hzq hz' |> HasSum.summable using 1
        exact .of_norm <| by simpa using Summable.mul_norm ( h_summable.1.norm ) ( h_summable.2.norm ) 
  have h_split : ∑' (p : ℕ × ℕ), q ^ p.1.choose 2 * z ^ p.1 * qPochhammerInf (q * q ^ p.1) q * (q ^ p.2.choose 2 * q ^ p.2 * z⁻¹ ^ p.2 / qPochhammer q q p.2) =
    ∑' (k : ℕ), ∑' (m : ℕ), q ^ (m + k).choose 2 * z ^ (m + k) * qPochhammerInf (q * q ^ (m + k)) q * (q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) +
    ∑' (l : ℕ), ∑' (n : ℕ), q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q * (q ^ (n + (l + 1)).choose 2 * q ^ (n + (l + 1)) * z⁻¹ ^ (n + (l + 1)) / qPochhammer q q (n + (l + 1))) := by
      have h_split : ∀ {f : ℕ × ℕ → ℂ}, Summable f → ∑' (p : ℕ × ℕ), f p = ∑' (k : ℕ), ∑' (m : ℕ), f (m + k, m) + ∑' (l : ℕ), ∑' (n : ℕ), f (n, n + (l + 1)) := by
        intros f hf
        have h_split : ∑' (p : ℕ × ℕ), f p = ∑' (p : ℕ × ℕ), f (p.1 + p.2, p.2) + ∑' (p : ℕ × ℕ), f (p.1, p.1 + p.2 + 1) := by
          have h_split : ∑' (p : ℕ × ℕ), f p = ∑' (p : ℕ × ℕ), f (p.1 + p.2, p.2) + ∑' (p : ℕ × ℕ), f (p.1, p.1 + p.2 + 1) := by
            have h_partition : ∀ p : ℕ × ℕ, p.1 ≥ p.2 ↔ ∃ m n : ℕ, p = (m + n, n) := by
              exact fun p => ⟨ fun hp => ⟨ p.1 - p.2, p.2, by simp +decide [ Nat.sub_add_cancel hp ] ⟩, by rintro ⟨ m, n, rfl ⟩ ; simp +decide ⟩
            have h_partition' : ∀ p : ℕ × ℕ, p.1 < p.2 ↔ ∃ m n : ℕ, p = (m, m + n + 1) := by
              exact fun p => ⟨ fun hp => ⟨ p.1, p.2 - p.1 - 1, by ext <;> norm_num ; omega ⟩, by rintro ⟨ m, n, rfl ⟩ ; simp +decide ⟩
            have h_split : ∑' (p : ℕ × ℕ), f p = ∑' (p : ℕ × ℕ), f p * (if p.1 ≥ p.2 then 1 else 0) + ∑' (p : ℕ × ℕ), f p * (if p.1 < p.2 then 1 else 0) := by
              rw [ ← Summable.tsum_add ] ; congr ; ext p ; split_ifs <;> ring <;> omega
              · exact Summable.of_norm <| by simpa using hf.norm.of_nonneg_of_le ( fun p => by positivity ) fun p => by split_ifs <;> norm_num
              · exact Summable.of_norm <| by simpa using hf.norm.of_nonneg_of_le ( fun p => by positivity ) fun p => by split_ifs <;> norm_num
            convert h_split using 2
            · rw [ ← tsum_eq_tsum_of_ne_zero_bij ]
              use fun p => ( p.val.1 + p.val.2, p.val.2 )
              · norm_num [ Function.Injective ]
                intros; omega
              · intro p hp; specialize h_partition p; aesop
              · simp +decide [ h_partition ]
            · rw [ ← tsum_eq_tsum_of_ne_zero_bij ]
              use fun x => ( x.val.1, x.val.1 + x.val.2 + 1 )
              · norm_num [ Function.Injective ]
                intros; omega
              · intro p hp; specialize h_partition' p; aesop
              · simp +decide [ Nat.lt_succ_iff ]
          exact h_split
        convert h_split using 1
        erw [ Summable.tsum_prod, Summable.tsum_prod ]
        · simp +decide only [add_comm, add_assoc]
          rw [ ← Summable.tsum_comm ]
          convert hf.comp_injective ( show Function.Injective ( fun p : ℕ × ℕ => ( p.2, p.2 + ( p.1 + 1 ) ) ) from fun p q h => by aesop ) using 1
        · convert hf.comp_injective ( show Function.Injective ( fun p : ℕ × ℕ => ( p.1, p.1 + p.2 + 1 ) ) from fun p q h => by aesop ) using 1
        · convert hf.comp_injective ( show Function.Injective ( fun p : ℕ × ℕ => ( p.1 + p.2, p.2 ) ) from fun p q h => by aesop ) using 1
      apply h_split
      have h_summable : Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) ∧ Summable (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
        constructor
        · convert qPochhammerInf_prod_hasSum hq hz |> HasSum.summable using 1
        · convert euler_second_at_qoz hq hzq hz' |> HasSum.summable using 1
      exact .of_norm <| by simpa using Summable.mul_norm ( h_summable.1.norm ) ( h_summable.2.norm ) 
  nontriviality
  have h_cauchy : ∀ k : ℕ, ∑' (m : ℕ), q ^ (m + k).choose 2 * z ^ (m + k) * qPochhammerInf (q * q ^ (m + k)) q * (q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) = z ^ k * q ^ k.choose 2 := by
    intro k
    have := cauchy_coeff_nonneg hq k
    simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, pow_add, pow_mul, tsum_mul_left, tsum_mul_right ]
    rw [ ← this.tsum_eq, ← tsum_mul_left ] ; congr ; ext m ; ring
  have h_cauchy_neg : ∀ l : ℕ, ∑' (n : ℕ), q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q * (q ^ (n + (l + 1)).choose 2 * q ^ (n + (l + 1)) * z⁻¹ ^ (n + (l + 1)) / qPochhammer q q (n + (l + 1))) = z⁻¹ ^ (l + 1) * q ^ (l + 2).choose 2 := by
    intro l
    have := cauchy_coeff_neg hq l
    simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, pow_add, pow_mul, tsum_mul_left, tsum_mul_right ]
    rw [ ← this.tsum_eq ] ; simp +decide [ mul_assoc, mul_comm, mul_left_comm, ← tsum_mul_left ] ; ring
    refine tsum_congr fun n => ?_ ; by_cases hn : n = 0 <;> simp_all +decide [ pow_succ, mul_assoc, mul_comm, mul_left_comm ]
  aesop

end

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Jacobi triple product identity

The **Jacobi triple product identity** states that for $\|q\| < 1$ and $z \neq 0$:
$$(q;q)_\infty \cdot (-z;q)_\infty \cdot (-q/z;q)_\infty
  = \sum_{k \in \mathbb{Z}} z^k \, q^{k(k-1)/2}.$$

## Proof strategy

The proof uses:
1. Both sides satisfy the functional equation $H(qz) = H(z)/z$.
2. The Euler identities (first and second) provide series expansions.
3. The Cauchy identity (`qBinom_infinite_thm`) relates the product to sums.
4. Extension from the annulus ‖q‖ < ‖z‖ < 1 to the full punctured disk.

## Main results

* `qSeries.jacobiTripleProduct` — the Jacobi triple product identity.
-/

open Finset Filter
open scoped Topology

namespace qSeries

noncomputable section

/-- Summability of the non-negative part $\sum_{k \geq 0} z^k q^{\binom{k}{2}}$. -/
theorem summable_jacobi_nonneg {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => z ^ k * q ^ k.choose 2) := by
  refine Summable.of_norm ?_
  simp +zetaDelta at *
  exact Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq.le))
    (summable_geometric_of_lt_one (by positivity) hz)

/-- Summability of the negative-index part $\sum_{m \geq 0} z^{-(m+1)} q^{\binom{m+2}{2}}$ for $\|q\| < 1$ and $z \neq 0$. -/
theorem summable_jacobi_neg {q z : ℂ} (hq : ‖q‖ < 1) (hz' : z ≠ 0) :
    Summable (fun m : ℕ => (z⁻¹) ^ (m + 1) * q ^ (m + 2).choose 2) := by
  refine summable_of_ratio_norm_eventually_le (r := ‖q‖ + (1 - ‖q‖) / 2) (by linarith) ?_
  · have h_eventually : ∃ N, ∀ n ≥ N, ‖q‖ ^ (n + 2) * ‖z⁻¹‖ ≤ (‖q‖ + (1 - ‖q‖) / 2) := by
      have h_eventually : Filter.Tendsto (fun n : ℕ => ‖q‖ ^ (n + 2) * ‖z⁻¹‖) Filter.atTop (nhds 0) := by
        simpa using Filter.Tendsto.mul ( tendsto_pow_atTop_nhds_zero_of_lt_one ( norm_nonneg q ) hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat 2 ) tendsto_const_nhds
      simpa using h_eventually.eventually ( ge_mem_nhds <| by linarith [ norm_nonneg q ] )
    simp_all +decide [ Nat.choose_succ_succ, pow_succ, mul_assoc, mul_comm ]
    obtain ⟨ N, hN ⟩ := h_eventually; use N; intro n hn; convert mul_le_mul_of_nonneg_left ( hN n hn ) ( by positivity : 0 ≤ ( ‖z‖ ^ n ) ⁻¹ * ‖q‖ ^ ( 1 + n + ( n + n.choose 2 ) ) ) using 1 ; ring
    ring

/-- The Jacobi triple product function
$f(z) = (q;q)_\infty \cdot (-z;q)_\infty \cdot (-q/z;q)_\infty$. -/
def jacobiProd (q z : ℂ) : ℂ :=
  qPochhammerInf q q * qPochhammerInf (-z) q * qPochhammerInf (-q / z) q

/-- The bilateral Jacobi series (non-negative part). -/
def jacobiBilateralPos (q z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k * q ^ k.choose 2

/-- The bilateral Jacobi series (negative part).
For $k = -(m+1)$ with $m \geq 0$, the exponent is $\binom{m+2}{2} = (m+1)(m+2)/2$. -/
def jacobiBilateralNeg (q z : ℂ) : ℂ :=
  ∑' m : ℕ, (z⁻¹) ^ (m + 1) * q ^ (m + 2).choose 2

/-- The full bilateral Jacobi series. -/
def jacobiBilateral (q z : ℂ) : ℂ :=
  jacobiBilateralPos q z + jacobiBilateralNeg q z

/-- **Telescoping for $(-z;q)_\infty$**: $(-z;q)_\infty = (1+z)(-zq;q)_\infty$. -/
theorem neg_qPochhammerInf_recursion {z q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-z) q = (1 + z) * qPochhammerInf (-(z * q)) q := by
  have h := qPochhammerInf_recursion (z := -z) hq
  rw [show (1 : ℂ) - -z = 1 + z from by ring,
      show -z * q = -(z * q) from by ring] at h
  exact h

/-- The product satisfies $f(qz) = f(z)/z$ when $q \neq 0$ and $z \neq 0$. -/
theorem jacobiProd_fe {q z : ℂ} (hq : ‖q‖ < 1) (hq' : q ≠ 0) (hz : z ≠ 0) :
    jacobiProd q (q * z) = jacobiProd q z / z := by
  unfold jacobiProd
  have hqz : q * z ≠ 0 := mul_ne_zero hq' hz
  have h1 := neg_qPochhammerInf_recursion (z := z) hq
  have h2 := neg_qPochhammerInf_recursion (z := z⁻¹) hq
  rw [show -(q * z) = -(z * q) from by ring]
  rw [show -q / (q * z) = -(z⁻¹) from by field_simp]
  rw [show -(z⁻¹ * q) = -q / z from by field_simp] at h2
  rw [h1, h2]
  have hzinv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  field_simp
  ring

/-- The bilateral Jacobi series satisfies the same functional equation $f(qz) = f(z)/z$ as the triple product. -/
theorem jacobiBilateral_fe {q z : ℂ} (hq : ‖q‖ < 1) (hq' : q ≠ 0) (hz : ‖z‖ < 1)
    (hz' : z ≠ 0) :
    jacobiBilateral q (q * z) = jacobiBilateral q z / z := by
  rw [ eq_div_iff hz', mul_comm ]
  set_option linter.unusedSimpArgs false in
  have h_pos : z * jacobiBilateralPos q (q * z) = ∑' k : ℕ, if k = 0 then 0 else z ^ k * q ^ k.choose 2 := by
    rw [ eq_comm, Summable.tsum_eq_zero_add ]
    · simp +decide [ Nat.choose_succ_succ, pow_succ', mul_pow, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left ]
      exact Or.inl ( tsum_congr fun n => by ring )
    · have h_summable : Summable (fun k : ℕ => z ^ k * q ^ k.choose 2) := by
        convert summable_jacobi_nonneg hq hz using 1
      rw [ ← summable_nat_add_iff 1 ] at * ; aesop
  set_option linter.unusedSimpArgs false in
  have h_neg : z * jacobiBilateralNeg q (q * z) = ∑' m : ℕ, z ^ (-m : ℤ) * q ^ (m + 1).choose 2 := by
    unfold jacobiBilateralNeg; simp +decide [ div_eq_mul_inv, pow_add, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left ] 
    simp +decide [ mul_assoc, mul_comm, Nat.choose_succ_succ ]
    simp +decide [ add_comm, add_left_comm, add_assoc, pow_add, mul_left_comm, tsum_mul_left, hq', hz' ]
    simp +decide [ mul_pow, mul_assoc, hq' ]
  convert congr_arg₂ ( · + · ) h_pos h_neg using 1
  · rw [ ← mul_add, jacobiBilateral ]
  · unfold jacobiBilateral jacobiBilateralPos jacobiBilateralNeg
    rw [ Summable.tsum_eq_zero_add ]
    · rw [ eq_comm, Summable.tsum_eq_zero_add ]
      · norm_num [ Nat.choose_succ_succ, pow_succ' ]
        rw [ eq_comm, Summable.tsum_eq_zero_add ]
        · norm_num [ add_comm, add_left_comm, add_assoc, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left, tsum_mul_right ]
          rw [ eq_comm, Summable.tsum_eq_zero_add ]
          · norm_num [ Nat.choose_succ_succ, pow_succ', mul_assoc, mul_comm, mul_left_comm, tsum_mul_left, tsum_mul_right ]
            grind
          · have := summable_jacobi_neg hq hz'
            rw [ ← summable_nat_add_iff 1 ] ; convert this using 2 ; norm_num [ Nat.choose_succ_succ, pow_succ' ] ; ring
        · refine Summable.of_norm ?_
          norm_num [ pow_add, pow_mul ]
          refine Summable.of_nonneg_of_le ( fun n => by positivity ) ( fun n => ?_ ) ( summable_geometric_of_lt_one ( by positivity ) hz )
          exact le_trans ( mul_le_of_le_one_right ( by positivity ) ( mul_le_one₀ ( pow_le_one₀ ( by positivity ) hq.le ) ( pow_nonneg ( by positivity ) _ ) ( pow_le_one₀ ( by positivity ) hq.le ) ) ) ( mul_le_of_le_one_left ( by positivity ) hz.le )
      · rw [ ← summable_nat_add_iff 1 ]
        convert summable_jacobi_nonneg hq hz |> Summable.comp_injective <| Nat.succ_injective using 1
    · convert summable_jacobi_nonneg hq hz using 1

/-- Summability of the Euler second series $\sum_{n \geq 0} q^{\binom{n}{2}} z^n / (q;q)_n$ for all $z$ when $\|q\| < 1$. -/
theorem euler_second_summable_all {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n / qPochhammer q q n) := by
  refine summable_of_ratio_norm_eventually_le (r := ‖q‖ + (1 - ‖q‖) / 2) (by linarith) ?_
  · have h_eventually : ∃ N, ∀ n ≥ N, ‖q‖ ^ n * ‖z‖ / ‖1 - q ^ (n + 1)‖ ≤ (‖q‖ + (1 - ‖q‖) / 2) := by
      have h_eventually : Filter.Tendsto (fun n : ℕ => ‖q‖ ^ n * ‖z‖ / ‖1 - q ^ (n + 1)‖) Filter.atTop (nhds 0) := by
        simpa using Filter.Tendsto.div ( tendsto_pow_atTop_nhds_zero_of_lt_one ( by positivity ) hq |> Filter.Tendsto.mul_const ‖z‖ ) ( Filter.Tendsto.norm ( tendsto_const_nhds.sub ( tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat 1 ) ) ) ( by norm_num )
      exact Filter.eventually_atTop.mp ( h_eventually.eventually ( ge_mem_nhds <| by linarith [ norm_nonneg q ] ) )
    obtain ⟨ N, hN ⟩ := h_eventually; filter_upwards [ Filter.eventually_ge_atTop N ] with n hn; specialize hN n hn; simp_all +decide [ Nat.choose_succ_succ, pow_add, mul_assoc, mul_div_mul_comm ]
    convert mul_le_mul_of_nonneg_right hN ( show 0 ≤ ‖q‖ ^ n.choose 2 * ‖z‖ ^ n / ‖qPochhammer q q n‖ by positivity ) using 1 ; ring
    rw [ show qPochhammer q q ( 1 + n ) = qPochhammer q q n * ( 1 - q ^ ( n + 1 ) ) by rw [ add_comm, qPochhammer_succ ] ; ring ] ; norm_num ; ring

/-- The Euler second series satisfies the recursion $E(z) = (1+z) \cdot E(qz)$. -/
theorem euler_second_series_recursion {q z : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n.choose 2 * z ^ n / qPochhammer q q n) =
    (1 + z) * (∑' n : ℕ, q ^ n.choose 2 * (z * q) ^ n / qPochhammer q q n) := by
  have h_series : ∀ n : ℕ, (q ^ n.choose 2 * z ^ n / qPochhammer q q n) - (q ^ n.choose 2 * (z * q) ^ n / qPochhammer q q n) = z * (q ^ (n - 1).choose 2 * (z * q) ^ (n - 1) / qPochhammer q q (n - 1)) * (if n = 0 then 0 else 1) := by
    intro n; rcases n <;> simp_all +decide [ Nat.choose_succ_succ, pow_succ, mul_assoc, mul_div_mul_left ] ; ring
    rw [ show qPochhammer q q ( 1 + _ ) = qPochhammer q q ‹_› * ( 1 - q ^ ( ‹_› + 1 ) ) by
          rw [ add_comm, qPochhammer_succ ] ; ring; ] ; ring
    convert mul_div_mul_right _ _ ( show ( - ( q * q ^ ‹_› ) + 1 ) ≠ 0 from _ ) using 1 ; ring
    exact fun h => by rw [ add_eq_zero_iff_eq_neg ] at h; replace h := congr_arg Norm.norm h; norm_num at h; nlinarith [ pow_le_pow_of_le_one ( norm_nonneg q ) hq.le ( show ‹_› ≥ 0 by positivity ), norm_nonneg q ] 
  have h_series_sum : ∑' n : ℕ, (q ^ n.choose 2 * z ^ n / qPochhammer q q n) - ∑' n : ℕ, (q ^ n.choose 2 * (z * q) ^ n / qPochhammer q q n) = z * ∑' n : ℕ, (q ^ n.choose 2 * (z * q) ^ n / qPochhammer q q n) := by
    rw [ ← Summable.tsum_sub, tsum_congr h_series ]
    · rw [ ← tsum_mul_left ] ; rw [ Summable.tsum_eq_zero_add ] ; aesop
      rw [ ← summable_nat_add_iff 1 ]
      convert Summable.mul_left z ( euler_second_summable_all hq |> Summable.comp_injective <| Nat.cast_injective ) using 2 ; aesop
    · convert euler_second_summable_all hq using 1
    · convert euler_second_summable_all hq using 1
  linear_combination' h_series_sum

/-- Euler second identity for all $z$: the series $\sum_{n \geq 0} q^{\binom{n}{2}} z^n / (q;q)_n$ has sum $(-z;q)_\infty$. -/
theorem euler_second_identity_all {q z : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => q ^ n.choose 2 * z ^ n / qPochhammer q q n)
      (qPochhammerInf (-z) q) := by
  have h_ind : ∀ N : ℕ, (∑' n : ℕ, q ^ n.choose 2 * z ^ n / qPochhammer q q n) = (∏ k ∈ Finset.range N, (1 + z * q ^ k)) * (∑' n : ℕ, q ^ n.choose 2 * (z * q ^ N) ^ n / qPochhammer q q n) := by
    intro N
    induction N with
    | zero => aesop
    | succ N ih =>
        have h_rec : (∑' n : ℕ, q ^ n.choose 2 * (z * q ^ N) ^ n / qPochhammer q q n) = (1 + z * q ^ N) * (∑' n : ℕ, q ^ n.choose 2 * (z * q ^ (N + 1)) ^ n / qPochhammer q q n) := by
          convert euler_second_series_recursion hq using 1 ; ring
        rw [ Finset.prod_range_succ, ih, h_rec, mul_assoc ]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖z * q ^ N‖ < 1 := by
    have h_lim : Filter.Tendsto (fun N : ℕ => ‖z * q ^ N‖) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ( tendsto_pow_atTop_nhds_zero_of_lt_one ( norm_nonneg q ) hq )
    exact ( h_lim.eventually ( gt_mem_nhds zero_lt_one ) ) |> fun h => h.exists
  have h_ind_step : (∑' n : ℕ, q ^ n.choose 2 * z ^ n / qPochhammer q q n) = (∏ k ∈ Finset.range N, (1 + z * q ^ k)) * qPochhammerInf (-(z * q ^ N)) q := by
    rw [ h_ind N, euler_second_identity hq hN |> HasSum.tsum_eq ]
  have h_ind_step : qPochhammerInf (-z) q = (∏ k ∈ Finset.range N, (1 + z * q ^ k)) * qPochhammerInf (-(z * q ^ N)) q := by
    have h_ind_step : ∀ N : ℕ, qPochhammerInf (-z) q = (∏ k ∈ Finset.range N, (1 + z * q ^ k)) * qPochhammerInf (-(z * q ^ N)) q := by
      intro N
      induction N with
      | zero => simp_all +decide [ Finset.prod_range_succ, pow_succ' ]
      | succ N ih =>
          simp_all +decide [ Finset.prod_range_succ, pow_succ' ]
          rw [ show qPochhammerInf ( - ( z * q ^ N ) ) q = ( 1 - ( - ( z * q ^ N ) ) ) * qPochhammerInf ( - ( z * q ^ N ) * q ) q from qPochhammerInf_recursion hq ]
          ring
    exact h_ind_step N
  convert Summable.hasSum _ using 1
  · grind +qlia
  · convert euler_second_summable_all hq using 1

/-- Euler second identity evaluated at $q/z$: the series $\sum_{m \geq 0} q^{\binom{m}{2}+m} z^{-m} / (q;q)_m$ has sum $(-q/z;q)_\infty$. -/
theorem euler_second_at_qoz_all {q z : ℂ} (hq : ‖q‖ < 1) (hz' : z ≠ 0) :
    HasSum (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m)
      (qPochhammerInf (-q / z) q) := by
  convert euler_second_identity_all hq |> HasSum.congr_fun <| fun n => ?_ using 1
  rotate_left
  exacts [ q * z⁻¹, by ring, by ring ]

set_option maxHeartbeats 800000 in
/-- **Jacobi triple product identity**: $(q;q)_\infty (-z;q)_\infty (-q/z;q)_\infty$ equals the bilateral theta series $\sum_{k \in \mathbb{Z}} z^k q^{k(k-1)/2}$ for $\|q\| < 1$, $\|z\| < 1$, and $z \neq 0$. -/
theorem jacobiTripleProduct {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hz' : z ≠ 0) :
    jacobiProd q z = jacobiBilateral q z := by
  have hPQ : qPochhammerInf q q * qPochhammerInf (-z) q * qPochhammerInf (-q / z) q = (∑' n : ℕ, q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) * (∑' m : ℕ, q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
    rw [ qPochhammerInf_prod_hasSum hq hz |>.tsum_eq, euler_second_at_qoz_all hq hz' |>.tsum_eq ]
  have h_fubini : (∑' n : ℕ, q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) * (∑' m : ℕ, q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) = ∑' p : ℕ × ℕ, q ^ p.1.choose 2 * z ^ p.1 * qPochhammerInf (q * q ^ p.1) q * (q ^ p.2.choose 2 * q ^ p.2 * z⁻¹ ^ p.2 / qPochhammer q q p.2) := by
    rw [ Summable.tsum_prod ]
    · simp +decide only [tsum_mul_left, tsum_mul_right]
    · have h_summable : Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) ∧ Summable (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
        constructor
        · convert qPochhammerInf_prod_hasSum hq hz |> HasSum.summable using 1
        · convert euler_second_at_qoz_all hq hz' |> HasSum.summable using 1
      exact .of_norm <| by simpa using Summable.mul_norm ( h_summable.1.norm ) ( h_summable.2.norm ) 
  have h_split : ∑' p : ℕ × ℕ, q ^ p.1.choose 2 * z ^ p.1 * qPochhammerInf (q * q ^ p.1) q * (q ^ p.2.choose 2 * q ^ p.2 * z⁻¹ ^ p.2 / qPochhammer q q p.2) = (∑' k : ℕ, ∑' m : ℕ, q ^ (m + k).choose 2 * z ^ (m + k) * qPochhammerInf (q * q ^ (m + k)) q * (q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m)) + (∑' l : ℕ, ∑' n : ℕ, q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q * (q ^ (n + (l + 1)).choose 2 * q ^ (n + (l + 1)) * z⁻¹ ^ (n + (l + 1)) / qPochhammer q q (n + (l + 1)))) := by
    have h_split : ∀ {f : ℕ × ℕ → ℂ}, Summable f → ∑' p : ℕ × ℕ, f p = ∑' k : ℕ, ∑' m : ℕ, f (m + k, m) + ∑' l : ℕ, ∑' n : ℕ, f (n, n + (l + 1)) := by
      intro f hf
      have h_split : ∑' p : ℕ × ℕ, f p = ∑' p : ℕ × ℕ, f (p.1 + p.2, p.2) + ∑' p : ℕ × ℕ, f (p.1, p.1 + p.2 + 1) := by
        have h_split : ∑' p : ℕ × ℕ, f p = ∑' p : ℕ × ℕ, f (p.1 + p.2, p.2) + ∑' p : ℕ × ℕ, f (p.1, p.1 + p.2 + 1) := by
          have h_partition : ∀ p : ℕ × ℕ, p ∈ {p : ℕ × ℕ | p.1 ≥ p.2} ↔ ∃ q : ℕ × ℕ, p = (q.1 + q.2, q.2) := by
            exact fun p => ⟨ fun hp => ⟨ ⟨ p.1 - p.2, p.2 ⟩, by simp +decide [ Nat.sub_add_cancel hp ] ⟩, by rintro ⟨ q, rfl ⟩ ; simp +decide ⟩
          have h_partition' : ∀ p : ℕ × ℕ, p ∈ {p : ℕ × ℕ | p.1 < p.2} ↔ ∃ q : ℕ × ℕ, p = (q.1, q.1 + q.2 + 1) := by
            simp +zetaDelta at *
            exact fun a b => ⟨ fun h => ⟨ b - a - 1, by omega ⟩, fun ⟨ x, hx ⟩ => by omega ⟩
          have h_split : ∑' p : ℕ × ℕ, f p = ∑' p : ℕ × ℕ, f p * (if p.1 ≥ p.2 then 1 else 0) + ∑' p : ℕ × ℕ, f p * (if p.1 < p.2 then 1 else 0) := by
            rw [ ← Summable.tsum_add ] ; congr ; ext p ; split_ifs <;> ring <;> omega
            · exact Summable.of_norm <| by simpa using hf.norm.of_nonneg_of_le ( fun p => by positivity ) fun p => by split_ifs <;> norm_num
            · exact Summable.of_norm <| by simpa using hf.norm.of_nonneg_of_le ( fun p => by positivity ) fun p => by split_ifs <;> norm_num
          convert h_split using 2
          · rw [ ← tsum_eq_tsum_of_ne_zero_bij ]
            use fun p => ( p.val.1 + p.val.2, p.val.2 )
            · norm_num [ Function.Injective ]
              intros; omega
            · intro p hp; specialize h_partition p; aesop
            · simp +decide [ Nat.le_add_left ]
          · rw [ ← tsum_eq_tsum_of_ne_zero_bij ]
            use fun p => ( p.val.1, p.val.1 + p.val.2 + 1 )
            · norm_num [ Function.Injective ]
              intros; subst_vars; exact ⟨ rfl, by omega ⟩ 
            · intro p hp; specialize h_partition' p; aesop
            · simp +decide [ Nat.lt_succ_iff ]
        convert h_split using 1
      convert h_split using 1
      rw [ Summable.tsum_prod, Summable.tsum_prod ]
      · simp +decide only [add_comm, add_assoc]
        rw [ Summable.tsum_comm ]
        exact hf.comp_injective fun x y h => by aesop
      · convert hf.comp_injective ( show Function.Injective ( fun p : ℕ × ℕ => ( p.1, p.1 + p.2 + 1 ) ) from fun p q h => by aesop ) using 1
      · convert hf.comp_injective ( show Function.Injective ( fun p : ℕ × ℕ => ( p.1 + p.2, p.2 ) ) from fun p q h => by aesop ) using 1
    apply h_split
    have h_summable : Summable (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q) ∧ Summable (fun m : ℕ => q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) := by
      constructor
      · exact qPochhammerInf_prod_hasSum hq hz |> HasSum.summable
      · convert euler_second_at_qoz_all hq hz' |> HasSum.summable using 1
    exact .of_norm <| by simpa using Summable.mul_norm ( h_summable.1.norm ) ( h_summable.2.norm ) 
  have h_cauchy : ∀ k : ℕ, ∑' m : ℕ, q ^ (m + k).choose 2 * z ^ (m + k) * qPochhammerInf (q * q ^ (m + k)) q * (q ^ m.choose 2 * q ^ m * z⁻¹ ^ m / qPochhammer q q m) = z ^ k * q ^ k.choose 2 := by
    intro k
    have := cauchy_coeff_nonneg hq k
    simp_all +decide [ mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv, tsum_mul_left, tsum_mul_right ]
    convert congr_arg ( fun x => z ^ k * x ) this.tsum_eq using 1 ; ring
    rw [ ← tsum_mul_left ] ; congr ; ext m ; ring
    simp +decide [ mul_assoc, mul_comm, mul_left_comm, hz' ]
  have h_cauchy_neg : ∀ l : ℕ, ∑' n : ℕ, q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q * (q ^ (n + (l + 1)).choose 2 * q ^ (n + (l + 1)) * z⁻¹ ^ (n + (l + 1)) / qPochhammer q q (n + (l + 1))) = z⁻¹ ^ (l + 1) * q ^ (l + 2).choose 2 := by
    intro l
    have := cauchy_coeff_neg hq l
    simp_all +decide [ mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv, tsum_mul_left, tsum_mul_right ]
    rw [ ← this.tsum_eq ]
    rw [ ← tsum_mul_left ] ; congr ; ext n ; ring
    simp +decide [ mul_assoc, mul_comm, mul_left_comm, hz' ]
  unfold jacobiProd jacobiBilateral jacobiBilateralPos jacobiBilateralNeg; aesop

end

end qSeries

/-
Copyright (c) 2026 Jonathan Conrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Conrad
-/

/-!
# Locally uniform convergence and analytic Jacobi triple product

We prove that both sides of the Jacobi triple product (JTP) identity converge
locally uniformly for $\|q\| < 1$ on $\{z \neq 0\}$, and deduce the **analytic JTP**:
the identity holds for **all** $\|q\| < 1$ and $z \neq 0$ (removing the earlier
restriction $\|z\| < 1$).

## Main results

* `qSeries.summable_jacobi_nonneg_all` — Summability of the nonneg bilateral
  sum for **all** $z$ when $\|q\| < 1$.
* `qSeries.jacobiProd_tendstoLocallyUniformlyOn` — The product side converges
  locally uniformly on $\{z \neq 0\}$.
* `qSeries.jacobiBilateral_tendstoLocallyUniformlyOn` — The series side
  converges locally uniformly on $\{z \neq 0\}$.
* `qSeries.jacobiTripleProduct_analytic` — The analytic JTP for all
  $\|q\| < 1$ and $z \neq 0$.
-/

open Finset Filter
open scoped Topology

namespace qSeries

noncomputable section

/-- The nonneg bilateral sum $\sum_{k \ge 0} z^k q^{\binom{k}{2}}$ converges
for **all** $z \in \mathbb{C}$ when $\|q\| < 1$. -/
theorem summable_jacobi_nonneg_all {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => z ^ k * q ^ k.choose 2) := by
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  · have h_lim : Filter.Tendsto (fun n => ‖z‖ * ‖q‖ ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    filter_upwards [h_lim.eventually (gt_mem_nhds <| show 0 < 1 / 2 by norm_num)] with n hn
    norm_num [Nat.choose_succ_succ, pow_succ, mul_assoc, mul_left_comm, mul_comm] at *
    rw [show n + n.choose 2 = n.choose 2 + n by ring, pow_add]
    nlinarith [show 0 ≤ ‖z‖ ^ n * ‖q‖ ^ n.choose 2 by positivity]

/-- Summability of the Weierstrass M-test bound $R^k \|q\|^{\binom{k}{2}}$ for any real $R$. -/
theorem summable_Mtest_nonneg {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    Summable (fun k : ℕ => R ^ k * ‖q‖ ^ k.choose 2) := by
  have h_ratio_test : Filter.Tendsto (fun k : ℕ => ‖R‖ * ‖q‖ ^ k) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul ( tendsto_pow_atTop_nhds_zero_of_lt_one ( norm_nonneg q ) hq )
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  · filter_upwards [ h_ratio_test.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ) ] with n hn
    convert mul_le_mul_of_nonneg_right hn.le ( show 0 ≤ ‖R ^ n * ‖q‖ ^ n.choose 2‖ by positivity ) using 1 ; norm_num [ Nat.choose_succ_succ, pow_succ' ] ; ring

/-- Summability of the Weierstrass M-test bound $(R')^{m+1} \|q\|^{\binom{m+2}{2}}$ for any real $R'$. -/
theorem summable_Mtest_neg {q : ℂ} (hq : ‖q‖ < 1) (R' : ℝ) :
    Summable (fun m : ℕ => R' ^ (m + 1) * ‖q‖ ^ (m + 2).choose 2) := by
  have h_ratio : Filter.Tendsto (fun m : ℕ => |R'| * ‖q‖ ^ (m + 2)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul ( tendsto_pow_atTop_nhds_zero_of_lt_one ( by positivity ) hq |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat 2 )
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  · filter_upwards [ h_ratio.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ) ] with n hn ; norm_num [ Nat.choose ] at *
    convert mul_le_mul_of_nonneg_right hn.le ( show 0 ≤ |R'| ^ ( n + 1 ) * ‖q‖ ^ ( 1 + n + ( n + n.choose 2 ) ) by positivity ) using 1 ; ring

/-- Extended product expansion for all $z$. -/
theorem qPochhammerInf_prod_hasSum_all {q z : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => q ^ n.choose 2 * z ^ n * qPochhammerInf (q * q ^ n) q)
      (qPochhammerInf q q * qPochhammerInf (-z) q) := by
  convert HasSum.mul_left (qPochhammerInf q q) (euler_second_identity_all hq) using 1
  ext n
  by_cases hn : qPochhammer q q n = 0
  · exact absurd hn <| qPochhammer_z_q_ne_zero hq (by linarith) n
  · simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    congr 1
    rw [qPochhammerInf_eq_mul hq n]
    field_simp

/-- The nonneg partial sums $\sum_{k < N} z^k q^{\binom{k}{2}}$ converge uniformly on $\{z : \|z\| \le R\}$ by the Weierstrass M-test. -/
theorem nonneg_tendstoUniformlyOn_ball {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, z ^ k * q ^ k.choose 2)
      (fun z => ∑' k : ℕ, z ^ k * q ^ k.choose 2)
      atTop (Metric.closedBall 0 R) := by
  convert tendstoUniformlyOn_tsum_nat _ _ using 1
  generalize_proofs at *
  exact inferInstance
  exact fun n => R ^ n * ‖q‖ ^ n.choose 2
  exact summable_Mtest_nonneg hq R
  intro n x hx
  simp [hx]
  exact mul_le_mul_of_nonneg_right ( pow_le_pow_left₀ ( norm_nonneg _ ) ( by simpa using hx ) _ ) ( by positivity )

/-- The negative-index partial sums converge uniformly on $\{z : \|z^{-1}\| \le R'\}$. -/
theorem neg_tendstoUniformlyOn_ball {q : ℂ} (hq : ‖q‖ < 1) (R' : ℝ) (hR' : 0 ≤ R') :
    TendstoUniformlyOn
      (fun N z => ∑ m ∈ Finset.range N, z⁻¹ ^ (m + 1) * q ^ (m + 2).choose 2)
      (fun z => ∑' m : ℕ, z⁻¹ ^ (m + 1) * q ^ (m + 2).choose 2)
      atTop {z : ℂ | ‖z⁻¹‖ ≤ R'} := by
  have := @tendstoUniformlyOn_tsum_nat
  convert this ( summable_Mtest_neg hq R' ) _ using 1
  · infer_instance
  · simp +zetaDelta at *
    exact fun n x hx => mul_le_mul_of_nonneg_right ( by simpa using pow_le_pow_left₀ ( by positivity ) hx _ ) ( by positivity )

/-- Convert Finset-indexed `TendstoUniformlyOn` to ℕ-indexed via `Finset.range`. -/
lemma tendstoUniformlyOn_prod_range_of_finset {α β : Type*}
    [CommMonoid β] [UniformSpace β] {f : ℕ → α → β} {g : α → β} {s : Set α}
    (h : TendstoUniformlyOn (fun (S : Finset ℕ) (x : α) => ∏ i ∈ S, f i x) g
         Filter.atTop s) :
    TendstoUniformlyOn (fun (n : ℕ) (x : α) => ∏ i ∈ Finset.range n, f i x) g
         Filter.atTop s := by
  intro U hU
  have h1 := h U hU
  rw [Filter.Eventually] at h1 ⊢
  have h_range : Filter.Tendsto Finset.range (Filter.atTop : Filter ℕ)
      (Filter.atTop : Filter (Finset ℕ)) := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    exact ⟨(s.sup id) + 1, fun n hn x hx =>
      Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hx; simp at this; omega)⟩
  exact h_range.eventually h1

/-- The partial Pochhammer products $(a;q)_n$ converge locally uniformly in $a$ when $\|q\| < 1$. -/
theorem qPochhammer_tendstoLocallyUniformly {q : ℂ} (hq : ‖q‖ < 1) :
    TendstoLocallyUniformly
      (fun n a => qPochhammer a q n)
      (fun a => qPochhammerInf a q) atTop := by
  unfold qPochhammer qPochhammerInf
  have h_uniform : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn (fun n a => ∏ k ∈ Finset.range n, (1 - a * q ^ k)) (fun a => ∏' k : ℕ, (1 - a * q ^ k)) Filter.atTop K := by
    intro K hK
    have h_uniform : Summable (fun k : ℕ => (SupSet.sSup (Set.image (fun a => ‖a‖) K)) * ‖q‖ ^ k) := by
      exact Summable.mul_left _ <| summable_geometric_of_lt_one ( norm_nonneg q ) hq
    have := @Summable.hasProdUniformlyOn_one_add
    specialize this hK h_uniform ( show ∀ᶠ i in cofinite, ∀ x ∈ K, ‖-x * q ^ i‖ ≤ sSup ( Set.image ( fun a => ‖a‖ ) K ) * ‖q‖ ^ i from ?_ ) ( show ∀ i, ContinuousOn ( fun x => -x * q ^ i ) K from ?_ )
    · filter_upwards [ Filter.eventually_cofinite_ne 0 ] with i hi x hx using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_right ( show ‖x‖ ≤ sSup ( Set.image ( fun a => ‖a‖ ) K ) from le_csSup ( by exact IsCompact.bddAbove ( hK.image ( continuous_norm ) ) ) ( Set.mem_image_of_mem _ hx ) ) ( by positivity ) 
    · exact fun i => ContinuousOn.mul ( continuousOn_id.neg ) ( continuousOn_const )
    · convert tendstoUniformlyOn_prod_range_of_finset this.tendstoUniformlyOn using 1
      · exact funext fun n => funext fun x => Finset.prod_congr rfl fun _ _ => by ring
      · exact funext fun x => tprod_congr fun i => by ring
  rw [ Metric.tendstoLocallyUniformly_iff ]
  intro ε hε x
  have := h_uniform ( Metric.closedBall x 1 ) ( ProperSpace.isCompact_closedBall x 1 )
  rw [ Metric.tendstoUniformlyOn_iff ] at this
  exact ⟨ Metric.closedBall x 1, Metric.closedBall_mem_nhds _ zero_lt_one, this ε hε ⟩

/-- The partial sums of the bilateral Jacobi series converge locally uniformly on $\{z \neq 0\}$ for fixed $\|q\| < 1$. -/
theorem jacobiBilateral_tendstoLocallyUniformlyOn {q : ℂ} (hq : ‖q‖ < 1) :
    TendstoLocallyUniformlyOn
      (fun N z =>
        (∑ k ∈ Finset.range N, z ^ k * q ^ k.choose 2) +
        (∑ m ∈ Finset.range N, z⁻¹ ^ (m + 1) * q ^ (m + 2).choose 2))
      (fun z => jacobiBilateral q z) atTop {z : ℂ | z ≠ 0} := by
  refine TendstoLocallyUniformlyOn.add ?_ ?_
  · apply TendstoLocallyUniformly.tendstoLocallyUniformlyOn
    have h_nonneg : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, z ^ k * q ^ k.choose 2) (fun z => ∑' k : ℕ, z ^ k * q ^ k.choose 2) atTop (Metric.closedBall 0 R) := by
      grind +suggestions
    rw [ Metric.tendstoLocallyUniformly_iff ]
    intro ε hε x; specialize h_nonneg ( ‖x‖ + 1 ) ( by positivity ) ; rw [ Metric.tendstoUniformlyOn_iff ] at h_nonneg
    exact ⟨ Metric.closedBall 0 ( ‖x‖ + 1 ), Metric.closedBall_mem_nhds_of_mem ( by norm_num ), h_nonneg ε hε ⟩
  ·
    have h_neg : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ r > 0, TendstoUniformlyOn (fun N z => ∑ m ∈ Finset.range N, z⁻¹ ^ (m + 1) * q ^ (m + 2).choose 2) (jacobiBilateralNeg q) atTop (Metric.ball z₀ r ∩ {z | z ≠ 0}) := by
      intro z₀ hz₀
      obtain ⟨r, hr_pos, hr⟩ : ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, ‖z⁻¹‖ ≤ 2 / ‖z₀‖ := by
        have := Metric.continuousAt_iff.mp ( show ContinuousAt ( fun z : ℂ => ‖z⁻¹‖ ) z₀ from ContinuousAt.norm <| ContinuousAt.inv₀ continuousAt_id hz₀ )
        obtain ⟨ δ, δ_pos, H ⟩ := this ( ‖z₀⁻¹‖ ) ( norm_pos_iff.mpr <| inv_ne_zero hz₀ ) ; exact ⟨ δ, δ_pos, fun z hz => by have := H hz; norm_num at *; ring_nf at *; linarith [ abs_lt.mp this ] ⟩ 
      refine ⟨ r, hr_pos, ?_ ⟩
      have := @neg_tendstoUniformlyOn_ball q hq ( 2 / ‖z₀‖ ) ( by positivity )
      exact this.mono fun x hx => hr x hx.1
    intro ε hε
    intro z₀ hz₀
    obtain ⟨r, hr₀, hr⟩ := h_neg z₀ hz₀
    use Metric.ball z₀ r ∩ {z | z ≠ 0}
    simp_all +decide [ Metric.mem_nhdsWithin_iff ]
    exact ⟨ ⟨ ⟨ r, hr₀, fun x hx => hx.1 ⟩, ⟨ 1, zero_lt_one ⟩ ⟩, by rcases Filter.eventually_atTop.mp ( hr ε hε ) with ⟨ N, hN ⟩ ; exact ⟨ N, fun n hn y hy₁ hy₂ => hN n hn y ⟨ hy₁, hy₂ ⟩ ⟩ ⟩

/-- Uniform convergence of the product of two bounded sequences in a normed ring. -/
lemma TendstoUniformlyOn.mul_of_bounded {s : Set ℂ}
    {f₁ f₂ : ℕ → ℂ → ℂ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : TendstoUniformlyOn f₁ F₁ atTop s)
    (h₂ : TendstoUniformlyOn f₂ F₂ atTop s)
    (hb₁ : ∃ C, ∀ n, ∀ z ∈ s, ‖f₁ n z‖ ≤ C)
    (hb₂ : ∃ C, ∀ z ∈ s, ‖F₂ z‖ ≤ C) :
    TendstoUniformlyOn (fun n z => f₁ n z * f₂ n z) (fun z => F₁ z * F₂ z) atTop s := by
  by_cases hs : s.Nonempty
  · rw [ Metric.tendstoUniformlyOn_iff ] at *
    obtain ⟨ C₁, hC₁ ⟩ := hb₁
    obtain ⟨ C₂, hC₂ ⟩ := hb₂
    have h_bound₁ : ∀ n, ∀ z ∈ s, ‖f₁ n z‖ ≤ C₁ := by
      assumption
    have h_bound₂ : ∀ z ∈ s, ‖F₂ z‖ ≤ C₂ := by
      assumption
    have h_diff : ∀ n, ∀ z ∈ s, ‖F₁ z * F₂ z - f₁ n z * f₂ n z‖ ≤ ‖F₁ z - f₁ n z‖ * ‖F₂ z‖ + ‖f₁ n z‖ * ‖F₂ z - f₂ n z‖ := by
      intro n z hz; rw [ ← norm_mul, ← norm_mul ] ; convert norm_add_le ( ( F₁ z - f₁ n z ) * F₂ z ) ( f₁ n z * ( F₂ z - f₂ n z ) ) using 2 ; ring
    intro ε hε
    obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ n ≥ N₁, ∀ z ∈ s, ‖F₁ z - f₁ n z‖ < ε / (2 * (C₂ + 1)) := by
      simpa [dist_eq_norm] using h₁ ( ε / ( 2 * ( C₂ + 1 ) ) ) ( div_pos hε ( mul_pos zero_lt_two ( add_pos_of_nonneg_of_pos ( le_trans ( norm_nonneg _ ) ( h_bound₂ _ hs.choose_spec ) ) zero_lt_one ) ) )
    obtain ⟨N₂, hN₂⟩ : ∃ N₂, ∀ n ≥ N₂, ∀ z ∈ s, ‖F₂ z - f₂ n z‖ < ε / (2 * (C₁ + 1)) := by
      simpa [dist_eq_norm] using h₂ ( ε / ( 2 * ( C₁ + 1 ) ) ) ( div_pos hε ( mul_pos zero_lt_two ( add_pos_of_nonneg_of_pos ( le_trans ( norm_nonneg _ ) ( h_bound₁ 0 _ hs.choose_spec ) ) zero_lt_one ) ) )
    filter_upwards [ Filter.eventually_ge_atTop N₁, Filter.eventually_ge_atTop N₂ ] with n hn₁ hn₂ z hz
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ( h_diff n z hz ) ?_
    refine lt_of_le_of_lt ( add_le_add ( mul_le_mul_of_nonneg_left ( h_bound₂ z hz ) ( norm_nonneg _ ) ) ( mul_le_mul_of_nonneg_right ( h_bound₁ n z hz ) ( norm_nonneg _ ) ) ) ?_
    have := hN₁ n hn₁ z hz; have := hN₂ n hn₂ z hz; rw [ lt_div_iff₀ ] at * <;> nlinarith [ norm_nonneg ( F₁ z - f₁ n z ), norm_nonneg ( F₂ z - f₂ n z ), show 0 ≤ C₁ by exact le_trans ( norm_nonneg _ ) ( h_bound₁ 0 z hz ), show 0 ≤ C₂ by exact le_trans ( norm_nonneg _ ) ( h_bound₂ z hz ) ] 
  · simp_all +decide [ Set.not_nonempty_iff_eq_empty.mp hs, TendstoUniformlyOn ]

/-- The partial Pochhammer products are uniformly bounded on any closed ball. -/
lemma qPochhammer_bounded_on_closedBall {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C, ∀ n, ∀ a ∈ Metric.closedBall (0 : ℂ) R, ‖qPochhammer a q n‖ ≤ C := by
  use Real.exp (R / (1 - ‖q‖))
  intro n a ha
  have h_prod_le : ‖qPochhammer a q n‖ ≤ ∏ k ∈ Finset.range n, (1 + R * ‖q‖ ^ k) := by
    have h_bound : ∀ k ∈ Finset.range n, ‖1 - a * q ^ k‖ ≤ 1 + R * ‖q‖ ^ k := by
      intros k hk; exact le_trans (norm_sub_le _ _) (by simpa [norm_mul] using add_le_add_left (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp ha) (pow_nonneg (norm_nonneg q) k)) 1) 
    simpa [ qPochhammer ] using Finset.prod_le_prod ( fun _ _ => norm_nonneg _ ) h_bound
  have h_exp_bound : ∏ k ∈ Finset.range n, (1 + R * ‖q‖ ^ k) ≤ Real.exp (∑ k ∈ Finset.range n, R * ‖q‖ ^ k) := by
    rw [ Real.exp_sum ] ; exact Finset.prod_le_prod ( fun _ _ => by nlinarith [ show 0 ≤ R by exact le_trans ( norm_nonneg a ) ( mem_closedBall_zero_iff.mp ha ), show 0 ≤ ‖q‖ ^ ‹_› by positivity ] ) fun _ _ => by rw [ add_comm ] ; exact Real.add_one_le_exp _
  refine le_trans h_prod_le <| h_exp_bound.trans <| Real.exp_le_exp.mpr ?_
  rw [ ← Finset.mul_sum _ _ _, div_eq_mul_inv ]
  exact mul_le_mul_of_nonneg_left ( by rw [ ← tsum_geometric_of_lt_one ( by positivity ) hq ] ; exact Summable.sum_le_tsum ( Finset.range n ) ( fun _ _ => by positivity ) ( by exact summable_geometric_of_lt_one ( by positivity ) hq ) ) ( by linarith [ norm_nonneg a, mem_closedBall_zero_iff.mp ha ] )

/-- The Pochhammer products $(a;q)_n$ converge uniformly on any closed ball as $n \to \infty$. -/
lemma qPochhammer_tendstoUniformlyOn_closedBall {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    TendstoUniformlyOn (fun n a => qPochhammer a q n)
      (fun a => qPochhammerInf a q) atTop (Metric.closedBall 0 R) := by
  have h_uniform : ∀ {s : Set ℂ}, IsCompact s → TendstoLocallyUniformlyOn (fun n a => qPochhammer a q n) (fun a => qPochhammerInf a q) atTop s → TendstoUniformlyOn (fun n a => qPochhammer a q n) (fun a => qPochhammerInf a q) atTop s := by
    grind +suggestions
  apply h_uniform
  · exact ProperSpace.isCompact_closedBall _ _
  · convert qPochhammer_tendstoLocallyUniformly hq |> fun h => h.tendstoLocallyUniformlyOn using 1

/-- The infinite Pochhammer product $\mathrm{qPochhammerInf}$ is uniformly bounded on any closed ball. -/
lemma qPochhammerInf_bounded_on_closedBall {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C, ∀ a ∈ Metric.closedBall (0 : ℂ) R, ‖qPochhammerInf a q‖ ≤ C := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ∀ a ∈ Metric.closedBall 0 R, ‖qPochhammer a q n‖ ≤ C :=
    qPochhammer_bounded_on_closedBall hq R
  use C + 1
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ∀ a ∈ Metric.closedBall 0 R, ‖qPochhammerInf a q - qPochhammer a q n‖ < 1 := by
    have := qPochhammer_tendstoUniformlyOn_closedBall hq R
    rw [ Metric.tendstoUniformlyOn_iff ] at this
    simpa [dist_eq_norm] using this 1 zero_lt_one
  intro a ha; specialize hN N le_rfl a ha; specialize hC N a ha; exact le_trans ( by simpa using norm_add_le ( qPochhammerInf a q - qPochhammer a q N ) ( qPochhammer a q N ) ) ( by linarith )

/-- For `z` in the closed ball of radius `‖z₀‖ / 2` around `z₀ ≠ 0`,
`-q / z` lies in the closed ball of radius `2 * ‖q‖ / ‖z₀‖` around `0`. -/
lemma neg_q_div_mem_closedBall {q z₀ z : ℂ} (hz₀ : z₀ ≠ 0)
    (hz : z ∈ Metric.closedBall z₀ (‖z₀‖ / 2)) :
    -q / z ∈ Metric.closedBall (0 : ℂ) (2 * ‖q‖ / ‖z₀‖) := by
  simp +zetaDelta at *
  rw [ div_le_div_iff₀ ] <;> try positivity
  · have := norm_sub_norm_le z₀ z; rw [ dist_eq_norm' ] at hz; nlinarith [ norm_nonneg q, norm_nonneg z, norm_nonneg z₀ ] 
  · contrapose! hz₀; simp_all +decide [ dist_eq_norm ]
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg z₀])

/-- The Pochhammer products `qPochhammer (-z) q n` converge uniformly to
`qPochhammerInf (-z) q` on any `Metric.closedBall z₀ r` when `‖q‖ < 1`. -/
lemma qPochhammer_neg_tendstoUniformlyOn_closedBall {q : ℂ} (hq : ‖q‖ < 1) (z₀ : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun n z => qPochhammer (-z) q n)
      (fun z => qPochhammerInf (-z) q) atTop (Metric.closedBall z₀ r) := by
  have h_subset : TendstoUniformlyOn (fun n z => qPochhammer z q n) (fun z => qPochhammerInf z q) atTop (Metric.closedBall 0 (‖z₀‖ + r)) :=
    qPochhammer_tendstoUniformlyOn_closedBall hq (‖z₀‖ + r)
  intro ε hε
  filter_upwards [h_subset ε hε] with n hn
  intro x hx; specialize hn (-x); simp_all +decide [Metric.mem_closedBall, dist_eq_norm]
  exact hn (by linarith [norm_sub_norm_le x z₀])

/-- The Pochhammer products `qPochhammer (-q / z) q n` converge uniformly to
`qPochhammerInf (-q / z) q` on `Metric.closedBall z₀ (‖z₀‖ / 2)` for `z₀ ≠ 0`,
`‖q‖ < 1`. -/
lemma qPochhammer_neg_q_div_tendstoUniformlyOn {q : ℂ} (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    TendstoUniformlyOn (fun n z => qPochhammer (-q / z) q n)
      (fun z => qPochhammerInf (-q / z) q) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
  have h_neg_q_div_mem_closedBall : ∀ z ∈ Metric.closedBall z₀ (‖z₀‖ / 2), -q / z ∈ Metric.closedBall 0 (2 * ‖q‖ / ‖z₀‖) :=
    fun z hz => neg_q_div_mem_closedBall hz₀ hz
  rw [ Metric.tendstoUniformlyOn_iff ]
  have := Metric.tendstoUniformlyOn_iff.mp ( qPochhammer_tendstoUniformlyOn_closedBall hq ( 2 * ‖q‖ / ‖z₀‖ ) )
  exact fun ε hε => by filter_upwards [ this ε hε ] with n hn x hx using hn _ ( h_neg_q_div_mem_closedBall x hx ) 

/-- The partial products `qPochhammer q q n * qPochhammer (-z) q n * qPochhammer (-q / z) q n`
converge locally uniformly to `jacobiProd q z` on `{z : ℂ | z ≠ 0}` when `‖q‖ < 1`. -/
theorem jacobiProd_tendstoLocallyUniformlyOn {q : ℂ} (hq : ‖q‖ < 1) :
    TendstoLocallyUniformlyOn
      (fun n z => qPochhammer q q n * qPochhammer (-z) q n * qPochhammer (-q / z) q n)
      (fun z => jacobiProd q z) atTop {z : ℂ | z ≠ 0} := by
  have h_suff : ∀ z₀ : ℂ, z₀ ≠ 0 → TendstoUniformlyOn (fun n z => qPochhammer q q n * qPochhammer (-z) q n * qPochhammer (-q / z) q n) (fun z => jacobiProd q z) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
    intro z₀ hz₀
    set R₁ := ‖z₀‖ + ‖z₀‖ / 2
    set R₂ := 2 * ‖q‖ / ‖z₀‖
    have h_neg : TendstoUniformlyOn (fun n z => qPochhammer (-z) q n) (fun z => qPochhammerInf (-z) q) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
      apply qPochhammer_neg_tendstoUniformlyOn_closedBall hq z₀ (‖z₀‖ / 2)
    have h_div : TendstoUniformlyOn (fun n z => qPochhammer (-q / z) q n) (fun z => qPochhammerInf (-q / z) q) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
      convert qPochhammer_neg_q_div_tendstoUniformlyOn hq hz₀ using 1
    have h_qq : TendstoUniformlyOn (fun n z => qPochhammer q q n) (fun z => qPochhammerInf q q) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
      rw [ Metric.tendstoUniformlyOn_iff ]
      intro ε hε
      have := qPochhammer_tendstoUniformlyOn_closedBall hq 1
      rw [ Metric.tendstoUniformlyOn_iff ] at this
      filter_upwards [ this ε hε ] with n hn using fun x hx => by simpa using hn q ( by simpa using hq.le ) 
    have h_BC := TendstoUniformlyOn.mul_of_bounded h_neg h_div (by
    obtain ⟨ C, hC ⟩ := qPochhammer_bounded_on_closedBall hq R₁
    use C
    intro n z hz
    convert hC n ( -z ) _ using 1
    simp +zetaDelta at *
    exact le_trans ( norm_le_of_mem_closedBall hz ) ( by linarith [ norm_nonneg z₀ ] )) (by
    exact qPochhammerInf_bounded_on_closedBall hq R₂ |> fun ⟨ C, hC ⟩ => ⟨ C, fun z hz => hC _ <| neg_q_div_mem_closedBall hz₀ hz ⟩)
    have h_ABC : TendstoUniformlyOn (fun n z => qPochhammer q q n * (qPochhammer (-z) q n * qPochhammer (-q / z) q n)) (fun z => qPochhammerInf q q * (qPochhammerInf (-z) q * qPochhammerInf (-q / z) q)) atTop (Metric.closedBall z₀ (‖z₀‖ / 2)) := by
      apply_rules [ TendstoUniformlyOn.mul_of_bounded ]
      · have := qPochhammer_bounded_on_closedBall hq 1
        exact ⟨ this.choose, fun n z hz => this.choose_spec n q <| by simpa using hq.le ⟩
      · obtain ⟨ C₁, hC₁ ⟩ := qPochhammerInf_bounded_on_closedBall hq R₁
        obtain ⟨ C₂, hC₂ ⟩ := qPochhammerInf_bounded_on_closedBall hq R₂
        use C₁ * C₂
        intro z hz
        have hz₁ : ‖-z‖ ≤ R₁ := by
          simp +zetaDelta at *
          exact le_trans ( norm_le_of_mem_closedBall hz ) ( by nlinarith [norm_nonneg z₀] )
        have hz₂ : ‖-q / z‖ ≤ R₂ := by
          exact neg_q_div_mem_closedBall hz₀ hz |> fun h => by simpa using h.out
        exact (by
        simpa only [ norm_mul ] using mul_le_mul ( hC₁ _ <| mem_closedBall_zero_iff.mpr hz₁ ) ( hC₂ _ <| mem_closedBall_zero_iff.mpr hz₂ ) ( by positivity ) ( by exact le_trans ( by positivity ) ( hC₁ _ <| mem_closedBall_zero_iff.mpr hz₁ ) ))
    simpa only [ ← mul_assoc, jacobiProd ] using h_ABC
  intro ε hε
  intro z₀ hz₀
  refine ⟨ Metric.closedBall z₀ ( ‖z₀‖ / 2 ) ∩ { z | z ≠ 0 }, ?_, ?_ ⟩
  · exact mem_nhdsWithin_of_mem_nhds ( Filter.inter_mem ( Metric.closedBall_mem_nhds _ <| half_pos <| norm_pos_iff.mpr hz₀ ) <| isOpen_ne.mem_nhds hz₀ )
  · have := h_suff z₀ hz₀ ε hε
    exact this.mono fun n hn y hy => hn y hy.1

/-- The bilateral series satisfies $g(qz) = g(z)/z$ for **all** $z \neq 0$. -/
theorem jacobiBilateral_fe_all {q z : ℂ} (hq : ‖q‖ < 1) (hq' : q ≠ 0)
    (hz' : z ≠ 0) :
    jacobiBilateral q (q * z) = jacobiBilateral q z / z := by
  have h_split : jacobiBilateral q (q * z) =
      jacobiBilateralPos q (q * z) + jacobiBilateralNeg q (q * z) := rfl
  have h_pos : jacobiBilateralPos q (q * z) = (jacobiBilateralPos q z - 1) / z := by
    unfold jacobiBilateralPos
    rw [eq_div_iff hz']; symm
    simp +decide [pow_succ, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left]
    rw [← Summable.sum_add_tsum_nat_add 1]
    · norm_num [pow_succ', mul_pow, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left]
      norm_num [Nat.choose_succ_succ, pow_add, mul_assoc, mul_comm, mul_left_comm]
    · convert summable_jacobi_nonneg_all hq using 1
  have h_neg : jacobiBilateralNeg q (q * z) = (jacobiBilateralNeg q z + 1) / z := by
    unfold jacobiBilateralNeg
    simp +decide [*, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, pow_succ,
                   tsum_mul_left]; ring
    rw [Summable.tsum_eq_zero_add]; norm_num [hq', hz']; ring
    · simp +decide [hq', mul_assoc, mul_comm, mul_left_comm, pow_add, pow_one, pow_mul,
                     tsum_mul_left, tsum_mul_right]; ring
      rw [← tsum_mul_left]; rw [← tsum_mul_left]; congr; ext x
      rw [show (3 + x).choose 2 = (2 + x).choose 2 + (2 + x) by
            simp +arith +decide [Nat.choose]]; ring
      simp +decide [mul_assoc, mul_comm, mul_left_comm, hq']
    · have := summable_jacobi_neg hq (show q * z ≠ 0 by aesop)
      convert this.mul_left (q * z) using 2; ring
      simp +decide [hq', hz', mul_assoc, mul_comm q]
  rw [h_split, h_pos, h_neg,
      show jacobiBilateral q z = jacobiBilateralPos q z + jacobiBilateralNeg q z from rfl]
  ring

/-- Iterating the product-side FE $N$ times. -/
theorem jacobiProd_iterate {q z : ℂ} (hq : ‖q‖ < 1) (hq' : q ≠ 0)
    (hz : z ≠ 0) (N : ℕ) :
    jacobiProd q z = z ^ N * q ^ N.choose 2 * jacobiProd q (q ^ N * z) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [ih, pow_succ']
      rw [show jacobiProd q (q ^ N * z) =
            jacobiProd q (q * (q ^ N * z)) * (q ^ N * z) by
        rw [eq_comm, jacobiProd_fe]
        · rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hq') hz)]
        · exact hq
        · assumption
        · aesop]; ring
      rw [show (1 + N).choose 2 = N.choose 2 + N by
        rw [Nat.add_comm, Nat.choose_succ_succ]; norm_num; ring]; ring

/-- Iterating the series-side FE $N$ times. -/
theorem jacobiBilateral_iterate {q z : ℂ} (hq : ‖q‖ < 1) (hq' : q ≠ 0)
    (hz : z ≠ 0) (N : ℕ) :
    jacobiBilateral q z =
      z ^ N * q ^ N.choose 2 * jacobiBilateral q (q ^ N * z) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      have h_fe : jacobiBilateral q (q * (q ^ N * z)) =
          jacobiBilateral q (q ^ N * z) / (q ^ N * z) :=
        jacobiBilateral_fe_all hq hq' (mul_ne_zero (pow_ne_zero _ hq') hz)
      simp_all +decide [Nat.choose_succ_succ, pow_succ', mul_assoc, mul_comm,
                         mul_left_comm, div_eq_mul_inv]
      simp +decide [pow_add, mul_assoc, mul_left_comm, hq']

/-- **Analytic Jacobi triple product identity.**
For $\|q\| < 1$ and $z \neq 0$:
$$(q;q)_\infty \cdot (-z;q)_\infty \cdot (-q/z;q)_\infty
  \;=\; \sum_{k \in \mathbb{Z}} z^k \, q^{k(k-1)/2}.$$

This extends the basic JTP (which required $\|z\| < 1$) to **all** $z \neq 0$
using the functional equation $f(qz) = f(z)/z$ satisfied by both sides. -/
theorem jacobiTripleProduct_analytic {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiProd q z = jacobiBilateral q z := by
  by_cases hq' : q = 0
  · subst hq'
    unfold jacobiProd jacobiBilateral jacobiBilateralPos jacobiBilateralNeg qPochhammerInf
    norm_num [Finset.sum_range_succ', Nat.choose]
    rw [tprod_eq_prod, tsum_eq_sum]
    any_goals exact {0, 1}
    · norm_num [Finset.prod, Finset.sum]
    · rintro (_ | _ | b) <;> simp +decide [Nat.choose]
    · aesop
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖q ^ N * z‖ < 1 := by
      simpa using (summable_geometric_of_lt_one (by positivity) hq) |> fun h =>
        h.mul_right _ |> fun h =>
        h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one) |> fun h => h.exists
    rw [jacobiProd_iterate hq hq' hz N,
        jacobiBilateral_iterate hq hq' hz N,
        jacobiTripleProduct hq hN (by aesop)]

end

end qSeries

open scoped BigOperators
open Filter

/-! Proof of NT-0059, using the Jacobi triple product formalization by Jonathan Conrad,
Paula Muermann, and Maryna Viazovska, released under Apache 2.0. -/
namespace Apostol_Ch14_Ex7

private def exponent (c : ℕ) (m : ℤ) : ℕ :=
  (m * (5 * m + c) / 2).toNat

private theorem choose_two_id (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem exponent_pos (c a : ℕ) (hca : 2 * a = 5 + c) (m : ℕ) :
    exponent c (m : ℤ) = a * m + 5 * m.choose 2 := by
  have h : (m : ℤ) * (5 * m + c) =
      2 * ((a * m + 5 * m.choose 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith [show (2 : ℤ) * a = 5 + c by exact_mod_cast hca,
      show (2 : ℤ) * m.choose 2 + m = m * m by exact_mod_cast choose_two_id m]
  unfold exponent
  rw [h]
  omega

private theorem exponent_neg (c a : ℕ) (hca : 2 * a = 5 + c)
    (ha : a ≤ 4) (m : ℕ) :
    exponent c (Int.negSucc m) + a * (m + 1) =
      5 * (m + 2).choose 2 := by
  have hc : c ≤ 3 := by omega
  have hchoose : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have hle : a * (m + 1) ≤ 5 * (m + 2).choose 2 := by
    rw [hchoose]
    nlinarith [Nat.zero_le ((m + 1).choose 2)]
  have h : (Int.negSucc m) * (5 * Int.negSucc m + c) =
      2 * ((5 * (m + 2).choose 2 - a * (m + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
    simp only [Int.negSucc_eq]
    push_cast
    nlinarith [show (2 : ℤ) * a = 5 + c by exact_mod_cast hca,
      show (2 : ℤ) * (m + 2).choose 2 + (m + 2) = (m + 2) * (m + 2) by
        exact_mod_cast choose_two_id (m + 2)]
  unfold exponent
  rw [h]
  omega

private theorem bilateral_eq_int_sum (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0)
    (c a : ℕ) (hca : 2 * a = 5 + c) (ha : a ≤ 4) :
    qSeries.jacobiBilateral (x ^ 5) (-x ^ a) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ exponent c m := by
  have hq : ‖x ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hz : (-x ^ a : ℂ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
  have hp := (qSeries.summable_jacobi_nonneg_all (q := x ^ 5) (z := -x ^ a) hq).hasSum
  have hn := (qSeries.summable_jacobi_neg (q := x ^ 5) (z := -x ^ a) hq hz).hasSum
  rw [qSeries.jacobiBilateral, qSeries.jacobiBilateralPos, qSeries.jacobiBilateralNeg]
  rw [← (hp.int_rec hn).tsum_eq]
  apply tsum_congr
  intro m
  cases m with
  | ofNat n =>
      change (-x ^ a) ^ n * (x ^ 5) ^ n.choose 2 =
        (-1 : ℂ) ^ n * x ^ exponent c (n : ℤ)
      rw [exponent_pos c a hca n]
      rw [neg_pow, ← pow_mul x a n, ← pow_mul x 5 (n.choose 2)]
      ring
  | negSucc n =>
      change (-x ^ a)⁻¹ ^ (n + 1) * (x ^ 5) ^ (n + 2).choose 2 =
        (-1 : ℂ) ^ (n + 1) * x ^ exponent c (Int.negSucc n)
      have he := exponent_neg c a hca ha n
      have hpowers : (x ^ 5) ^ (n + 2).choose 2 =
          x ^ exponent c (Int.negSucc n) * x ^ (a * (n + 1)) := by
        rw [← pow_mul, ← pow_add, he]
      rw [hpowers]
      rw [pow_mul x a (n + 1)]
      have hneg : (-x ^ a)⁻¹ * x ^ a = -1 := by
        field_simp [pow_ne_zero _ hx0]
      calc
        (-x ^ a)⁻¹ ^ (n + 1) * (x ^ exponent c (Int.negSucc n) *
            (x ^ a) ^ (n + 1)) =
            ((-x ^ a)⁻¹ * x ^ a) ^ (n + 1) * x ^ exponent c (Int.negSucc n) := by
              rw [mul_pow]
              ring
        _ = _ := by rw [hneg]

private theorem product_eq_jacobi (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0)
    (a b : ℕ) (hab : a + b = 5) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - b)) *
        (1 - x ^ (5 * (n + 1) - a))) =
      qSeries.jacobiProd (x ^ 5) (-x ^ a) := by
  have hq : ‖x ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hdiv : (-(x ^ 5) / -x ^ a : ℂ) = x ^ b := by
    apply (div_eq_iff (neg_ne_zero.mpr (pow_ne_zero _ hx0))).mpr
    rw [mul_neg, ← pow_add, add_comm b a, hab]
  have h1 := qSeries.multipliable_one_sub_smul_qpow (a := x ^ 5) hq
  have h2 := qSeries.multipliable_one_sub_smul_qpow (a := x ^ a) hq
  have h3 := qSeries.multipliable_one_sub_smul_qpow (a := x ^ b) hq
  have hmul := (h1.mul h2).tprod_mul h3
  have hmul' := h1.tprod_mul h2
  unfold qSeries.jacobiProd
  rw [neg_neg, hdiv]
  unfold qSeries.qPochhammerInf
  rw [← hmul', ← hmul]
  apply tprod_congr
  intro n
  have hb : b ≤ 5 := by omega
  have ha : a ≤ 5 := by omega
  have he1 : 5 * (n + 1) = 5 * n + 5 := by omega
  have he2 : 5 * (n + 1) - b = 5 * n + a := by omega
  have he3 : 5 * (n + 1) - a = 5 * n + b := by omega
  rw [he2, he3]
  simp only [pow_mul]
  ring

private theorem exponent_ne_zero (c a : ℕ) (hca : 2 * a = 5 + c)
    (ha : a ≤ 4) (ha0 : 0 < a) (m : ℤ) (hm : m ≠ 0) :
    exponent c m ≠ 0 := by
  cases m with
  | ofNat n =>
      have hn : 0 < n := by
        by_contra hn
        have : n = 0 := by omega
        subst n
        exact hm rfl
      change exponent c (n : ℤ) ≠ 0
      rw [exponent_pos c a hca n]
      have : 0 < a * n := Nat.mul_pos ha0 hn
      omega
  | negSucc n =>
      have he := exponent_neg c a hca ha n
      have hchoose : (n + 2).choose 2 = (n + 1) + (n + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [hchoose] at he
      have hbound : a * (n + 1) ≤ 4 * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) ha
      omega

private theorem specialized (x : ℂ) (hx : ‖x‖ < 1)
    (c a b : ℕ) (hca : 2 * a = 5 + c) (hab : a + b = 5)
    (ha : a ≤ 4) (ha0 : 0 < a) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - b)) *
        (1 - x ^ (5 * (n + 1) - a))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ exponent c m := by
  by_cases hx0 : x = 0
  · subst x
    have hp : ∀ n : ℕ, (1 - (0 : ℂ) ^ (5 * (n + 1))) *
        (1 - (0 : ℂ) ^ (5 * (n + 1) - b)) *
        (1 - (0 : ℂ) ^ (5 * (n + 1) - a)) = 1 := by
      intro n
      have hb : b ≤ 4 := by omega
      have h1 : 0 < 5 * (n + 1) := by omega
      have h2 : 0 < 5 * (n + 1) - b := by omega
      have h3 : 0 < 5 * (n + 1) - a := by omega
      simp [zero_pow h1.ne', zero_pow h2.ne', zero_pow h3.ne']
    simp_rw [hp]
    rw [tprod_one, tsum_eq_single 0]
    · simp [exponent]
    · intro m hm
      simp [zero_pow (exponent_ne_zero c a hca ha ha0 m hm)]
  · have hq : ‖(x ^ 5 : ℂ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
    calc
      (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
          (1 - x ^ (5 * (n + 1) - b)) *
          (1 - x ^ (5 * (n + 1) - a))) =
          qSeries.jacobiProd (x ^ 5) (-x ^ a) := product_eq_jacobi x hx hx0 a b hab
      _ = qSeries.jacobiBilateral (x ^ 5) (-x ^ a) :=
        qSeries.jacobiTripleProduct_analytic hq
          (neg_ne_zero.mpr (pow_ne_zero _ hx0))
      _ = _ := bilateral_eq_int_sum x hx hx0 c a hca ha


/-- Exercise 7(a).  For `|x| < 1` (a consequence of Jacobi's triple product):
`∏_{n=1}^∞ (1 - x^{5n})(1 - x^{5n-1})(1 - x^{5n-4})
   = ∑_{m=-∞}^∞ (-1)ᵐ x^{m(5m+3)/2}`.

In LaTeX:
`\prod_{n=1}^{\infty}(1-x^{5n})(1-x^{5n-1})(1-x^{5n-4})
   = \sum_{m=-\infty}^{\infty}(-1)^{m}x^{m(5m+3)/2}`.

(The product index `n ≥ 1` is encoded as `n+1` for `n : ℕ`; the bilateral sum is
indexed by `m : ℤ`, with the integer exponent `m(5m+3)/2 ≥ 0` written via
`Int.toNat`, and `(-1)ᵐ` via `m.natAbs`.)

(Apostol Ch.14, Ex. 7a) -/
theorem statement_a (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - 1)) * (1 - x ^ (5 * (n + 1) - 4))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ ((m * (5 * m + 3) / 2).toNat) := by
  exact specialized x hx 3 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exercise 7(b).  For `|x| < 1` (a consequence of Jacobi's triple product):
`∏_{n=1}^∞ (1 - x^{5n})(1 - x^{5n-2})(1 - x^{5n-3})
   = ∑_{m=-∞}^∞ (-1)ᵐ x^{m(5m+1)/2}`.

In LaTeX:
`\prod_{n=1}^{\infty}(1-x^{5n})(1-x^{5n-2})(1-x^{5n-3})
   = \sum_{m=-\infty}^{\infty}(-1)^{m}x^{m(5m+1)/2}`.

(Same encoding conventions as part (a).)

(Apostol Ch.14, Ex. 7b) -/
theorem statement_b (x : ℂ) (hx : ‖x‖ < 1) :
    (∏' n : ℕ, (1 - x ^ (5 * (n + 1))) *
        (1 - x ^ (5 * (n + 1) - 2)) * (1 - x ^ (5 * (n + 1) - 3))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * x ^ ((m * (5 * m + 1) / 2).toNat) := by
  exact specialized x hx 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Apostol_Ch14_Ex7
