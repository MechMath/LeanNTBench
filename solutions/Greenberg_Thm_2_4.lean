import Mathlib
import Common.EllipticCurve.PointTopology


/- Inlined verified source: solutions/SilvermanTate_Ex4_9.lean -/
section
/- @problem
id:          NT-0400
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ex4_9.lean
status:      in-review
targets:     statement_a, statement_b_four, statement_b_square, statement_b_otherwise
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/400
upstream:
reviewed_by:
defects:
-/

/-
Formal-group and reduction proofs adapted from Michael Stoll, EllipticCurves,
commit 3bfe12446d7b2f5ac5c4ca138c932620fe24331c (Apache-2.0).
Original notices and per-source attribution are retained below.
Lean 4.29.1 port adaptations were made in LeanNTBench.
-/

/- Source: .workspace/tmp/NT0413Port/Mathlib/RingTheory/MvPowerSeries/Derivative.lean -/
/-
Copyright (c) 2026 Justus Springer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justus Springer
-/
-- Ported from mathlib4 commit 282fbb865d53622ef7f9ef29f6763a0327ee6b5.


/-!
# Formal partial derivatives of multivariate power series

This file defines `MvPowerSeries.pderiv R i`, the formal partial derivative of a multivariate
power series with respect to variable `i`, as a
`Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`.

See also `PowerSeries.derivative` for the univariate setting.

## Main definitions

- `MvPowerSeries.pderiv R i`: the formal partial derivative with respect to `i`, as a derivation.

## Main results

- `MvPowerSeries.coeff_pderiv`: coefficient formula
  `coeff n (pderiv R i f) = coeff (n + single i 1) f * (n i + 1)`.
- `MvPowerSeries.pderiv_coe`: compatibility with `MvPolynomial.pderiv`.
- `MvPowerSeries.trunc_pderiv`: truncation commutes with partial differentiation.
- `MvPowerSeries.pderiv.ext`: a power series is determined by its constant term and its partial
  derivatives.
- `MvPowerSeries.pderiv_pow`: power rule.
- `MvPowerSeries.pderiv_inv`, `MvPowerSeries.pderiv_inv'`: derivative of an inverse.

-/

section

namespace MvPowerSeries

open MvPolynomial Finsupp

variable {σ R : Type*}

section Semiring

variable [Semiring R]

/-- The underlying function of the formal partial derivative with respect to variable `i`.
This is packaged as a derivation in `MvPowerSeries.pderiv`. -/
noncomputable def pderivFun (i : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun d ↦ coeff (d + single i 1) f * (d i + 1)

theorem coeff_pderivFun {i : σ} (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (f.pderivFun i) = coeff (d + single i 1) f * (d i + 1) := by
  rfl

theorem pderivFun_add {i : σ} (f g : MvPowerSeries σ R) :
    pderivFun i (f + g) = pderivFun i f + pderivFun i g := by
  ext
  rw [coeff_pderivFun, map_add, map_add, coeff_pderivFun, coeff_pderivFun, add_mul]

theorem pderivFun_C {i : σ} (r : R) : pderivFun i (C r) = 0 := by
  classical
  ext n
  rw [coeff_pderivFun, coeff_C, if_neg (show n + single i 1 ≠ 0 by
    intro h
    have := congrArg (fun d : σ →₀ ℕ ↦ d i) h
    simp at this), zero_mul, (coeff n).map_zero]

theorem pderivFun_one {i : σ} : pderivFun i (1 : MvPowerSeries σ R) = 0 := by
  rw [← map_one C, pderivFun_C (1 : R)]

end Semiring

section CommSemiring

variable [CommSemiring R]

private theorem coeff_poly_pderiv (i : σ) (f : MvPolynomial σ R) (n : σ →₀ ℕ) :
    MvPolynomial.coeff n (MvPolynomial.pderiv i f) =
      MvPolynomial.coeff (n + single i 1) f * (n i + 1) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hm : m i = 0
    · have hne : n + single i 1 ≠ m := by
        intro h
        have := congrArg (fun d : σ →₀ ℕ ↦ d i) h
        simp [Finsupp.add_apply, hm] at this
      simp only [hm, Nat.cast_zero, mul_zero, ite_self]
      rw [if_neg (fun h ↦ hne h.symm), zero_mul]
    · have hcancel : m - single i 1 + single i 1 = m := sub_add_single_one_cancel hm
      have heq : m - single i 1 = n ↔ n + single i 1 = m := by
        constructor
        · intro h
          rw [← h, hcancel]
        · intro h
          rw [← h, add_tsub_cancel_right]
      by_cases hmn : n + single i 1 = m
      · rw [if_pos (heq.mpr hmn), if_pos hmn.symm]
        have hmi : m i = n i + 1 := by
          rw [← hmn, Finsupp.add_apply, Finsupp.single_eq_same]
        rw [hmi, Nat.cast_add, Nat.cast_one]
      · rw [if_neg (fun h ↦ hmn (heq.mp h)), if_neg (fun h ↦ hmn h.symm), zero_mul]
  | add p q hp hq =>
    simpa only [map_add, MvPolynomial.coeff_add, hp, hq, add_mul]

private theorem pderivFun_coe {i : σ} (f : MvPolynomial σ R) :
    (f : MvPowerSeries σ R).pderivFun i = f.pderiv i := by
  ext
  rw [coeff_pderivFun, coeff_coe, coeff_coe]
  exact (coeff_poly_pderiv i f _).symm

private theorem trunc_pderivFun [DecidableEq σ] {i : σ} (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    trunc R n (pderivFun i f) = pderiv i (trunc R (n + single i 1) f) := by
  ext
  rw [coeff_trunc]
  split_ifs with h
  · rw [coeff_poly_pderiv, coeff_trunc, if_pos (add_lt_add_left h _), coeff_pderivFun]
  · rw [coeff_poly_pderiv, coeff_trunc, if_neg ((add_lt_add_iff_right _).not.mpr h),
      zero_mul]

-- A special case of `pderivFun_mul`, used in its proof.
private theorem pderivFun_coe_mul_coe {i : σ} (f g : MvPolynomial σ R) :
    pderivFun i (f * g : MvPowerSeries σ R) = f * pderiv i g + g * pderiv i f := by
  rw [← MvPolynomial.coe_mul, pderivFun_coe, pderiv_mul, add_comm, mul_comm _ g, ← MvPolynomial.coe_mul, ← MvPolynomial.coe_mul,
    MvPolynomial.coe_add]

private theorem pderivFun_mul {i : σ} (f g : MvPowerSeries σ R) :
    pderivFun i (f * g) = f • g.pderivFun i + g • f.pderivFun i := by
  classical
  ext n
  have h₁ : n < n + single i 1 := lt_def.mpr ⟨self_le_add_right _ _, i, by simp⟩
  have h₂ : n + single i 1 < n + single i 1 + single i 1 :=
    lt_def.mpr ⟨self_le_add_right _ _, i, by simp⟩
  have h₃ : n < n + single i 1 + single i 1 := lt_trans h₁ h₂
  have hprod (a b : MvPowerSeries σ R) (m N₁ N₂ : σ →₀ ℕ)
      (hm₁ : m < N₁) (hm₂ : m < N₂) :
      coeff m (a * b) =
        MvPolynomial.coeff m (trunc R N₁ a * trunc R N₂ b) := by
    simp only [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨p, q⟩ hp
    have hpq : p + q = m := by simpa using hp
    have hp_le : p ≤ m := by rw [← hpq]; exact le_add_right le_rfl
    have hq_le : q ≤ m := by rw [← hpq]; exact le_add_left le_rfl
    rw [coeff_trunc, coeff_trunc, if_pos (lt_of_le_of_lt hp_le hm₁),
      if_pos (lt_of_le_of_lt hq_le hm₂)]
  rw [coeff_pderivFun, map_add, hprod f g _ _ _ h₂ h₂, smul_eq_mul, smul_eq_mul,
    hprod g (f.pderivFun i) _ _ _ h₃ h₁,
    hprod f (g.pderivFun i) _ _ _ h₃ h₁,
    trunc_pderivFun, trunc_pderivFun, ← coeff_coe, ← coeff_coe, ← coeff_coe, ← map_add,
    MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← pderivFun_coe_mul_coe, coeff_pderivFun]

private theorem pderivFun_smul {i : σ} (r : R) (f : MvPowerSeries σ R) :
    pderivFun i (r • f) = r • pderivFun i f := by
  rw [smul_eq_C_mul, smul_eq_C_mul, pderivFun_mul, pderivFun_C, smul_zero, add_zero, smul_eq_mul]

/-- The formal partial derivative of a multivariate formal power series with respect to
variable `i`, as an `R`-derivation on `MvPowerSeries σ R`. -/
@[no_expose]
noncomputable def pderiv (i : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toFun := pderivFun i
  map_add' := pderivFun_add
  map_smul' := pderivFun_smul
  map_one_eq_zero' := pderivFun_one
  leibniz' := pderivFun_mul

@[simp] theorem pderiv_C {i : σ} {r : R} : pderiv i (C r) = 0 := pderivFun_C r

theorem pderiv_one {i : σ} : pderiv i (1 : MvPowerSeries σ R) = 0 := pderiv_C

theorem coeff_pderiv {i : σ} (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (pderiv i f) = coeff (n + single i 1) f * (n i + 1) :=
  coeff_pderivFun f n

theorem pderiv_coe {i : σ} (f : MvPolynomial σ R) :
    pderiv i (f : MvPowerSeries σ R) = MvPolynomial.pderiv i f := pderivFun_coe f

@[simp]
theorem pderiv_X_self {i : σ} : pderiv i (X i) = (1 : MvPowerSeries σ R) := by
  classical
  ext n
  simp only [coeff_pderiv, coeff_X, boole_mul, add_eq_right, coeff_one]
  split_ifs <;> simp_all

@[simp]
theorem pderiv_X_of_ne {i j : σ} (h : j ≠ i) : pderiv i (X j) = (0 : MvPowerSeries σ R) := by
  classical
  ext n
  simp only [coeff_pderiv, coeff_X, boole_mul, coeff_zero]
  split_ifs with heq
  · have := congrArg (fun d : σ →₀ ℕ ↦ d i) heq
    simp [Finsupp.add_apply, h] at this
  · rfl

theorem pderiv_X [DecidableEq σ] (i j : σ) :
    pderiv i (X j) = Pi.single (M := fun _ => MvPowerSeries σ R) i 1 j := by
  by_cases h : i = j
  · subst h; simp only [pderiv_X_self, Pi.single_eq_same]
  · grind [pderiv_X_of_ne]

theorem trunc_pderiv [DecidableEq σ] {i : σ} (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    trunc R n (pderiv i f) = MvPolynomial.pderiv i (trunc R (n + single i 1) f) :=
  trunc_pderivFun ..

/-- The partial derivative of `g^n` equals `n * g^(n-1) * g'`. -/
theorem pderiv_pow {i : σ} (g : MvPowerSeries σ R) (n : ℕ) :
    pderiv i (g ^ n) = n * g ^ (n - 1) * pderiv i g := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

end CommSemiring

/-- If `f` and `g` have the same constant term and all partial derivatives, then they are equal.

The `CommRing` assumption is needed because the proof uses `smul_right_inj`, which requires
cancellation of addition in `R`; `IsAddTorsionFree` alone does not suffice. -/
theorem pderiv.ext [CommRing R] [IsAddTorsionFree R] {f g : MvPowerSeries σ R}
    (hD : ∀ i, pderiv i f = pderiv i g) (hc : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  by_cases h : n = 0
  · rw [h, coeff_zero_eq_constantCoeff, hc]
  obtain ⟨i, hi : n i ≠ 0⟩ := ne_iff.mp h
  have : single i 1 ≤ n := fun j ↦ by
    by_cases hj : j = i <;> grind [single_eq_same, single_eq_of_ne]
  have e := congr(coeff (n - single i 1) $(hD i))
  rwa [coeff_pderiv, coeff_pderiv, tsub_add_cancel_of_le this, coe_tsub, Pi.sub_apply,
    single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one, sub_add_cancel,
    mul_comm, ← nsmul_eq_mul, mul_comm, ← nsmul_eq_mul, smul_right_inj hi] at e

@[simp]
theorem pderiv_inv {i : σ} [CommRing R] (f : (MvPowerSeries σ R)ˣ) :
    pderiv i ↑f⁻¹ = -(↑f⁻¹ : MvPowerSeries σ R) ^ 2 * pderiv i f :=
  (pderiv i).leibniz_of_mul_eq_one f.inv_mul

@[simp]
theorem pderiv_invOf {i : σ} [CommRing R] (f : MvPowerSeries σ R) [Invertible f] :
    pderiv i ⅟f = -⅟f ^ 2 * pderiv i f :=
  (pderiv i).leibniz_invOf f

/-
The following theorem is stated only in the case that `R` is a field. This is because
there is currently no instance of `Inv (MvPowerSeries σ R)` for more general base rings `R`.
-/

@[simp]
theorem pderiv_inv' {i : σ} [Field R] (f : MvPowerSeries σ R) :
    pderiv i f⁻¹ = -f⁻¹ ^ 2 * pderiv i f := by
  by_cases h : constantCoeff f = 0
  · suffices f⁻¹ = 0 by
      rw [this, pow_two, zero_mul, neg_zero, zero_mul, map_zero]
    rwa [MvPowerSeries.inv_eq_zero]
  apply Derivation.leibniz_of_mul_eq_one
  exact MvPowerSeries.inv_mul_cancel (h := h)

end MvPowerSeries
end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/AdicTopology.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/AdicTopology.lean`).



section

/-!
# Additions to the `IsAdic` API

Consequences of `IsAdic I` for a topological ring: the topology is linear, and elements
of `I` are topologically nilpotent. These are the `IsAdic` counterparts of
`Ideal.isLinearTopology` and `WithIdeal.isTopologicallyNilpotent_of_mem`.
-/


variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

/-- A ring with the `I`-adic topology is linearly topologized. -/
theorem IsAdic.isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero

/-- A ring with an adic topology is nonarchimedean. -/
theorem IsAdic.nonarchimedeanRing (hI : IsAdic I) : NonarchimedeanRing R := by
  simp only [IsAdic] at hI
  subst hI
  exact I.nonarchimedean

/-- In a ring with the `I`-adic topology, the powers of `I` are open. -/
theorem IsAdic.isOpen_pow (hI : IsAdic I) (n : ℕ) :
    IsOpen ((I ^ n : Ideal R) : Set R) := by
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  exact (I.openAddSubgroup n).isOpen'

/-- In a ring with the `I`-adic topology, the powers of `I` are closed. -/
theorem IsAdic.isClosed_pow (hI : IsAdic I) (n : ℕ) :
    IsClosed ((I ^ n : Ideal R) : Set R) := by
  have hopen := hI.isOpen_pow n
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  have : NonarchimedeanRing R := I.nonarchimedean
  exact AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup hopen

/-- In a ring with the `I`-adic topology, elements of `I` are topologically nilpotent. -/
theorem IsAdic.isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a := by
  suffices ∀ m : ℕ, ∃ n₀, ∀ n, n₀ ≤ n → a ^ n ∈ I ^ m by
    simpa [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
  exact fun m ↦ ⟨m, fun n hn ↦ Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha _)⟩

open Filter Topology in
/-- In an `I`-adic ring, a family lying in growing powers of `I` (the exponents tending to
`∞`) tends to `0`. -/
theorem IsAdic.tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ}
    {g : γ → R} {e : γ → ℕ} (hg : ∀ i, g i ∈ I ^ e i) (he : Tendsto e l atTop) :
    Tendsto g l (𝓝 0) := by
  rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  filter_upwards [he.eventually_ge_atTop k] with i hi
  exact Ideal.pow_le_pow_right hi (hg i)

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/PadicInt.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/PadicInt.lean`).



section

/-!
# The topology of `ℤ_p` is the maximal-ideal-adic one

`PadicInt.isAdic` identifies the metric topology of `ℤ_p` with the adic topology of its
maximal ideal `pℤ_p`: the ideals `pⁿℤ_p` are exactly the closed balls of radius `p⁻ⁿ`,
which are open and form a neighborhood basis of `0`. We register this as a `Fact`
instance, so that `ℤ_p` satisfies the standing hypotheses of the `p`-adic kit
(`Chabauty.Series.PSeries`).
-/


open IsLocalRing

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- The metric topology of `ℤ_p` is the adic topology of its maximal ideal. -/
theorem isAdic : IsAdic (maximalIdeal ℤ_[p]) := by
  rw [isAdic_iff]
  constructor
  · intro n
    refine Metric.isOpen_iff.mpr fun x hx ↦
      ⟨(p : ℝ) ^ (-n : ℤ), zpow_pos (mod_cast hp.out.pos) _, fun y hy ↦ ?_⟩
    rw [SetLike.mem_coe, maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← norm_le_pow_iff_mem_span_pow] at hx ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using nonarchimedean (y - x) x
      _ ≤ (p : ℝ) ^ (-n : ℤ) := max_le hy.le hx
  · intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨k, hk⟩ := exists_pow_neg_lt p hε
    refine ⟨k, fun x hx ↦ hball ?_⟩
    rw [SetLike.mem_coe, maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← norm_le_pow_iff_mem_span_pow] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact hx.trans_lt hk

instance instFactIsAdic : Fact (IsAdic (maximalIdeal ℤ_[p])) := ⟨isAdic⟩

end PadicInt

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/PadicValNat.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/PadicValNat.lean`).




section

/-!
# The gap `n - v_p(n)` grows

The `p`-adic valuation (and, more crudely, `Nat.log p`) grows slower than the identity, so
`n - v_p(n) → ∞`. This is the coefficient-decay estimate behind convergence of the formal
logarithm on `(pO)^n`.
-/


open Filter

/-- `Nat.log` increases by at most one when its argument does. -/
theorem Nat.log_succ_le (b n : ℕ) : Nat.log b (n + 1) ≤ Nat.log b n + 1 := by
  by_cases hb : 1 < b
  · rcases Nat.eq_zero_or_pos (Nat.log b (n + 1)) with h0 | hL
    · lia
    set L := Nat.log b (n + 1) with hLdef
    have hpL : b ^ L ≤ n + 1 := Nat.pow_log_le_self b (Nat.succ_ne_zero n)
    have hone : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by lia)
    have h2 : 2 * b ^ (L - 1) ≤ b ^ L := by
      have he : b ^ L = b ^ (L - 1) * b := by rw [← pow_succ]; congr 1; lia
      rw [he, mul_comm]
      exact Nat.mul_le_mul_left _ hb
    have h4 : b ^ (L - 1) ≤ n := by lia
    have := Nat.le_log_of_pow_le hb h4
    lia
  · simp [Nat.log_of_left_le_one (by lia : b ≤ 1)]

/-- `n - Nat.log p n → ∞`: the base-`p` logarithm is sublinear. -/
theorem tendsto_sub_log_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - Nat.log p n) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    have h1 : Nat.log p (n + 1) ≤ Nat.log p n + 1 := Nat.log_succ_le p n
    have h2 : Nat.log p n ≤ Nat.log p (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    lia
  · intro B
    refine ⟨p ^ (B + 1), ?_⟩
    rw [Nat.log_pow hp]
    have hk : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
    have h2 : 2 ^ (B + 1) ≤ p ^ (B + 1) := Nat.pow_le_pow_left (by lia) (B + 1)
    have h3 : 2 * (B + 1) ≤ 2 ^ (B + 1) := by rw [pow_succ]; lia
    lia

/-- `n - v_p(n) → ∞`: the `p`-adic valuation is sublinear. -/
theorem tendsto_sub_padicValNat_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - padicValNat p n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.sub_le_sub_left (padicValNat_le_nat_log n) n)
    (tendsto_sub_log_atTop hp)

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/LocalRing.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/LocalRing.lean`).




section

/-!
# Units in a local ring of prescribed residue characteristic

In a local ring `O` whose maximal ideal contains a prime `p` (equivalently, of residue
characteristic `p`), every integer prime to `p` is a unit.
-/


open IsLocalRing

/-- Integers prime to `p` are units in a local ring whose maximal ideal contains `p`
(equivalently, of residue characteristic `p`). -/
theorem isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}
    (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  by_contra hu
  have hmem : (n : O) ∈ maximalIdeal O := hu
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).symm.cast (R := O)
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hpmem)
  exact (maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- In a local ring, elements with distinct residues differ by a unit. -/
theorem isUnit_sub_of_residue_ne {O : Type*} [CommRing O] [IsLocalRing O] {a b : O}
    (h : residue O a ≠ residue O b) : IsUnit (a - b) := by
  refine notMem_maximalIdeal.mp fun hmem ↦ h ?_
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub] at this
  exact sub_eq_zero.mp this

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/PSeries.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/PSeries.lean`).




section

/-!
# The p-adic kit: evaluation of power series

Evaluation of a power series `h ∈ O⟦X⟧` at a point `z₀` of the maximal ideal of `O`
(`ChabautyColeman.PSeries.eval`), as the convergent sum `∑ aₖ z₀ᵏ`
(`ChabautyColeman.PSeries.hasSum_eval`). This is a thin layer over Mathlib's
`PowerSeries.eval₂`; the point of this file is the standing hypothesis pack of the
whole `p`-adic kit:

`O` is a complete Hausdorff uniform ring that is local with `𝔪`-adic topology
(`[Fact (IsAdic (maximalIdeal O))]`). The model case is `O = ℤ_p`
(`PadicInt.instFactIsAdic`); rings of integers of finite extensions of `ℚ_p` also
qualify. From the `Fact` we derive `IsLinearTopology O O` and topological nilpotency of
the points of `𝔪` (`ChabautyColeman.PSeries.hasEval_of_mem`), which is what Mathlib's
evaluation machinery consumes.

The evaluation calculus: evaluation is a ring homomorphism
(`ChabautyColeman.PSeries.evalRingHom`); it is compatible with the composition
`ChabautyColeman.PSeries.comp` of power series, defined for inner series with constant
coefficient in `𝔪` by evaluating in `O⟦X⟧` with the product topology
(`ChabautyColeman.PSeries.eval_comp`) — this is more general than Mathlib's algebraic
`PowerSeries.subst`, which requires a nilpotent constant coefficient. The formal
derivative computes the first-order behaviour of evaluation, with an explicit
second-order remainder (`ChabautyColeman.PSeries.eval_deriv`).

The setting is complete: `ChabautyColeman.PSeries.instIsAdicComplete` derives
`IsAdicComplete (maximalIdeal O) O` from completeness and separatedness of the adic
topology, so Mathlib's Weierstrass preparation
(`PowerSeries.exists_isWeierstrassFactorization`, uniqueness
`PowerSeries.IsWeierstrassFactorization.elim`) applies to `O⟦X⟧` as-is.

Blueprint nodes: `def:eval`, `lem:eval-hom`, `thm:wprep`.
-/


open PowerSeries IsLocalRing Filter Topology
open scoped PowerSeries.WithPiTopology

namespace ChabautyColeman

namespace PSeries

variable {O : Type*} [CommRing O] [UniformSpace O]

/-- Evaluation of a power series `h ∈ O⟦X⟧` at a point `z₀` of the maximal ideal:
the convergent sum `∑ aₖ z₀ᵏ` (Mathlib's `PowerSeries.eval₂`; the value is junk
for `z₀` outside the maximal ideal). -/
noncomputable def eval (z₀ : O) (h : O⟦X⟧) : O :=
  PowerSeries.eval₂ (RingHom.id O) z₀ h

theorem eval_eq_eval₂ (z₀ : O) (h : O⟦X⟧) : eval z₀ h = PowerSeries.eval₂ (RingHom.id O) z₀ h :=
  rfl

@[simp]
theorem eval_coe (f : Polynomial O) (z₀ : O) : eval z₀ (f : O⟦X⟧) = f.eval z₀ := by
  rw [eval_eq_eval₂, eval₂_coe, Polynomial.eval₂_id]

@[simp]
theorem eval_C (r : O) (z₀ : O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r

@[simp]
theorem eval_X (z₀ : O) : eval z₀ (X : O⟦X⟧) = z₀ :=
  eval₂_X _ _

/-- Composition `h ↦ h(k(X))` of power series, for `k` with constant coefficient in the
maximal ideal (junk otherwise); defined by evaluating `h` at the point `k` of `O⟦X⟧`
with the product topology. In contrast to Mathlib's algebraic `PowerSeries.subst`,
the constant coefficient of `k` need not be nilpotent. -/
noncomputable def comp (k h : O⟦X⟧) : O⟦X⟧ :=
  PowerSeries.eval₂ (C (R := O)) k h

theorem comp_eq_eval₂ (k h : O⟦X⟧) : comp k h = PowerSeries.eval₂ (C (R := O)) k h := rfl

variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

instance instIsLinearTopology : IsLinearTopology O O :=
  (Fact.out : IsAdic (maximalIdeal O)).isLinearTopology

instance instNonarchimedeanRing : NonarchimedeanRing O :=
  (Fact.out : IsAdic (maximalIdeal O)).nonarchimedeanRing

/-- In a linearly topologized ring, multiplying a null sequence by an arbitrary
sequence gives a null sequence. -/
theorem tendsto_mul_zero_of_tendsto_zero {ι : Type*} {l : Filter ι} {f g : ι → O}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun k ↦ f k * g k) l (𝓝 0) := by
  rw [IsLinearTopology.hasBasis_ideal.tendsto_right_iff] at hf ⊢
  intro I hI
  filter_upwards [hf I hI] with k hk
  exact I.mul_mem_right _ hk

theorem isClosed_maximalIdeal : IsClosed ((maximalIdeal O : Ideal O) : Set O) := by
  have := IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out 1
  simpa using this

/-- Points of the maximal ideal are legitimate evaluation points for power series. -/
theorem hasEval_of_mem {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O) : PowerSeries.HasEval z₀ :=
  (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem hz₀

/-- Power series with constant coefficient in the maximal ideal are legitimate
evaluation points in `O⟦X⟧`. -/
theorem hasEval_of_constantCoeff_mem {k : O⟦X⟧} (hk : constantCoeff k ∈ maximalIdeal O) :
    PowerSeries.HasEval k :=
  MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (hasEval_of_mem hk)

variable [IsUniformAddGroup O] [CompleteSpace O]

/-- The adic summability test: a series whose terms lie in growing powers of the
maximal ideal is summable. -/
theorem summable_of_mem_pow {f : ℕ → O} {m : ℕ}
    (hf : ∀ n, f n ∈ maximalIdeal O ^ (n - m)) : Summable f := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop,
    (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff]
  refine fun i _ ↦ eventually_atTop.mpr ⟨i + m, fun n hn ↦ ?_⟩
  exact Ideal.pow_le_pow_right (by lia) (hf n)

variable [T2Space O]

/-- The standing hypotheses make `O` a complete local ring in the algebraic sense, so
Mathlib's Weierstrass preparation applies to `O⟦X⟧` (blueprint node `thm:wprep`). -/
instance instIsAdicComplete : IsAdicComplete (maximalIdeal O) O :=
  ((Fact.out : IsAdic (maximalIdeal O)).isAdicComplete_iff).mpr ⟨‹_›, ‹_›⟩

-- Weierstrass preparation is available in the standing setting
example (g : O⟦X⟧) (hg : g.map (residue O) ≠ 0) :
    ∃ (W : Polynomial O) (u : O⟦X⟧), g.IsWeierstrassFactorization W u :=
  g.exists_isWeierstrassFactorization hg

variable [IsTopologicalRing O]
variable {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O)

include hz₀ in
/-- The defining series of `PSeries.eval` converges. -/
theorem hasSum_eval (h : O⟦X⟧) :
    HasSum (fun k ↦ coeff k h * z₀ ^ k) (eval z₀ h) :=
  hasSum_eval₂ continuous_id (hasEval_of_mem hz₀) h

include hz₀ in
theorem eval_eq_tsum (h : O⟦X⟧) : eval z₀ h = ∑' k, coeff k h * z₀ ^ k :=
  (hasSum_eval hz₀ h).tsum_eq.symm

/-! ### Evaluation as a ring homomorphism (blueprint node `lem:eval-hom`) -/

/-- Evaluation at a point of the maximal ideal, as a ring homomorphism. -/
noncomputable def evalRingHom (hz₀ : z₀ ∈ maximalIdeal O) : O⟦X⟧ →+* O :=
  PowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

@[simp]
theorem evalRingHom_apply (h : O⟦X⟧) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h

theorem continuous_evalRingHom : Continuous (evalRingHom hz₀) := by
  rw [coe_evalRingHom]
  exact continuous_eval₂ (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)

include hz₀

theorem eval_add (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ + h₂) = eval z₀ h₁ + eval z₀ h₂ := by
  simpa using map_add (evalRingHom hz₀) h₁ h₂

theorem eval_mul (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ * h₂) = eval z₀ h₁ * eval z₀ h₂ := by
  simpa using map_mul (evalRingHom hz₀) h₁ h₂

theorem eval_pow (h : O⟦X⟧) (n : ℕ) : eval z₀ (h ^ n) = eval z₀ h ^ n := by
  simpa using map_pow (evalRingHom hz₀) h n

theorem eval_sub (h₁ h₂ : O⟦X⟧) : eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂

omit hz₀

/-! ### Compatibility with composition -/

variable {k : O⟦X⟧} (hk : constantCoeff k ∈ maximalIdeal O)

include hk hz₀ in
/-- Evaluation of a composition is the composition of the evaluations. -/
theorem eval_comp (h : O⟦X⟧) : eval z₀ (comp k h) = eval (eval z₀ k) h := by
  have key := PowerSeries.comp_eval₂ WithPiTopology.continuous_C
    (hasEval_of_constantCoeff_mem hk) (continuous_evalRingHom hz₀)
    (φ := C (R := O)) (ε := (evalRingHom hz₀ : O⟦X⟧ →+* O))
  have h1 : (evalRingHom hz₀ : O⟦X⟧ →+* O).comp (C (R := O)) = RingHom.id O :=
    RingHom.ext fun r ↦ by simp
  have h2 := congrFun key h
  simpa [h1, eval_eq_eval₂, comp_eq_eval₂] using h2

include hk in
/-- The constant coefficient of a composition is the value of `h` at the constant
coefficient of `k`. -/
theorem constantCoeff_comp (h : O⟦X⟧) :
    constantCoeff (comp k h) = eval (constantCoeff k) h := by
  have hcont : Continuous (constantCoeff (R := O)) := by
    have := (WithPiTopology.uniformContinuous_coeff (R := O) 0).continuous
    simpa [funext_iff] using this
  have key := PowerSeries.comp_eval₂ WithPiTopology.continuous_C
    (hasEval_of_constantCoeff_mem hk) hcont
    (φ := C (R := O)) (ε := (constantCoeff : O⟦X⟧ →+* O))
  have h1 : (constantCoeff : O⟦X⟧ →+* O).comp (C (R := O)) = RingHom.id O :=
    RingHom.ext fun r ↦ by simp
  have h2 := congrFun key h
  simpa [h1, eval_eq_eval₂, comp_eq_eval₂] using h2

/-! ### The derivative and difference quotients -/

-- the binomial expansion with the first two terms peeled off
private lemma add_pow_eq {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (x + y) ^ n = x ^ n + n * x ^ (n - 1) * y
      + (∑ j ∈ Finset.range (n - 1), n.choose j * x ^ j * y ^ (n - 2 - j)) * y ^ 2 := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hsplit : ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n + 2 - j) * (n + 2).choose j
        = (∑ j ∈ Finset.range (n + 2 - 1),
              ((n + 2).choose j : R) * x ^ j * y ^ (n + 2 - 2 - j)) * y ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : n + 2 - j = (n - j) + 2 := by
        have := Finset.mem_range.mp hj; lia
      rw [hj2, pow_add]
      push_cast
      ring
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, hsplit]
    simp only [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self, pow_zero,
      show n + 2 - (n + 1) = 1 by lia, pow_one]
    push_cast
    ring

include hz₀ in
/-- Taylor expansion to second order: the formal derivative gives the first-order
behaviour of evaluation, with an explicit second-order remainder. -/
theorem eval_deriv {w : O} (hw : w ∈ maximalIdeal O) (h : O⟦X⟧) :
    ∃ r : O, eval (z₀ + w) h = eval z₀ h + eval z₀ (PowerSeries.derivative O h) * w + r * w ^ 2 := by
  set c : ℕ → O := fun n ↦
    ∑ j ∈ Finset.range (n - 1), n.choose j * z₀ ^ j * w ^ (n - 2 - j) with hc
  -- the tail coefficients lie in high powers of the maximal ideal, so `∑ aₙ cₙ` converges
  have hmem (n : ℕ) : coeff n h * c n ∈ maximalIdeal O ^ (n - 2) := by
    refine Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    have hj2 : j + (n - 2 - j) = n - 2 := by
      have := Finset.mem_range.mp hj; lia
    have hmul := Ideal.mul_mem_mul (Ideal.pow_mem_pow hz₀ j)
      (Ideal.pow_mem_pow hw (n - 2 - j))
    rw [← pow_add, hj2] at hmul
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ hmul
  obtain ⟨r, hr⟩ := summable_of_mem_pow hmem
  refine ⟨r, ?_⟩
  -- identify the three convergent series
  have hB := hasSum_eval hz₀ h
  have hD := hasSum_eval hz₀ (PowerSeries.derivative O h)
  have hD' : HasSum (fun (n : ℕ) ↦ (n : O) * coeff n h * z₀ ^ (n - 1) * w)
      (eval z₀ (PowerSeries.derivative O h) * w) := by
    have h0 : (fun (n : ℕ) ↦ (n : O) * coeff n h * z₀ ^ (n - 1) * w) 0 = 0 := by simp
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, h0, PowerSeries.coeff_derivative, mul_comm, mul_assoc,
      mul_left_comm] using hD.mul_right w
  have hsum : HasSum (fun n ↦ coeff n h * (z₀ + w) ^ n)
      (eval z₀ h + eval z₀ (PowerSeries.derivative O h) * w + r * w ^ 2) := by
    have := (hB.add hD').add ((hr.mul_right (w ^ 2)))
    convert this using 2 with n
    rw [add_pow_eq]
    ring
  exact (hasSum_eval (Ideal.add_mem _ hz₀ hw) h).unique hsum

include hz₀ in
/-- The value of a power series at a point of the maximal ideal is congruent to its
constant coefficient modulo the maximal ideal. -/
theorem eval_sub_constantCoeff_mem (h : O⟦X⟧) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  obtain ⟨g, hg⟩ : (X : O⟦X⟧) ∣ h - PowerSeries.C (constantCoeff h) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  have key : eval z₀ h - constantCoeff h = z₀ * eval z₀ g := by
    rw [show eval z₀ h - constantCoeff h
        = eval z₀ (h - PowerSeries.C (constantCoeff h)) by rw [eval_sub hz₀, eval_C],
      hg, eval_mul hz₀, eval_X]
  rw [key]
  exact Ideal.mul_mem_right _ _ hz₀

end PSeries

end ChabautyColeman

-- the standing hypotheses are satisfied by `ℤ_p`
section instantiation

open IsLocalRing in
example {p : ℕ} [Fact p.Prime] (h : PowerSeries ℤ_[p]) {z₀ : ℤ_[p]}
    (hz₀ : z₀ ∈ maximalIdeal ℤ_[p]) :
    HasSum (fun k ↦ PowerSeries.coeff k h * z₀ ^ k) (ChabautyColeman.PSeries.eval z₀ h) :=
  ChabautyColeman.PSeries.hasSum_eval hz₀ h

end instantiation

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/MvPowerSeriesPDeriv.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/MvPowerSeriesPDeriv.lean`).



section

/-!
# Formal partial derivatives of multivariate power series

Additions to Mathlib's `MvPowerSeries.pderiv`, the formal partial derivative with respect to
a variable. The chain rule for substitution (`MvPowerSeries.pderiv_subst`) is proved by
continuity and density from the polynomial case: both sides are continuous for the product
topologies with *any* ring topology, so the proof instals the discrete topology and the
statement remains topology-free.

Also provides `MvPowerSeries.continuous_subst'`: substitution is continuous for the
product topologies over a topological ring of coefficients — each coefficient of
`subst a f` is a fixed finite linear combination of coefficients of `f`. (The prime
distinguishes it from Mathlib's `MvPowerSeries.continuous_subst`, which assumes the
discrete uniformity.)
-/

open Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace MvPowerSeries

section subst

variable {σ R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Substitution of power series is continuous, coefficientwise: each coefficient of
`subst a f` is a fixed finite linear combination of coefficients of `f`.
This generalizes `MvPowerSeries.continuous_subst` from discrete coefficients to any
topological ring of coefficients. -/
theorem continuous_subst' {τ : Type*} {a : τ → MvPowerSeries σ R}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.subst a : MvPowerSeries τ R → MvPowerSeries σ R) := by
  classical
  have hc (e : σ →₀ ℕ) : (Function.support fun d : τ →₀ ℕ ↦
      MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i)).Finite := by
    have h1 := MvPowerSeries.coeff_subst_finite ha
      ((fun _ ↦ 1) : MvPowerSeries τ R) e
    simpa [Function.HasFiniteSupport, show ∀ d, MvPowerSeries.coeff (R := R) d
      ((fun _ ↦ 1) : MvPowerSeries τ R) = 1 from fun d ↦ rfl] using h1
  refine continuous_pi fun e ↦ ?_
  change Continuous fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f)
  have heq : (fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f))
      = fun f ↦ ∑ d ∈ (hc e).toFinset,
          MvPowerSeries.coeff d f * MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i) := by
    funext f
    rw [MvPowerSeries.coeff_subst ha, finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Set.Finite.coe_toFinset, Function.mem_support]
      exact fun h0 ↦ hd (by rw [h0, smul_zero])
  rw [heq]
  exact continuous_finset_sum _ fun d _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff R d).mul continuous_const

end subst

variable {σ R : Type*} [CommRing R]

/-- Substitution along families with vanishing constant coefficients preserves the
constant coefficient. -/
theorem constantCoeff_subst_of_constantCoeff_zero {τ : Type*}
    {a : τ → MvPowerSeries σ R} (ha : HasSubst a)
    (ha' : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries τ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0 ?_]
  · simp
  · intro d hd
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, smul_eq_mul,
      Finset.prod_eq_zero hs (by
        rw [map_pow, ha' s, zero_pow (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hs)).ne']), mul_zero]

/-- `pderiv s` is continuous for the product topology: each coefficient of the derivative is
a fixed multiple of a single coefficient of the argument. This is what carries the calculus
from polynomials to power series by density. -/
theorem continuous_pderiv [TopologicalSpace R] [IsTopologicalSemiring R] (s : σ) :
    Continuous (pderiv s : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun h : MvPowerSeries σ R ↦ coeff d (pderiv s h)
  simp only [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const

-- The chain rule at a polynomial. The general case follows by density (`pderiv_subst`);
-- the induction is on the polynomial, so it cannot be run on a power series directly.
private theorem pderiv_subst_coe {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (p : MvPolynomial τ R) :
    pderiv s (subst a (p : MvPowerSeries τ R))
      = ∑ t : τ, subst a (pderiv t (p : MvPowerSeries τ R)) * pderiv s (a t) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hCc : subst a (C c : MvPowerSeries τ R) = C c := by
      rw [← coe_substAlgHom ha]
      exact (substAlgHom ha).commutes c
    have h0 : subst a (0 : MvPowerSeries τ R) = 0 := by
      rw [← MvPowerSeries.coe_substAlgHom ha]
      exact map_zero _
    rw [MvPolynomial.coe_C, hCc, pderiv_C]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [pderiv_C, h0, zero_mul]
  | add p q hp hq =>
    push_cast
    rw [MvPowerSeries.subst_add ha, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_add, MvPowerSeries.subst_add ha]
    ring
  | mul_X p i ih =>
    push_cast
    rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ih]
    have hexp (t : τ) : subst a (pderiv t ((p : MvPowerSeries τ R) * X i))
        = (if i = t then subst a (p : MvPowerSeries τ R) else 0)
          + a i * subst a (pderiv t (p : MvPowerSeries τ R)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
        MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
        MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha]
      split
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_one, mul_one]
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_zero, mul_zero]
    simp only [hexp, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

/-- The chain rule for formal partial derivatives of a substitution. -/
theorem pderiv_subst {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) := by
  let : UniformSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have key := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := τ) (R := R)
  have h1 : Continuous fun f : MvPowerSeries τ R ↦ pderiv s (subst a f) :=
    (continuous_pderiv s).comp (continuous_subst' ha)
  have h2 : Continuous fun f : MvPowerSeries τ R ↦
      ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) :=
    continuous_finset_sum _ fun t _ ↦
      ((continuous_subst' ha).comp (continuous_pderiv t)).mul_const _
  exact congrFun (key.equalizer h1 h2 (funext (pderiv_subst_coe ha s))) f

/-- Formal partial derivatives commute. -/
theorem pderiv_comm (s t : σ) (h : MvPowerSeries σ R) :
    pderiv s (pderiv t h) = pderiv t (pderiv s h) := by
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    add_right_comm d (Finsupp.single s 1) (Finsupp.single t 1)]
  rcases eq_or_ne s t with rfl | hst
  · ring
  · have h1 : (d + Finsupp.single s 1 : σ →₀ ℕ) t = d t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : (d + Finsupp.single t 1 : σ →₀ ℕ) s = d s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    rw [h1, h2]
    ring

/-- A substitution whose family is annihilated by `∂_s` is annihilated by `∂_s`. -/
theorem pderiv_subst_eq_zero {τ : Type*} [Finite τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (hz : ∀ t, pderiv s (a t) = 0) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = 0 := by
  cases nonempty_fintype τ
  rw [pderiv_subst ha]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hz t, mul_zero]

theorem coeff_X_mul_pderiv (s : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X s * pderiv s f) = ((d s : ℕ) : R) * coeff d f := by
  classical
  rw [mul_comm, show (X s : MvPowerSeries σ R) = monomial (Finsupp.single s 1) 1 from rfl,
    coeff_mul_monomial]
  rcases eq_or_ne (d s) 0 with h0 | h0
  · rw [ite_eq_right_iff.mpr fun hle ↦ by simpa [h0] using Finsupp.single_le_iff.mp hle, h0]
    simp
  · have hle : Finsupp.single s 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0)
    rw [if_pos hle, mul_one, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
      Finsupp.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
    ring

/-- The Euler identity for formal power series: the operator `∑ s, X s * ∂/∂X s` acts on
the degree-`n` homogeneous part as multiplication by `n`. -/
theorem coeff_sum_X_mul_pderiv [Fintype σ] (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (∑ s, X s * pderiv s f) = ((d.degree : ℕ) : R) * coeff d f := by
  rw [map_sum, Finset.sum_congr rfl fun s _ ↦ coeff_X_mul_pderiv s f d, ← Finset.sum_mul,
    Finsupp.degree_eq_sum]
  push_cast
  rfl

theorem coeff_rename_equiv {τ : Type*} (e : σ ≃ τ) (f : MvPowerSeries σ R) (d : τ →₀ ℕ) :
    coeff d (rename (⇑e) f) = coeff (Finsupp.equivMapDomain e.symm d) f := by
  have hemb : Finsupp.embDomain e.toEmbedding = Finsupp.equivMapDomain (M := ℕ) e := by
    funext v
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  have hd : Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) = d := by
    rw [hemb, ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self,
      Finsupp.equivMapDomain_refl]
  calc coeff d (rename (⇑e) f)
      = coeff (Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d))
          (rename (⇑e) f) := by rw [hd]
    _ = coeff (Finsupp.equivMapDomain e.symm d) f := coeff_embDomain_rename _ _ _

/-- Formal partial derivatives commute with variable renaming along an equivalence. -/
theorem rename_pderiv {τ : Type*} (e : σ ≃ τ) (s : σ) (f : MvPowerSeries σ R) :
    rename (⇑e) (pderiv s f) = pderiv (e s) (rename (⇑e) f) := by
  ext d
  rw [coeff_pderiv, coeff_rename_equiv, coeff_rename_equiv, coeff_pderiv]
  have h1 : Finsupp.equivMapDomain e.symm (d + Finsupp.single (e s) 1)
      = Finsupp.equivMapDomain e.symm d + Finsupp.single s 1 := by
    ext t
    classical
    simp [Finsupp.single_apply, e.injective.eq_iff]
  have h2 : Finsupp.equivMapDomain e.symm d s = d (e s) := by simp
  rw [h1, h2]

/-- Formal partial derivatives commute with a coefficient ring homomorphism. -/
theorem map_pderiv {S : Type*} [CommRing S] (f : R →+* S) (s : σ) (g : MvPowerSeries σ R) :
    map f (pderiv s g) = pderiv s (map f g) := by
  ext d
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

end MvPowerSeries

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/MvPowerSeriesComp.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/MvPowerSeriesComp.lean`).




section

/-!
# Compositional inverses of multivariate formal substitutions

A family `a : σ → MvPowerSeries σ R` is a formal self-map `X ↦ (a_i(X))`; composition of
two such maps is `(a ∘ b)_i = subst b (a_i)`, with the identity `X`. Associativity is
`MvPowerSeries.subst_comp_subst_apply` and the identity laws are `subst_X` and `subst_self`,
so these maps form a monoid (subject to the `HasSubst` side conditions). This file records the
resulting uniqueness of compositional inverses; the construction of the inverse for a map
with identity linear part is developed separately.
-/


namespace MvPowerSeries

open Finset

variable {σ R : Type*} [CommRing R] {k : ℕ} {a E F : σ → MvPowerSeries σ R}

/-- A left compositional inverse equals a right compositional inverse. If `F` is a left
inverse of `a` (`F ∘ a = X`, i.e. `subst a (F i) = X i`) and `E` is a right inverse
(`a ∘ E = X`, i.e. `subst E (a i) = X i`), then `E = F`. In particular the compositional
inverse of a formal substitution, when it exists, is unique. -/
theorem leftInv_eq_rightInv (hE : HasSubst E) (hF : HasSubst a)
    (hFa : ∀ i, subst a (F i) = X i) (haE : ∀ i, subst E (a i) = X i) :
    E = F := by
  funext i
  calc E i = subst E (X i) := (subst_X hE i).symm
    _ = subst E (subst a (F i)) := by rw [hFa]
    _ = subst (fun t ↦ subst E (a t)) (F i) := subst_comp_subst_apply hF hE (F i)
    _ = subst (X : σ → MvPowerSeries σ R) (F i) := by simp only [haE]
    _ = F i := by rw [subst_self, id]

/-- Two power series *agree below degree `k`* if their coefficients coincide in all
degrees `< k`. -/
def AgreeBelow (k : ℕ) (f g : MvPowerSeries σ R) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < k → coeff e f = coeff e g

theorem AgreeBelow.mul {f f' g g' : MvPowerSeries σ R}
    (hf : AgreeBelow k f f') (hg : AgreeBelow k g g') :
    AgreeBelow k (f * g) (f' * g') := by
  classical
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpe : p.1 + p.2 = d := by simpa using hp
  have h1 : p.1.degree ≤ d.degree := hpe ▸ Finsupp.degree_mono le_self_add
  have h2 : p.2.degree ≤ d.degree := hpe ▸ Finsupp.degree_mono le_add_self
  rw [hf p.1 (h1.trans_lt hd), hg p.2 (h2.trans_lt hd)]

theorem AgreeBelow.pow {f g : MvPowerSeries σ R} (h : AgreeBelow k f g)
    (n : ℕ) : AgreeBelow k (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp [AgreeBelow]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Factor one variable out of a product of powers `∏ (c s)^{m s}`. -/
theorem prod_pow_single_add (c : σ → MvPowerSeries σ R) (s : σ) (n : ℕ) (m' : σ →₀ ℕ) :
    (Finsupp.single s n + m').prod (fun s e ↦ c s ^ e)
      = c s ^ n * m'.prod fun s e ↦ c s ^ e := by
  rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (c a)) (fun a b₁ b₂ ↦ pow_add (c a) b₁ b₂)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero (c s))

theorem AgreeBelow.prod {b b' : σ → MvPowerSeries σ R}
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) (m : σ →₀ ℕ) :
    AgreeBelow k (m.prod fun s e ↦ b s ^ e) (m.prod fun s e ↦ b' s ^ e) := by
  induction m using Finsupp.induction with
  | zero => intro d _; simp
  | single_add s n m' hs hn ih =>
    rw [prod_pow_single_add, prod_pow_single_add]
    exact ((hbb s).pow n).mul ih

theorem constantCoeff_prod_pow_eq_zero {b : σ → MvPowerSeries σ R}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {m : σ →₀ ℕ} (hm : m ≠ 0) :
    constantCoeff (m.prod fun s e ↦ b s ^ e) = 0 := by
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_eq_zero hs ?_
  rw [map_pow, hb0, zero_pow (Finsupp.mem_support_iff.mp hs)]

theorem coeff_prod_pow_agree_boost {b b' : σ → MvPowerSeries σ R}
    (hb0 : ∀ s, constantCoeff (b s) = 0) (hb'0 : ∀ s, constantCoeff (b' s) = 0)
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) {m : σ →₀ ℕ} (hm2 : 2 ≤ m.degree)
    {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (m.prod fun s e ↦ b s ^ e) = coeff d (m.prod fun s e ↦ b' s ^ e) := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm2
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hms : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs))
  set m'' := m - Finsupp.single s 1 with hm''def
  have hm'' : m = Finsupp.single s 1 + m'' := by rw [hm''def, add_tsub_cancel_of_le hms]
  have hdeg'' : m''.degree = m.degree - 1 := by
    have := congrArg Finsupp.degree hm''
    rw [map_add, Finsupp.degree_single] at this; lia
  have hm''0 : m'' ≠ 0 := by rw [Ne, ← Finsupp.degree_eq_zero_iff]; lia
  have hsplit (c : σ → MvPowerSeries σ R) :
      m.prod (fun s e ↦ c s ^ e) = c s * m''.prod fun s e ↦ c s ^ e := by
    rw [hm'', prod_pow_single_add, pow_one]
  rw [hsplit b, hsplit b', coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpe : p.1 + p.2 = d := by simpa using hp
  have hpdeg : p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, hpe]
  rcases Nat.eq_zero_or_pos p.1.degree with hp1z | hp1p
  · have : p.1 = 0 := (Finsupp.degree_eq_zero_iff p.1).mp hp1z
    simp [this, coeff_zero_eq_constantCoeff_apply, hb0 s, hb'0 s]
  · have hp2 : p.2.degree < k := by lia
    have hprod2 := AgreeBelow.prod hbb m'' p.2 hp2
    rcases lt_or_ge p.1.degree k with hp1k | hp1k
    · rw [hbb s p.1 hp1k, hprod2]
    · have hp20 : p.2 = 0 := (Finsupp.degree_eq_zero_iff p.2).mp (by lia)
      simp only [hp20, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_prod_pow_eq_zero hb0 hm''0,
        constantCoeff_prod_pow_eq_zero hb'0 hm''0, mul_zero]

/-- The **boost lemma**: substituting a series `g` of order `≥ 2` into two families that
agree below degree `k` (and have zero constant coefficients) yields results agreeing below
degree `k + 1`. This one-degree gain is what makes the fixed-point iteration for the
compositional inverse converge. -/
theorem coeff_subst_agree_boost {b b' : σ → MvPowerSeries σ R}
    (hb : HasSubst b) (hb' : HasSubst b')
    (hb0 : ∀ s, constantCoeff (b s) = 0) (hb'0 : ∀ s, constantCoeff (b' s) = 0)
    (hbb : ∀ s, AgreeBelow k (b s) (b' s)) {g : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e g = 0) {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (subst b g) = coeff d (subst b' g) := by
  rw [coeff_subst hb, coeff_subst hb']
  refine finsum_congr fun m ↦ ?_
  rcases eq_or_ne (coeff m g) 0 with h0 | h0
  · rw [h0]; simp
  · have hm2 : 2 ≤ m.degree := by by_contra h; exact h0 (hg m (by lia))
    rw [coeff_prod_pow_agree_boost hb0 hb'0 hbb hm2 hd]

section CompositionalInverse

/-- The fixed-point iteration for the compositional inverse of `a`: `iterInv 0 = X` and
`iterInv (k+1) i = X i - (a i - X i)(iterInv k)`. -/
noncomputable def iterInv (a : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | k + 1 => fun i ↦ X i - subst (iterInv a k) (a i - X i)

@[simp]
theorem iterInv_zero : iterInv a 0 = X := rfl

theorem iterInv_succ (n : ℕ) (i : σ) :
    iterInv a (n + 1) i = X i - subst (iterInv a n) (a i - X i) := rfl

/-- The compositional inverse of `a`, assembled from the stabilized coefficients of the
iteration. -/
noncomputable def invSubst (a : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun d ↦ coeff d (iterInv a (d.degree + 1) i)

theorem coeff_invSubst (a : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (invSubst a i) = coeff d (iterInv a (d.degree + 1) i) :=
  coeff_apply (invSubst a i) d

attribute [irreducible] invSubst

theorem coeff_subst_low {b : σ → MvPowerSeries σ R} (hb : HasSubst b)
    (hb0 : ∀ s, constantCoeff (b s) = 0) {g : MvPowerSeries σ R}
    (hg : ∀ e' : σ →₀ ℕ, e'.degree ≤ 1 → coeff e' g = 0) {e : σ →₀ ℕ} (he : e.degree ≤ 1) :
    coeff e (subst b g) = 0 := by
  rw [coeff_subst hb, finsum_eq_zero_of_forall_eq_zero]
  intro m
  rcases eq_or_ne (coeff m g) 0 with h0 | h0
  · rw [h0, zero_smul]
  · have hm2 : 2 ≤ m.degree := by by_contra h; exact h0 (hg m (by lia))
    have horder : (m.degree : ℕ∞) ≤ (m.prod fun s e ↦ b s ^ e).order := by
      rw [Finsupp.prod]
      calc (m.degree : ℕ∞) = ∑ s ∈ m.support, (m s : ℕ∞) := by
            rw [Finsupp.degree_apply, Nat.cast_sum]
        _ ≤ ∑ s ∈ m.support, (b s ^ m s).order :=
            Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hb0 s)
        _ ≤ (∏ s ∈ m.support, b s ^ m s).order := le_order_prod _ _
    have hlt : (e.degree : ℕ∞) < (m.prod fun s e ↦ b s ^ e).order :=
      calc (e.degree : ℕ∞) ≤ 1 := by exact_mod_cast he
        _ < (m.degree : ℕ∞) := by exact_mod_cast (show 1 < m.degree by lia)
        _ ≤ _ := horder
    rw [coeff_of_lt_order hlt, smul_zero]

variable [Finite σ] {a : σ → MvPowerSeries σ R}
  (ha : ∀ i, ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e (a i - X i) = 0)

include ha

theorem constantCoeff_iterInv (k : ℕ) (i : σ) : constantCoeff (iterInv a k i) = 0 := by
  induction k generalizing i with
  | zero => simp [iterInv_zero]
  | succ k ih =>
    have hsub : HasSubst (iterInv a k) := hasSubst_of_constantCoeff_zero ih
    have hf : constantCoeff (a i - X i) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact ha i 0 (by simp)
    rw [iterInv_succ, map_sub, constantCoeff_X, constantCoeff_subst_eq_zero hsub ih hf, sub_zero]

theorem hasSubst_iterInv (k : ℕ) : HasSubst (iterInv a k) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_iterInv ha k)

/-- Consecutive iterates agree below one more degree each step: this is the boost lemma
applied to the perturbation `a i - X i` (of order `≥ 2`). -/
theorem agreeBelow_iterInv_succ (k : ℕ) (i : σ) :
    AgreeBelow (k + 1) (iterInv a (k + 1) i) (iterInv a k i) := by
  induction k generalizing i with
  | zero =>
    intro e he
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by lia)
    subst he0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_iterInv ha, constantCoeff_iterInv ha]
  | succ k ih =>
    intro e he
    rw [iterInv_succ (k + 1) i, iterInv_succ k i, map_sub, map_sub, sub_right_inj]
    exact coeff_subst_agree_boost (hasSubst_iterInv ha _) (hasSubst_iterInv ha _)
      (constantCoeff_iterInv ha _) (constantCoeff_iterInv ha _) ih (ha i) (by lia)

/-- Coefficient stabilization: from degree `d.degree + 1` onward the degree-`d`
coefficient of the iterates is constant. -/
theorem coeff_iterInv_stable (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (iterInv a (d.degree + 1) i) := by
  induction j with
  | zero => lia
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
    · rw [agreeBelow_iterInv_succ ha j i d (by lia), ih (by lia)]

theorem constantCoeff_invSubst (i : σ) : constantCoeff (invSubst a i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSubst, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_iterInv ha]

theorem hasSubst_invSubst : HasSubst (invSubst (R := R) a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_invSubst ha)

theorem coeff_iterInv_eq_invSubst (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (invSubst a i) := by
  rw [coeff_invSubst, coeff_iterInv_stable ha i d hj]

theorem agreeBelow_invSubst_iterInv (k : ℕ) (i : σ) :
    AgreeBelow k (invSubst a i) (iterInv a k i) := by
  intro e he
  rw [coeff_invSubst]
  exact (coeff_iterInv_stable ha i e (by lia)).symm

theorem subst_iterInv_eq (k : ℕ) (i : σ) :
    subst (iterInv a k) (a i) = iterInv a k i + X i - iterInv a (k + 1) i := by
  have h1 : iterInv a (k + 1) i = X i - subst (iterInv a k) (a i - X i) := iterInv_succ k i
  rw [← coe_substAlgHom (hasSubst_iterInv ha k), map_sub,
    coe_substAlgHom (hasSubst_iterInv ha k), subst_X (hasSubst_iterInv ha k)] at h1
  linear_combination h1

/-- **Existence** of the compositional inverse: `invSubst a` is a right inverse of `a`
(`a ∘ invSubst a = X`), for any `a` with zero constant term and identity linear part. -/
theorem subst_invSubst (i : σ) : subst (invSubst a) (a i) = X i := by
  ext d
  set k := d.degree + 1 with hk
  have hstep : coeff d (subst (invSubst a) (a i)) = coeff d (subst (iterInv a k) (a i)) := by
    have haX : a i = X i + (a i - X i) := by ring
    rw [haX, subst_add (hasSubst_invSubst ha), subst_add (hasSubst_iterInv ha k),
      subst_X (hasSubst_invSubst ha), subst_X (hasSubst_iterInv ha k), map_add, map_add]
    congr 1
    · exact agreeBelow_invSubst_iterInv ha k i d (by lia)
    · exact coeff_subst_agree_boost (hasSubst_invSubst ha) (hasSubst_iterInv ha k)
        (constantCoeff_invSubst ha) (constantCoeff_iterInv ha _)
        (fun s ↦ agreeBelow_invSubst_iterInv ha k s) (ha i) (by lia)
  rw [hstep, subst_iterInv_eq ha k i, map_sub, map_add,
    coeff_iterInv_eq_invSubst ha i d (by lia),
    coeff_iterInv_eq_invSubst ha i d (by lia)]
  abel

/-- Each iterate agrees with the identity `X` below degree `2`: the corrections have
order `≥ 2`. So `invSubst a` again has zero constant term and identity linear part. -/
theorem agreeBelow_iterInv_X (k : ℕ) (i : σ) : AgreeBelow 2 (iterInv a k i) (X i) := by
  induction k generalizing i with
  | zero => intro e _; rfl
  | succ k ih =>
    intro e he
    rw [iterInv_succ k i, map_sub,
      coeff_subst_low (hasSubst_iterInv ha k) (constantCoeff_iterInv ha k) (ha i) (by lia),
      sub_zero]

theorem coeff_invSubst_sub_X (i : σ) (e : σ →₀ ℕ) (he : e.degree ≤ 1) :
    coeff e (invSubst a i - X i) = 0 := by
  rw [map_sub, coeff_invSubst, agreeBelow_iterInv_X ha (e.degree + 1) i e (by lia), sub_self]

/-- **Two-sided**: `invSubst a` is also a left inverse of `a` (`invSubst a ∘ a = X`). -/
theorem subst_a_invSubst (i : σ) : subst a (invSubst a i) = X i := by
  have h1 : invSubst (invSubst a) = a :=
    leftInv_eq_rightInv (hasSubst_invSubst (coeff_invSubst_sub_X ha)) (hasSubst_invSubst ha)
      (subst_invSubst ha) (subst_invSubst (coeff_invSubst_sub_X ha))
  have h2 := subst_invSubst (coeff_invSubst_sub_X ha) i
  rwa [h1] at h2

end CompositionalInverse

end MvPowerSeries

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/MvPSeries.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/MvPSeries.lean`).




section

/-!
# The p-adic kit: multivariate evaluation

Evaluation of a multivariate power series `h ∈ O⟦z_s : s ∈ σ⟧` at a family of points of
the maximal ideal (`ChabautyColeman.MvPSeries.eval`), as a thin layer over Mathlib's
`MvPowerSeries.eval₂`, in the standing setting of the `p`-adic kit (`Chabauty.Series.PSeries`).
For a finite index type, any family in the maximal ideal is a legitimate evaluation
point (`ChabautyColeman.MvPSeries.hasEval_of_mem`); evaluation is a ring homomorphism
(`ChabautyColeman.MvPSeries.evalRingHom`) computed by a convergent sum
(`ChabautyColeman.MvPSeries.hasSum_eval`).

Composition: Mathlib's formal substitution `MvPowerSeries.subst` is continuous for the
product topologies (`MvPowerSeries.continuous_subst'` — each coefficient of
`subst a f` is a fixed finite linear combination of coefficients of `f`, by
`MvPowerSeries.coeff_subst_finite` applied to the all-ones series), whence evaluation of
a substitution is evaluation at the evaluated family
(`ChabautyColeman.MvPSeries.eval_subst`, via uniqueness of continuous algebra
homomorphisms `MvPowerSeries.aeval_unique`), and the evaluated family is itself a
legitimate evaluation point (`ChabautyColeman.MvPSeries.hasEval_eval`).

The chain rule mentioned in the blueprint node is `MvPowerSeries.pderiv_subst` in
`EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv`: Mathlib provides the formal partial
derivative `MvPowerSeries.pderiv`, but no chain rule for `subst`.

For power series whose coefficients *decay* (tend to `0` cofinitely), evaluation
converges at *any* family of points of `O` — not only those in the maximal ideal —
because the terms tend to `0` for a bounded point family; this is
`ChabautyColeman.MvPSeries.evalT`, agreeing with `eval` where the latter converges
(`ChabautyColeman.MvPSeries.evalT_eq_eval`).

Blueprint nodes: `def:mv-eval`, `def:mv-evalT`.
-/


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

/-- On `ι →₀ ℕ` with `ι` finite, the total degree tends to `∞` along the cofinite
filter: only finitely many multi-indices have degree below any bound. -/
theorem Finsupp.tendsto_degree_cofinite {ι : Type*} [Finite ι] :
    Filter.Tendsto (Finsupp.degree : (ι →₀ ℕ) → ℕ) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_cofinite]
  exact (Finsupp.finite_of_degree_le b).subset fun d hd ↦ le_of_lt (by simpa using hd)

namespace ChabautyColeman

namespace MvPSeries

variable {σ : Type*} {O : Type*} [CommRing O] [UniformSpace O]

/-- Evaluation of a multivariate power series at a family of points of the maximal
ideal: the convergent sum `∑ a_d z₀^d` (junk if the series does not converge). -/
noncomputable def eval (z₀ : σ → O) (h : MvPowerSeries σ O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) z₀ h

@[simp]
theorem eval_coe (f : MvPolynomial σ O) (z₀ : σ → O) :
    eval z₀ (f : MvPowerSeries σ O) = MvPolynomial.eval z₀ f := by
  rw [eval, eval₂_coe, MvPolynomial.eval₂_id]

@[simp]
theorem eval_C (r : O) (z₀ : σ → O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r

@[simp]
theorem eval_X (z₀ : σ → O) (s : σ) : eval z₀ (X s) = z₀ s :=
  eval₂_X _ _ s

@[simp]
theorem eval_zero (z₀ : σ → O) : eval z₀ (0 : MvPowerSeries σ O) = 0 := by
  rw [show (0 : MvPowerSeries σ O) = C 0 from (map_zero _).symm, eval_C]

/-- Evaluation of a multivariate power series with decaying coefficients at an arbitrary
family of points of `O` (junk if the defining series does not converge). Unlike
`MvPSeries.eval`, the evaluation points need not lie in the maximal ideal; convergence is
supplied instead by the decay of the coefficients. -/
noncomputable def evalT (z : σ → O) (h : MvPowerSeries σ O) : O :=
  ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e

theorem evalT_eq_tsum (z : σ → O) (h : MvPowerSeries σ O) :
    evalT z h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e :=
  rfl

@[simp]
theorem evalT_zero (z : σ → O) : evalT z (0 : MvPowerSeries σ O) = 0 := by
  simp [evalT_eq_tsum]

@[simp]
theorem evalT_C (z : σ → O) (r : O) : evalT z (C r) = r := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single 0]
  · simp
  · intro d hd
    rw [coeff_C, if_neg hd, zero_mul]

@[simp]
theorem evalT_X (z : σ → O) (s : σ) : evalT z (X s : MvPowerSeries σ O) = z s := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single (Finsupp.single s 1)]
  · simp [coeff_X, Finsupp.prod_single_index]
  · intro d hd
    rw [coeff_X, if_neg hd, zero_mul]

@[simp]
theorem evalT_one (z : σ → O) : evalT z (1 : MvPowerSeries σ O) = 1 := by
  rw [show (1 : MvPowerSeries σ O) = C 1 from (map_one _).symm, evalT_C]

/-- The constant power series `1` has decaying coefficients. -/
theorem decay_one : Tendsto (fun d ↦ coeff d (1 : MvPowerSeries σ O)) cofinite (𝓝 0) := by
  classical
  refine tendsto_nhds_of_eventually_eq ?_
  rw [eventually_cofinite]
  refine Set.Finite.subset (Set.finite_singleton 0) fun d hd ↦ ?_
  simp only [Set.mem_setOf_eq] at hd
  simp only [Set.mem_singleton_iff]
  by_contra hne
  exact hd (by rw [coeff_one, if_neg hne])

/-- Coefficient decay is preserved by renaming the variables along an injection. -/
theorem decay_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e) [TendstoCofinite e]
    {h : MvPowerSeries σ O} (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Tendsto (fun x ↦ coeff x (rename e h)) cofinite (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ mem_cofinite.mpr ?_
  have h1 : {d : σ →₀ ℕ | coeff d h ∉ U}.Finite := by
    have h2 := tendsto_def.mp hh U hU
    rw [mem_cofinite] at h2
    exact h2.subset fun d hd ↦ hd
  refine ((h1.image (Finsupp.mapDomain e)).subset fun x hx ↦ ?_)
  rw [Set.mem_compl_iff, Set.mem_preimage] at hx
  by_cases hxr : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d, rfl⟩ := hxr
    refine ⟨d, ?_, rfl⟩
    rwa [Set.mem_setOf_eq, ← coeff_embDomain_rename ⟨e, he⟩ h d,
      Finsupp.embDomain_eq_mapDomain]
  · rw [coeff_rename_eq_zero e h hxr] at hx
    exact absurd (mem_of_mem_nhds hU) hx

section substContinuity

variable [IsTopologicalRing O]

private lemma continuous_substAlgHom {τ : Type*} {a : τ → MvPowerSeries σ O}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.substAlgHom (R := O) (S := O) ha) := by
  rw [MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.continuous_subst' ha

end substContinuity

variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

/-- Families of points of the maximal ideal, indexed by a finite type, are legitimate
evaluation points for multivariate power series. -/
theorem hasEval_of_mem [Finite σ] {z₀ : σ → O} (hz₀ : ∀ i, z₀ i ∈ maximalIdeal O) :
    MvPowerSeries.HasEval z₀ where
  hpow i := (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem (hz₀ i)
  tendsto_zero := by
    rw [Filter.cofinite_eq_bot]
    exact tendsto_bot

/-- A sufficient condition for the coefficients of a multivariate power series to decay
(hence for `evalT` to converge): each coefficient lies in a power of the maximal ideal
whose exponent tends to `∞` cofinitely. -/
theorem tendsto_coeff_zero_of_mem_pow {h : MvPowerSeries σ O} {e : (σ →₀ ℕ) → ℕ}
    (hmem : ∀ d, coeff d h ∈ maximalIdeal O ^ e d) (he : Tendsto e cofinite atTop) :
    Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0) :=
  (Fact.out : IsAdic (maximalIdeal O)).tendsto_zero_of_mem_pow hmem he

variable [IsUniformAddGroup O] [CompleteSpace O]

/-- The defining series of `evalT` is summable when the coefficients of `h` decay. -/
theorem summable_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Summable fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (PSeries.tendsto_mul_zero_of_tendsto_zero hh)

theorem hasSum_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e) (evalT z h) :=
  (summable_evalT z hh).hasSum

variable [T2Space O] [IsTopologicalRing O]

/-- `evalT` is additive on power series with decaying coefficients. -/
theorem evalT_add (z : σ → O) {h₁ h₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d h₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d h₂) cofinite (𝓝 0)) :
    evalT z (h₁ + h₂) = evalT z h₁ + evalT z h₂ := by
  have hsum := (hasSum_evalT z hh₁).add (hasSum_evalT z hh₂)
  simp only [← add_mul, ← map_add] at hsum
  exact hsum.tsum_eq

/-- The product of two coefficient-decaying power series again has decaying coefficients
(the coefficients are the Cauchy convolution of two null sequences). -/
theorem decay_mul {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    Tendsto (fun d ↦ coeff d (g₁ * g₂)) cofinite (𝓝 0) := by
  classical
  have s₁ : Summable fun d ↦ coeff d g₁ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₁
  have s₂ : Summable fun d ↦ coeff d g₂ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₂
  have hs : Summable fun n ↦ coeff n (g₁ * g₂) :=
    (summable_sum_mul_antidiagonal_of_summable_mul (s₁.mul_of_nonarchimedean s₂)).congr
      fun n ↦ (coeff_mul n g₁ g₂).symm
  exact hs.tendsto_cofinite_zero

/-- `evalT` is multiplicative on power series with decaying coefficients: the Cauchy product
of the two convergent value series. -/
theorem evalT_mul (z : σ → O) {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    evalT z (g₁ * g₂) = evalT z g₁ * evalT z g₂ := by
  classical
  have hprod := (hasSum_evalT z hh₁).mul_of_nonarchimedean (hasSum_evalT z hh₂)
  have hsig := (Equiv.hasSum_iff
    (Finset.sigmaAntidiagonalEquivProd (A := σ →₀ ℕ))).mpr hprod
  have hg : HasSum (fun n : σ →₀ ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e)) (evalT z g₁ * evalT z g₂) := by
    refine hsig.sigma fun n ↦ ?_
    rw [← Finset.sum_attach (Finset.antidiagonal n) fun kl ↦
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e)]
    exact hasSum_fintype _
  have hfun : (fun n : σ →₀ ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
      (coeff kl.1 g₁ * kl.1.prod fun s e ↦ z s ^ e)
        * (coeff kl.2 g₂ * kl.2.prod fun s e ↦ z s ^ e))
      = fun n ↦ coeff n (g₁ * g₂) * n.prod fun s e ↦ z s ^ e := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [← hkl, Finsupp.prod_add_index' (fun a ↦ pow_zero (z a)) (fun a b1 b2 ↦ pow_add (z a) b1 b2)]
    ring
  rw [hfun] at hg
  exact (hasSum_evalT z (decay_mul hh₁ hh₂)).unique hg

theorem decay_pow {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    Tendsto (fun d ↦ coeff d (g ^ n)) cofinite (𝓝 0) := by
  induction n with
  | zero => simpa using decay_one
  | succ n ih => rw [pow_succ]; exact decay_mul ih hh

/-- A product `∏ᵢ (b i)^{mᵢ}` of coefficient-decaying series has decaying coefficients. -/
theorem decay_prod {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    Tendsto (fun d ↦ coeff d (m.prod fun s e ↦ b s ^ e)) cofinite (𝓝 0) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using decay_one
  | single_add s n m' hs hn ih =>
    have hsplit : (Finsupp.single s n + m').prod (fun s' e ↦ b s' ^ e)
        = b s ^ n * m'.prod (fun s' e ↦ b s' ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (b a)) (fun a b1 b2 ↦ pow_add (b a) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (b s))
    rw [hsplit]
    exact decay_mul (decay_pow (hb s) n) ih

theorem evalT_pow (z : σ → O) {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    evalT z (g ^ n) = evalT z g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalT_one]
  | succ n ih => rw [pow_succ, pow_succ, evalT_mul z (decay_pow hh n) hh, ih]

/-- `evalT` is multiplicative on products of powers of decaying series: it evaluates
`∏ᵢ (b i)^{mᵢ}` at the family of values `evalT z (b i)`. -/
theorem evalT_prod (z : σ → O) {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    evalT z (m.prod fun s e ↦ b s ^ e) = m.prod fun s e ↦ evalT z (b s) ^ e := by
  classical
  induction m using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, Finsupp.prod_zero_index, evalT_one]
  | single_add s n m' hs hn ih =>
    have hsplitb : (Finsupp.single s n + m').prod (fun s' e ↦ b s' ^ e)
        = b s ^ n * m'.prod (fun s' e ↦ b s' ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (b a)) (fun a b1 b2 ↦ pow_add (b a) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (b s))
    have hsplite : (Finsupp.single s n + m').prod (fun s' e ↦ evalT z (b s') ^ e)
        = evalT z (b s) ^ n * m'.prod (fun s' e ↦ evalT z (b s') ^ e) := by
      rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (evalT z (b a)))
        (fun a b1 b2 ↦ pow_add (evalT z (b a)) b1 b2)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero (evalT z (b s)))
    rw [hsplitb, hsplite, evalT_mul z (decay_pow (hb s) n) (decay_prod hb m'),
      evalT_pow z (hb s) n, ih]

variable {τ : Type*}

/-- Joint summability of the substitution terms `coeff_m g · coeff_e(∏ aᵐ) · zᵉ` over
`(m, e)`, by a two-regime argument: for each `𝔪ᵏ`, the `m` with `coeff_m g ∉ 𝔪ᵏ` are finite
(`g` decays), and for each such `m` the `e` with the term `∉ 𝔪ᵏ` are finite (`∏ aᵐ` decays). -/
private theorem summable_subst_terms (z : τ → O) {a : σ → MvPowerSeries τ O}
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    Summable fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦
      coeff p.1 g * (coeff p.2 (p.1.prod fun s e ↦ a s ^ e) * p.2.prod fun s e ↦ z s ^ e) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [(Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  rw [eventually_cofinite]
  have hgk : {m : σ →₀ ℕ | coeff m g ∉ (maximalIdeal O ^ k : Ideal O)}.Finite := by
    have h := (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff.mp hg k
      trivial
    rwa [eventually_cofinite] at h
  have hEk : ∀ m : σ →₀ ℕ, {e : τ →₀ ℕ |
      coeff e (m.prod fun s e ↦ a s ^ e) * e.prod (fun s e ↦ z s ^ e)
        ∉ (maximalIdeal O ^ k : Ideal O)}.Finite := by
    intro m
    have hd : Tendsto (fun e ↦ coeff e (m.prod fun s e ↦ a s ^ e) * e.prod fun s e' ↦ z s ^ e')
        cofinite (𝓝 0) := PSeries.tendsto_mul_zero_of_tendsto_zero (decay_prod ha m)
    have h := (Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff.mp hd k
      trivial
    rwa [eventually_cofinite] at h
  refine Set.Finite.subset (hgk.biUnion fun m _ ↦ (hEk m).image (Prod.mk m)) ?_
  rintro ⟨m, e⟩ hp
  simp only [Set.mem_setOf_eq] at hp
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq]
  refine ⟨m, fun hmem ↦ hp (Ideal.mul_mem_right _ _ hmem), e,
    fun hmem ↦ hp (Ideal.mul_mem_left _ _ hmem), rfl, rfl⟩

/-- **`evalT` composes with substitution**: evaluating a formal substitution at `z` is
evaluating the outer series at the family of values of the inner series. Both `g` and each
`a s` must have decaying coefficients. -/
theorem evalT_subst (z : τ → O) {a : σ → MvPowerSeries τ O} (ha_subst : MvPowerSeries.HasSubst a)
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    evalT z (subst a g) = evalT (fun s ↦ evalT z (a s)) g := by
  classical
  have hsum := (summable_subst_terms z hg ha).hasSum
  have hbym := hsum.prod_fiberwise fun m ↦ (hasSum_evalT z (decay_prod ha m)).mul_left (coeff m g)
  have hw : HasSum (fun m ↦ coeff m g * evalT z (m.prod fun s e ↦ a s ^ e))
      (evalT (fun s ↦ evalT z (a s)) g) := by
    refine (hasSum_evalT (fun s ↦ evalT z (a s)) hg).congr_fun fun m ↦ ?_
    rw [evalT_prod z ha m]
  have hswap := (Equiv.prodComm (τ →₀ ℕ) (σ →₀ ℕ)).hasSum_iff.mpr hsum
  have hbye := hswap.prod_fiberwise fun e ↦ by
    have hFS := coeff_subst_finite ha_subst g e
    have hFin : (Function.support fun m ↦ coeff m g •
        coeff e (m.prod fun s e' ↦ a s ^ e')).Finite := by
      simpa only [Function.HasFiniteSupport] using hFS
    have hce : HasSum (fun m ↦ coeff m g * coeff e (m.prod fun s e' ↦ a s ^ e'))
        (coeff e (subst a g)) := by
      have hkey : HasSum (fun m ↦ coeff m g • coeff e (m.prod fun s e' ↦ a s ^ e'))
          (coeff e (subst a g)) := by
        rw [show coeff e (subst a g)
            = ∑' m, coeff m g • coeff e (m.prod fun s e' ↦ a s ^ e') by
          rw [tsum_eq_finsum hFin]; exact coeff_subst ha_subst g e]
        exact (summable_of_hasFiniteSupport hFS).hasSum
      simpa only [smul_eq_mul] using hkey
    exact (funext fun m ↦ mul_assoc (coeff m g) (coeff e (m.prod fun s e' ↦ a s ^ e'))
      (e.prod fun s e' ↦ z s ^ e')) ▸ hce.mul_right (e.prod fun s e' ↦ z s ^ e')
  exact hbye.tsum_eq.trans (hbym.unique hw)

variable {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀)

include hz₀ in
/-- The defining series of `MvPSeries.eval` converges. -/
theorem hasSum_eval (h : MvPowerSeries σ O) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) (eval z₀ h) :=
  hasSum_eval₂ continuous_id hz₀ h

include hz₀ in
theorem eval_eq_tsum (h : MvPowerSeries σ O) :
    eval z₀ h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z₀ s ^ e :=
  (hasSum_eval hz₀ h).tsum_eq.symm

include hz₀ in
/-- On a legitimate (point-nilpotent) evaluation point, `evalT` agrees with `eval`. -/
theorem evalT_eq_eval (h : MvPowerSeries σ O) : evalT z₀ h = eval z₀ h :=
  (hasSum_eval hz₀ h).tsum_eq

/-- Evaluation at a legitimate point, as a ring homomorphism. -/
noncomputable def evalRingHom (hz₀ : MvPowerSeries.HasEval z₀) : MvPowerSeries σ O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id hz₀

theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id hz₀

@[simp]
theorem evalRingHom_apply (h : MvPowerSeries σ O) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h

theorem continuous_evalRingHom : Continuous (evalRingHom hz₀) := by
  rw [coe_evalRingHom]
  exact continuous_eval₂ (φ := RingHom.id O) continuous_id hz₀

include hz₀

theorem eval_add (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ + h₂) = eval z₀ h₁ + eval z₀ h₂ := by
  simpa using map_add (evalRingHom hz₀) h₁ h₂

theorem eval_mul (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ * h₂) = eval z₀ h₁ * eval z₀ h₂ := by
  simpa using map_mul (evalRingHom hz₀) h₁ h₂

theorem eval_pow (h : MvPowerSeries σ O) (n : ℕ) : eval z₀ (h ^ n) = eval z₀ h ^ n := by
  simpa using map_pow (evalRingHom hz₀) h n

theorem eval_sub (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂

include hz₀ in
/-- The value of a multivariate power series at a point of the maximal ideal is
congruent to its constant coefficient modulo the maximal ideal. -/
theorem eval_sub_constantCoeff_mem (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  classical
  have htot := hasSum_eval hz₀ h
  have hupd := htot.update 0 0
  have hval : ∀ d : σ →₀ ℕ, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d
        ∈ maximalIdeal O := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Function.update_of_ne hd]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ _ ?_))
      · exact hmem i
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hmemsum : (∑' d, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d)
        ∈ maximalIdeal O :=
    tsum_mem PSeries.isClosed_maximalIdeal hval
  rw [hupd.tsum_eq] at hmemsum
  simpa [Finsupp.prod_zero_index, zero_sub, neg_add_eq_sub] using hmemsum

include hz₀ in
/-- Values of a power series with constant coefficient in the maximal ideal lie in the
maximal ideal. -/
theorem eval_mem_maximalIdeal (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) (hcc : constantCoeff h ∈ maximalIdeal O) :
    eval z₀ h ∈ maximalIdeal O := by
  have := Ideal.add_mem _ (eval_sub_constantCoeff_mem hz₀ hmem h) hcc
  simpa using this

section algHomCompat

variable {τ : Type*} {ψ : MvPowerSeries τ O →ₐ[O] MvPowerSeries σ O} (hψ : Continuous ψ)

include hψ

/-- The values of a continuous algebra homomorphism of power series rings at the
variables form a legitimate evaluation point. -/
theorem hasEval_eval_algHom :
    MvPowerSeries.HasEval fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  exact hXs ▸ MvPowerSeries.HasEval.X.map hcont

/-- Evaluation along a continuous algebra homomorphism of power series rings is
evaluation at the images of the variables (by uniqueness of continuous algebra
homomorphisms). -/
theorem eval_algHom (h : MvPowerSeries τ O) :
    eval z₀ (ψ h) = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have happ := congrFun (congrArg DFunLike.coe (MvPowerSeries.aeval_unique hcont)) h
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h1 : ((MvPowerSeries.aeval hz₀).comp ψ) h = eval z₀ (ψ h) := by
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h2 : (MvPowerSeries.aeval (MvPowerSeries.HasEval.X.map hcont)) h
      = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
    rw [← hXs]
    exact congrFun (MvPowerSeries.coe_aeval _) h
  rw [← h1, ← happ, h2]

end algHomCompat

section subst

variable {τ : Type*} {a : τ → MvPowerSeries σ O} (ha : MvPowerSeries.HasSubst a)

include ha

/-- The family of values of a substitutable family is a legitimate evaluation point. -/
theorem hasEval_eval : MvPowerSeries.HasEval fun s ↦ eval z₀ (a s) := by
  have := hasEval_eval_algHom hz₀ (continuous_substAlgHom ha)
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

/-- Evaluation of a (formal) substitution is evaluation at the evaluated family. -/
theorem eval_subst (h : MvPowerSeries τ O) :
    eval z₀ (MvPowerSeries.subst a h) = eval (fun s ↦ eval z₀ (a s)) h := by
  have := eval_algHom hz₀ (continuous_substAlgHom ha) h
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

end subst

end MvPSeries

end ChabautyColeman

-- Compatibility lemmas from mathlib4 commit 282fbb865d53622ef7f9ef29f6763a0327ee6b5
-- (Mathlib/RingTheory/MvPowerSeries/{Rename,Substitution}.lean, Apache-2.0).
namespace MvPowerSeries

open Finsupp Filter

variable {σ τ R S : Type*} [CommRing R] [CommRing S]

lemma HasSubst.X_comp (f : σ → τ) [TendstoCofinite f] :
    HasSubst (X ∘ f : σ → MvPowerSeries τ R) where
  const_coeff := by simp
  coeff_zero d := Set.Finite.subset (d.support.finite_toSet.biUnion'
    (fun i _ ↦ TendstoCofinite.finite_preimage_singleton f i)) (fun x => by
      contrapose; intro _ _; classical simp_all [coeff_X])

theorem rename_eq_subst (f : σ → τ) [TendstoCofinite f] (p : MvPowerSeries σ R) :
    rename f p = p.subst (X ∘ f) := by
  classical
  have hmonomial (d : σ →₀ ℕ) :
      monomial (mapDomain f d) (1 : R) = d.prod fun s e ↦ X (f s) ^ e := by
    rw [← rename_monomial, monomial_one_eq]
    simp only [map_finsuppProd, map_pow, rename_X]
  ext n
  rw [coeff_rename, coeff_subst (HasSubst.X_comp _) p n, finsum_eq_sum _
    (coeff_subst_finite (HasSubst.X_comp _) p n)]
  have (d : σ →₀ ℕ) (hd : (coeff d) p * (coeff n) (d.prod fun s e ↦ X (f s) ^ e) ≠ 0) :
      mapDomain f d = n := by
    simp_rw [← hmonomial] at hd
    exact (eq_of_coeff_monomial_ne_zero (right_ne_zero_of_mul hd)).symm
  refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun x hx => ?_)).symm
  · exact Set.Finite.toFinset_mono this
  · simp +contextual [← hmonomial]
  · simp only [Set.Finite.mem_toFinset] at hx
    simp [← this _ hx, ← hmonomial, coeff_monomial_same]

variable [Algebra R S]

lemma subst_zero_eq_C_constantCoeff {f : MvPowerSeries σ R} :
    f.subst (0 : σ → MvPowerSeries τ S) = (C f.constantCoeff).map (algebraMap R S) := by
  classical
  ext n
  rw [coeff_subst (by simp [hasSubst_def]), coeff_map, finsum_eq_single _ 0]
  · by_cases hn : n = 0
    · simp [hn, Algebra.algebraMap_eq_smul_one]
    simp [coeff_C, hn, coeff_one]
  intro d hd
  obtain ⟨i, hi⟩ : d.support.Nonempty := d.support_nonempty_iff.mpr hd
  simp [Finsupp.prod, Finset.prod_eq_zero hi, coeff_zero, zero_pow <| d.mem_support_iff.mp hi]

end MvPowerSeries

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Basic.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Basic.lean`).



section


/-!
# Formal group laws: structure, differential matrix, base change

`ChabautyColeman.FormalGroupLaw O ι` is an `ι`-dimensional commutative formal group law over
`O`: a family of power series `F i` in two blocks of `ι` variables with `F(X,0) = X`,
`F(0,Y) = Y`, `F(X,Y) = F(Y,X)` and `F(F(X,Y),Z) = F(X,F(Y,Z))`, the substitutions being
Mathlib's formal `MvPowerSeries.subst`. This file sets up the structure and its foundational
API: the `HasSubst` witnesses for the axiom families, the differential (Jacobian) matrix at the
origin, and base change along a ring homomorphism.

## Main definitions
* `ChabautyColeman.FormalGroupLaw`: the structure of a formal group law.
* `ChabautyColeman.FormalGroupLaw.diffMatrix`: the Jacobian matrix `(∂ⱼ Fᵢ)(X, 0)`.
* `ChabautyColeman.FormalGroupLaw.map`: base change of a formal group law along `f : O →+* O'`.

## Main statements
* `ChabautyColeman.FormalGroupLaw.isUnit_diffMatrix`: the differential matrix is invertible.
* `ChabautyColeman.FormalGroupLaw.diffMatrix_map`: base change commutes with `diffMatrix`.

Blueprint nodes: `def:fgl`, `def:fgl-diff`.
-/


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman
/-! ### The associativity substitution families -/

section families

variable {O : Type*} [CommRing O] {ι : Type*}

/-- The substitution family embedding `F(X,Y)` into the first two of three blocks of
variables (for the left side of associativity). -/
noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inl a)) fun b ↦ X (Sum.inr (Sum.inl b))) (F j))
    fun j ↦ X (Sum.inr (Sum.inr j))

/-- The substitution family embedding `F(Y,Z)` into the last two of three blocks of
variables (for the right side of associativity). -/
noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ X (Sum.inl j))
    fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inr (Sum.inl a))) fun b ↦ X (Sum.inr (Sum.inr b))) (F j)

end families

variable (O : Type*) [CommRing O] (ι : Type*)

/-- An `ι`-dimensional commutative formal group law over `O`: a family of power series
`F i` in two blocks of `ι` variables (the blocks being the two summands of `ι ⊕ ι`),
with `F(X,0) = X`, `F(0,Y) = Y`, `F(X,Y) = F(Y,X)` and `F(F(X,Y),Z) = F(X,F(Y,Z))`. -/
structure FormalGroupLaw where
  /-- The underlying family of power series in the variables `X = inl`, `Y = inr`. -/
  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, constantCoeff (F i) = 0
  add_zero' : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i)
    = MvPowerSeries.subst (assocRightFam F) (F i)

namespace FormalGroupLaw

variable {O ι} (Φ : FormalGroupLaw O ι)

/-! ### `HasSubst` witnesses for the axiom substitutions -/

section hasSubst

variable [Finite ι]

-- `HasSubst` for the axiom families
lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι ↦ (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a)) (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
        (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_assocLeft :
    MvPowerSeries.HasSubst (assocLeftFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero (hasSubst_emb12 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
  · simp [assocLeftFam]

lemma hasSubst_assocRight :
    MvPowerSeries.HasSubst (assocRightFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp [assocRightFam]
  · exact constantCoeff_subst_eq_zero (hasSubst_emb23 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)

end hasSubst

/-! ### The differential (Jacobian) matrix at the origin -/

section diffMatrix

/-- The Jacobian matrix `M(X) = (∂F/∂Y)(X, 0)` of a formal group law, with entries in
the power series ring in the `X`-block of variables. -/
noncomputable def diffMatrix : Matrix ι ι (MvPowerSeries ι O) :=
  Matrix.of fun i j ↦ MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O)
    (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i))

variable [DecidableEq ι]

/-- `M(0)` is the identity matrix. -/
theorem diffMatrix_map_constantCoeff [Finite ι] :
    Φ.diffMatrix.map (constantCoeff (R := O)) = 1 := by
  cases nonempty_fintype ι
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  have hch := MvPowerSeries.pderiv_subst (hasSubst_unitL (O := O) (ι := ι)) j (Φ.F i)
  rw [Φ.zero_add' i, MvPowerSeries.pderiv_X] at hch
  have hsum : ∑ t : ι ⊕ ι,
      MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv t (Φ.F i))
      * MvPowerSeries.pderiv j
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) t)
      = MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) := by
    rw [Fintype.sum_sum_type]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  rw [hsum] at hch
  have h1 : constantCoeff (Φ.diffMatrix i j)
      = constantCoeff (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitR
      (by rintro (a | a) <;> simp) _
  have h2 : constantCoeff (MvPowerSeries.subst
        (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)))
      = constantCoeff (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitL
      (by rintro (a | a) <;> simp) _
  rw [h1, ← h2, ← hch]
  simp [Pi.single_apply]

/-- The Jacobian matrix of a formal group law is invertible. -/
theorem isUnit_diffMatrix [Fintype ι] : IsUnit Φ.diffMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : constantCoeff Φ.diffMatrix.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Φ.diffMatrix_map_constantCoeff,
      Matrix.det_one]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hdet]
  exact isUnit_one

/-- The constant term of the inverse Jacobian matrix is the identity. -/
theorem diffMatrixInv_map_constantCoeff [Fintype ι] :
    Φ.diffMatrix⁻¹.map (constantCoeff (R := O)) = 1 := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hmap := congrArg
    (fun A : Matrix ι ι (MvPowerSeries ι O) ↦ A.map (constantCoeff (R := O))) hNM
  simp only [Matrix.map_mul, Matrix.map_one (constantCoeff (R := O)) (map_zero _)
    (map_one _)] at hmap
  rw [Φ.diffMatrix_map_constantCoeff, mul_one] at hmap
  exact hmap

end diffMatrix

/-! ### Base change along a ring homomorphism -/

section baseChange

variable {O' : Type*} [CommRing O'] [Finite ι]

/-- Base change of a formal group law along a ring homomorphism `f : O →+* O'`: apply
`MvPowerSeries.map f` to each defining power series. -/
noncomputable def map (f : O →+* O') (Φ : FormalGroupLaw O ι) : FormalGroupLaw O' ι where
  F i := MvPowerSeries.map f (Φ.F i)
  zero_constantCoeff i := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Φ.zero_constantCoeff i, map_zero]
  add_zero' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.add_zero' i)
    rw [MvPowerSeries.map_subst (hasSubst_unitR), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  zero_add' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.zero_add' i)
    rw [MvPowerSeries.map_subst (hasSubst_unitL), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  comm' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.comm' i)
    rw [MvPowerSeries.map_subst (hasSubst_swap)] at h
    rw [← h]
    congr 1
    funext s
    simp
  assoc' i := by
    have hL : (fun s ↦ MvPowerSeries.map f (assocLeftFam Φ.F s))
        = assocLeftFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb12 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
      · simp [assocLeftFam]
    have hR : (fun s ↦ MvPowerSeries.map f (assocRightFam Φ.F s))
        = assocRightFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam]
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb23 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
    have h := congrArg (MvPowerSeries.map f) (Φ.assoc' i)
    rw [MvPowerSeries.map_subst (hasSubst_assocLeft Φ),
      MvPowerSeries.map_subst (hasSubst_assocRight Φ), hL, hR] at h
    exact h

@[simp]
theorem F_map (f : O →+* O') (i : ι) :
    (Φ.map f).F i = MvPowerSeries.map f (Φ.F i) := rfl

/-- The differential matrix commutes with base change. -/
theorem diffMatrix_map (f : O →+* O') :
    (Φ.map f).diffMatrix = Φ.diffMatrix.map (MvPowerSeries.map f) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  have hfam : (fun s ↦ MvPowerSeries.map f ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
        : ι ⊕ ι → MvPowerSeries ι O) s))
      = (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O') := by
    funext s; rcases s with a | a <;> simp
  calc (Φ.map f).diffMatrix i j
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0)
            : ι ⊕ ι → MvPowerSeries ι O')
          (MvPowerSeries.map f (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_pderiv]; rfl
    _ = MvPowerSeries.map f (MvPowerSeries.subst
          (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_subst hasSubst_unitR, hfam]
    _ = MvPowerSeries.map f (Φ.diffMatrix i j) := rfl

variable [Fintype ι] [DecidableEq ι]

/-- The inverse differential matrix commutes with base change: in particular, base change
of an invertible differential matrix stays invertible. This is the integrality statement
for the invariant differential — the entries of `M⁻¹` are already defined over `O`. -/
theorem diffMatrixInv_map (f : O →+* O') :
    (Φ.map f).diffMatrix⁻¹ = Φ.diffMatrix⁻¹.map (MvPowerSeries.map f) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  refine Matrix.inv_eq_left_inv ?_
  rw [diffMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ hunit, map_one]

end baseChange

end FormalGroupLaw

end ChabautyColeman

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Invariance.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Invariance.lean`).




section

/-!
# Invariance: closedness of the invariant differential

The differential form `ω_i = ∑_k (M⁻¹)_{ik} dX_k` attached to a formal group law is invariant,
and — the content of this file — *closed*: `∂_l (M⁻¹)_{ik} = ∂_k (M⁻¹)_{il}`
(`ChabautyColeman.FormalGroupLaw.pderiv_diffMatrixInv_symm`). This is the technical heart of
the formal-logarithm construction: it is what lets the radial antiderivative recover the
invariant differential. The proof runs through the substitution identities
`ChabautyColeman.FormalGroupLaw.diffMatrix_subst_F` and
`ChabautyColeman.FormalGroupLaw.diffMatrixInv_subst_F` and an antisymmetrization argument.

## Main statements
* `ChabautyColeman.FormalGroupLaw.diffMatrixInv_subst_F`: the invariant differential is invariant.
* `ChabautyColeman.FormalGroupLaw.pderiv_diffMatrixInv_symm`: the invariant differential is closed.

Blueprint node: `lem:fgl-invariance`.
-/


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
private lemma eq_zero_of_transpose_mul_mul {R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M B : Matrix ι ι R} (hM : IsUnit M.det) (h : M.transpose * B * M = 0) :
    B = 0 := by
  calc B = M.transpose⁻¹ * M.transpose * B * (M * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hM),
          Matrix.mul_nonsing_inv _ hM, one_mul, mul_one]
    _ = M.transpose⁻¹ * (M.transpose * B * M) * M⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

section invariance

open MvPowerSeries

private lemma subst_zero' {τ : Type*} {a : τ → MvPowerSeries (ι ⊕ ι) O}
    (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (0 : MvPowerSeries τ O) = 0 := by
  rw [← coe_substAlgHom ha]
  exact map_zero _

-- `Y := 0` sends `∂_{Y_k} F a` to the corresponding entry of the Jacobian matrix
private lemma subst_unitR_pderiv_F (a k : ι) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (pderiv (Sum.inr k) (Φ.F a))
      = Φ.diffMatrix a k := rfl

-- renaming by the block swap fixes `F` (commutativity)
private lemma rename_sumComm_F (j : ι) :
    rename (⇑(Equiv.sumComm ι ι)) (Φ.F j) = Φ.F j := by
  rw [rename_eq_subst]
  exact Φ.comm' j

variable [Finite ι]

-- the substitution family `F` itself, the `Y`-block embedding, `F` in the first slot
-- with `0` in the second, and the three-block specialization `(X, Y, 0) ← (A, B, C)`
lemma hasSubst_F : MvPowerSeries.HasSubst fun j : ι ↦ Φ.F j :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.zero_constantCoeff j

lemma hasSubst_Yemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

private lemma hasSubst_F0 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact Φ.zero_constantCoeff j
  · simp

private lemma hasSubst_C0 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (a | b | c) <;> simp

-- specializing the left association at `C = 0` gives `F(X, Y)` in the first slot
private lemma subst_C0_assocLeft (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocLeftFam Φ.F) h)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0) h := by
  rw [subst_comp_subst_apply (hasSubst_assocLeft Φ) hasSubst_C0]
  congr 1
  funext t
  rcases t with j | j
  · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
    rw [subst_comp_subst_apply hasSubst_emb12 hasSubst_C0]
    have hfam : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inl a))
            (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
          ((Sum.elim (fun a : ι ↦ X (Sum.inl a)) fun b : ι ↦ X (Sum.inr (Sum.inl b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
        = fun s : ι ⊕ ι ↦ (X s : MvPowerSeries (ι ⊕ ι) O) := by
      funext s
      rcases s with a | b <;>
        simp [MvPowerSeries.subst_X hasSubst_C0]
    rw [hfam, subst_self]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr j)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    rw [MvPowerSeries.subst_X hasSubst_C0]
    rfl

-- the substituted differential matrix, in terms of the `(F, 0)` specialization
private lemma subst_F_diffMatrix (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0)
          (pderiv (Sum.inr k) (Φ.F i)) := by
  change MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv (Sum.inr k) (Φ.F i))) = _
  rw [subst_comp_subst_apply hasSubst_unitR (hasSubst_F Φ)]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X a : MvPowerSeries ι O) = _
    rw [MvPowerSeries.subst_X (hasSubst_F Φ)]
    rfl
  · change MvPowerSeries.subst _ (0 : MvPowerSeries ι O) = _
    rw [subst_zero' (hasSubst_F Φ)]
    rfl

-- the axiom `F(Y, 0) = Y`, transported to the `Y`-block of a two-block ring
private lemma subst_F_Yzero (j : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0)
        (Φ.F j)
      = X (Sum.inr j) := by
  have hax := congrArg
    (MvPowerSeries.subst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
    (Φ.add_zero' j)
  rw [MvPowerSeries.subst_X hasSubst_Yemb, subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
    at hax
  rw [← hax]
  congr 1
  funext t
  rcases t with a | a <;>
    simp [MvPowerSeries.subst_X hasSubst_Yemb, subst_zero' hasSubst_Yemb]

-- specializing the right association at `C = 0` is the identity
private lemma subst_C0_assocRight (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocRightFam Φ.F) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_assocRight Φ) hasSubst_C0]
  have hfam : (fun t : ι ⊕ ι ↦ MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (assocRightFam Φ.F t))
      = fun t : ι ⊕ ι ↦ (X t : MvPowerSeries (ι ⊕ ι) O) := by
    funext t
    rcases t with j | j
    · change MvPowerSeries.subst _ (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
      rw [MvPowerSeries.subst_X hasSubst_C0]
      rfl
    · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
      rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
      have hfam2 : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
            (Sum.elim (fun a : ι ↦ X (Sum.inl a))
              (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
            ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
              fun b : ι ↦ X (Sum.inr (Sum.inr b))
              : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
          = (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0) := by
        funext s
        rcases s with a | b <;> simp [MvPowerSeries.subst_X hasSubst_C0]
      rw [hfam2, subst_F_Yzero]
  rw [hfam, subst_self]
  rfl

-- the differential matrix in the `Y`-block, via the `C = 0` specialization
private lemma subst_C0_emb23_pderiv (j k : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv (Sum.inr k) (Φ.F j)))
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix j k) := by
  rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
  change _ = MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv (Sum.inr k) (Φ.F j)))
  rw [subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (X a : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, MvPowerSeries.subst_X hasSubst_Yemb]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (0 : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, subst_zero' hasSubst_Yemb]
    rfl

-- `Y := 0` composed with the `Y`-block embedding extracts the constant coefficient
private lemma subst_unitR_Yemb (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = C (constantCoeff h) := by
  rw [subst_comp_subst_apply (hasSubst_Yemb) (hasSubst_unitR)]
  have hfam : (fun s : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      = (0 : ι → MvPowerSeries ι O) := by
    funext s
    rw [MvPowerSeries.subst_X (hasSubst_unitR)]
    rfl
  rw [hfam, subst_zero_eq_C_constantCoeff]
  rw [Algebra.algebraMap_self, MvPowerSeries.map_id]
  rfl

-- `Y := 0` composed with `F` is the identity, by the unit axiom
private lemma subst_unitR_F (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_F Φ) (hasSubst_unitR)]
  have hfam : (fun j : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) (Φ.F j))
      = MvPowerSeries.X :=
    funext fun j ↦ Φ.add_zero' j
  rw [hfam, subst_self]
  rfl

-- commutativity makes the mixed second derivatives symmetric
private lemma coeff_F_symm (i k l : ι) :
    coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i)
      = coeff (Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr l) 1) (Φ.F i) := by
  have hren : rename (Sum.swap : ι ⊕ ι → ι ⊕ ι) (Φ.F i) = Φ.F i := by
    rw [rename_eq_subst]
    exact Φ.comm' i
  have hemb := coeff_embDomain_rename (⟨Sum.swap, Sum.swap_leftInverse.injective⟩ : ι ⊕ ι ↪ ι ⊕ ι)
    (Φ.F i) (Finsupp.single (Sum.inr l) 1 + Finsupp.single (Sum.inl k) 1)
  rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single] at hemb
  change coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1)
    (rename Sum.swap (Φ.F i)) = _ at hemb
  rw [hren] at hemb
  rw [hemb, add_comm]

-- `∂_{C_k}` of the left associated substitution
private lemma pderiv_substLeft (i : ι) (k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocLeftFam Φ.F) (Φ.F i))
      = MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv (Sum.inr k) (Φ.F i)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_assocLeft Φ)]
  rw [Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inl j)) = 0 := by
    refine pderiv_subst_eq_zero hasSubst_emb12 _ ?_ _
    rintro (a | b) <;> simp
  have hinr (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inr j))
      = if j = k then 1 else 0 := by
    change pderiv (Sum.inr (Sum.inr k)) (X (Sum.inr (Sum.inr j)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    simp [pderiv_X, Pi.single_apply]
  simp only [hinl, hinr, mul_zero, mul_ite, mul_one, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun j ↦ MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv (Sum.inr j) (Φ.F i)),
    if_pos (Finset.mem_univ k)]

-- `∂_{C_k}` of the embedded second factor
private lemma pderiv_emb23 (j k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
          : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
        (Φ.F j))
      = MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv (Sum.inr k) (Φ.F j)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst hasSubst_emb23, Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0 := by
    simp
  have hinr (b : ι) : pderiv (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inr b)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = if b = k then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, hinl, hinr, mul_zero, mul_ite, mul_one,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun b ↦ MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      (pderiv (Sum.inr b) (Φ.F j)),
    if_pos (Finset.mem_univ k)]

-- the `Y`-block embedding commutes with `∂/∂Y`
lemma pderiv_Yemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv (Sum.inr l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Yemb)]
  have hx (t : ι) : pderiv (Sum.inr l) (X (Sum.inr t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv t h),
    if_pos (Finset.mem_univ l)]

-- `Y := 0` intertwines `∂/∂X_l` on both sides
private lemma pderiv_unitR (l : ι) (h : MvPowerSeries (ι ⊕ ι) O) :
    pderiv l (MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) h)
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv (Sum.inl l) h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_unitR), Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inl a)) = if a = l then 1 else 0 := by
    change pderiv l (MvPowerSeries.X a : MvPowerSeries ι O) = _
    simp [pderiv_X, Pi.single_apply]
  have hinr (b : ι) : pderiv l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inr b)) = 0 := by
    change pderiv l (0 : MvPowerSeries ι O) = 0
    exact map_zero _
  simp only [hinl, hinr, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun a ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv (Sum.inl a) h),
    if_pos (Finset.mem_univ l)]

-- the linear part of `M` is a mixed second derivative of `F`
private lemma constantCoeff_pderiv_diffMatrix (i k l : ι) :
    constantCoeff (pderiv l (Φ.diffMatrix i k))
      = coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i) := by
  classical
  rw [show Φ.diffMatrix i k = MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv (Sum.inr k) (Φ.F i)) from rfl,
    pderiv_unitR,
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_unitR)
      (by rintro (a | a) <;> simp),
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv]
  simp

lemma hasSubst_Xemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

-- renaming by the block swap fixes substitution of `F`
private lemma rename_sumComm_subst_F (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h := by
  rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_F Φ) (HasSubst.X_comp _)]
  congr 1
  funext j
  exact (rename_eq_subst _ _).symm.trans (rename_sumComm_F Φ j)

-- renaming by the block swap turns the `Y`-embedding into the `X`-embedding
private lemma rename_sumComm_Yemb (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h := by
  rw [rename_eq_subst, subst_comp_subst_apply hasSubst_Yemb (HasSubst.X_comp _)]
  congr 1
  funext s
  rw [MvPowerSeries.subst_X (HasSubst.X_comp _)]
  rfl

-- the `X`-block embedding commutes with `∂/∂X`
lemma pderiv_Xemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv (Sum.inl l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Xemb)]
  have hx (t : ι) : pderiv (Sum.inl l) (X (Sum.inl t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv t h),
    if_pos (Finset.mem_univ l)]

variable [Fintype ι]

-- `∂_{C_k}` of the right associated substitution
private lemma pderiv_substRight (i k : ι) :
    pderiv (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocRightFam Φ.F) (Φ.F i))
      = ∑ j, MvPowerSeries.subst (assocRightFam Φ.F) (pderiv (Sum.inr j) (Φ.F i))
          * MvPowerSeries.subst
              (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                fun b : ι ↦ X (Sum.inr (Sum.inr b))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
              (pderiv (Sum.inr k) (Φ.F j)) := by
  classical
  rw [pderiv_subst (hasSubst_assocRight Φ), Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv (Sum.inr (Sum.inr k)) (assocRightFam Φ.F (Sum.inl j)) = 0 := by
    change pderiv (Sum.inr (Sum.inr k)) (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0
    simp
  simp only [hinl, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact pderiv_emb23 Φ j k

/-- The matrix invariance identity of the invariant differential:
`M(F(X,Y)) = (D_Y F)(X,Y) · M(Y)`, obtained by differentiating associativity in the
third block of variables at `0`. -/
theorem diffMatrix_subst_F (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = ∑ j, pderiv (Sum.inr j) (Φ.F i)
          * MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
              (Φ.diffMatrix j k) := by
  have hax := congrArg
    (MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O))
    (congrArg (pderiv (Sum.inr (Sum.inr k))) (Φ.assoc' i))
  rw [pderiv_substLeft, pderiv_substRight, subst_C0_assocLeft] at hax
  rw [← coe_substAlgHom hasSubst_C0, map_sum] at hax
  rw [subst_F_diffMatrix, hax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, coe_substAlgHom hasSubst_C0, subst_C0_assocRight, subst_C0_emb23_pderiv]



variable [DecidableEq ι]

/-- The invariance identity for the inverse Jacobian matrix `N = M⁻¹` of a formal group
law: `N(F(X,Y)) · D_Y F(X,Y) = N(Y)`, entrywise. Equivalently, the invariant differential
`δ = N(X) dX` satisfies `δ(F(X,Y)) · D_Y F(X,Y) = δ(Y)`. -/
theorem diffMatrixInv_subst_F (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  set SF := (substAlgHom (R := O) (hasSubst_F Φ)).mapMatrix (m := ι) with hSF
  set SY := (substAlgHom (R := O) (hasSubst_Yemb (O := O) (ι := ι))).mapMatrix (m := ι)
    with hSY
  set D : Matrix ι ι (MvPowerSeries (ι ⊕ ι) O) :=
    Matrix.of fun i j ↦ pderiv (Sum.inr j) (Φ.F i) with hD
  have h1 : SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  have h2 : SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have hMF : SF Φ.diffMatrix = D * SY Φ.diffMatrix := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.of_apply, coe_substAlgHom]
    exact Φ.diffMatrix_subst_F i k
  have key : SF Φ.diffMatrix⁻¹ * D = SY Φ.diffMatrix⁻¹ := by
    calc SF Φ.diffMatrix⁻¹ * D
        = SF Φ.diffMatrix⁻¹ * D * (SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹) := by
          rw [h2, mul_one]
      _ = SF Φ.diffMatrix⁻¹ * (D * SY Φ.diffMatrix) * SY Φ.diffMatrix⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix * SY Φ.diffMatrix⁻¹ := by rw [← hMF]
      _ = SY Φ.diffMatrix⁻¹ := by rw [h1, one_mul]
  have hik := congrFun (congrFun key i) k
  simpa only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.of_apply, coe_substAlgHom] using hik

-- expansion of `∂_{Y_l}` of the left side of the inverse-matrix invariance identity
private lemma pderiv_inr_expand (i k l : ι) :
    pderiv (Sum.inr l) (∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a))
      = (∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
            * pderiv (Sum.inr l) (Φ.F b) * pderiv (Sum.inr k) (Φ.F a))
        + ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a)) := by
  rw [map_sum]
  have hterm (a : ι) : pderiv (Sum.inr l)
      (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (Φ.F a))
      = (∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
            * pderiv (Sum.inr l) (Φ.F b) * pderiv (Sum.inr k) (Φ.F a))
        + MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (pderiv (Sum.inr k) (Φ.F a)), pderiv_subst (hasSubst_F Φ),
      Finset.sum_mul, add_comm]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib]

-- the antisymmetrized (in `(k,l)`) differentiated invariance identity
private lemma subst_Yemb_pderiv_sub (i k l : ι) :
    MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
        (pderiv l (Φ.diffMatrix⁻¹ i k) - pderiv k (Φ.diffMatrix⁻¹ i l))
      = ∑ a, ∑ b,
          MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
              (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
            * pderiv (Sum.inr k) (Φ.F a) * pderiv (Sum.inr l) (Φ.F b) := by
  have hkl := congrArg (pderiv (Sum.inr l)) (diffMatrixInv_subst_F Φ i k)
  have hlk := congrArg (pderiv (Sum.inr k)) (diffMatrixInv_subst_F Φ i l)
  rw [pderiv_inr_expand, pderiv_Yemb] at hkl hlk
  rw [← coe_substAlgHom (hasSubst_Yemb), map_sub,
    coe_substAlgHom (hasSubst_Yemb), ← hkl, ← hlk]
  have hsecond : ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr l) (pderiv (Sum.inr k) (Φ.F a))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inr k) (pderiv (Sum.inr l) (Φ.F a)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [pderiv_comm]
  rw [hsecond, add_sub_add_right_eq_sub]
  have hT2 : ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv b (Φ.diffMatrix⁻¹ i a))
        * pderiv (Sum.inr k) (Φ.F b) * pderiv (Sum.inr l) (Φ.F a)
      = ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv a (Φ.diffMatrix⁻¹ i b))
        * pderiv (Sum.inr k) (Φ.F a) * pderiv (Sum.inr l) (Φ.F b) :=
    Finset.sum_comm
  rw [hT2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hS : MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
      (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv b (Φ.diffMatrix⁻¹ i a))
        - MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv a (Φ.diffMatrix⁻¹ i b)) := by
    rw [← coe_substAlgHom (hasSubst_F Φ), map_sub]
  rw [hS]
  ring

-- the specialization of the antisymmetrized identity at `Y = 0`
private lemma closedness_C_eq (i k l : ι) :
    C (constantCoeff (pderiv l (Φ.diffMatrix⁻¹ i k) - pderiv k (Φ.diffMatrix⁻¹ i l)))
      = ∑ a, ∑ b, (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
          * Φ.diffMatrix a k * Φ.diffMatrix b l := by
  have h := congrArg (MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O))
    (subst_Yemb_pderiv_sub Φ i k l)
  rw [subst_unitR_Yemb] at h
  rw [h, ← coe_substAlgHom (hasSubst_unitR), map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, map_mul, coe_substAlgHom (hasSubst_unitR), subst_unitR_F Φ,
    subst_unitR_pderiv_F Φ, subst_unitR_pderiv_F Φ]

-- the linear parts of `M⁻¹` and `M` are opposite
private lemma constantCoeff_pderiv_diffMatrixInv (i k l : ι) :
    constantCoeff (pderiv l (Φ.diffMatrix⁻¹ i k))
      = - constantCoeff (pderiv l (Φ.diffMatrix i k)) := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hik := congrFun (congrFun hNM i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hik
  have h := congrArg (fun g ↦ constantCoeff (pderiv l g)) hik
  have hN (j : ι) : constantCoeff (Φ.diffMatrix⁻¹ i j) = if i = j then 1 else 0 := by
    have hc := congrFun (congrFun (diffMatrixInv_map_constantCoeff Φ) i) j
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hM (j : ι) : constantCoeff (Φ.diffMatrix j k) = if j = k then 1 else 0 := by
    have hc := congrFun (congrFun Φ.diffMatrix_map_constantCoeff j) k
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hrhs : constantCoeff (pderiv l (if i = k then (1 : MvPowerSeries ι O) else 0)) = 0 := by
    split <;> simp
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hN, hM, hrhs, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  linear_combination h



-- the double sum in the specialized identity vanishes
private lemma closedness_sum_eq_zero (i k l : ι) :
    ∑ a, ∑ b, (pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b))
        * Φ.diffMatrix a k * Φ.diffMatrix b l
      = 0 := by
  rw [← closedness_C_eq Φ i k l, map_sub, constantCoeff_pderiv_diffMatrixInv Φ,
    constantCoeff_pderiv_diffMatrixInv Φ, constantCoeff_pderiv_diffMatrix Φ,
    constantCoeff_pderiv_diffMatrix Φ, coeff_F_symm Φ, neg_sub_neg, sub_self, map_zero]

/-- The invariant differential of a commutative formal group law is closed: the partial
derivatives of the entries of any row of the inverse Jacobian matrix `M⁻¹` satisfy the
symmetry `∂_l (M⁻¹)_{ik} = ∂_k (M⁻¹)_{il}`. Commutativity of the formal group law is
essential here. -/
theorem pderiv_diffMatrixInv_symm (i k l : ι) :
    pderiv l (Φ.diffMatrix⁻¹ i k) = pderiv k (Φ.diffMatrix⁻¹ i l) := by
  set A : Matrix ι ι (MvPowerSeries ι O) :=
    Matrix.of fun a b ↦ pderiv b (Φ.diffMatrix⁻¹ i a) - pderiv a (Φ.diffMatrix⁻¹ i b)
    with hA
  have hMAM : Φ.diffMatrix.transpose * A * Φ.diffMatrix = 0 := by
    refine Matrix.ext fun k l ↦ ?_
    calc (Φ.diffMatrix.transpose * A * Φ.diffMatrix) k l
        = ∑ a, ∑ b, A a b * Φ.diffMatrix a k * Φ.diffMatrix b l := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by
          simp only [hA, Matrix.of_apply]
          exact closedness_sum_eq_zero Φ i k l
  have h := congrFun (congrFun (eq_zero_of_transpose_mul_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix) hMAM) k) l
  simp only [hA, Matrix.of_apply, Matrix.zero_apply] at h
  exact sub_eq_zero.mp (by simpa using h)

-- the `X`-block version of the inverse-matrix invariance identity, by commutativity
lemma diffMatrixInv_subst_F_inl (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv (Sum.inl k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have h := congrArg (rename (⇑(Equiv.sumComm ι ι))) (diffMatrixInv_subst_F Φ i k)
  rw [map_sum, rename_sumComm_Yemb] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, rename_sumComm_subst_F, rename_pderiv, rename_sumComm_F]
  rfl

end invariance

end FormalGroupLaw

end ChabautyColeman

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Points.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Points.lean`).



section


/-!
# Points of a formal group law in the maximal ideal

In the standing setting of the `p`-adic kit and for finite `ι`, the tuples
`ChabautyColeman.FormalGroupLaw.Points` with entries in the maximal ideal form a commutative
monoid under evaluation of `F` (addition is total on `𝔪`-tuples since the values of series with
vanishing constant term stay in `𝔪`); each monoid axiom is the corresponding formal axiom of
`F`, evaluated via `ChabautyColeman.MvPSeries.eval_subst`. Inverses are not constructed here.

## Main definitions
* `ChabautyColeman.FormalGroupLaw.Points`: the `𝔪`-tuples, with their `AddCommMonoid` structure.

Blueprint node: `def:fgl`.
-/


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
variable [IsLocalRing O]

/-- The `𝔪`-points of a formal group law: tuples with entries in the maximal ideal.
The group law is evaluation of `F`. -/
def Points (_Φ : FormalGroupLaw O ι) := ι → maximalIdeal O

instance : Zero Φ.Points := ⟨fun _ ↦ 0⟩

@[simp]
lemma zero_apply_coe (i : ι) : ((0 : Φ.Points) i : O) = 0 := rfl

/-- The evaluation-point family attached to a pair of points: the first block of
variables gets `z`, the second `w`. -/
def pairFam (z w : Φ.Points) : ι ⊕ ι → O :=
  Sum.elim (fun j ↦ (z j : O)) fun j ↦ (w j : O)

lemma pairFam_mem (z w : Φ.Points) (s : ι ⊕ ι) :
    pairFam Φ z w s ∈ maximalIdeal O := by
  rcases s with j | j
  · exact (z j).2
  · exact (w j).2

section points

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))] [Finite ι]

lemma hasEval_coe (z : Φ.Points) :
    MvPowerSeries.HasEval fun j : ι ↦ (z j : O) :=
  MvPSeries.hasEval_of_mem fun j ↦ (z j).2

lemma hasEval_pairFam (z w : Φ.Points) :
    MvPowerSeries.HasEval (pairFam Φ z w) :=
  MvPSeries.hasEval_of_mem (pairFam_mem Φ z w)

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

noncomputable instance : Add Φ.Points :=
  ⟨fun z w i ↦ ⟨MvPSeries.eval (pairFam Φ z w) (Φ.F i),
    MvPSeries.eval_mem_maximalIdeal (hasEval_pairFam Φ z w) (pairFam_mem Φ z w) (Φ.F i)
      (by rw [Φ.zero_constantCoeff i]; exact zero_mem _)⟩⟩

@[simp]
lemma add_apply_coe (z w : Φ.Points) (i : ι) :
    ((z + w) i : O) = MvPSeries.eval (pairFam Φ z w) (Φ.F i) := rfl

noncomputable instance : AddCommMonoid Φ.Points where
  add := (· + ·)
  zero := 0
  nsmul := nsmulRec
  add_zero z := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.add_zero' i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitR, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ z 0 := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  zero_add z := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.zero_add' i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitL, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ 0 z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  add_comm z w := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval (pairFam Φ z w)) (Φ.comm' i)
    rw [MvPSeries.eval_subst (hasEval_pairFam Φ z w) hasSubst_swap] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (pairFam Φ z w)
          (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O))
        = pairFam Φ w z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax.symm
  add_assoc z w u := by
    funext i
    refine Subtype.ext ?_
    set p3 : ι ⊕ ι ⊕ ι → O :=
      Sum.elim (fun j ↦ (z j : O)) (Sum.elim (fun j ↦ (w j : O)) fun j ↦ (u j : O))
      with hp3def
    have hp3mem (s : ι ⊕ ι ⊕ ι) : p3 s ∈ maximalIdeal O := by
      rcases s with j | j | j
      · exact (z j).2
      · exact (w j).2
      · exact (u j).2
    have hp3 : MvPowerSeries.HasEval p3 := MvPSeries.hasEval_of_mem hp3mem
    have hax := congrArg (MvPSeries.eval p3) (Φ.assoc' i)
    rw [MvPSeries.eval_subst hp3 (hasSubst_assocLeft Φ),
      MvPSeries.eval_subst hp3 (hasSubst_assocRight Φ)] at hax
    have hleft : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocLeftFam Φ.F s))
        = pairFam Φ (z + w) u := by
      funext s
      rcases s with j | j
      · have h1 : MvPSeries.eval p3 (assocLeftFam Φ.F (Sum.inl j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb12 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ z w := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ (z + w) u (Sum.inl j) = ((z + w) j : O) := rfl
        rw [h1, h3, add_apply_coe]
      · simp [assocLeftFam, pairFam, hp3def]
    have hright : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocRightFam Φ.F s))
        = pairFam Φ z (w + u) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam, pairFam, hp3def]
      · have h1 : MvPSeries.eval p3 (assocRightFam Φ.F (Sum.inr j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb23 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ w u := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ z (w + u) (Sum.inr j) = ((w + u) j : O) := rfl
        rw [h1, h3, add_apply_coe]
    rw [hleft, hright] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax

end points

end FormalGroupLaw

end ChabautyColeman

end

/- Source: .workspace/tmp/nt0392-formal-port/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Log.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Log.lean`).




section

/-!
# The formal logarithm of a formal group law

Over a field `K`, the formal logarithm `ChabautyColeman.FormalGroupLaw.log` is the radial
(Euler) antiderivative `ChabautyColeman.eulerAntideriv` of the row `∑_j (M⁻¹)_{ij} X_j` of the
invariant differential; `ChabautyColeman.FormalGroupLaw.exp` is its compositional inverse. That
`log`'s differential is the invariant differential (`pderiv_log`) uses the closedness proved in
`Chabauty.Series.FormalGroupLaw.Invariance` together with `CharZero`. Over a `p`-adic base,
`coeff_log_map_padic`/`coeff_log_map_scale` bound the `p`-power denominators and
`exists_integral_scaled_log` produces the `p`-scaled integral form.

## Main definitions
* `ChabautyColeman.eulerAntideriv`: the radial antiderivative (divide the degree-`k` part by `k`).
* `ChabautyColeman.FormalGroupLaw.log`, `ChabautyColeman.FormalGroupLaw.exp`.

## Main statements
* `ChabautyColeman.FormalGroupLaw.log_comp_exp`, `.exp_comp_log`: `log` and `exp` are inverse.
* `ChabautyColeman.FormalGroupLaw.pderiv_log`, `.log_subst_F`: the differential of `log`.
* `ChabautyColeman.FormalGroupLaw.exists_integral_scaled_log`: the `p`-scaled integral logarithm.

Blueprint nodes: `def:fgl-log`, `lem:fgl-log`.
-/


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman
/-! ### The radial (Euler) antiderivative -/

section euler

variable {ι K : Type*} [Field K]

/-- The radial (Euler) antiderivative of a multivariate power series: divide the
degree-`k` homogeneous part by `k`. (At `k = 0` the junk value `(0 : K)⁻¹ = 0` kills
the constant term, as intended.) -/
noncomputable def eulerAntideriv (g : MvPowerSeries ι K) : MvPowerSeries ι K :=
  fun d ↦ (d.degree : K)⁻¹ * MvPowerSeries.coeff d g

theorem coeff_eulerAntideriv (g : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (eulerAntideriv g)
      = (d.degree : K)⁻¹ * MvPowerSeries.coeff d g := rfl

@[simp]
theorem constantCoeff_eulerAntideriv (g : MvPowerSeries ι K) :
    constantCoeff (eulerAntideriv g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerAntideriv]
  simp

end euler

namespace FormalGroupLaw

/-! ### The formal logarithm and exponential -/

section log

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw K ι)

/-- The formal logarithm of a formal group law over a field of characteristic zero:
the radial antiderivative of the row `∑_j (M⁻¹)_{ij} X_j` of the invariant
differential. That its differential is the invariant differential is proved with the
invariance identities. -/
noncomputable def log (i : ι) : MvPowerSeries ι K :=
  eulerAntideriv (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)

@[simp]
theorem constantCoeff_log (i : ι) : constantCoeff (Φ.log i) = 0 :=
  constantCoeff_eulerAntideriv _

/-- The linear term of the logarithm is `X i`. -/
theorem coeff_single_log (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single j 1) (Φ.log i) = if i = j then 1 else 0 := by
  classical
  rw [log, coeff_eulerAntideriv, map_sum]
  have hterm (l : ι) : MvPowerSeries.coeff (Finsupp.single j 1)
      (Φ.diffMatrix⁻¹ i l * MvPowerSeries.X l)
      = if l = j then constantCoeff (Φ.diffMatrix⁻¹ i l) else 0 := by
    have hX : (MvPowerSeries.X l : MvPowerSeries ι K)
        = MvPowerSeries.monomial (Finsupp.single l 1) 1 := rfl
    by_cases hl : l = j
    · subst hl
      rw [if_pos rfl, hX, MvPowerSeries.coeff_mul_monomial, if_pos le_rfl]
      simp
    · rw [if_neg hl, hX, MvPowerSeries.coeff_mul_monomial, if_neg]
      intro hle
      have h1 := Finsupp.le_def.mp hle l
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hl] at h1
      exact absurd h1 (by lia)
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l,
    Finset.sum_ite_eq' Finset.univ j (fun l ↦ constantCoeff (Φ.diffMatrix⁻¹ i l)),
    if_pos (Finset.mem_univ j)]
  have h2 : (Φ.diffMatrix⁻¹.map (constantCoeff (R := K))) i j
      = (1 : Matrix ι ι K) i j := by
    rw [Φ.diffMatrixInv_map_constantCoeff]
  rw [Matrix.map_apply, Matrix.one_apply] at h2
  rw [h2]
  simp [Finsupp.degree_single]

/-- The logarithm has zero constant term and identity linear part, so `Λ i - X i` has
order `≥ 2`. -/
theorem log_sub_X_order (i : ι) (e : ι →₀ ℕ) (he : e.degree ≤ 1) :
    coeff e (Φ.log i - X i) = 0 := by
  rw [map_sub]
  rcases Nat.lt_or_ge e.degree 1 with h | h
  · have h0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by lia)
    subst h0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      Φ.constantCoeff_log, constantCoeff_X, sub_zero]
  · have he1 : e.degree = 1 := by lia
    obtain ⟨j, rfl⟩ : ∃ j, e = Finsupp.single j 1 := by
      have hne0 : e ≠ 0 := by intro h0; rw [h0, map_zero] at he1; simp at he1
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
      refine ⟨j, ?_⟩
      have hej : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have hejle : e j ≤ 1 := he1 ▸ Finsupp.le_degree j e
      ext s
      rcases eq_or_ne s j with rfl | hs
      · rw [Finsupp.single_eq_same]; lia
      · rw [Finsupp.single_eq_of_ne hs]
        by_contra hne
        have hes : 1 ≤ e s := Nat.one_le_iff_ne_zero.mpr hne
        have hsum : e j + e s ≤ e.degree := by
          have hsub : ({j, s} : Finset ι) ⊆ e.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hj
            · exact Finsupp.mem_support_iff.mpr hne
          calc e j + e s = ∑ x ∈ ({j, s} : Finset ι), e x := (Finset.sum_pair (Ne.symm hs)).symm
            _ ≤ ∑ x ∈ e.support, e x := Finset.sum_le_sum_of_subset hsub
            _ = e.degree := (Finsupp.degree_apply e).symm
        lia
    rw [Φ.coeff_single_log, coeff_X]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [if_neg hij,
        if_neg (fun h ↦ hij (Finsupp.single_left_injective one_ne_zero h).symm), sub_zero]

/-- The formal exponential of a formal group law: the compositional inverse of the
logarithm. -/
noncomputable def exp (i : ι) : MvPowerSeries ι K := invSubst Φ.log i

/-- `Λ ∘ Exp = X`: the logarithm composed with the exponential is the identity. -/
theorem log_comp_exp (i : ι) : subst Φ.exp (Φ.log i) = X i :=
  subst_invSubst (log_sub_X_order Φ) i

/-- `Exp ∘ Λ = X`: the exponential composed with the logarithm is the identity. -/
theorem exp_comp_log (i : ι) : subst Φ.log (Φ.exp i) = X i :=
  subst_a_invSubst (log_sub_X_order Φ) i

-- `∂_k` of the invariant differential row, rewritten with closedness
private lemma pderiv_log_row (i k : ι) :
    pderiv k (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = (∑ j, MvPowerSeries.X j * pderiv j (Φ.diffMatrix⁻¹ i k)) + Φ.diffMatrix⁻¹ i k := by
  rw [map_sum]
  have hterm (j : ι) : pderiv k (Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = MvPowerSeries.X j * pderiv j (Φ.diffMatrix⁻¹ i k)
        + if j = k then Φ.diffMatrix⁻¹ i j else 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X,
      Φ.pderiv_diffMatrixInv_symm i j k, add_comm]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k fun j ↦ Φ.diffMatrix⁻¹ i j,
    if_pos (Finset.mem_univ k)]

variable [CharZero K]

/-- The differential of the formal logarithm is the invariant differential:
`∂_k Λ_i = (M⁻¹)_{ik}`. This is where characteristic zero is used: the Euler operator
plus one is invertible on coefficients. -/
theorem pderiv_log (i k : ι) : pderiv k (Φ.log i) = Φ.diffMatrix⁻¹ i k := by
  ext d
  have hdeg : (d + Finsupp.single k 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hn : ((d.degree + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr d.degree.succ_ne_zero
  have hkey := congrArg (coeff (R := K) d) (pderiv_log_row Φ i k)
  rw [map_add, coeff_pderiv, coeff_sum_X_mul_pderiv] at hkey
  rw [coeff_pderiv, log, coeff_eulerAntideriv, hdeg, mul_assoc, hkey,
    show ((d.degree : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) + coeff d (Φ.diffMatrix⁻¹ i k)
        = ((d.degree + 1 : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) by push_cast; ring,
    inv_mul_cancel_left₀ hn]

-- `∂/∂Y_k` of both sides of the additivity identity agree
private lemma pderiv_inr_log_subst (i k : ι) :
    pderiv (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv (Sum.inr k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv (Sum.inr k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F Φ i k, pderiv_Yemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Xemb (Sum.inr k) (fun _ ↦ by simp) (Φ.log i), zero_add]

-- `∂/∂X_k` of both sides of the additivity identity agree
private lemma pderiv_inl_log_subst (i k : ι) :
    pderiv (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv (Sum.inl k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv (Sum.inl k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F_inl Φ i k, pderiv_Xemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Yemb (Sum.inl k) (fun _ ↦ by simp) (Φ.log i), add_zero]

/-- The formal logarithm is additive on the formal group law:
`Λ(F(X,Y)) = Λ(X) + Λ(Y)` as formal power series in the two blocks of variables. -/
theorem log_subst_F (i : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i)
        + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i) := by
  refine pderiv.ext (fun s ↦ ?_) ?_
  · rcases s with k | k
    · exact pderiv_inl_log_subst Φ i k
    · exact pderiv_inr_log_subst Φ i k
  · rw [map_add,
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_F Φ)
        (fun j ↦ Φ.zero_constantCoeff j),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_Xemb)
        (fun s ↦ by simp),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_Yemb
        (fun s ↦ by simp),
      constantCoeff_log]
    ring

end log

/-! ### Base change of the logarithm; p-adic denominator bounds -/

section logBaseChange

variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw O ι)

-- the integral row `∑_j (M⁻¹)_{ij} X_j` base-changes to the row over `K`
private lemma map_log_row (f : O →+* K) (i : ι) :
    MvPowerSeries.map f (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = ∑ j, (Φ.map f).diffMatrix⁻¹ i j * MvPowerSeries.X j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, MvPowerSeries.map_X, Φ.diffMatrixInv_map f, Matrix.map_apply]

/-- The coefficients of the logarithm of a base-changed formal group law: the numerator
`f (coeff_d (∑_j (M⁻¹)_{ij} X_j))` is integral (in the image of `f`), and the only
denominator is the total degree `deg d`. This is the "denominator bookkeeping" behind
convergence of the logarithm. -/
theorem coeff_log_map (f : O →+* K) (i : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d ((Φ.map f).log i)
      = (d.degree : K)⁻¹ * f (MvPowerSeries.coeff d (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j))
      := by
  rw [log, coeff_eulerAntideriv, ← Φ.map_log_row f, coeff_map]

variable [IsLocalRing O] {p : ℕ}

/-- The `p`-power denominator bound for the logarithm of a base-changed formal group law
over a local ring of residue characteristic `p`: multiplying the degree-`d` coefficient by
`f(p)^(v_p(deg d))` clears the denominator, landing in the image of `f`. So the only
denominators are powers of `p`, with exponent `v_p(deg d)`. -/
theorem coeff_log_map_padic (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    ∃ c : O, f (p : O) ^ (padicValNat p d.degree)
      * MvPowerSeries.coeff d ((Φ.map f).log i) = f c := by
  rw [Φ.coeff_log_map f]
  set k := d.degree with hk
  set cd := MvPowerSeries.coeff d (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j) with hcd
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exact ⟨0, by simp [hk0]⟩
  set v := padicValNat p k with hv
  obtain ⟨m, hm⟩ : p ^ v ∣ k := pow_padicValNat_dvd
  have hnd : ¬ p ∣ m := by
    intro hd
    have hdvd : p ^ (v + 1) ∣ k := by rw [hm, pow_succ]; exact mul_dvd_mul_left _ hd
    have := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by lia)).mp hdvd
    lia
  obtain ⟨u, hu⟩ := isUnit_natCast_of_not_dvd hp hpmem hnd
  refine ⟨(↑u⁻¹ : O) * cd, ?_⟩
  have hkK : (k : K) = f (p : O) ^ v * f (↑u : O) := by
    have hkO : (k : O) = (p : O) ^ v * (↑u : O) := by rw [hm]; push_cast; rw [← hu]
    rw [← map_natCast f k, hkO, map_mul, map_pow]
  have hbne : f (↑u : O) ≠ 0 := (u.isUnit.map f).ne_zero
  have hfu : (f (↑u : O))⁻¹ = f (↑u⁻¹ : O) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one])
  rw [map_mul, ← hfu, hkK]
  rw [mul_inv_rev]
  calc
    _ = (f (↑u : O))⁻¹ * (f (p : O) ^ v * (f (p : O) ^ v)⁻¹) * f cd := by ring
    _ = _ := by
      have hpK : (p : K) ≠ 0 := by simpa using hfp
      simp [hpK]

/-- The `p`-scaled logarithm has integral coefficients, with the growing `p`-power made
explicit: `p^(deg d) · coeff_d Λ = f(p^(deg d - v_p(deg d)) · c)`. Substituting
`X_j ↦ p·U_j` therefore lands the logarithm in `O⟦U⟧`, and the exponent
`deg d - v_p(deg d) → ∞` drives convergence on `(pO)^n`. -/
theorem coeff_log_map_scale (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    ∃ c : O, f (p : O) ^ d.degree * MvPowerSeries.coeff d ((Φ.map f).log i)
      = f ((p : O) ^ (d.degree - padicValNat p d.degree) * c) := by
  obtain ⟨c, hc⟩ := Φ.coeff_log_map_padic hp hpmem f hfp i d
  refine ⟨c, ?_⟩
  have hvle : padicValNat p d.degree ≤ d.degree :=
    (padicValNat_le_nat_log d.degree).trans (Nat.log_le_self p d.degree)
  rw [map_mul, map_pow, ← hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hvle]

end logBaseChange

/-! ### The p-scaled integral logarithm -/

section logConvergence

variable {O K : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}

/-- Convergence of the logarithm on `(pO)^n`: after scaling the variables by `p`, the
logarithm of the base change `f_*Φ` descends to a power series `H` with coefficients in
`O` that tend to `0`. Concretely `H` is the integral form of `Λ(pU)`: its base change is
the `p`-scaled logarithm (`f (coeff_d H) = f(p)^{deg d} · coeff_d Λ`) and its coefficients
lie in growing powers of `𝔪`, so `H` — hence `Λ` on `(pO)^n` via `evalT` — converges. -/
theorem exists_integral_scaled_log (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) :
    ∃ H : MvPowerSeries ι O,
      (∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      Tendsto (fun d ↦ coeff d H) cofinite (𝓝 0) := by
  have hb (d : ι →₀ ℕ) : ∃ b : O,
      f b = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)
        ∧ b ∈ maximalIdeal O ^ (d.degree - padicValNat p d.degree) := by
    obtain ⟨c, hc⟩ := Φ.coeff_log_map_scale hp hpmem f hfp i d
    exact ⟨(p : O) ^ (d.degree - padicValNat p d.degree) * c, hc.symm,
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)⟩
  choose b hb1 hb2 using hb
  refine ⟨b, fun d ↦ hb1 d, ?_⟩
  exact MvPSeries.tendsto_coeff_zero_of_mem_pow (h := b)
    (e := fun d ↦ d.degree - padicValNat p d.degree) (fun d ↦ hb2 d)
    ((tendsto_sub_padicValNat_atTop hp.one_lt).comp Finsupp.tendsto_degree_cofinite)

end logConvergence

end FormalGroupLaw

end ChabautyColeman

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/Mathlib/AdicCompletionExtension.lean -/


section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1000000

section

/-!
# Extension of adic completions along an extension of Dedekind domains

Let `A` be a Dedekind domain with fraction field `K`, let `L/K` be a finite extension and
`B` a Dedekind domain with fraction field `L` extending `A` (e.g. the integral closure of
`A` in `L`), and let `w` be a height-one prime of `B` lying over the height-one prime `v`
of `A`. This file provides

* `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`: the induced continuous ring
  homomorphism `K_v →+* L_w` of adic completions, with
  `valued_adicCompletionExtension`: the valuation of `L_w` restricted along it is the
  valuation of `K_v` raised to the ramification index of `w` over `v`, and
  `adicCompletionIntegersExtension`, its restriction `𝒪_v →+* 𝒪_w` to the rings of
  integers, under which the maximal ideal contracts to the maximal ideal
  (`comap_maximalIdeal_adicCompletionIntegersExtension`);
* `IsDedekindDomain.HeightOneSpectrum.valuation_maximalIdeal_adicCompletionIntegers`:
  the valuation associated to the height-one prime of the ring of integers `𝒪_v` (a discrete
  valuation ring) of a completion `K_v` is the valuation of the completion;
* `IsDedekindDomain.HeightOneSpectrum.henselianLocalRing_adicCompletionIntegers` (and the
  instances leading up to it): the subspace topology on `𝒪_v` is the `𝔪`-adic topology
  (`isAdic_maximalIdeal_adicCompletionIntegers`, via `mem_maximalIdeal_pow_iff`), `𝒪_v` is
  complete, hence `𝔪`-adically complete, hence a Henselian local ring.

The completion-extension material is adapted from the FLT project
(https://github.com/ImperialCollegeLondon/FLT), file
`FLT/DedekindDomain/Completion/BaseChange.lean` by Kevin Buzzard, Andrew Yang and
Matthew Jasper, ported to build on Mathlib's `valuation_liesOver` and
`uniformContinuous_algebraMap_liesOver`.
-/

open Polynomial IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- An irreducible element of the ring of integers of a completion has valuation `exp (-1)`. -/
theorem valued_irreducible_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  rwa [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_neg_exp_one_of_surjective
      (v.valuedAdicCompletion_surjective K)] at huni

/-- The valuation associated to the maximal ideal of the ring of integers of an adic
completion is the valuation of the completion. -/
theorem valuation_maximalIdeal_adicCompletionIntegers (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  -- reduce to elements of the ring of integers
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := v.adicCompletionIntegers K) x
  rw [map_div₀, map_div₀]
  suffices h : ∀ y : v.adicCompletionIntegers K,
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) (algebraMap _ _ y) = Valued.v (algebraMap _ _ y) by
    rw [h, h]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  -- decompose `y` as a unit times a power of a uniformizer
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  rw [valuation_of_algebraMap]
  -- the unit has valuation `1` on both sides
  have hu1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation (u : v.adicCompletionIntegers K) = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  -- the uniformizer has valuation `exp (-1)` on both sides
  have hπ1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation π = exp (-1) :=
    (IsDiscreteValuationRing.maximalIdeal _).intValuation_singleton hπ.ne_zero
      hπ.maximalIdeal_eq
  have hπ2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) =
      exp (-1) := v.valued_irreducible_adicCompletionIntegers hπ
  simp only [map_mul, map_pow]
  rw [hu1, hu2, hπ1, hπ2]

/-- An element of the ring of integers of a completion of valuation `exp (-e)` generates the
`e`-th power of the maximal ideal. -/
theorem span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ))) :
    Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hx
    exact absurd hx.symm exp_ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  have hval : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (↑u * π ^ n)) = exp (-(n : ℤ)) := by
    rw [map_mul, map_mul, hu2, one_mul, map_pow, map_pow,
      v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [hval, exp_inj, neg_inj, Int.natCast_inj] at hx
  subst hx
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
    ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

/-- Conversely, a generator of the `e`-th power of the maximal ideal of the ring of integers
of a completion has valuation `exp (-e)`. -/
theorem valued_of_span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπe : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ e)) =
      exp (-(e : ℤ)) := by
    rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hx.trans (span_singleton_eq_maximalIdeal_pow v hπe).symm)
  have hu1 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  rwa [← hu, map_mul, map_mul, hu1, mul_one] at hπe

private theorem exists_valuation_sub_lt_of_integer_local (x : K)
    (hx : v.valuation K x ≤ 1) :
    ∃ a : R, v.valuation K (x - algebraMap R K a) < 1 := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  let q : R →+* R ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal
  have hdq : q d ≠ 0 := by
    intro h
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q n / q d)
  have hmem : n - a * d ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (n - a * d) = 0
    rw [map_sub, map_mul, ha]
    simp [hdq]
  have hdval : v.valuation K (algebraMap R K d) = 1 := by
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_eq_one_iff_mem_primeCompl d).mpr d.property
  have hd0 : (algebraMap R K d) ≠ 0 := by
    intro h
    rw [h, map_zero] at hdval
    exact zero_ne_one hdval
  have heq : x - algebraMap R K a =
      algebraMap R K (n - a * d) / algebraMap R K d := by
    apply (eq_div_iff hd0).mpr
    rw [sub_mul, map_sub, map_mul]
    linear_combination hnd
  refine ⟨a, ?_⟩
  rw [heq, map_div₀, hdval, div_one, v.valuation_of_algebraMap]
  exact (v.intValuation_lt_one_iff_mem _).mpr hmem

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa [Valuation.restrict_lt_iff_lt_embedding] using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer_local z hz1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by
        change Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)) < 1
          at hwball
        simpa only [Valuation.map_sub_swap] using hwball) ha'

/-- The maximal ideal of the completion's valuation ring contracts to `v`. -/
theorem comap_maximalIdeal_adicCompletionIntegers :
    Ideal.comap (algebraMap R (v.adicCompletionIntegers K))
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext r
  rw [Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    ℤᵐ⁰))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) r : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K r : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

/-- `residueFieldEquivAdicCompletionIntegers` sends the class of `a : R` to the residue of the
image of `a` in `𝒪_v`. -/
@[simp] lemma residueFieldEquivAdicCompletionIntegers_mk (a : R) :
    v.residueFieldEquivAdicCompletionIntegers (K := K) (Ideal.Quotient.mk v.asIdeal a)
      = IsLocalRing.residue (v.adicCompletionIntegers K)
          (algebraMap R (v.adicCompletionIntegers K) a) := by
  change Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)
    (Ideal.Quotient.mk v.asIdeal a) = _
  exact Ideal.quotientMap_mk

/-- At a place of odd residue characteristic, the ring of integers of the completion has a
unit that is not a square in the completion: any lift of a non-square of the residue
field. -/
theorem exists_unit_not_isSquare [Finite (R ⧸ v.asIdeal)] (hv2 : (2 : R) ∉ v.asIdeal) :
    ∃ c : (v.adicCompletionIntegers K)ˣ,
      ¬ IsSquare (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (c : v.adicCompletionIntegers K)) := by
  have hfin : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  -- the residue characteristic is odd
  have h2 : IsLocalRing.residue (v.adicCompletionIntegers K) 2 ≠ 0 := by
    intro h0
    have hmem : (2 : v.adicCompletionIntegers K) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [show (2 : v.adicCompletionIntegers K) = algebraMap R (v.adicCompletionIntegers K) 2
        from (map_ofNat _ 2).symm, ← Ideal.mem_comap,
      v.comap_maximalIdeal_adicCompletionIntegers] at hmem
    exact hv2 hmem
  have hchar : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ≠ 2 := by
    intro h
    apply h2
    have h0 : ((2 : ℕ) : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = 0 := by
      rw [← h]
      exact ringChar.Nat.cast_ringChar
    rw [Nat.cast_ofNat] at h0
    rw [show IsLocalRing.residue (v.adicCompletionIntegers K) 2 =
      (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) from map_ofNat _ 2]
    exact h0
  -- a non-square in the residue field
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  -- lift it to a unit of the ring of integers
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := v.adicCompletionIntegers K) a
  have hxu : IsUnit x := by
    by_contra h
    exact ha0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨hxu.unit, fun ⟨d, hd⟩ ↦ ?_⟩
  rw [IsUnit.unit_spec] at hd
  -- a square root would have valuation `1`
  have hx1 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) = 1 := by
    rw [show x = (hxu.unit : v.adicCompletionIntegers K) from hxu.unit_spec.symm]
    exact (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit hxu.unit
  rw [hd, map_mul] at hx1
  have hd0 : Valued.v d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx1
    exact zero_ne_one hx1
  have hlog := congrArg WithZero.log hx1
  rw [WithZero.log_mul hd0 hd0, WithZero.log_one] at hlog
  have hd1 : Valued.v d = 1 := by
    have hz : WithZero.log (Valued.v d) = 0 := by omega
    rw [← WithZero.exp_log hd0, hz, WithZero.exp_zero]
  -- hence it lies in the ring of integers, and reduces to a square root of the non-square
  have hdmem : d ∈ v.adicCompletionIntegers K := (mem_adicCompletionIntegers R K v).mpr hd1.le
  have hinj : Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
    fun a b h ↦ Subtype.ext h
  have hx_eq : x = (⟨d, hdmem⟩ : v.adicCompletionIntegers K) * ⟨d, hdmem⟩ :=
    hinj (by rw [map_mul]; exact hd)
  exact ha ⟨IsLocalRing.residue _ ⟨d, hdmem⟩, by rw [hx_eq, map_mul]⟩

/-- An element of `𝒪_v` lies in the `n`-th power of the maximal ideal exactly when its
valuation is at most `exp (-n)`. -/
theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ n)) =
      exp (-(n : ℤ)) := by
    rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [← span_singleton_eq_maximalIdeal_pow v hπn, Ideal.mem_span_singleton]
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  exact ⟨fun h ↦ (hint.le_of_dvd h).trans hπn.le, fun h ↦ hint.dvd_of_le (h.trans_eq hπn.symm)⟩

/-- An element of `R` lies in `v ^ n` exactly when its image in `𝒪_v` lies in `𝔪 ^ n`:
passing to the completion changes neither the valuation nor the `v`-adic filtration of `R`. -/
theorem algebraMap_mem_maximalIdeal_pow_iff {r : R} {n : ℕ} :
    algebraMap R (v.adicCompletionIntegers K) r
        ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔ r ∈ v.asIdeal ^ n := by
  rw [mem_maximalIdeal_pow_iff, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_of_algebraMap, intValuation_le_pow_iff_mem]

instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)

/-- The subspace topology on the ring of integers `𝒪_v` of an adic completion is the
`𝔪`-adic topology of its maximal ideal. -/
theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  rw [isAdic_iff]
  constructor
  · -- each `𝔪 ^ n` is open: it is the preimage of a closed ball
    intro n
    obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-(n : ℤ)))
    have hr0 : Valued.v.restrict z ≠ 0 := by
      intro h
      have h0 : Valued.v z = 0 := by rw [← Valuation.embedding_restrict, h, map_zero]
      rw [hz] at h0
      exact exp_ne_zero h0
    have : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
          Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
        (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
          {y | Valued.v.restrict y ≤ Valued.v.restrict z} := by
      ext x
      change x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
        Valued.v.restrict (x : v.adicCompletion K) ≤ Valued.v.restrict z
      rw [Valuation.restrict_le_iff, hz]
      exact v.mem_maximalIdeal_pow_iff (K := K)
    rw [this]
    exact (Valued.isOpen_closedBall _ hr0).preimage continuous_subtype_val
  · -- each neighbourhood of `0` contains some `𝔪 ^ n`
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
    rw [ZeroMemClass.coe_zero] at ht
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ht
    obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      obtain ⟨a, ha⟩ :=
        WithZero.ne_zero_iff_exists.mp (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
      refine ⟨Multiplicative.toAdd a - 1, ?_⟩
      calc exp (Multiplicative.toAdd a - 1) < exp (Multiplicative.toAdd a) :=
          exp_lt_exp.mpr (by lia)
        _ = _ := ha
    refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
    refine Set.mem_preimage.mpr (hγ ?_)
    have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
    refine (Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr
      (h1.trans_lt ?_)
    calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
      _ < _ := hm

instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe

instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup

instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

instance henselianLocalRing_adicCompletionIntegers :
    HenselianLocalRing (v.adicCompletionIntegers K) where
  is_henselian f hf a₀ h₁ h₂ :=
    (IsAdicComplete.henselianRing _
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).is_henselian f hf a₀ h₁ (h₂.map _)

/- The remaining extension-map section is retained for a later port. Foundations uses the
valuation, residue and Henselian API above.

/-- `Units.modPow`-friendly form: the valuation of the height-one prime of `𝒪_v` at the
image of a unit of `K` is the `v`-adic valuation of the unit. -/
theorem valuationOfNeZero_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R)
    (u : Kˣ) :
    (IsDiscreteValuationRing.maximalIdeal
        (v.adicCompletionIntegers K)).valuationOfNeZero
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom u) =
      v.valuationOfNeZero u := by
  rw [valuationOfNeZero_eq_iff, valuationOfNeZero_eq,
    valuation_maximalIdeal_adicCompletionIntegers]
  exact v.valuedAdicCompletion_eq_valuation' _

/-- Any height-one prime `P` of the valuation ring `𝒪_v` (necessarily its maximal ideal)
induces on `K` the valuation `v` itself. -/
theorem valuation_adicCompletion_algebraMap (v : HeightOneSpectrum R)
    (P : HeightOneSpectrum (v.adicCompletionIntegers K)) (z : K) :
    P.valuation (v.adicCompletion K) (algebraMap K (v.adicCompletion K) z) =
      v.valuation K z := by
  rw [P.eq_maximalIdeal, valuation_maximalIdeal_adicCompletionIntegers]
  exact v.valuedAdicCompletion_eq_valuation' z

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

section Extension

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Module.IsTorsionFree R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

variable (K L)

/-- The extension of adic completions along `w ∣ v`: the ring homomorphism `K_v →+* L_w`
extending `K → L` continuously. Adapted from the FLT project
(`FLT.DedekindDomain.Completion.BaseChange`, by Kevin Buzzard, Andrew Yang, Matthew Jasper). -/
noncomputable def adicCompletionExtension : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp <|
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom

/-- The completion of `x : K_v` under `adicCompletionExtension` is the base change of its
underlying element of the completion of `WithVal (v.valuation K)`. -/
lemma toCompletion_adicCompletionExtension (x : v.adicCompletion K) :
    (adicCompletionExtension K L v w x).toCompletion =
      UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
        (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous x.toCompletion :=
  rfl

/-- The square with sides `K → K_v → L_w` and `K → L → L_w` commutes. -/
lemma adicCompletionExtension_coe (x : K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) =
      (algebraMap K L x : w.adicCompletion L) := by
  apply adicCompletion.ext
  rw [toCompletion_adicCompletionExtension, show (↑x : v.adicCompletion K).toCompletion
      = ((WithVal.equiv (v.valuation K)).symm x : (v.valuation K).Completion) from rfl,
    UniformSpace.Completion.mapRingHom_coe]
  rfl

lemma adicCompletionExtension_coe' (a : WithVal (v.valuation K)) :
    adicCompletionExtension K L v w ↑a =
      ↑(algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)) a) := by
  apply adicCompletion.ext
  rw [toCompletion_adicCompletionExtension, show (↑a : v.adicCompletion K).toCompletion
      = (a : (v.valuation K).Completion) from rfl, UniformSpace.Completion.mapRingHom_coe]

open WithZeroTopology in
/-- The valuation on `L_w` restricted along `K_v → L_w` is the valuation on `K_v` raised to
the ramification index of `w` over `v`. Adapted from FLT's
`valued_adicCompletionSemialgHom` (Buzzard, Yang, Jasper). -/
lemma valued_adicCompletionExtension (x : v.adicCompletion K) :
    Valued.v (adicCompletionExtension K L v w x) =
      Valued.v x ^ w.asIdeal.ramificationIdx R := by
  rw [← adicCompletion.valued_toCompletion L w (adicCompletionExtension K L v w x),
    toCompletion_adicCompletionExtension, ← adicCompletion.valued_toCompletion K v x]
  have hsurjK : Function.Surjective (⇑(Valued.v : Valuation (v.valuation K).Completion ℤᵐ⁰)) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (v.valuation_surjective K)
  have hsurjL : Function.Surjective (⇑(Valued.v : Valuation (w.valuation L).Completion ℤᵐ⁰)) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (w.valuation_surjective L)
  generalize x.toCompletion = y
  revert y
  apply funext_iff.mp
  symm
  apply UniformSpace.Completion.ext
  · exact (Valued.continuous_valuation_of_surjective hsurjK).pow _
  · exact (Valued.continuous_valuation_of_surjective hsurjL).comp
      UniformSpace.Completion.continuous_map
  intro a
  rw [UniformSpace.Completion.mapRingHom_coe, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply]
  exact valuation_liesOver (K := K) L v w (WithVal.equiv (v.valuation K) a)

lemma adicCompletionExtension_mem_adicCompletionIntegers (x : v.adicCompletionIntegers K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) ∈ w.adicCompletionIntegers L := by
  rw [mem_adicCompletionIntegers, valued_adicCompletionExtension]
  exact pow_le_one' x.2 _

/-- The restriction of `adicCompletionExtension` to the rings of integers. -/
noncomputable def adicCompletionIntegersExtension :
    v.adicCompletionIntegers K →+* w.adicCompletionIntegers L :=
  ((adicCompletionExtension K L v w).comp
    (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).codRestrict
      (w.adicCompletionIntegers L).toSubring
      fun x ↦ adicCompletionExtension_mem_adicCompletionIntegers K L v w x

lemma algebraMap_adicCompletionIntegersExtension (x : v.adicCompletionIntegers K) :
    (adicCompletionIntegersExtension K L v w x : w.adicCompletion L) =
      adicCompletionExtension K L v w (x : v.adicCompletion K) :=
  rfl

/-- The maximal ideal of the ring of integers of `L_w` contracts to the maximal ideal
of the ring of integers of `K_v`. -/
lemma comap_maximalIdeal_adicCompletionIntegersExtension :
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).comap
        (adicCompletionIntegersExtension K L v w) =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  ext x
  rw [Ideal.mem_comap]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (w.adicCompletion L)
    (WithZero (Multiplicative ℤ))))).trans <| Iff.trans ?_
      (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
        (WithZero (Multiplicative ℤ))))).symm
  rw [algebraMap_adicCompletionIntegersExtension K L v w, valued_adicCompletionExtension]
  exact pow_lt_one_iff (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'

end Extension

end IsDedekindDomain.HeightOneSpectrum

end

-/

end IsDedekindDomain.HeightOneSpectrum

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/Mathlib/MulSeries.lean -/
/-
Ported from `EllipticCurves/Mathlib/AdicFormalGroupLog.lean` in the
EllipticCurves reference tree. This file isolates the generic multiplication
series, which does not depend on adic logarithms or completions.
-/



section

open MvPowerSeries

namespace ChabautyColeman.FormalGroupLaw

variable {O : Type*} [CommRing O] (Φ : FormalGroupLaw O Unit)

/-- The multiplication-by-`m` series of a one-parameter formal group law. -/
noncomputable def mulSeries : ℕ → MvPowerSeries Unit O
  | 0 => 0
  | m + 1 => MvPowerSeries.subst
      (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ mulSeries m)
      (Φ.F ())

theorem mulSeries_zero : Φ.mulSeries 0 = 0 := rfl

theorem mulSeries_succ (m : ℕ) : Φ.mulSeries (m + 1) = MvPowerSeries.subst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m)
    (Φ.F ()) := rfl

theorem constantCoeff_mulSeries (m : ℕ) : constantCoeff (Φ.mulSeries m) = 0 := by
  induction m with
  | zero => rw [mulSeries_zero, map_zero]
  | succ m ih =>
    have h0 : ∀ i : Unit ⊕ Unit, constantCoeff (Sum.elim (fun _ : Unit ↦
        (X () : MvPowerSeries Unit O)) (fun _ : Unit ↦ Φ.mulSeries m) i) = 0 := by
      rintro (u | u)
      · exact constantCoeff_X ()
      · exact ih
    rw [mulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0
      (Φ.zero_constantCoeff ())

theorem hasSubst_mulSeries_pair (m : ℕ) : MvPowerSeries.HasSubst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero (by
    rintro (u | u)
    · exact constantCoeff_X ()
    · exact Φ.constantCoeff_mulSeries m)

theorem hasSubst_mulSeries (m : ℕ) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ Φ.constantCoeff_mulSeries m

theorem map_mulSeries {O' : Type*} [CommRing O'] (f : O →+* O') (m : ℕ) :
    MvPowerSeries.map f (Φ.mulSeries m) = (Φ.map f).mulSeries m := by
  induction m with
  | zero => rw [mulSeries_zero, mulSeries_zero, map_zero]
  | succ m ih =>
    rw [mulSeries_succ, mulSeries_succ, map_subst (Φ.hasSubst_mulSeries_pair m)]
    congr 1
    funext i
    rcases i with u | u
    · exact MvPowerSeries.map_X f _
    · exact ih

end ChabautyColeman.FormalGroupLaw
end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/Mathlib/MulSeriesCoeffs.lean -/
/-
Ported from `EllipticCurves/Mathlib/AdicFormalGroupLog.lean` in the
EllipticCurves reference tree. This isolates the coefficient facts for the
multiplication series used by the formal group filtration.
-/



section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1000000

open MvPowerSeries IsLocalRing

private lemma map_injective_coeff {A B σ : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := σ) f) := fun a b h ↦ by
  ext d
  exact hf (by rw [← coeff_map, ← coeff_map, h])

namespace ChabautyColeman.FormalGroupLaw

private lemma subst_zero_fam {σ R : Type*} [Finite σ] [CommRing R] {f : MvPowerSeries σ R}
    (hf : constantCoeff f = 0) :
    MvPowerSeries.subst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) f = 0 := by
  have h0 : MvPowerSeries.HasSubst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ map_zero _
  ext d
  rw [coeff_subst h0]
  refine (finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_).trans (map_zero (coeff d)).symm
  rcases eq_or_ne m 0 with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    rw [Finsupp.prod, Finset.prod_eq_zero hi
      (zero_pow (Finsupp.mem_support_iff.mp hi)), map_zero, smul_zero]

variable {K₀ : Type*} [Field K₀] [CharZero K₀] (Ψ : FormalGroupLaw K₀ Unit)

theorem subst_mulSeries_log (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Ψ.mulSeries m) (Ψ.log ()) = m • Ψ.log () := by
  induction m with
  | zero => rw [mulSeries_zero, zero_smul, subst_zero_fam (Ψ.constantCoeff_log ())]
  | succ m ih =>
    have hpair := Ψ.hasSubst_mulSeries_pair m
    have hXfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Ψ.mulSeries m)) (X (Sum.inl s) : MvPowerSeries (Unit ⊕ Unit) K₀))
        = (X ∘ id : Unit → MvPowerSeries Unit K₀) :=
      funext fun s ↦ by cases s; rw [subst_X hpair]; rfl
    have hψfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Ψ.mulSeries m)) (X (Sum.inr s) : MvPowerSeries (Unit ⊕ Unit) K₀))
        = fun _ : Unit ↦ Ψ.mulSeries m :=
      funext fun s ↦ by rw [subst_X hpair]; rfl
    have hinl : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inl s) :
        MvPowerSeries (Unit ⊕ Unit) K₀) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    have hinr : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inr s) :
        MvPowerSeries (Unit ⊕ Unit) K₀) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    calc MvPowerSeries.subst (fun _ : Unit ↦ Ψ.mulSeries (m + 1)) (Ψ.log ())
        = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Ψ.mulSeries m)
            (MvPowerSeries.subst (fun j : Unit ↦ Ψ.F j) (Ψ.log ())) := by
          rw [show (fun _ : Unit ↦ Ψ.mulSeries (m + 1)) = fun j : Unit ↦ MvPowerSeries.subst
            (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Ψ.mulSeries m) (Ψ.F j) from
              funext fun j ↦ by cases j; rw [mulSeries_succ],
            subst_comp_subst_apply (hasSubst_F Ψ) hpair]
      _ = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Ψ.mulSeries m)
            (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
                MvPowerSeries (Unit ⊕ Unit) K₀)) (Ψ.log ()))
          + MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Ψ.mulSeries m)
              (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
                  MvPowerSeries (Unit ⊕ Unit) K₀)) (Ψ.log ())) := by
          rw [Ψ.log_subst_F (), ← coe_substAlgHom hpair, map_add, coe_substAlgHom hpair]
      _ = Ψ.log () + m • Ψ.log () := by
          rw [subst_comp_subst_apply hinl hpair, subst_comp_subst_apply hinr hpair,
            hXfam, hψfam, ← rename_eq_subst, rename_id, ih]
          rfl
      _ = (m + 1) • Ψ.log () := (succ_nsmul' _ _).symm

theorem subst_mulSeries_diffInv_mul_pderiv (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Ψ.mulSeries m) (Ψ.diffMatrix⁻¹ () ())
        * pderiv () (Ψ.mulSeries m)
      = m • Ψ.diffMatrix⁻¹ () () := by
  have h := congrArg (pderiv ()) (Ψ.subst_mulSeries_log m)
  rw [map_nsmul, pderiv_subst (Ψ.hasSubst_mulSeries m), Ψ.pderiv_log] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, Ψ.pderiv_log] at h
  exact h

end ChabautyColeman.FormalGroupLaw

namespace ChabautyColeman

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FormalGroupLaw

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
  (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)

private lemma coe_injective :
    Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
  fun _ _ h ↦ Subtype.ext h

private lemma constantCoeff_diffInv :
    constantCoeff (Φ.diffMatrix⁻¹ () ()) = 1 := by
  have h := congrArg (fun A ↦ A () ()) Φ.diffMatrixInv_map_constantCoeff
  simpa using h

variable [CharZero K]

private lemma subst_mulSeries_diffInv_mul_pderiv_int (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ())
        * pderiv () (Φ.mulSeries m)
      = m • Φ.diffMatrix⁻¹ () () := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  apply map_injective_coeff (coe_injective (v := v) (K := K))
  rw [map_mul, map_subst (Φ.hasSubst_mulSeries m), map_pderiv, map_nsmul,
    show (fun i : Unit ↦ MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)) (Φ.mulSeries m))
      = fun _ : Unit ↦ (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).mulSeries m from
      funext fun _ ↦ Φ.map_mulSeries _ m,
    Φ.map_mulSeries _ m,
    show MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
        (Φ.diffMatrix⁻¹ () ())
      = (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).diffMatrix⁻¹ () () from by
      rw [Φ.diffMatrixInv_map]
      rfl]
  exact (Φ.map _).subst_mulSeries_diffInv_mul_pderiv m

private lemma coeff_pderiv_mulSeries_mem (m : ℕ) (e : Unit →₀ ℕ) :
    coeff e (pderiv () (Φ.mulSeries m)) ∈ Ideal.span {(m : v.adicCompletionIntegers K)} := by
  have hU : IsUnit (MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m)
      (Φ.diffMatrix⁻¹ () ())) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
        (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ]
    exact isUnit_one
  obtain ⟨Uinv, hUinv⟩ := hU.exists_left_inv
  have hψ : pderiv () (Φ.mulSeries m) = Uinv * (m • Φ.diffMatrix⁻¹ () ()) := by
    rw [← subst_mulSeries_diffInv_mul_pderiv_int Φ m, ← mul_assoc, hUinv, one_mul]
  rw [hψ, MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self _))

theorem coeff_single_mulSeries (m : ℕ) :
    coeff (Finsupp.single () 1) (Φ.mulSeries m) = m := by
  have h := congrArg constantCoeff (subst_mulSeries_diffInv_mul_pderiv_int Φ m)
  rw [map_mul, constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
      (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ, one_mul, map_nsmul,
    constantCoeff_diffInv, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at h
  simpa using h

theorem coeff_mulSeries_mem_span {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    {d : Unit →₀ ℕ} (hd : ¬ p ∣ d ()) :
    coeff d (Φ.mulSeries p) ∈ Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hne : d () ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hstep := coeff_pderiv_mulSeries_mem Φ p (d - Finsupp.single () 1)
  rw [coeff_pderiv] at hstep
  have hd1 : (d - Finsupp.single () 1) + Finsupp.single () 1 = d :=
    Finsupp.ext fun i ↦ by
      cases i
      simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)]
  have hd2 : ((d - Finsupp.single () 1 : Unit →₀ ℕ) () : v.adicCompletionIntegers K) + 1
      = (d () : v.adicCompletionIntegers K) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one, sub_add_cancel]
  rw [hd1, hd2] at hstep
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem hd).exists_left_inv
  rw [show coeff d (Φ.mulSeries p)
      = coeff d (Φ.mulSeries p) * (d () : v.adicCompletionIntegers K) * u by
    rw [mul_assoc, mul_comm _ u, hu, mul_one]]
  exact Ideal.mul_mem_right _ _ hstep

end ChabautyColeman
end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/Mathlib/ValuedExp.lean -/
/-
Ported from `EllipticCurves/Mathlib/AdicFormalGroupLog.lean` in the
EllipticCurves reference tree.
-/



section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1000000

open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

namespace ChabautyColeman

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

/-- A nonzero element of the completion's maximal ideal has valuation `exp (-e)` for `e ≥ 1`. -/
theorem exists_valued_eq_exp_neg {x : v.adicCompletionIntegers K}
    (hx : x ∈ maximalIdeal (v.adicCompletionIntegers K)) (hx0 : x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-(e : ℤ)) := by
  have hv0 : Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    simpa using hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K)
      = exp m := ⟨_, (exp_log hv0).symm⟩
  have hle := (v.mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)).mp (by rwa [pow_one])
  rw [hm, exp_le_exp] at hle
  push_cast at hle
  exact ⟨(-m).toNat, by lia, by rw [hm]; congr 1; lia⟩

end ChabautyColeman
end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/IntegralModel.lean -/



section

/-!
# Integral models of Weierstrass curves over a local field

Let `K` be the fraction field of a Dedekind domain, `v` a height-one prime, and `K_v` the
completion. `WeierstrassCurve.Affine.exists_variableChange_map_eq` shows that every Weierstrass
curve over `K_v` has an integral model: after an admissible change of variables its coefficients
lie in `𝒪_v`.

This feeds the structure theorem
`WeierstrassCurve.Affine.exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers` (the group
`E(K_v)` has a finite-index subgroup isomorphic to `(𝒪_v, +)`), which lives in
`EllipticCurves.WeierstrassFormalGroup`.
-/

open IsDedekindDomain

namespace WeierstrassCurve.Affine

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

section IntegralModel

variable (W : Affine (v.adicCompletion K))

private lemma pow_mul_mem_adicCompletionIntegers {z : v.adicCompletion K}
    (hz : Valued.v z = exp (-1)) {N i : ℕ} (hi : 1 ≤ i) {a : v.adicCompletion K}
    (ha : log (Valued.v a) ≤ (N : ℤ)) :
    (z ^ N) ^ i * a ∈ v.adicCompletionIntegers K := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  refine (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr ?_
  have hva : Valued.v a = exp (log (Valued.v a)) :=
    (exp_log ((Valuation.ne_zero_iff _).mpr ha0)).symm
  rw [map_mul, map_pow, map_pow, hz, ← exp_nsmul, ← exp_nsmul, hva, ← exp_add, ← exp_zero]
  refine exp_le_exp.mpr ?_
  have h2 : (N : ℤ) ≤ ((i * N : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left N hi
  push_cast at h2 ⊢
  lia

/-- Every Weierstrass curve over `K_v` has an integral model: after an admissible change of
variables, the coefficients lie in `𝒪_v`. -/
theorem exists_variableChange_map_eq :
    ∃ (C : VariableChange (v.adicCompletion K))
      (W₀ : WeierstrassCurve (v.adicCompletionIntegers K)),
      W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = C • W := by
  -- an element of valuation `exp (-1)`
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-1))
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact exp_ne_zero hz.symm
  set w : (v.adicCompletion K)ˣ := Units.mk0 z hz0 with hw
  -- a bound for the valuations of the coefficients
  set M : ℤ := log (Valued.v W.a₁) ⊔ log (Valued.v W.a₂) ⊔ log (Valued.v W.a₃) ⊔
    log (Valued.v W.a₄) ⊔ log (Valued.v W.a₆) ⊔ 0
  set N : ℕ := M.toNat
  -- scaling a coefficient by `z ^ (N * i)` lands in the ring of integers
  have key (a : v.adicCompletion K) (ha : log (Valued.v a) ≤ M) {i : ℕ} (hi : 1 ≤ i) :
      (z ^ N) ^ i * a ∈ v.adicCompletionIntegers K :=
    pow_mul_mem_adicCompletionIntegers v hz hi (ha.trans (Int.self_le_toNat M))
  -- the change of variables by `u = w⁻¹ ^ N`
  set C : VariableChange (v.adicCompletion K) := ⟨w⁻¹ ^ N, 0, 0, 0⟩ with hC
  have hu (i : ℕ) : ((C.u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ^ i =
      (z ^ N) ^ i := by
    simp [hC, hw]
  have hb₁ : log (Valued.v W.a₁) ≤ M :=
    le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₂ : log (Valued.v W.a₂) ≤ M :=
    le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₃ : log (Valued.v W.a₃) ≤ M :=
    le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₄ : log (Valued.v W.a₄) ≤ M := le_sup_right.trans <| le_sup_left.trans le_sup_left
  have hb₆ : log (Valued.v W.a₆) ≤ M := le_sup_right.trans le_sup_left
  refine ⟨C, ⟨⟨_, key W.a₁ hb₁ le_rfl⟩, ⟨_, key W.a₂ hb₂ one_le_two⟩,
    ⟨_, key W.a₃ hb₃ (i := 3) (by lia)⟩, ⟨_, key W.a₄ hb₄ (i := 4) (by lia)⟩,
    ⟨_, key W.a₆ hb₆ (i := 6) (by lia)⟩⟩, ?_⟩
  ext : 1
  · show (z ^ N) ^ 1 * W.a₁ = (C • W).a₁
    rw [variableChange_a₁, ← hu 1]
    ring
  · show (z ^ N) ^ 2 * W.a₂ = (C • W).a₂
    rw [variableChange_a₂, ← hu 2]
    ring
  · show (z ^ N) ^ 3 * W.a₃ = (C • W).a₃
    rw [variableChange_a₃, ← hu 3]
    ring
  · show (z ^ N) ^ 4 * W.a₄ = (C • W).a₄
    rw [variableChange_a₄, ← hu 4]
    ring
  · show (z ^ N) ^ 6 * W.a₆ = (C • W).a₆
    rw [variableChange_a₆, ← hu 6]
    ring

end IntegralModel

end WeierstrassCurve.Affine

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/VariableChange.lean -/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/



section

/-!
# Isomorphism of point groups induced by a change of variables

Material for `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`.

Mathlib's affine `Point` API provides the group homomorphism `WeierstrassCurve.Affine.Point.map`
induced by a change of the base field (for a *fixed* Weierstrass curve), but not the isomorphism of
Mordell–Weil groups induced by an admissible change of variables between two *different* curves.
This file supplies that: for `C : VariableChange F` and an elliptic curve `W` over a field `F`, the
admissible change of variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)` gives a group isomorphism
`WeierstrassCurve.Affine.Point.equivVariableChange : (C • W).Point ≃+ W.Point`. All definitions
are computable (given decidable equality on `F`): the inverse of the isomorphism is given
explicitly by the change of variables `C⁻¹`, not obtained from bijectivity via choice.

## Main definitions

* `WeierstrassCurve.Affine.Point.mapVariableChange` : the group homomorphism `(C • W).Point →+
  W.Point`, `(x, y) ↦ (u²x + r, u³y + u²sx + t)`.
* `WeierstrassCurve.Affine.Point.equivVariableChange` : the group isomorphism `(C • W).Point ≃+
  W.Point`, with inverse coming from `C⁻¹`.
* `WeierstrassCurve.Affine.Point.equivOfEq` : transport of the point group along an equality of
  Weierstrass curves.

-/

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### Transformation of the group-law formulae under a change of variables

Throughout, the change of variables carries a point `(x, y)` of `C • W` to the point
`(u²x + r, u³y + u²sx + t)` of `W`. -/

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

/-- The image of a pair of points under the change of variables satisfies the `y₁ = -y₂`
degeneracy condition (`WeierstrassCurve.Affine.negY`) only if the original pair does. -/
lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

/-- A point `(x, y)` lies on `C • W` if and only if `(u²x + r, u³y + u²sx + t)` lies on `W`: the
change of variables scales the Weierstrass polynomial by `u⁶`. -/
lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-! ### The induced isomorphism of point groups -/

namespace Point

variable [W.IsElliptic]

/-- The underlying map `(C • W).Point → W.Point` of the change of variables, sending `0` to `0` and
`(x, y)` to `(u²x + r, u³y + u²sx + t)`. -/
def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

/-- The group homomorphism `(C • W).Point →+ W.Point` induced by the admissible change of variables
`(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

/-- The group isomorphism `(C • W).Point ≃+ W.Point` induced by the admissible change of
variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)`, with inverse coming from `C⁻¹`. -/
def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/Chord.lean -/


/-!
# The Weierstrass fixed-point series and the chord data

For a Weierstrass curve `W` over a commutative ring `O`, this file builds the fixed-point
series `w(t) ∈ O⟦t⟧` (solution of `w = t³ + a₁tw + a₂t²w + a₃w² + a₄tw² + a₆w³`) and the
two-variable chord data of the curve `(t, w(t))`: `slopeSeries`, `interceptSeries`,
`thirdRootSeries`, `addSeries`, and the inverse `inverseSeries`, with their basic identities,
the swap-invariance giving commutativity, the `t₂ = 0` specialization, and naturality under
coefficient-ring maps.
-/

section

open ChabautyColeman PowerSeries IsDedekindDomain

namespace WeierstrassCurve

section wSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)

/-- The right-hand side of the Weierstrass equation in the coordinates `(t, w)`, with the
parameter series `q` in place of `t` and the unknown `v` in place of `w`. -/
noncomputable def wStepAt (q v : PowerSeries O) : PowerSeries O :=
  q ^ 3 + C W.a₁ * q * v + C W.a₂ * q ^ 2 * v + C W.a₃ * v ^ 2 + C W.a₄ * q * v ^ 2 +
    C W.a₆ * v ^ 3

/-- One step of the fixed-point iteration defining `wSeries`: the right-hand side of the
Weierstrass equation in the coordinates `(t, w)`. -/
noncomputable def wStep (w : PowerSeries O) : PowerSeries O :=
  W.wStepAt X w

private lemma wStepAt_contract {q u v : PowerSeries O} (hq : X ∣ q) (hu : X ∣ u) (hv : X ∣ v)
    {k : ℕ} (h : X ^ k ∣ u - v) : X ^ (k + 1) ∣ W.wStepAt q u - W.wStepAt q v := by
  have h2 : X ^ (k + 1) ∣ u ^ 2 - v ^ 2 := by
    have : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [this, pow_succ, mul_comm (X ^ k)]
    exact mul_dvd_mul (dvd_add hu hv) h
  have h3 : X ^ (k + 1) ∣ u ^ 3 - v ^ 3 := by
    have : u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) := by ring
    rw [this, pow_succ, mul_comm (X ^ k)]
    refine mul_dvd_mul ?_ h
    exact dvd_add (dvd_add ((hu.mul_right u).trans (by rw [pow_two])) (hu.mul_right v))
      ((hv.mul_right v).trans (by rw [pow_two]))
  have hXk : X ^ (k + 1) ∣ q * (u - v) := by
    rw [pow_succ, mul_comm (X ^ k)]
    exact mul_dvd_mul hq h
  have hstep : W.wStepAt q u - W.wStepAt q v = C W.a₁ * (q * (u - v)) +
      C W.a₂ * q * (q * (u - v)) + C W.a₃ * (u ^ 2 - v ^ 2) + C W.a₄ * q * (u ^ 2 - v ^ 2) +
      C W.a₆ * (u ^ 3 - v ^ 3) := by
    simp only [wStepAt]
    ring
  rw [hstep]
  exact dvd_add (dvd_add (dvd_add (dvd_add (hXk.mul_left _) ((hXk.mul_left _)))
    (h2.mul_left _)) (h2.mul_left _)) (h3.mul_left _)

/-- Two solutions of the Weierstrass equation at the same parameter series that both have
vanishing constant term agree. -/
private lemma eq_of_wStepAt_fixed {q v v' : PowerSeries O} (hq : X ∣ q) (hv : X ∣ v)
    (hv' : X ∣ v') (h : v = W.wStepAt q v) (h' : v' = W.wStepAt q v') : v = v' := by
  have key (k : ℕ) : X ^ k ∣ v - v' := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := W.wStepAt_contract hq hv hv' ih
      rwa [← h, ← h'] at this
  ext n
  have h0 := X_pow_dvd_iff.mp (key (n + 1)) n (by lia)
  rwa [map_sub, sub_eq_zero] at h0

private lemma X_dvd_wStep {w : PowerSeries O} (hw : X ∣ w) : X ∣ W.wStep w := by
  obtain ⟨u, rfl⟩ := hw
  refine ⟨X ^ 2 + C W.a₁ * X * u + C W.a₂ * X ^ 2 * u + C W.a₃ * (X * u ^ 2) +
    C W.a₄ * X * (X * u ^ 2) + C W.a₆ * (X ^ 2 * u ^ 3), ?_⟩
  simp only [wStep, wStepAt]
  ring

private lemma wStep_contract {u v : PowerSeries O} (hu : X ∣ u) (hv : X ∣ v) {k : ℕ}
    (h : X ^ k ∣ u - v) : X ^ (k + 1) ∣ W.wStep u - W.wStep v :=
  W.wStepAt_contract dvd_rfl hu hv h

private lemma X_dvd_iterate (m : ℕ) : X ∣ (W.wStep)^[m] (0 : PowerSeries O) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply']; exact W.X_dvd_wStep ih

private lemma iterate_congr (m d : ℕ) :
    X ^ m ∣ (W.wStep)^[m + d] (0 : PowerSeries O) - (W.wStep)^[m] (0 : PowerSeries O) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact W.wStep_contract (W.X_dvd_iterate _) (W.X_dvd_iterate _) ih

/-- The power series `w(t) ∈ O⟦t⟧` describing a Weierstrass curve near the origin in the
coordinates `t = -x/y`, `w = -1/y`: the unique solution with `w ≡ t³ mod t⁴` of the
fixed-point equation `wSeries_eq` (Silverman, IV.1.1), obtained as the `t`-adic limit of
the iteration of the right-hand side starting at `0`. -/
noncomputable def wSeries : PowerSeries O :=
  PowerSeries.mk fun n ↦ coeff n ((W.wStep)^[n + 1] 0)

private lemma coeff_wSeries (n : ℕ) :
    coeff n W.wSeries = coeff n ((W.wStep)^[n + 1] 0) :=
  coeff_mk _ _

private lemma X_pow_dvd_wSeries_sub_iterate (m : ℕ) :
    X ^ m ∣ W.wSeries - (W.wStep)^[m] (0 : PowerSeries O) := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, W.coeff_wSeries, sub_eq_zero]
  have h1 := W.iterate_congr (k + 1) (m - (k + 1))
  rw [show k + 1 + (m - (k + 1)) = m by lia] at h1
  have h2 := X_pow_dvd_iff.mp h1 k (by lia)
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

private lemma X_dvd_wSeries : (X : PowerSeries O) ∣ W.wSeries := by
  have h := W.X_pow_dvd_wSeries_sub_iterate 1
  rw [pow_one] at h
  have h2 := dvd_add h (W.X_dvd_iterate 1)
  rwa [sub_add_cancel] at h2

theorem wSeries_eq_wStep : W.wSeries = W.wStep W.wSeries := by
  have hX : (X : PowerSeries O) ∣ W.wSeries := W.X_dvd_wSeries
  have key (m : ℕ) : X ^ (m + 1) ∣ W.wSeries - W.wStep W.wSeries := by
    have h1 := W.X_pow_dvd_wSeries_sub_iterate (m + 1)
    have h2 : X ^ (m + 1) ∣ (W.wStep)^[m + 1] (0 : PowerSeries O) - W.wStep W.wSeries := by
      rw [Function.iterate_succ_apply']
      exact W.wStep_contract (W.X_dvd_iterate m) hX
        (dvd_sub_comm.mp (W.X_pow_dvd_wSeries_sub_iterate m))
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  ext n
  have h := X_pow_dvd_iff.mp (key n) n (by lia)
  rwa [map_sub, sub_eq_zero] at h

private lemma X_pow_three_dvd_wStep {w : PowerSeries O} (hw : X ^ 3 ∣ w) :
    X ^ 3 ∣ W.wStep w := by
  obtain ⟨u, rfl⟩ := hw
  refine ⟨1 + C W.a₁ * X * u + C W.a₂ * X ^ 2 * u + C W.a₃ * (X ^ 3 * u ^ 2) +
    C W.a₄ * (X ^ 4 * u ^ 2) + C W.a₆ * (X ^ 6 * u ^ 3), ?_⟩
  simp only [wStep, wStepAt]
  ring

theorem X_pow_three_dvd_wSeries : (X : PowerSeries O) ^ 3 ∣ W.wSeries := by
  have h3 : X ^ 3 ∣ (W.wStep)^[3] (0 : PowerSeries O) := by
    have h0 : (X : PowerSeries O) ^ 3 ∣ 0 := dvd_zero _
    exact W.X_pow_three_dvd_wStep (W.X_pow_three_dvd_wStep (W.X_pow_three_dvd_wStep h0))
  have h := dvd_add (W.X_pow_dvd_wSeries_sub_iterate 3) h3
  rwa [sub_add_cancel] at h

@[simp]
theorem constantCoeff_wSeries : constantCoeff W.wSeries = 0 :=
  X_dvd_iff.mp (dvd_trans (dvd_pow_self X three_ne_zero) W.X_pow_three_dvd_wSeries)

theorem coeff_wSeries_of_lt {k : ℕ} (hk : k < 3) : coeff k W.wSeries = 0 :=
  X_pow_dvd_iff.mp W.X_pow_three_dvd_wSeries k hk

@[simp]
theorem coeff_wSeries_three : coeff 3 W.wSeries = 1 := by
  have h4 : X ^ 4 ∣ W.wStep W.wSeries - X ^ 3 := by
    obtain ⟨u, hu⟩ := W.X_pow_three_dvd_wSeries
    refine ⟨C W.a₁ * u + C W.a₂ * (X * u) + C W.a₃ * (X ^ 2 * u ^ 2) +
      C W.a₄ * (X ^ 3 * u ^ 2) + C W.a₆ * (X ^ 5 * u ^ 3), ?_⟩
    rw [hu]
    simp only [wStep, wStepAt]
    ring
  have h0 : coeff 3 (W.wStep W.wSeries - X ^ 3) = 0 := X_pow_dvd_iff.mp h4 3 (by lia)
  rw [map_sub, coeff_X_pow, if_pos rfl, sub_eq_zero] at h0
  rw [W.wSeries_eq_wStep, h0]

/-- The defining fixed-point equation of `wSeries`, i.e. the Weierstrass equation in the
coordinates `(t, w)`. -/
theorem wSeries_eq :
    W.wSeries = X ^ 3 + PowerSeries.C W.a₁ * X * W.wSeries +
      PowerSeries.C W.a₂ * X ^ 2 * W.wSeries + PowerSeries.C W.a₃ * W.wSeries ^ 2 +
      PowerSeries.C W.a₄ * X * W.wSeries ^ 2 + PowerSeries.C W.a₆ * W.wSeries ^ 3 :=
  W.wSeries_eq_wStep

/-- The unit part of `wSeries`: `w = t³·v` with `v(0) = 1`. -/
noncomputable def vSeries : PowerSeries O :=
  (W.X_pow_three_dvd_wSeries).choose

lemma wSeries_eq_X_pow_three_mul : W.wSeries = X ^ 3 * W.vSeries :=
  (W.X_pow_three_dvd_wSeries).choose_spec

@[simp]
lemma constantCoeff_vSeries : constantCoeff W.vSeries = 1 := by
  have h := congrArg (coeff 3) W.wSeries_eq_X_pow_three_mul
  rw [W.coeff_wSeries_three, show (3 : ℕ) = 0 + 3 from rfl,
    PowerSeries.coeff_X_pow_mul] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h.symm

/-!
### The chord construction

The slope and intercept of the chord through the points with parameters `t₁`, `t₂` on the
curve `(t, w(t))`, as power series in `O⟦t₁, t₂⟧` (variables indexed by `Unit ⊕ Unit`, as
in the formal-group-law kit).
-/

section Chord

open MvPowerSeries

-- coefficients of a one-variable series renamed into a single variable `s`
lemma coeff_rename_single {τ : Type*} [DecidableEq τ] (s : τ) (w : PowerSeries O)
    (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename (fun _ : Unit ↦ s) w) =
      if d = Finsupp.single s (d s) then PowerSeries.coeff (d s) w else 0 := by
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ ↦ s, fun _ _ _ ↦ rfl⟩ : Unit ↪ τ)
        (Finsupp.single () (d s)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := coeff_embDomain_rename (⟨fun _ ↦ s, fun _ _ _ ↦ rfl⟩ : Unit ↪ τ) w
      (Finsupp.single () (d s))
    rw [← hd] at h1
    exact h1
  · refine coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ ↦ h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp

variable (W : WeierstrassCurve O)

/-- The slope (divided difference) series `λ(t₁, t₂) = (w(t₂) - w(t₁))/(t₂ - t₁)`,
defined directly by its coefficients: the coefficient of `t₁ⁱt₂ʲ` is the coefficient of
`t^(i+j+1)` in `wSeries`. -/
noncomputable def slopeSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  fun d ↦ PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) W.wSeries

lemma coeff_slopeSeries (d : Unit ⊕ Unit →₀ ℕ) :
    MvPowerSeries.coeff d W.slopeSeries =
      PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) W.wSeries :=
  rfl

private lemma eq_single_iff (d : Unit ⊕ Unit →₀ ℕ) :
    d = Finsupp.single (Sum.inr ()) (d (Sum.inr ())) ↔ d (Sum.inl ()) = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    ext t
    match t with
    | .inl () => simpa using h
    | .inr () => simp

private lemma eq_single_iff' (d : Unit ⊕ Unit →₀ ℕ) :
    d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) ↔ d (Sum.inr ()) = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    ext t
    match t with
    | .inl () => simp
    | .inr () => simpa using h

/-- The defining property of the slope series:
`λ(t₁, t₂) · (t₂ - t₁) = w(t₂) - w(t₁)`. -/
theorem slopeSeries_mul_sub :
    W.slopeSeries * (MvPowerSeries.X (Sum.inr ()) - MvPowerSeries.X (Sum.inl ())) =
      MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries -
        MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries := by
  ext d
  set i := d (Sum.inl ()) with hi
  set j := d (Sum.inr ()) with hj
  rw [mul_sub, map_sub, map_sub,
    show (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inr ()) 1) 1 from rfl,
    show (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl ()) 1) 1 from rfl,
    MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial,
    coeff_rename_single, coeff_rename_single]
  have hsubr : 1 ≤ j → (d - Finsupp.single (Sum.inr ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) +
      (d - Finsupp.single (Sum.inr ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inr ()) + 1 = i + j := by
    intro h
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    lia
  have hsubl : 1 ≤ i → (d - Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) +
      (d - Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inr ()) + 1 = i + j := by
    intro h
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    lia
  simp only [mul_one, eq_single_iff, eq_single_iff', Finsupp.single_le_iff, coeff_slopeSeries]
  split_ifs with h1 h2 h3 h4 <;>
    grind

/-- The intercept series `ν(t₁, t₂) = w(t₁) - λ(t₁, t₂)·t₁` of the chord through the
points with parameters `t₁`, `t₂` on the curve `(t, w(t))`. -/
noncomputable def interceptSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
    W.slopeSeries * MvPowerSeries.X (Sum.inl ())

/-- The intercept series is symmetric in the two parameters. -/
theorem interceptSeries_eq :
    W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inr ()) := by
  have h := W.slopeSeries_mul_sub
  simp only [interceptSeries]
  linear_combination h

@[simp]
lemma constantCoeff_slopeSeries : constantCoeff W.slopeSeries = 0 := by
  have h : constantCoeff W.slopeSeries =
      PowerSeries.coeff ((0 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) + (0 : Unit ⊕ Unit →₀ ℕ)
        (Sum.inr ()) + 1) W.wSeries :=
    W.coeff_slopeSeries 0
  rw [h]
  exact W.coeff_wSeries_of_lt (by simp)

lemma constantCoeff_wSeries_mv : MvPowerSeries.constantCoeff W.wSeries = 0 :=
  W.constantCoeff_wSeries

@[simp]
lemma constantCoeff_interceptSeries : constantCoeff W.interceptSeries = 0 := by
  simp [interceptSeries, constantCoeff_rename, W.constantCoeff_wSeries_mv]

/-- The third-root series: the parameter `t₃(t₁, t₂)` of the third intersection point of
the chord through the points with parameters `t₁`, `t₂` with the curve `(t, w(t))`.
By Vieta applied to the cubic in `t` obtained by substituting `w = λt + ν` into the
Weierstrass equation,
`t₃ = -t₁ - t₂ - (a₁λ + a₂ν + a₃λ² + 2a₄λν + 3a₆λ²ν)/(1 + a₂λ + a₄λ² + a₆λ³)`. -/
noncomputable def thirdRootSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
    (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1

@[simp]
lemma constantCoeff_thirdRootSeries : constantCoeff W.thirdRootSeries = 0 := by
  simp [thirdRootSeries]

/-- The series `u(t) = 1 - a₁t - a₃w(t)`: minus the denominator `y` of the coordinates
`x = t/w`, `y = -1/w` of the negative of the point with parameter `t`, rescaled by `w`. -/
noncomputable def uSeries : PowerSeries O :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * W.wSeries

@[simp]
lemma constantCoeff_uSeries : PowerSeries.constantCoeff W.uSeries = 1 := by
  simp [uSeries]

lemma mul_invOfUnit_uSeries : W.uSeries * PowerSeries.invOfUnit W.uSeries 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)

lemma isUnit_uSeries : IsUnit W.uSeries :=
  IsUnit.of_mul_eq_one _ W.mul_invOfUnit_uSeries

/-- The formal inverse parameter series: the parameter `ι(t) = -t/(1 - a₁t - a₃w(t))` of
the negative of the point with parameter `t` on the curve `(t, w(t))`. -/
noncomputable def inverseSeries : PowerSeries O :=
  -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1)

@[simp]
lemma constantCoeff_inverseSeries : PowerSeries.constantCoeff W.inverseSeries = 0 := by
  simp [inverseSeries]

lemma hasSubst_inverseSeries : PowerSeries.HasSubst (W.inverseSeries : PowerSeries O) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' W.constantCoeff_inverseSeries

private lemma subst_one_eq (a : PowerSeries O) (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (1 : PowerSeries O) = 1 := by
  rw [← PowerSeries.coe_substAlgHom ha, map_one]

-- substitution along `ι` maps `invOfUnit` to `invOfUnit` of the image
private lemma subst_inverseSeries_invOfUnit {D : PowerSeries O}
    (hD : PowerSeries.constantCoeff D = 1)
    (hD' : PowerSeries.constantCoeff (PowerSeries.subst W.inverseSeries D) = 1) :
    PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) =
      PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by
  have h1 : PowerSeries.subst W.inverseSeries D *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) = 1 := by
    rw [← PowerSeries.subst_mul W.hasSubst_inverseSeries,
      PowerSeries.mul_invOfUnit _ 1 (by rw [hD]; rfl), subst_one_eq _ W.hasSubst_inverseSeries]
  have h2 : PowerSeries.subst W.inverseSeries D *
      PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hD']; rfl)
  calc PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1)
      = PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) *
        (PowerSeries.subst W.inverseSeries D *
          PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1) := by
        rw [h2, mul_one]
    _ = (PowerSeries.subst W.inverseSeries D *
          PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1)) *
        PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by ring
    _ = PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by rw [h1, one_mul]

private lemma subst_inverseSeries_wStepAt (v : PowerSeries O) :
    PowerSeries.subst W.inverseSeries (W.wStepAt X v) =
      W.wStepAt W.inverseSeries (PowerSeries.subst W.inverseSeries v) := by
  simp only [wStepAt, PowerSeries.subst_add W.hasSubst_inverseSeries,
    PowerSeries.subst_mul W.hasSubst_inverseSeries,
    PowerSeries.subst_pow W.hasSubst_inverseSeries, PowerSeries.subst_C,
    PowerSeries.subst_X W.hasSubst_inverseSeries]
  rfl

/-- Composition with the formal inverse maps `w` to `-w/u` (the `w`-coordinate of the
negative of a point). -/
theorem subst_inverseSeries_wSeries :
    PowerSeries.subst W.inverseSeries W.wSeries =
      -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
  refine W.eq_of_wStepAt_fixed (q := W.inverseSeries)
    ⟨-(PowerSeries.invOfUnit W.uSeries 1), by rw [inverseSeries]; ring⟩ ?_ ?_ ?_ ?_
  · -- `X ∣ subst ι w`
    rw [PowerSeries.X_dvd_iff]
    exact MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_inverseSeries.const
      (fun _ ↦ W.constantCoeff_inverseSeries) W.constantCoeff_wSeries
  · exact ((PowerSeries.X_dvd_iff.mpr W.constantCoeff_wSeries).mul_right _).neg_right
  · -- `w ∘ ι` solves the Weierstrass equation at `ι`
    conv_lhs => rw [W.wSeries_eq_wStep]
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl,
      W.subst_inverseSeries_wStepAt]
  · -- `-w/u` solves the Weierstrass equation at `ι`
    refine (W.isUnit_uSeries.pow 3).mul_left_cancel ?_
    have h1 := W.mul_invOfUnit_uSeries
    have h2 := W.wSeries_eq_wStep
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl, wStepAt] at h2
    simp only [wStepAt, inverseSeries, uSeries] at h1 h2 ⊢
    grobner

/-- Composition with the formal inverse maps `u` to its inverse. -/
theorem subst_inverseSeries_uSeries :
    PowerSeries.subst W.inverseSeries W.uSeries = PowerSeries.invOfUnit W.uSeries 1 := by
  refine W.isUnit_uSeries.mul_left_cancel ?_
  rw [W.mul_invOfUnit_uSeries]
  simp only [uSeries, PowerSeries.subst_sub W.hasSubst_inverseSeries,
    PowerSeries.subst_mul W.hasSubst_inverseSeries, PowerSeries.subst_C,
    PowerSeries.subst_X W.hasSubst_inverseSeries, subst_one_eq _ W.hasSubst_inverseSeries,
    W.subst_inverseSeries_wSeries]
  have h1 := W.mul_invOfUnit_uSeries
  simp only [uSeries, inverseSeries,
    show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl] at h1 ⊢
  grobner

/-- The formal inverse is an involution. -/
theorem subst_inverseSeries_self :
    PowerSeries.subst W.inverseSeries W.inverseSeries = PowerSeries.X := by
  have hinv := W.subst_inverseSeries_invOfUnit (D := W.uSeries) (by simp)
    (by rw [W.subst_inverseSeries_uSeries]
        simp [PowerSeries.constantCoeff_invOfUnit])
  have hdouble : PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 = W.uSeries := by
    have h1 : PowerSeries.invOfUnit W.uSeries 1 * W.uSeries = 1 := by
      rw [mul_comm]
      exact W.mul_invOfUnit_uSeries
    have h2 : PowerSeries.invOfUnit W.uSeries 1 *
        PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [PowerSeries.constantCoeff_invOfUnit])
    calc PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1
        = (PowerSeries.invOfUnit W.uSeries 1 * W.uSeries) *
          PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 := by rw [h1, one_mul]
      _ = W.uSeries * (PowerSeries.invOfUnit W.uSeries 1 *
          PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1) := by ring
      _ = W.uSeries := by rw [h2, mul_one]
  have hexp : PowerSeries.subst W.inverseSeries (-(PowerSeries.X *
      PowerSeries.invOfUnit W.uSeries 1)) = -(W.inverseSeries *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit W.uSeries 1)) := by
    rw [← PowerSeries.coe_substAlgHom W.hasSubst_inverseSeries, map_neg, map_mul,
      PowerSeries.coe_substAlgHom W.hasSubst_inverseSeries,
      PowerSeries.subst_X W.hasSubst_inverseSeries]
  rw [show PowerSeries.subst W.inverseSeries W.inverseSeries = -(W.inverseSeries *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit W.uSeries 1)) from hexp,
    hinv, W.subst_inverseSeries_uSeries, hdouble, inverseSeries]
  linear_combination (PowerSeries.X : PowerSeries O) * W.mul_invOfUnit_uSeries

/-- The addition series of the chord construction: `F(t₁, t₂) = ι(t₃(t₁, t₂))`, the
parameter of the sum of the points with parameters `t₁`, `t₂`. -/
noncomputable def addSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.inverseSeries

lemma hasSubst_thirdRootSeries :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ W.thirdRootSeries) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ W.constantCoeff_thirdRootSeries

@[simp]
lemma constantCoeff_addSeries :
    MvPowerSeries.constantCoeff W.addSeries = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_thirdRootSeries
    (fun _ ↦ W.constantCoeff_thirdRootSeries) W.constantCoeff_inverseSeries

/-! Swap-invariance of the chord data, giving commutativity of the formal group law. -/

lemma rename_swap_slopeSeries :
    MvPowerSeries.rename Sum.swap W.slopeSeries = W.slopeSeries := by
  ext d
  have hd : d = Finsupp.embDomain (Equiv.sumComm Unit Unit).toEmbedding
      (Finsupp.mapDomain Sum.swap d) := by
    ext t
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : (⇑(Equiv.sumComm Unit Unit).toEmbedding ∘ Sum.swap) = id := by
      ext s
      match s with
      | .inl () => rfl
      | .inr () => rfl
    rw [this, Finsupp.mapDomain_id]
  calc MvPowerSeries.coeff d (MvPowerSeries.rename Sum.swap W.slopeSeries)
      = MvPowerSeries.coeff (Finsupp.mapDomain Sum.swap d) W.slopeSeries := by
        conv_lhs => rw [hd]
        exact coeff_embDomain_rename _ _ _
    _ = MvPowerSeries.coeff d W.slopeSeries := by
        rw [W.coeff_slopeSeries, W.coeff_slopeSeries]
        have h1 : Finsupp.mapDomain Sum.swap d (Sum.inl ()) = d (Sum.inr ()) := by
          rw [show (Sum.inl () : Unit ⊕ Unit) = (Equiv.sumComm Unit Unit) (Sum.inr ()) from rfl]
          exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm Unit Unit) d _ |>.trans (by rfl)
        have h2 : Finsupp.mapDomain Sum.swap d (Sum.inr ()) = d (Sum.inl ()) := by
          rw [show (Sum.inr () : Unit ⊕ Unit) = (Equiv.sumComm Unit Unit) (Sum.inl ()) from rfl]
          exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm Unit Unit) d _ |>.trans (by rfl)
        rw [h1, h2, add_comm (d (Sum.inr ()))]

lemma rename_swap_interceptSeries :
    MvPowerSeries.rename Sum.swap W.interceptSeries = W.interceptSeries := by
  rw [interceptSeries, map_sub, map_mul, W.rename_swap_slopeSeries, rename_X, rename_rename]
  exact W.interceptSeries_eq.symm

private lemma rename_swap_invOfUnit {D : MvPowerSeries (Unit ⊕ Unit) O}
    (hD : MvPowerSeries.constantCoeff D = 1) :
    MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) =
      MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by
  have h1 : MvPowerSeries.rename Sum.swap D *
      MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) = 1 := by
    rw [← map_mul, MvPowerSeries.mul_invOfUnit D 1 (by rw [hD]; rfl), map_one]
  have h2 : MvPowerSeries.rename Sum.swap D *
      MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 =
      1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_rename, hD]; rfl)
  calc MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1)
      = MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) *
        (MvPowerSeries.rename Sum.swap D *
          MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1) := by rw [h2, mul_one]
    _ = (MvPowerSeries.rename Sum.swap D *
          MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1)) *
        MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by ring
    _ = MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by rw [h1, one_mul]

lemma rename_swap_thirdRootSeries :
    MvPowerSeries.rename Sum.swap W.thirdRootSeries = W.thirdRootSeries := by
  have hD : MvPowerSeries.constantCoeff (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) =
      1 := by
    simp
  rw [thirdRootSeries]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, rename_X,
    MvPowerSeries.rename_C, W.rename_swap_slopeSeries, W.rename_swap_interceptSeries,
    rename_swap_invOfUnit hD]
  simp only [show Sum.swap (Sum.inl () : Unit ⊕ Unit) = Sum.inr () from rfl,
    show Sum.swap (Sum.inr () : Unit ⊕ Unit) = Sum.inl () from rfl]
  ring

lemma rename_swap_addSeries :
    MvPowerSeries.rename Sum.swap W.addSeries = W.addSeries := by
  rw [addSeries, rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries (HasSubst.X_comp _)]
  congr 1
  funext u
  rw [← rename_eq_subst, W.rename_swap_thirdRootSeries]

section AddZero

/-! Specialization of the chord data at `t₂ = 0`: the slope becomes `w(t)/t`, the intercept
vanishes, and the third root becomes the formal inverse `ι(t)`. -/

lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

private lemma subst_unitR_renameL :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries) = W.wSeries := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitR]
  have hX : (fun u : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ fun _ ↦ Sum.inl () : Unit → MvPowerSeries (Unit ⊕ Unit) O) u)) =
      MvPowerSeries.X := by
    funext u
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitR]
    rfl
  rw [hX, ← MvPowerSeries.map_algebraMap_eq_subst_X]
  have : algebraMap O O = RingHom.id O := rfl
  rw [this]
  exact congrFun (congrArg _ (MvPowerSeries.map_id)) W.wSeries

private lemma subst_unitR_renameR :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries) = 0 := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitR]
  have hX : (fun u : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ fun _ ↦ Sum.inr () : Unit → MvPowerSeries (Unit ⊕ Unit) O) u)) =
      fun _ ↦ 0 := by
    funext u
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitR]
    rfl
  rw [hX]
  change MvPowerSeries.subst (0 : Unit → MvPowerSeries Unit O) W.wSeries = 0
  rw [MvPowerSeries.subst_zero_eq_C_constantCoeff]
  have hzero : MvPowerSeries.constantCoeff W.wSeries = 0 := W.constantCoeff_wSeries
  simp [hzero]

private lemma X_mul_subst_unitR_slopeSeries :
    (PowerSeries.X : PowerSeries O) *
      MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0) W.slopeSeries = W.wSeries := by
  have h := congrArg (MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O))
    W.slopeSeries_mul_sub
  rw [← MvPowerSeries.coe_substAlgHom hasSubst_unitR] at h
  simp only [map_mul, map_sub] at h
  simp only [MvPowerSeries.coe_substAlgHom hasSubst_unitR, W.subst_unitR_renameL,
    W.subst_unitR_renameR, MvPowerSeries.subst_X hasSubst_unitR] at h
  have h1 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inr ()) = 0 := rfl
  have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h1, h2] at h
  linear_combination -h

private lemma subst_unitR_interceptSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.interceptSeries = 0 := by
  rw [interceptSeries, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR, map_sub, map_mul]
  simp only [MvPowerSeries.coe_substAlgHom hasSubst_unitR, W.subst_unitR_renameL,
    MvPowerSeries.subst_X hasSubst_unitR]
  have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h2]
  linear_combination -W.X_mul_subst_unitR_slopeSeries

-- transport of `invOfUnit` along a ring homomorphism fixing the constant coefficient
private lemma ringHom_invOfUnit {O' : Type*} [CommRing O'] {σ' τ' : Type*} {F : Type*}
    [FunLike F (MvPowerSeries σ' O) (MvPowerSeries τ' O')]
    [RingHomClass F (MvPowerSeries σ' O) (MvPowerSeries τ' O')] (φ : F)
    {D : MvPowerSeries σ' O} (hD : MvPowerSeries.constantCoeff D = 1)
    (hD' : MvPowerSeries.constantCoeff (φ D) = 1) :
    φ (MvPowerSeries.invOfUnit D 1) = MvPowerSeries.invOfUnit (φ D) 1 := by
  have h1 : φ D * φ (MvPowerSeries.invOfUnit D 1) = 1 := by
    rw [← map_mul, MvPowerSeries.mul_invOfUnit D 1 (by rw [hD]; rfl), map_one]
  have h2 : φ D * MvPowerSeries.invOfUnit (φ D) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by rw [hD']; rfl)
  calc φ (MvPowerSeries.invOfUnit D 1)
      = φ (MvPowerSeries.invOfUnit D 1) * (φ D * MvPowerSeries.invOfUnit (φ D) 1) := by
        rw [h2, mul_one]
    _ = (φ D * φ (MvPowerSeries.invOfUnit D 1)) * MvPowerSeries.invOfUnit (φ D) 1 := by ring
    _ = MvPowerSeries.invOfUnit (φ D) 1 := by rw [h1, one_mul]

/-- Specializing the third-root series at `t₂ = 0` gives the formal inverse. -/
theorem subst_unitR_thirdRootSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries = W.inverseSeries := by
  set L : PowerSeries O :=
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.slopeSeries with hL
  have hXL : PowerSeries.X * L = W.wSeries := W.X_mul_subst_unitR_slopeSeries
  -- the specialized slope satisfies the `X`-cancelled Weierstrass equation
  have hLfix : L = PowerSeries.X ^ 2 + PowerSeries.C W.a₁ * PowerSeries.X * L +
      PowerSeries.C W.a₂ * PowerSeries.X ^ 2 * L + PowerSeries.C W.a₃ * PowerSeries.X * L ^ 2 +
      PowerSeries.C W.a₄ * PowerSeries.X ^ 2 * L ^ 2 +
      PowerSeries.C W.a₆ * PowerSeries.X ^ 2 * L ^ 3 := by
    refine PowerSeries.X_mul_cancel ?_
    rw [hXL]
    conv_lhs => rw [W.wSeries_eq]
    rw [← hXL]
    ring
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    have := congrArg PowerSeries.constantCoeff hLfix
    simpa [pow_two] using this
  -- push the substitution through the definition of the third root
  set D : MvPowerSeries (Unit ⊕ Unit) O := 1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
    MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3 with hD
  have hDsub : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O) D =
      1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3 := by
    rw [hD, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [map_add, map_mul, map_pow, map_one]
    rw [MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [MvPowerSeries.subst_C,
      show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl]
    rfl
  have hD1 : MvPowerSeries.constantCoeff D = 1 := by simp [hD]
  have hD1' : PowerSeries.constantCoeff
      (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) = 1 := by
    simp [hL0]
  have hInv : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.invOfUnit D 1) =
      MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) 1 := by
    have h := ringHom_invOfUnit (O' := O) (MvPowerSeries.substAlgHom hasSubst_unitR) hD1
      (by rw [MvPowerSeries.coe_substAlgHom, hDsub]; exact hD1')
    rwa [MvPowerSeries.coe_substAlgHom, hDsub] at h
  -- expand the substituted third root
  have hexp : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries = -PowerSeries.X -
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2) *
        MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
          PowerSeries.C W.a₆ * L ^ 3) 1 := by
    rw [thirdRootSeries, ← hD, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [MvPowerSeries.subst_C, MvPowerSeries.subst_X hasSubst_unitR, hInv,
      W.subst_unitR_interceptSeries,
      show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl]
    have h1 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
        (Sum.inr ()) = 0 := rfl
    have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
        (Sum.inl ()) = PowerSeries.X := rfl
    rw [h1, h2]
    ring
  rw [hexp]
  -- compare with `ι = -X·u⁻¹` after multiplying by the units `u` and `D̃`
  set d : PowerSeries O := MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L +
    PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) 1 with hd
  have hUnit2 : (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * d = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by exact_mod_cast hD1')
  have hUnit1 := W.mul_invOfUnit_uSeries
  clear_value L d
  refine (W.isUnit_uSeries.mul (IsUnit.of_mul_eq_one _ hUnit2)).mul_left_cancel ?_
  rw [inverseSeries]
  simp only [uSeries] at hUnit1 ⊢
  rw [← hXL] at hUnit1 ⊢
  linear_combination ((1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * PowerSeries.X) * hUnit1 -
    ((1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * (PowerSeries.X * L)) *
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2)) * hUnit2 -
    (PowerSeries.C W.a₁ + PowerSeries.C W.a₃ * L) * hLfix

/-- Adding the zero point does nothing: specialization of the addition series at `t₂ = 0`
is the identity. -/
theorem subst_unitR_addSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.addSeries = PowerSeries.X := by
  rw [addSeries, MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries hasSubst_unitR]
  have h : (fun _ : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries) = fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O) := by
    funext u
    exact W.subst_unitR_thirdRootSeries
  rw [h]
  exact W.subst_inverseSeries_self

private lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

/-- Adding the zero point on the left does nothing either, by commutativity. -/
theorem subst_unitL_addSeries :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.addSeries = PowerSeries.X := by
  conv_lhs => rw [← W.rename_swap_addSeries]
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitL]
  have h : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ Sum.swap : Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit) O) s)) =
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O) := by
    funext s
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitL]
    match s with
    | .inl () => rfl
    | .inr () => rfl
  rw [h]
  exact W.subst_unitR_addSeries

/-- Extract a linear coefficient from an axis substitution: if substituting `X` at `s₀` and
`0` at the other variable turns `f` into `X`, the linear coefficient of `f` at `s₀` is `1`. -/
private lemma coeff_single_eq_one_of_subst_eq_X {f : MvPowerSeries (Unit ⊕ Unit) O}
    {s₀ : Unit ⊕ Unit} {fam : Unit ⊕ Unit → MvPowerSeries Unit O}
    (hfam₀ : fam s₀ = MvPowerSeries.X ()) (hfam : ∀ s ≠ s₀, fam s = 0)
    (hsubst : MvPowerSeries.subst fam f = PowerSeries.X) :
    MvPowerSeries.coeff (Finsupp.single s₀ 1) f = 1 := by
  have hS : MvPowerSeries.HasSubst fam := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
    rcases eq_or_ne s s₀ with rfl | h
    · rw [hfam₀]
      exact MvPowerSeries.constantCoeff_X ()
    · rw [hfam s h, map_zero]
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single () 1)) hsubst
  rw [MvPowerSeries.coeff_subst hS, show (PowerSeries.X : PowerSeries O) =
    MvPowerSeries.X () from rfl, MvPowerSeries.coeff_X, if_pos rfl] at h
  rw [finsum_eq_single _ (Finsupp.single s₀ 1) (fun d hd ↦ ?_)] at h
  · rwa [Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀, pow_one,
      MvPowerSeries.coeff_X, if_pos rfl, smul_eq_mul, mul_one] at h
  · rcases Classical.em (∃ s ≠ s₀, d s ≠ 0) with ⟨s, hs, hds⟩ | hd0
    · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds)
        (by rw [hfam s hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at hd0
      have hd' : d = Finsupp.single s₀ (d s₀) := Finsupp.ext fun u ↦ by
        rcases eq_or_ne u s₀ with rfl | hu
        · rw [Finsupp.single_eq_same]
        · simp [hd0 u hu, Ne.symm hu]
      have hne1 : d s₀ ≠ 1 := fun h1 ↦ hd (by rw [hd', h1])
      rw [hd', Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀,
        MvPowerSeries.X_pow_eq () (d s₀), MvPowerSeries.coeff_monomial,
        if_neg (by simpa using fun h ↦ absurd h.symm hne1), smul_zero]

/-- The linear coefficient of the addition series in the first variable is `1`. -/
theorem coeff_single_inl_addSeries :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1) W.addSeries = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · exact absurd rfl h
      · rfl)
    W.subst_unitR_addSeries

/-- The linear coefficient of the addition series in the second variable is `1`. -/
theorem coeff_single_inr_addSeries :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr ()) 1) W.addSeries = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · rfl
      · exact absurd rfl h)
    W.subst_unitL_addSeries

private lemma degree_two_var (d : Unit ⊕ Unit →₀ ℕ) :
    d.degree = d (Sum.inl ()) + d (Sum.inr ()) := by
  conv_lhs => rw [show d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) +
    Finsupp.single (Sum.inr ()) (d (Sum.inr ())) from Finsupp.ext fun s ↦ by
      rcases s with u | u <;> simp]
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- Below total degree `2`, the addition series agrees with `t₁ + t₂`: the formal group
law is `F(t₁, t₂) = t₁ + t₂ + (higher order)`. -/
theorem coeff_addSeries_sub_of_degree_lt {d : Unit ⊕ Unit →₀ ℕ} (hd : d.degree < 2) :
    MvPowerSeries.coeff d (W.addSeries - MvPowerSeries.X (Sum.inl ()) -
      MvPowerSeries.X (Sum.inr ())) = 0 := by
  rw [degree_two_var] at hd
  simp only [map_sub, MvPowerSeries.coeff_X]
  have hcase : d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 1 := by lia
  have hext : ∀ a b, d (Sum.inl ()) = a → d (Sum.inr ()) = b →
      d = Finsupp.single (Sum.inl ()) a + Finsupp.single (Sum.inr ()) b := fun a b ha hb ↦
    Finsupp.ext fun s ↦ by rcases s with u | u <;> simp [← ha, ← hb]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [show d = _ from hext _ _ h1 h2] <;>
    simp [show MvPowerSeries.coeff (0 : Unit ⊕ Unit →₀ ℕ) W.addSeries =
        MvPowerSeries.constantCoeff W.addSeries from rfl, W.constantCoeff_addSeries,
      W.coeff_single_inl_addSeries, W.coeff_single_inr_addSeries,
      Finsupp.single_eq_single_iff,
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inl ()) 1),
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inr ()) 1)]

end AddZero

section Naturality

/-! ### Naturality of the chord construction under coefficient ring maps

Every ingredient of the chord construction commutes with base change along a ring
homomorphism `φ : O →+* O'`. This is the reduction engine for associativity: it transports
identities from the universal Weierstrass curve over `ℤ[A₁, …, A₆]` to any curve.
-/

variable {O' : Type*} [CommRing O'] (φ : O →+* O')

theorem map_wSeries : PowerSeries.map φ W.wSeries = (W.map φ).wSeries := by
  refine (W.map φ).eq_of_wStepAt_fixed (q := X) dvd_rfl ?_ ?_ ?_ ((W.map φ).wSeries_eq_wStep)
  · rw [PowerSeries.X_dvd_iff, show PowerSeries.constantCoeff (PowerSeries.map φ W.wSeries) =
      φ (PowerSeries.constantCoeff W.wSeries) from rfl, W.constantCoeff_wSeries, map_zero]
  · exact PowerSeries.X_dvd_iff.mpr (W.map φ).constantCoeff_wSeries
  · conv_lhs => rw [W.wSeries_eq_wStep]
    simp only [wStep, wStepAt, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

theorem map_slopeSeries :
    MvPowerSeries.map φ W.slopeSeries = (W.map φ).slopeSeries := by
  ext d
  rw [MvPowerSeries.coeff_map, W.coeff_slopeSeries, (W.map φ).coeff_slopeSeries,
    ← W.map_wSeries φ, PowerSeries.coeff_map]

theorem map_interceptSeries :
    MvPowerSeries.map φ W.interceptSeries = (W.map φ).interceptSeries := by
  simp only [interceptSeries, map_sub, map_mul, ← MvPowerSeries.rename_map,
    MvPowerSeries.map_X, W.map_slopeSeries φ]
  rw [show MvPowerSeries.map φ (W.wSeries : MvPowerSeries Unit O) =
    ((W.map φ).wSeries : MvPowerSeries Unit O') from W.map_wSeries φ]

theorem map_uSeries : PowerSeries.map φ W.uSeries = (W.map φ).uSeries := by
  simp only [uSeries, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    W.map_wSeries φ, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]

theorem map_thirdRootSeries :
    MvPowerSeries.map φ W.thirdRootSeries = (W.map φ).thirdRootSeries := by
  have hinv : MvPowerSeries.map φ (MvPowerSeries.invOfUnit
      (1 + MvPowerSeries.C W.a₂ * W.slopeSeries + MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1) =
      MvPowerSeries.invOfUnit
      (1 + MvPowerSeries.C (W.map φ).a₂ * (W.map φ).slopeSeries +
        MvPowerSeries.C (W.map φ).a₄ * (W.map φ).slopeSeries ^ 2 +
        MvPowerSeries.C (W.map φ).a₆ * (W.map φ).slopeSeries ^ 3) 1 := by
    have h := ringHom_invOfUnit (MvPowerSeries.map φ)
      (D := 1 + MvPowerSeries.C W.a₂ * W.slopeSeries + MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) (by simp) (by simp)
    rw [h]
    congr 1
    simp only [map_add, map_one, map_mul, map_pow, MvPowerSeries.map_C, W.map_slopeSeries φ,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  simp only [thirdRootSeries, map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat,
    MvPowerSeries.map_X, MvPowerSeries.map_C, W.map_slopeSeries φ, W.map_interceptSeries φ,
    hinv, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

theorem map_inverseSeries :
    PowerSeries.map φ W.inverseSeries = (W.map φ).inverseSeries := by
  simp only [inverseSeries, PowerSeries.invOfUnit]
  have hD' : MvPowerSeries.constantCoeff (PowerSeries.map φ W.uSeries) = 1 := by
    rw [show (PowerSeries.map φ W.uSeries : PowerSeries O') = (W.map φ).uSeries
      from W.map_uSeries φ]
    exact (W.map φ).constantCoeff_uSeries
  have h := ringHom_invOfUnit (PowerSeries.map φ) (σ' := Unit) (τ' := Unit) (D := W.uSeries)
    (by exact W.constantCoeff_uSeries) hD'
  rw [map_neg, map_mul, PowerSeries.map_X, h, W.map_uSeries φ]

theorem map_addSeries :
    MvPowerSeries.map φ W.addSeries = (W.map φ).addSeries := by
  rw [addSeries, MvPowerSeries.map_subst W.hasSubst_thirdRootSeries, addSeries]
  congr 1
  · funext u
    exact W.map_thirdRootSeries φ
  · exact W.map_inverseSeries φ

end Naturality

lemma hasSubst_assocLeftFam_addSeries :
    MvPowerSeries.HasSubst (assocLeftFam (fun _ : Unit ↦ W.addSeries)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact MvPowerSeries.constantCoeff_subst_eq_zero (FormalGroupLaw.hasSubst_emb12 (O := O))
      (by rintro (j | j) <;> simp) W.constantCoeff_addSeries
  · simp [assocLeftFam]

lemma hasSubst_assocRightFam_addSeries :
    MvPowerSeries.HasSubst (assocRightFam (fun _ : Unit ↦ W.addSeries)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp [assocRightFam]
  · exact MvPowerSeries.constantCoeff_subst_eq_zero (FormalGroupLaw.hasSubst_emb23 (O := O))
      (by rintro (j | j) <;> simp) W.constantCoeff_addSeries

section Naturality

variable {O' : Type*} [CommRing O'] (φ : O →+* O')

lemma map_assocLeftFam_addSeries :
    (fun s ↦ MvPowerSeries.map φ (assocLeftFam (fun _ : Unit ↦ W.addSeries) s)) =
      assocLeftFam (fun _ : Unit ↦ (W.map φ).addSeries) := by
  funext s
  match s with
  | .inl j =>
    simp only [assocLeftFam, Sum.elim_inl,
      MvPowerSeries.map_subst (FormalGroupLaw.hasSubst_emb12 (O := O)), W.map_addSeries φ]
    congr 1
    funext t
    rcases t with t | t <;> simp [MvPowerSeries.map_X]
  | .inr j => simp [assocLeftFam, MvPowerSeries.map_X]

lemma map_assocRightFam_addSeries :
    (fun s ↦ MvPowerSeries.map φ (assocRightFam (fun _ : Unit ↦ W.addSeries) s)) =
      assocRightFam (fun _ : Unit ↦ (W.map φ).addSeries) := by
  funext s
  match s with
  | .inl j => simp [assocRightFam, MvPowerSeries.map_X]
  | .inr j =>
    simp only [assocRightFam, Sum.elim_inr,
      MvPowerSeries.map_subst (FormalGroupLaw.hasSubst_emb23 (O := O)), W.map_addSeries φ]
    congr 1
    funext t
    rcases t with t | t <;> simp [MvPowerSeries.map_X]

end Naturality

end Chord
end wSeries
end WeierstrassCurve

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean -/


/-!
# The chord computes the group law, and the third intersection point lies on the chord

Working over a field (`FieldChord`), the chord/tangent construction on `(t, w(t))` computes the
addition of points; then, over a general coefficient ring, the third intersection point of the
line through two points lies on the chord (the `OnLine` machinery, via the `Pair` and
`SingleIota` parameter specializations). This is the geometric input to the associativity of the
formal group law, assembled in `EllipticCurves.WeierstrassFormalGroup.GroupLaw`.
-/

section

open ChabautyColeman PowerSeries IsDedekindDomain

namespace WeierstrassCurve

section wSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)

section Chord

open MvPowerSeries

section FieldChord

/-! ### The chord construction computes the group law, at the level of field identities -/

variable {F : Type*} [Field F] (WF : WeierstrassCurve F)

private lemma chord_x_ne {q₁ q₂ w₁ w₂ : F} (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) : q₁ / w₁ ≠ q₂ / w₂ := by
  intro h
  apply hx
  field_simp at h
  linear_combination h

/-- The parametrized point `(q/w, -1/w)` is nonsingular whenever `(q, w)` satisfies the
Weierstrass equation in the `(t, w)`-chart and the discriminant does not vanish. -/
lemma chord_point_nonsingular {q w : F}
    (hw : w = q ^ 3 + WF.a₁ * q * w + WF.a₂ * q ^ 2 * w + WF.a₃ * w ^ 2 +
      WF.a₄ * q * w ^ 2 + WF.a₆ * w ^ 3)
    (hw0 : w ≠ 0) (hΔ : WF.Δ ≠ 0) :
    WF.toAffine.Nonsingular (q / w) (-1 / w) := by
  refine (WF.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  rw [Affine.equation_iff]
  field_simp
  linear_combination hw

variable [DecidableEq F]

private lemma chord_addX_addY {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + WF.a₁ * q₁ * w₁ + WF.a₂ * q₁ ^ 2 * w₁ + WF.a₃ * w₁ ^ 2 +
      WF.a₄ * q₁ * w₁ ^ 2 + WF.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + WF.a₁ * q₂ * w₂ + WF.a₂ * q₂ ^ 2 * w₂ + WF.a₃ * w₂ ^ 2 +
      WF.a₄ * q₂ * w₂ ^ 2 + WF.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(WF.a₁ * Λ + WF.a₂ * N + WF.a₃ * Λ ^ 2 + 2 * WF.a₄ * Λ * N + 3 * WF.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) :
    T₃ / wT = WF.toAffine.addX (q₁ / w₁) (q₂ / w₂)
        (WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) ∧
      (1 - WF.a₁ * T₃ - WF.a₃ * wT) / wT =
        WF.toAffine.addY (q₁ / w₁) (q₂ / w₂) (-1 / w₁)
          (WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) := by
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hne : q₁ / w₁ - q₂ / w₂ ≠ 0 := sub_ne_zero.mpr hxq
  have hline₁ : w₁ = Λ * q₁ + N := by linear_combination -hN
  have hline₂ : w₂ = Λ * q₂ + N := by linear_combination -hN - hslope
  have hqw : q₁ * w₂ - q₂ * w₁ = N * (q₁ - q₂) := by
    linear_combination q₁ * hline₂ - q₂ * hline₁
  have hN0 : N ≠ 0 := fun h ↦ hx (by rw [hqw, h, zero_mul])
  have hℓ : WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂) = Λ / N := by
    rw [Affine.slope_of_X_ne hxq, div_eq_div_iff (sub_ne_zero.mpr hxq) hN0]
    field_simp
    linear_combination (w₂ - Λ * q₂) * hline₁ - w₁ * hline₂ + Λ * q₂ * hline₁
  have hq12 : q₁ - q₂ ≠ 0 := by
    intro h
    apply hx
    rw [hqw, h, mul_zero]
  rw [hℓ]
  set AA := 1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3 with hAA2
  have hCub₁ : -N + AA*q₁^3 + WF.a₃*N^2 + WF.a₆*N^3 - Λ*q₁ + Λ*WF.a₁*q₁^2 + N*WF.a₁*q₁
    + N*WF.a₂*q₁^2 + WF.a₃*Λ^2*q₁^2 + WF.a₄*q₁*N^2 + 2*Λ*N*WF.a₃*q₁ + 2*Λ*N*WF.a₄*q₁^2
    + 3*Λ*WF.a₆*q₁*N^2 + 3*N*WF.a₆*Λ^2*q₁^2 = 0 := by
    linear_combination -hw₁ + (1 + w₁*(-WF.a₃ - N*WF.a₆ - WF.a₄*q₁ - Λ*WF.a₆*q₁) - N*WF.a₃
      - WF.a₁*q₁ - WF.a₂*q₁^2 - WF.a₆*N^2 - WF.a₆*w₁^2 - Λ*WF.a₃*q₁ - Λ*WF.a₄*q₁^2 - N*WF.a₄*q₁
      - WF.a₆*Λ^2*q₁^2 - 2*Λ*N*WF.a₆*q₁) * hline₁ + (q₁^3) * hAA2
  have hCub₂ : -N + AA*q₂^3 + WF.a₃*N^2 + WF.a₆*N^3 - Λ*q₂ + Λ*WF.a₁*q₂^2 + N*WF.a₁*q₂
    + N*WF.a₂*q₂^2 + WF.a₃*Λ^2*q₂^2 + WF.a₄*q₂*N^2 + 2*Λ*N*WF.a₃*q₂ + 2*Λ*N*WF.a₄*q₂^2
    + 3*Λ*WF.a₆*q₂*N^2 + 3*N*WF.a₆*Λ^2*q₂^2 = 0 := by
    linear_combination -hw₂ + (1 + w₂*(-WF.a₃ - N*WF.a₆ - WF.a₄*q₂ - Λ*WF.a₆*q₂) - N*WF.a₃
      - WF.a₁*q₂ - WF.a₂*q₂^2 - WF.a₆*N^2 - WF.a₆*w₂^2 - Λ*WF.a₃*q₂ - Λ*WF.a₄*q₂^2 - N*WF.a₄*q₂
      - WF.a₆*Λ^2*q₂^2 - 2*Λ*N*WF.a₆*q₂) * hline₂ + (q₂^3) * hAA2
  clear_value AA
  constructor
  · rw [Affine.addX]
    field_simp
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
    linear_combination (AA^3*(w₂*N^2*q₁^2 - w₁*N^2*q₂^2 + q₁*q₂*w₁*N^2 + q₂*w₁*w₂*Λ^2
      - q₁*q₂*w₂*N^2 - q₁*w₁*w₂*Λ^2 + WF.a₂*q₁*w₁*w₂*N^2 - WF.a₂*q₂*w₁*w₂*N^2
      + Λ*N*WF.a₁*q₂*w₁*w₂ - Λ*N*WF.a₁*q₁*w₁*w₂)) * hwT +
    (AA^3*(-N^3*q₂^2 + q₁*q₂*N^3 + N*q₂*w₂*Λ^2 + T₃*q₁*w₂*N^2 + T₃*q₂*w₂*Λ^3 + WF.a₂*q₁*w₂*N^3
      - Λ*T₃*N^2*q₂^2 - N*q₁*w₂*Λ^2 - T₃*q₁*w₂*Λ^3 - T₃*q₂*w₂*N^2 - WF.a₂*q₂*w₂*N^3
      + Λ*T₃*q₁*q₂*N^2 + Λ*WF.a₁*q₂*w₂*N^2 - Λ*WF.a₁*q₁*w₂*N^2 + Λ*T₃*WF.a₂*q₁*w₂*N^2
      + N*T₃*WF.a₁*q₂*w₂*Λ^2 - Λ*T₃*WF.a₂*q₂*w₂*N^2 - N*T₃*WF.a₁*q₁*w₂*Λ^2)) * hline₁ +
    (AA^3*(N^3*q₁^2 + T₃*q₁*N^3 + WF.a₂*q₁*N^4 + q₂*Λ^2*N^2 - N*Λ^3*q₁^2 - T₃*q₂*N^3
      - T₃*Λ^4*q₁^2 - WF.a₂*q₂*N^4 - q₁*q₂*N^3 - q₁*Λ^2*N^2 + Λ*WF.a₁*q₂*N^3 + Λ*WF.a₂*N^3*q₁^2
      + N*T₃*q₂*Λ^3 + N*q₁*q₂*Λ^3 + T₃*q₁*q₂*Λ^4 - Λ*WF.a₁*q₁*N^3 - N*T₃*q₁*Λ^3
      - WF.a₁*Λ^2*N^2*q₁^2 + 2*Λ*T₃*N^2*q₁^2 + Λ*T₃*WF.a₂*q₁*N^3 + T₃*WF.a₁*q₂*Λ^2*N^2
      + T₃*WF.a₂*Λ^2*N^2*q₁^2 + WF.a₁*q₁*q₂*Λ^2*N^2 - Λ*T₃*WF.a₂*q₂*N^3 - Λ*WF.a₂*q₁*q₂*N^3
      - N*T₃*WF.a₁*Λ^3*q₁^2 - T₃*WF.a₁*q₁*Λ^2*N^2 - 2*Λ*T₃*q₁*q₂*N^2 + N*T₃*WF.a₁*q₁*q₂*Λ^3
      - T₃*WF.a₂*q₁*q₂*Λ^2*N^2)) * hline₂ +
    (AA^2*(q₁*N^4 - q₂*N^4 + N*Λ^4*q₂^2 + q₁*Λ^5*q₂^2 + q₂*Λ^3*N^2 - N*Λ^4*q₁^2 - q₁*Λ^3*N^2
      - q₂*Λ^5*q₁^2 - 2*Λ*N^3*q₂^2 + 2*Λ*N^3*q₁^2 + Λ*WF.a₂*q₁*N^4 + WF.a₁*q₂*Λ^2*N^3
      + WF.a₁*Λ^3*N^2*q₂^2 + WF.a₂*Λ^2*N^3*q₁^2 - Λ*WF.a₂*q₂*N^4 - WF.a₁*q₁*Λ^2*N^3
      - WF.a₁*Λ^3*N^2*q₁^2 - WF.a₂*Λ^2*N^3*q₂^2 - 3*q₁*Λ^2*N^2*q₂^2 + 3*q₂*Λ^2*N^2*q₁^2
      + N*WF.a₁*q₁*Λ^4*q₂^2 + WF.a₂*q₂*Λ^3*N^2*q₁^2 - N*WF.a₁*q₂*Λ^4*q₁^2
      - WF.a₂*q₁*Λ^3*N^2*q₂^2)) * hT₃ +
    (AA*(AA*N*Λ^4 + AA*q₂*Λ^5 - 2*AA*Λ*N^3 + AA*WF.a₁*Λ^3*N^2 - AA*WF.a₂*Λ^2*N^3
      - 3*AA*q₂*Λ^2*N^2 + AA*N*WF.a₁*q₂*Λ^4 - AA*WF.a₂*q₂*Λ^3*N^2)) * hCub₁ +
    (-N*AA^2*Λ^4 - q₁*AA^2*Λ^5 + 2*Λ*AA^2*N^3 + WF.a₂*AA^2*Λ^2*N^3 - WF.a₁*AA^2*Λ^3*N^2
      + 3*q₁*AA^2*Λ^2*N^2 + WF.a₂*q₁*AA^2*Λ^3*N^2 - N*WF.a₁*q₁*AA^2*Λ^4) * hCub₂ +
    (AA^2*(WF.a₂*q₁*N^5 + q₂*Λ^2*N^3 - WF.a₂*q₂*N^5 - q₁*Λ^2*N^3 + Λ*WF.a₁*q₂*N^4
      - Λ*WF.a₁*q₁*N^4)) * hAA2
  · rw [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
    field_simp
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
    linear_combination (AA^3*(q₂*w₂*N^3 - q₁*w₂*N^3 + Λ*w₁*N^2*q₂^2 + WF.a₁*w₁*N^3*q₂^2
      + q₁*w₁*w₂*Λ^3 - WF.a₁*w₂*N^3*q₁^2 - q₂*w₁*w₂*Λ^3 - 2*Λ*w₂*N^2*q₁^2 + WF.a₁*q₁*q₂*w₂*N^3
      - Λ*q₁*q₂*w₁*N^2 - WF.a₁*q₁*q₂*w₁*N^3 + 2*Λ*q₁*q₂*w₂*N^2 + Λ*WF.a₂*q₂*w₁*w₂*N^2
      + Λ*q₁*w₁*w₂*N^2*WF.a₁^2 + WF.a₁*WF.a₂*q₂*w₁*w₂*N^3 - Λ*WF.a₂*q₁*w₁*w₂*N^2
      - Λ*q₂*w₁*w₂*N^2*WF.a₁^2 - WF.a₁*WF.a₂*q₁*w₁*w₂*N^3 - 2*N*WF.a₁*q₂*w₁*w₂*Λ^2
      + 2*N*WF.a₁*q₁*w₁*w₂*Λ^2)) * hwT +
    (AA^3*(Λ*N^3*q₂^2 + WF.a₁*N^4*q₂^2 + q₁*w₂*N^3 - q₂*w₂*N^3 + N*q₁*w₂*Λ^3 + T₃*q₁*w₂*Λ^4
      + T₃*Λ^2*N^2*q₂^2 - Λ*q₁*q₂*N^3 - N*q₂*w₂*Λ^3 - T₃*q₂*w₂*Λ^4 - WF.a₁*q₁*q₂*N^4
      + Λ*T₃*WF.a₁*N^3*q₂^2 + Λ*WF.a₂*q₂*w₂*N^3 + Λ*q₁*w₂*N^3*WF.a₁^2 + T₃*WF.a₁*q₂*w₂*N^3
      + WF.a₁*WF.a₂*q₂*w₂*N^4 - Λ*WF.a₂*q₁*w₂*N^3 - Λ*q₂*w₂*N^3*WF.a₁^2 - T₃*WF.a₁*q₁*w₂*N^3
      - T₃*q₁*q₂*Λ^2*N^2 - WF.a₁*WF.a₂*q₁*w₂*N^4 - 2*WF.a₁*q₂*w₂*Λ^2*N^2 + 2*WF.a₁*q₁*w₂*Λ^2*N^2
      + T₃*WF.a₂*q₂*w₂*Λ^2*N^2 + T₃*q₁*w₂*Λ^2*N^2*WF.a₁^2 - Λ*T₃*WF.a₁*q₁*q₂*N^3
      - T₃*WF.a₂*q₁*w₂*Λ^2*N^2 - T₃*q₂*w₂*Λ^2*N^2*WF.a₁^2 - 2*N*T₃*WF.a₁*q₂*w₂*Λ^3
      + 2*N*T₃*WF.a₁*q₁*w₂*Λ^3 + Λ*T₃*WF.a₁*WF.a₂*q₂*w₂*N^3
      - Λ*T₃*WF.a₁*WF.a₂*q₁*w₂*N^3)) * hline₁ +
    (AA^3*(N*Λ^4*q₁^2 + T₃*Λ^5*q₁^2 + q₁*Λ^3*N^2 - Λ*N^3*q₁^2 - WF.a₁*N^4*q₁^2 - q₂*Λ^3*N^2
      + Λ*T₃*q₂*N^3 + Λ*WF.a₂*q₂*N^4 + Λ*q₁*q₂*N^3 + Λ*q₁*N^4*WF.a₁^2 + N*T₃*q₁*Λ^4
      + T₃*WF.a₁*q₂*N^4 + WF.a₁*WF.a₂*q₂*N^5 + WF.a₁*q₁*q₂*N^4 + Λ^2*N^3*WF.a₁^2*q₁^2
      - Λ*T₃*q₁*N^3 - Λ*WF.a₂*q₁*N^4 - Λ*q₂*N^4*WF.a₁^2 - N*T₃*q₂*Λ^4 - N*q₁*q₂*Λ^4
      - T₃*WF.a₁*q₁*N^4 - T₃*q₁*q₂*Λ^5 - WF.a₁*WF.a₂*q₁*N^5 - WF.a₂*Λ^2*N^3*q₁^2
      - 2*T₃*Λ^2*N^2*q₁^2 - 2*WF.a₁*q₂*Λ^2*N^3 + 2*WF.a₁*q₁*Λ^2*N^3 + 2*WF.a₁*Λ^3*N^2*q₁^2
      + T₃*WF.a₂*q₂*Λ^2*N^3 + T₃*q₁*Λ^2*N^3*WF.a₁^2 + T₃*Λ^3*N^2*WF.a₁^2*q₁^2
      + WF.a₂*q₁*q₂*Λ^2*N^3 - Λ*WF.a₁*WF.a₂*N^4*q₁^2 - T₃*WF.a₂*q₁*Λ^2*N^3
      - T₃*WF.a₂*Λ^3*N^2*q₁^2 - T₃*q₂*Λ^2*N^3*WF.a₁^2 - q₁*q₂*Λ^2*N^3*WF.a₁^2
      - 2*Λ*T₃*WF.a₁*N^3*q₁^2 - 2*T₃*WF.a₁*q₂*Λ^3*N^2 - 2*WF.a₁*q₁*q₂*Λ^3*N^2
      + 2*N*T₃*WF.a₁*Λ^4*q₁^2 + 2*T₃*WF.a₁*q₁*Λ^3*N^2 + 2*T₃*q₁*q₂*Λ^2*N^2
      + Λ*T₃*WF.a₁*WF.a₂*q₂*N^4 + Λ*WF.a₁*WF.a₂*q₁*q₂*N^4 + T₃*WF.a₂*q₁*q₂*Λ^3*N^2
      - Λ*T₃*WF.a₁*WF.a₂*q₁*N^4 - T₃*WF.a₁*WF.a₂*Λ^2*N^3*q₁^2 - T₃*q₁*q₂*Λ^3*N^2*WF.a₁^2
      - 2*N*T₃*WF.a₁*q₁*q₂*Λ^4 + 2*Λ*T₃*WF.a₁*q₁*q₂*N^3 + T₃*WF.a₁*WF.a₂*q₁*q₂*Λ^2*N^3)) * hline₂ +
    (AA^2*(Λ*q₂*N^4 + N*Λ^5*q₁^2 + WF.a₁*q₂*N^5 + q₁*Λ^4*N^2 + q₂*Λ^6*q₁^2 - Λ*q₁*N^4
      - N*Λ^5*q₂^2 - WF.a₁*q₁*N^5 - q₁*Λ^6*q₂^2 - q₂*Λ^4*N^2 - 2*Λ^2*N^3*q₁^2 + 2*Λ^2*N^3*q₂^2
      + WF.a₂*q₂*Λ^2*N^4 + WF.a₂*Λ^3*N^3*q₂^2 + q₁*Λ^2*N^4*WF.a₁^2 + Λ^3*N^3*WF.a₁^2*q₁^2
      - WF.a₂*q₁*Λ^2*N^4 - WF.a₂*Λ^3*N^3*q₁^2 - q₂*Λ^2*N^4*WF.a₁^2 - Λ^3*N^3*WF.a₁^2*q₂^2
      - 3*q₂*Λ^3*N^2*q₁^2 - 2*Λ*WF.a₁*N^4*q₁^2 - 2*WF.a₁*q₂*Λ^3*N^3 - 2*WF.a₁*Λ^4*N^2*q₂^2
      + 2*Λ*WF.a₁*N^4*q₂^2 + 2*WF.a₁*q₁*Λ^3*N^3 + 2*WF.a₁*Λ^4*N^2*q₁^2 + 3*q₁*Λ^3*N^2*q₂^2
      + Λ*WF.a₁*WF.a₂*q₂*N^5 + WF.a₁*WF.a₂*Λ^2*N^4*q₂^2 + WF.a₂*q₁*Λ^4*N^2*q₂^2
      + q₂*Λ^4*N^2*WF.a₁^2*q₁^2 - Λ*WF.a₁*WF.a₂*q₁*N^5 - WF.a₁*WF.a₂*Λ^2*N^4*q₁^2
      - WF.a₂*q₂*Λ^4*N^2*q₁^2 - q₁*Λ^4*N^2*WF.a₁^2*q₂^2 - 3*WF.a₁*q₂*Λ^2*N^3*q₁^2
      - 2*N*WF.a₁*q₁*Λ^5*q₂^2 + 2*N*WF.a₁*q₂*Λ^5*q₁^2 + 3*WF.a₁*q₁*Λ^2*N^3*q₂^2
      + WF.a₁*WF.a₂*q₁*Λ^3*N^3*q₂^2 - WF.a₁*WF.a₂*q₂*Λ^3*N^3*q₁^2)) * hT₃ +
    (AA*(-AA*N*Λ^5 - AA*q₂*Λ^6 + 2*AA*Λ^2*N^3 + AA*WF.a₂*Λ^3*N^3 - AA*Λ^3*N^3*WF.a₁^2
      - 2*AA*WF.a₁*Λ^4*N^2 + 2*AA*Λ*WF.a₁*N^4 + 3*AA*q₂*Λ^3*N^2 + AA*WF.a₁*WF.a₂*Λ^2*N^4
      + AA*WF.a₂*q₂*Λ^4*N^2 - AA*q₂*Λ^4*N^2*WF.a₁^2 - 2*AA*N*WF.a₁*q₂*Λ^5
      + 3*AA*WF.a₁*q₂*Λ^2*N^3 + AA*WF.a₁*WF.a₂*q₂*Λ^3*N^3)) * hCub₁ +
    (N*AA^2*Λ^5 + q₁*AA^2*Λ^6 - 2*AA^2*Λ^2*N^3 + AA^2*Λ^3*N^3*WF.a₁^2 - WF.a₂*AA^2*Λ^3*N^3
      - 3*q₁*AA^2*Λ^3*N^2 - 2*Λ*WF.a₁*AA^2*N^4 + 2*WF.a₁*AA^2*Λ^4*N^2 + q₁*AA^2*Λ^4*N^2*WF.a₁^2
      - WF.a₁*WF.a₂*AA^2*Λ^2*N^4 - WF.a₂*q₁*AA^2*Λ^4*N^2 - 3*WF.a₁*q₁*AA^2*Λ^2*N^3
      + 2*N*WF.a₁*q₁*AA^2*Λ^5 - WF.a₁*WF.a₂*q₁*AA^2*Λ^3*N^3) * hCub₂ +
    (AA^2*(q₁*Λ^3*N^3 - q₂*Λ^3*N^3 + Λ*WF.a₂*q₂*N^5 + Λ*q₁*N^5*WF.a₁^2 + WF.a₁*WF.a₂*q₂*N^6
      - Λ*WF.a₂*q₁*N^5 - Λ*q₂*N^5*WF.a₁^2 - WF.a₁*WF.a₂*q₁*N^6 - 2*WF.a₁*q₂*Λ^2*N^4
      + 2*WF.a₁*q₁*Λ^2*N^4)) * hAA2

/-- The chord construction computes the group law, at the level of nonsingular points. -/
lemma chord_point_add {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + WF.a₁ * q₁ * w₁ + WF.a₂ * q₁ ^ 2 * w₁ + WF.a₃ * w₁ ^ 2 +
      WF.a₄ * q₁ * w₁ ^ 2 + WF.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + WF.a₁ * q₂ * w₂ + WF.a₂ * q₂ ^ 2 * w₂ + WF.a₃ * w₂ ^ 2 +
      WF.a₄ * q₂ * w₂ ^ 2 + WF.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(WF.a₁ * Λ + WF.a₂ * N + WF.a₃ * Λ ^ 2 + 2 * WF.a₄ * Λ * N + 3 * WF.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0)
    (h₁ : WF.toAffine.Nonsingular (q₁ / w₁) (-1 / w₁))
    (h₂ : WF.toAffine.Nonsingular (q₂ / w₂) (-1 / w₂)) :
    ∃ h₃ : WF.toAffine.Nonsingular (T₃ / wT) ((1 - WF.a₁ * T₃ - WF.a₃ * wT) / wT),
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h₃ := by
  obtain ⟨hX, hY⟩ := chord_addX_addY WF hw₁ hw₂ hslope hN hT₃ hwT hA hw₁0 hw₂0 hwT0 hx
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hxy : ¬(q₁ / w₁ = q₂ / w₂ ∧ -1 / w₁ = WF.toAffine.negY (q₂ / w₂) (-1 / w₂)) :=
    fun h ↦ hxq h.1
  refine ⟨hX ▸ hY ▸ Affine.nonsingular_add h₁ h₂ hxy, ?_⟩
  rw [Affine.Point.add_some hxy]
  simp only [Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩

end FieldChord

section OnLine

/-! ### The third intersection point lies on the chord

`w(t₃(t₁, t₂)) = λ(t₁, t₂)·t₃(t₁, t₂) + ν(t₁, t₂)`, proved via a multivariate version of
the fixed-point uniqueness engine (filtration by total degree) and the Vieta argument:
the cubic obtained by substituting the chord into the Weierstrass equation has roots
`t₁`, `t₂`, and its third root is `t₃` by construction, so the line value at `t₃` solves
the Weierstrass equation there; so does `w ∘ t₃`, and solutions are unique.
-/

-- vanishing of all coefficients of total degree `< k`
def LowVanish {σ : Type*} (k : ℕ) (f : MvPowerSeries σ O) : Prop :=
  ∀ d : σ →₀ ℕ, Finsupp.degree d < k → MvPowerSeries.coeff d f = 0

private lemma lowVanish_zero {σ : Type*} (f : MvPowerSeries σ O) : LowVanish 0 f :=
  fun _ hd ↦ absurd hd (by lia)

private lemma LowVanish.of_eq {σ : Type*} {k l : ℕ} {f : MvPowerSeries σ O}
    (hf : LowVanish k f) (h : k = l) : LowVanish l f := h ▸ hf

private lemma LowVanish.mono {σ : Type*} {k l : ℕ} {f : MvPowerSeries σ O}
    (hf : LowVanish l f) (h : k ≤ l) : LowVanish k f :=
  fun d hd ↦ hf d (lt_of_lt_of_le hd h)

private lemma LowVanish.add {σ : Type*} {k : ℕ} {f g : MvPowerSeries σ O}
    (hf : LowVanish k f) (hg : LowVanish k g) : LowVanish k (f + g) := fun d hd ↦ by
  rw [map_add, hf d hd, hg d hd, add_zero]

private lemma LowVanish.sub {σ : Type*} {k : ℕ} {f g : MvPowerSeries σ O}
    (hf : LowVanish k f) (hg : LowVanish k g) : LowVanish k (f - g) := fun d hd ↦ by
  rw [map_sub, hf d hd, hg d hd, sub_zero]

private lemma LowVanish.mul {σ : Type*} {k l : ℕ} {f g : MvPowerSeries σ O}
    (hf : LowVanish k f) (hg : LowVanish l g) : LowVanish (k + l) (f * g) := by
  intro d hd
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases lt_or_ge (Finsupp.degree p.1) k with h1 | h1
  · rw [hf _ h1, zero_mul]
  · have hpd : p.1 + p.2 = d := by simpa using hp
    have hdeg : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree d := by
      rw [← hpd, map_add]
    rw [hg _ (by lia), mul_zero]

lemma lowVanish_one {σ : Type*} {f : MvPowerSeries σ O}
    (hf : MvPowerSeries.constantCoeff f = 0) : LowVanish 1 f := by
  intro d hd
  have hd0 : d = 0 := by
    ext s
    have := Finsupp.le_degree s d
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    lia
  rw [hd0]
  exact hf

private lemma eq_of_lowVanish {σ : Type*} {f g : MvPowerSeries σ O}
    (h : ∀ k, LowVanish k (f - g)) : f = g := by
  ext d
  have := h (Finsupp.degree d + 1) d (by lia)
  rwa [map_sub, sub_eq_zero] at this

variable {σ : Type*}

/-- The Weierstrass right-hand side with parameter `q` and unknown `v`, in a multivariate
power series ring. -/
noncomputable def mvWStepAt (q v : MvPowerSeries σ O) : MvPowerSeries σ O :=
  q ^ 3 + MvPowerSeries.C W.a₁ * q * v + MvPowerSeries.C W.a₂ * q ^ 2 * v +
    MvPowerSeries.C W.a₃ * v ^ 2 + MvPowerSeries.C W.a₄ * q * v ^ 2 +
    MvPowerSeries.C W.a₆ * v ^ 3

private lemma mvWStepAt_contract {q u v : MvPowerSeries σ O} (hq : LowVanish 1 q)
    (hu : LowVanish 1 u) (hv : LowVanish 1 v) {k : ℕ} (h : LowVanish k (u - v)) :
    LowVanish (k + 1) (W.mvWStepAt q u - W.mvWStepAt q v) := by
  have hC : ∀ a : O, LowVanish 0 (MvPowerSeries.C a : MvPowerSeries σ O) := fun a ↦
    lowVanish_zero _
  have h2 : LowVanish (k + 1) (u ^ 2 - v ^ 2) := by
    have he : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [he]
    exact ((hu.add hv).mul h).of_eq (by lia)
  have h3 : LowVanish (k + 1) (u ^ 3 - v ^ 3) := by
    have he : u ^ 3 - v ^ 3 = (u * u + u * v + v * v) * (u - v) := by ring
    rw [he]
    exact ((((hu.mul hu).mono one_le_two).add ((hu.mul hv).mono one_le_two)).add
      ((hv.mul hv).mono one_le_two)).mul h |>.of_eq (by lia)
  have hq1 : LowVanish (k + 1) (q * (u - v)) := (hq.mul h).of_eq (by lia)
  have hstep : W.mvWStepAt q u - W.mvWStepAt q v = MvPowerSeries.C W.a₁ * (q * (u - v)) +
      MvPowerSeries.C W.a₂ * q * (q * (u - v)) + MvPowerSeries.C W.a₃ * (u ^ 2 - v ^ 2) +
      MvPowerSeries.C W.a₄ * q * (u ^ 2 - v ^ 2) + MvPowerSeries.C W.a₆ * (u ^ 3 - v ^ 3) := by
    simp only [mvWStepAt]
    ring
  rw [hstep]
  refine ((((((hC W.a₁).mul hq1).of_eq (by lia)).add ?_).add ?_).add ?_).add ?_
  · exact (((hC W.a₂).mul hq).mul hq1).mono (by lia)
  · exact ((hC W.a₃).mul h2).of_eq (by lia)
  · exact (((hC W.a₄).mul hq).mul h2).mono (by lia)
  · exact ((hC W.a₆).mul h3).of_eq (by lia)

lemma eq_of_mvWStepAt_fixed {q v v' : MvPowerSeries σ O} (hq : LowVanish 1 q)
    (hv : LowVanish 1 v) (hv' : LowVanish 1 v') (h : v = W.mvWStepAt q v)
    (h' : v' = W.mvWStepAt q v') : v = v' := by
  refine eq_of_lowVanish fun k ↦ ?_
  induction k with
  | zero => exact lowVanish_zero _
  | succ k ih =>
    have := W.mvWStepAt_contract hq hv hv' ih
    rwa [← h, ← h'] at this

section Pair

/-! Specialization of the chord data along a pair of parameter series `(q₁, q₂)` in a
multivariate power series ring: the substitution plumbing feeding the identification of
the addition series with the group law over the fraction field. -/

variable {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}

lemma hasSubst_pair (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂) : Unit ⊕ Unit → MvPowerSeries σ' O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simpa)

lemma hasSubst_single {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ q) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hq

private lemma subst_pair_rename (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) (c : Unit → Unit ⊕ Unit) (f : PowerSeries O) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) (MvPowerSeries.rename c f) =
      MvPowerSeries.subst (fun _ : Unit ↦ Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂) (c ())) f := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
      (hasSubst_pair h₁ h₂)]
  congr 1
  funext u
  rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂)]

/-- The Weierstrass equation holds for `w` composed with any parameter series. -/
lemma subst_wSeries_fix {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries =
      W.mvWStepAt q (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) := by
  conv_lhs => rw [W.wSeries_eq_wStep]
  rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl]
  rw [wStepAt, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_add, map_mul, map_pow]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hq), mvWStepAt]

lemma pair_slope_identity (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * (q₂ - q₁) =
      MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
        MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂)) W.slopeSeries_mul_sub
  simp only [map_mul, map_sub] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inl, Sum.elim_inr] at h
  exact h

lemma pair_intercept_identity₁ (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries -
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * q₁ := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (show W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inl ()) from rfl)
  simp only [map_sub, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inl] at h
  exact h

lemma pair_intercept_identity₂ (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * q₂ := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂)) W.interceptSeries_eq
  simp only [map_sub, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inr] at h
  exact h

lemma pair_thirdRoot_constantCoeff (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂)
    (by rintro (j | j) <;> simpa) W.constantCoeff_thirdRootSeries

private lemma pair_F_comp (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries =
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.inverseSeries := by
  rw [addSeries, MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries
    (hasSubst_pair h₁ h₂)]

lemma pair_u_mul (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.uSeries *
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        (PowerSeries.invOfUnit W.uSeries 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom
    (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one] at h
  simpa only [MvPowerSeries.coe_substAlgHom
    (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))] using h

lemma pair_F_eq (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries =
      -(MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries *
        MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          (PowerSeries.invOfUnit W.uSeries 1)) := by
  rw [W.pair_F_comp h₁ h₂,
    show W.inverseSeries = -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))]
  simp only [map_neg, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂)),
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_X (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))]

lemma pair_wF (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries =
      -(MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.wSeries *
        MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          (PowerSeries.invOfUnit W.uSeries 1)) := by
  have hT := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hcomp : MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries =
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        (MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries) := by
    rw [MvPowerSeries.subst_comp_subst_apply
      (hasSubst_single W.constantCoeff_inverseSeries) (hasSubst_single hT),
      show (fun _ : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
          W.addSeries) = fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.inverseSeries
        from funext fun _ ↦ W.pair_F_comp h₁ h₂]
  rw [hcomp, show MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries =
      PowerSeries.subst W.inverseSeries W.wSeries from rfl, W.subst_inverseSeries_wSeries,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [map_neg, map_mul]

lemma pair_u_eq (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.uSeries =
      1 - MvPowerSeries.C W.a₁ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries -
        MvPowerSeries.C W.a₃ * MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.wSeries := by
  have hT := W.pair_thirdRoot_constantCoeff h₁ h₂
  rw [uSeries, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [map_sub, map_one, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hT)]

private lemma pair_A_mul (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    (1 + MvPowerSeries.C W.a₂ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
      MvPowerSeries.C W.a₄ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 3) *
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
        (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
          MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
          MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 (by simp))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₂ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₂
      from MvPowerSeries.subst_C _,
    show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₄ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₄
      from MvPowerSeries.subst_C _,
    show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₆ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₆
      from MvPowerSeries.subst_C _] at h

/-- The defining relation of the third root at a pair, with the inverse eliminated. -/
lemma pair_T₃_relation (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    (1 + MvPowerSeries.C W.a₂ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
      MvPowerSeries.C W.a₄ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 3) *
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries + q₁ + q₂) =
      -(MvPowerSeries.C W.a₁ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
        MvPowerSeries.C W.a₂ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries +
        MvPowerSeries.C W.a₃ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries) := by
  have hexp := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (show W.thirdRootSeries = -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
      (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 from rfl)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    MvPowerSeries.subst_X (hasSubst_pair h₁ h₂), MvPowerSeries.subst_C, Sum.elim_inl,
    Sum.elim_inr] at hexp
  have hAd := W.pair_A_mul h₁ h₂
  set Λp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries
  set Np := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries
  set Tp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries
  set dp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1)
  clear_value Λp Np Tp dp
  linear_combination (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
      MvPowerSeries.C W.a₆ * Λp ^ 3) * hexp -
    (MvPowerSeries.C W.a₁ * Λp + MvPowerSeries.C W.a₂ * Np + MvPowerSeries.C W.a₃ * Λp ^ 2 +
      2 * MvPowerSeries.C W.a₄ * Λp * Np + 3 * MvPowerSeries.C W.a₆ * Λp ^ 2 * Np) * hAd

end Pair

section SingleIota

variable {σ' : Type*} {q : MvPowerSeries σ' O}

lemma single_u_mul (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries *
      MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_single hq)) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one] at h
  simpa only [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)] using h

lemma single_u_eq (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries =
      1 - MvPowerSeries.C W.a₁ * q -
        MvPowerSeries.C W.a₃ * MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries := by
  rw [uSeries, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_sub, map_one, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hq)]

lemma single_iota_eq (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries =
      -(q * MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) := by
  rw [show W.inverseSeries = -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_neg, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq),
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_X (hasSubst_single hq)]

lemma single_wIota (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst
      (fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries =
      -(MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries *
        MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) := by
  have hcomp : MvPowerSeries.subst
      (fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q)
        (MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries) := by
    rw [MvPowerSeries.subst_comp_subst_apply
      (hasSubst_single W.constantCoeff_inverseSeries) (hasSubst_single hq)]
  rw [hcomp, show MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries =
      PowerSeries.subst W.inverseSeries W.wSeries from rfl, W.subst_inverseSeries_wSeries,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_neg, map_mul]

/-- The chord through a point and its formal inverse passes through the origin:
the intercept at the pair `(t, ι(t))`, multiplied by `ι(t) - t`, vanishes. -/
lemma pair_X_inverse_intercept_mul :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.interceptSeries * (W.inverseSeries - MvPowerSeries.X ()) = 0 := by
  have h₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit O) = 0 :=
    MvPowerSeries.constantCoeff_X ()
  have h₂ : MvPowerSeries.constantCoeff (W.inverseSeries : MvPowerSeries Unit O) = 0 :=
    W.constantCoeff_inverseSeries
  have hi₁ := W.pair_intercept_identity₁ h₁ h₂
  have hi₂ := W.pair_intercept_identity₂ h₁ h₂
  have hidw : MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
      W.wSeries = W.wSeries := congrFun MvPowerSeries.subst_self _
  have hw : MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
      W.wSeries = -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
    rw [show MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
        W.wSeries = PowerSeries.subst W.inverseSeries W.wSeries from rfl,
      W.subst_inverseSeries_wSeries]
  have hd : W.inverseSeries =
      -(MvPowerSeries.X () * PowerSeries.invOfUnit W.uSeries 1) := rfl
  rw [hidw] at hi₁
  rw [hw] at hi₂
  linear_combination W.inverseSeries * hi₁ - MvPowerSeries.X () * hi₂ +
    (W.wSeries : MvPowerSeries Unit O) * hd

end SingleIota

lemma line_left :
    W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries =
      MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries := by
  rw [interceptSeries]
  ring

lemma line_right :
    W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries =
      MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries := by
  rw [interceptSeries_eq]
  ring

lemma wsAt_rename (c : Unit → Unit ⊕ Unit) :
    MvPowerSeries.rename c W.wSeries =
      W.mvWStepAt (MvPowerSeries.X (c ())) (MvPowerSeries.rename c W.wSeries) := by
  conv_lhs => rw [W.wSeries_eq_wStep]
  simp only [wStep, wStepAt, mvWStepAt, map_add, map_mul, map_pow,
    show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl, MvPowerSeries.rename_C,
    show MvPowerSeries.rename c (PowerSeries.X : PowerSeries O) =
      MvPowerSeries.X (c ()) from MvPowerSeries.rename_X c ()]

/-- Substitution of a pair of distinct variables is a rename. -/
lemma subst_pair_X_eq_rename {σ' : Type*} (s₁ s₂ : σ')
    (f : MvPowerSeries (Unit ⊕ Unit) O) :
    MvPowerSeries.subst
      (Sum.elim (fun _ ↦ (MvPowerSeries.X s₁ : MvPowerSeries σ' O)) fun _ ↦ MvPowerSeries.X s₂)
      f = MvPowerSeries.rename (Sum.elim (fun _ ↦ s₁) fun _ ↦ s₂) f := by
  rw [MvPowerSeries.rename_eq_subst]
  congr 1
  funext s
  rcases s with u | u <;> rfl


end OnLine

end Chord

end wSeries

end WeierstrassCurve

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean -/


/-!
# The formal group law of a Weierstrass curve

Over the fraction field of a domain, the addition series realizes the group law of the curve
`(t, w(t))` (the `Domain` and `Assembly` sections); the universal curve over
`ℤ[A₁, …, A₆]⟦…⟧` then yields associativity (`Universal`). Assembling all the axioms gives
`WeierstrassCurve.formalGroupLaw`, the one-dimensional `ChabautyColeman.FormalGroupLaw` of the
curve, together with the inverse property `subst_inverseSeries_addSeries`.
-/

section

open ChabautyColeman PowerSeries IsDedekindDomain

namespace WeierstrassCurve

section wSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)

section Chord

open MvPowerSeries

section OnLine

variable {σ : Type*}

section Domain

variable [IsDomain O]

private lemma X_inl_ne_X_inr :
    (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) ≠
      MvPowerSeries.X (Sum.inr ()) := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1)) h
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] at h1

set_option maxRecDepth 4000 in
/-- Vieta: the chord value at the third root satisfies the Weierstrass equation there. -/
private lemma line_at_thirdRoot :
    W.slopeSeries * W.thirdRootSeries + W.interceptSeries =
      W.mvWStepAt W.thirdRootSeries
        (W.slopeSeries * W.thirdRootSeries + W.interceptSeries) := by
  have hC1 : W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries =
      W.mvWStepAt (MvPowerSeries.X (Sum.inl ()))
        (W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries) := by
    rw [W.line_left]
    exact W.wsAt_rename _
  have hC2 : W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries =
      W.mvWStepAt (MvPowerSeries.X (Sum.inr ()))
        (W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries) := by
    rw [W.line_right]
    exact W.wsAt_rename _
  have hAd : (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by simp)
  simp only [mvWStepAt, thirdRootSeries] at hC1 ⊢
  set Λ := W.slopeSeries
  set N := W.interceptSeries
  set t₁ := (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O)
  set t₂ := (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) O)
  set d := MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * Λ +
    MvPowerSeries.C W.a₄ * Λ ^ 2 + MvPowerSeries.C W.a₆ * Λ ^ 3) 1
  -- extract the linear coefficient of the chord cubic by cancelling `t₁ - t₂`
  have hsub : (t₁ - t₂) * (-(1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
      MvPowerSeries.C W.a₆ * Λ ^ 3) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) -
      (MvPowerSeries.C W.a₁ * Λ + MvPowerSeries.C W.a₂ * N + MvPowerSeries.C W.a₃ * Λ ^ 2 +
        2 * MvPowerSeries.C W.a₄ * Λ * N + 3 * MvPowerSeries.C W.a₆ * Λ ^ 2 * N) *
        (t₁ + t₂) +
      (Λ - (MvPowerSeries.C W.a₁ * N + 2 * MvPowerSeries.C W.a₃ * Λ * N +
        MvPowerSeries.C W.a₄ * N ^ 2 + 3 * MvPowerSeries.C W.a₆ * Λ * N ^ 2))) = 0 := by
    simp only [mvWStepAt] at hC1 hC2
    linear_combination hC1 - hC2
  have hE1 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr X_inl_ne_X_inr)
  clear_value Λ N t₁ t₂ d
  set B := MvPowerSeries.C W.a₁ * Λ + MvPowerSeries.C W.a₂ * N + MvPowerSeries.C W.a₃ * Λ ^ 2 +
    2 * MvPowerSeries.C W.a₄ * Λ * N + 3 * MvPowerSeries.C W.a₆ * Λ ^ 2 * N with hB
  set T := -t₁ - t₂ - B * d with hT
  clear_value B T
  linear_combination hC1 + (T - t₁) * hE1 + ((T - t₁) * (T - t₂) * B) * hAd -
    ((T - t₁) * (T - t₂) * (1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
      MvPowerSeries.C W.a₆ * Λ ^ 3)) * hT + (T ^ 2 - t₁ ^ 2) * hB

/-- The third intersection point lies on the chord:
`w(t₃(t₁, t₂)) = λ(t₁, t₂)·t₃(t₁, t₂) + ν(t₁, t₂)`. -/
theorem subst_thirdRootSeries_wSeries :
    MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.slopeSeries * W.thirdRootSeries + W.interceptSeries := by
  have hfix : MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.mvWStepAt W.thirdRootSeries
        (MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries) := by
    conv_lhs => rw [W.wSeries_eq_wStep]
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl]
    rw [wStepAt, ← MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [map_add, map_mul, map_pow]
    rw [MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
      show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X W.hasSubst_thirdRootSeries, mvWStepAt]
  refine W.eq_of_mvWStepAt_fixed (q := W.thirdRootSeries)
    (lowVanish_one W.constantCoeff_thirdRootSeries) ?_ ?_ hfix W.line_at_thirdRoot
  · exact lowVanish_one (MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_thirdRootSeries
      (fun _ ↦ W.constantCoeff_thirdRootSeries) W.constantCoeff_wSeries)
  · exact lowVanish_one (by simp)

/-- The on-line identity, along a parameter pair. -/
private lemma pair_online {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.wSeries =
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries +
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    W.subst_thirdRootSeries_wSeries
  simp only [map_add, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries
    (hasSubst_pair h₁ h₂)] at h

variable {σ' : Type*}

/-- `w` composed with a nonzero parameter is nonzero (over a domain). -/
private lemma subst_wSeries_ne_zero {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries ≠ 0 := by
  have hs := hasSubst_single hq
  have hexp : MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries =
      q ^ 3 * MvPowerSeries.subst (fun _ : Unit ↦ q) W.vSeries := by
    conv_lhs => rw [W.wSeries_eq_X_pow_three_mul]
    rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, map_pow,
      MvPowerSeries.coe_substAlgHom hs,
      show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
      MvPowerSeries.subst_X hs]
  rw [hexp]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [map_zero, MvPowerSeries.constantCoeff_subst hs, finsum_eq_single _ (0 : Unit →₀ ℕ)
    (fun d hd ↦ ?_)] at hc
  · rw [show MvPowerSeries.coeff (0 : Unit →₀ ℕ) W.vSeries =
      PowerSeries.constantCoeff W.vSeries from rfl, W.constantCoeff_vSeries] at hc
    simp at hc
  · rcases Finsupp.ne_iff.mp hd with ⟨u, hu⟩
    have hu' : d u ≠ 0 := by simpa using hu
    rw [smul_eq_mul, Finsupp.prod, map_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hu') ?_)
    rw [map_pow, hq, zero_pow hu']

/-- The intercept series does not vanish: its coefficient at `t₁²t₂` is `-1`. -/
private lemma interceptSeries_ne_zero : W.interceptSeries ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff
    (Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1)) h
  rw [map_zero, interceptSeries, map_sub, coeff_rename_single,
    if_neg (by
      intro heq
      have heq' := congrArg (fun d : Unit ⊕ Unit →₀ ℕ => d (Sum.inr ())) heq
      simp at heq'),
    show (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl ()) 1) 1 from rfl,
    MvPowerSeries.coeff_mul_monomial, if_pos (by
      refine Finsupp.le_def.mpr fun s ↦ ?_
      rcases s with u | u <;> simp),
    W.coeff_slopeSeries] at h1
  have h2 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inl ()) = 1 := by
    simp
  have h3 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inr ()) = 1 := by
    simp
  rw [h2, h3, W.coeff_wSeries_three, mul_one] at h1
  simp at h1

private lemma X_pair_intercept_ne_zero {σ' : Type*} {s₁ s₂ : σ'} (h : s₁ ≠ s₂) :
    MvPowerSeries.subst
      (Sum.elim (fun _ ↦ (MvPowerSeries.X s₁ : MvPowerSeries σ' O)) fun _ ↦ MvPowerSeries.X s₂)
      W.interceptSeries ≠ 0 := by
  rw [subst_pair_X_eq_rename]
  intro h0
  refine W.interceptSeries_ne_zero (MvPowerSeries.rename_injective
    (⟨Sum.elim (fun _ ↦ s₁) fun _ ↦ s₂, ?_⟩ : Unit ⊕ Unit ↪ σ') ?_)
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hv
    · rfl
    · exact absurd hv h
    · exact absurd hv.symm h
    · rfl
  · rw [map_zero]
    exact h0

/-- Over a domain, if `ι ≠ X`, the intercept of the chord through a point and its formal
inverse vanishes. -/
private lemma pair_X_inverse_intercept_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O)) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.interceptSeries = 0 :=
  (mul_eq_zero.mp W.pair_X_inverse_intercept_mul).resolve_right (sub_ne_zero.mpr hne)

/-- Over a domain with `2 ≠ 0` and `ι ≠ X`: the third root of the chord through a point
and its formal inverse is `0` (the third intersection point is the point at infinity). -/
private lemma pair_X_inverse_thirdRoot_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.thirdRootSeries = 0 := by
  have h₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit O) = 0 :=
    MvPowerSeries.constantCoeff_X ()
  have h₂ : MvPowerSeries.constantCoeff (W.inverseSeries : MvPowerSeries Unit O) = 0 :=
    W.constantCoeff_inverseSeries
  have hNp := W.pair_X_inverse_intercept_eq_zero hne
  have hOL := W.pair_online h₁ h₂
  have hTc := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hfix := W.subst_wSeries_fix hTc
  have hrel := W.pair_T₃_relation h₁ h₂
  have hslope := W.pair_slope_identity h₁ h₂
  have hidw : MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
      W.wSeries = W.wSeries := congrFun MvPowerSeries.subst_self _
  have hw : MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
      W.wSeries = -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
    rw [show MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
        W.wSeries = PowerSeries.subst W.inverseSeries W.wSeries from rfl,
      W.subst_inverseSeries_wSeries]
  rw [hidw, hw] at hslope
  simp only [mvWStepAt] at hfix
  set d := PowerSeries.invOfUnit W.uSeries 1 with hddef
  set Λp := MvPowerSeries.subst
    (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
    W.slopeSeries
  set Tp := MvPowerSeries.subst
    (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
    W.thirdRootSeries
  set wT := MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.wSeries
  rw [hNp, add_zero] at hOL
  -- the cubic in `Tp` with the line substituted in factors through `Tp`
  have hTP : Tp * (Λp - Tp ^ 2 - MvPowerSeries.C W.a₁ * Λp * Tp -
      MvPowerSeries.C W.a₂ * Λp * Tp ^ 2 - MvPowerSeries.C W.a₃ * Λp ^ 2 * Tp -
      MvPowerSeries.C W.a₄ * Λp ^ 2 * Tp ^ 2 - MvPowerSeries.C W.a₆ * Λp ^ 3 * Tp ^ 2) = 0 := by
    linear_combination hfix - (1 - MvPowerSeries.C W.a₁ * Tp - MvPowerSeries.C W.a₂ * Tp ^ 2 -
      MvPowerSeries.C W.a₃ * (Λp * Tp + wT) - MvPowerSeries.C W.a₄ * Tp * (Λp * Tp + wT) -
      MvPowerSeries.C W.a₆ * (Λp ^ 2 * Tp ^ 2 + Λp * Tp * wT + wT ^ 2)) * hOL
  refine (mul_eq_zero.mp hTP).resolve_right fun hbranch ↦ ?_
  -- in the second branch, `Λp = -A·Tp·(X + ι)`, contradicting `w·(d + 1)` having order 3
  rw [hNp] at hrel
  have hcontr : W.wSeries * (d + 1) =
      (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) * Tp *
        (MvPowerSeries.X () + W.inverseSeries) * (W.inverseSeries - MvPowerSeries.X ()) := by
    linear_combination hslope - (W.inverseSeries - MvPowerSeries.X ()) * hbranch -
      (W.inverseSeries - MvPowerSeries.X ()) * Tp * hrel
  have hd : W.inverseSeries =
      -(MvPowerSeries.X () * d) := rfl
  have hdvd : (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 4 ∣
      (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) * Tp *
        (MvPowerSeries.X () + W.inverseSeries) * (W.inverseSeries - MvPowerSeries.X ()) := by
    have d1 : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣ Tp :=
      PowerSeries.X_dvd_iff.mpr hTc
    have d2 : (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 2 ∣
        (MvPowerSeries.X () + W.inverseSeries) := by
      have h1d : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣ (1 - d) :=
        PowerSeries.X_dvd_iff.mpr (by simp [hddef])
      obtain ⟨c, hc⟩ := h1d
      exact ⟨c, by rw [hd]; linear_combination MvPowerSeries.X () * hc⟩
    have d3 : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣
        (W.inverseSeries - MvPowerSeries.X ()) :=
      PowerSeries.X_dvd_iff.mpr
        (by simp [show (MvPowerSeries.X () : MvPowerSeries Unit O) = PowerSeries.X from rfl])
    rw [show (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 4 =
      MvPowerSeries.X () * MvPowerSeries.X () ^ 2 * MvPowerSeries.X () by ring]
    exact mul_dvd_mul (mul_dvd_mul (Dvd.dvd.mul_left d1 _) d2) d3
  have h3 := congrArg (PowerSeries.coeff 3) hcontr
  rw [PowerSeries.X_pow_dvd_iff.mp hdvd 3 (by lia), W.wSeries_eq_X_pow_three_mul,
    mul_assoc, show (3 : ℕ) = 0 + 3 from rfl, PowerSeries.coeff_X_pow_mul] at h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, W.constantCoeff_vSeries,
    map_add, map_one, one_mul, hddef, PowerSeries.constantCoeff_invOfUnit] at h3
  simp only [inv_one, Units.val_one] at h3
  exact h2 (by linear_combination h3)

/-- Over a domain with `2 ≠ 0` and `ι ≠ X`: the addition series vanishes at the pair
`(t, ι(t))` — the formal inverse property. -/
private lemma pair_X_inverse_addSeries_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  rw [W.pair_F_eq (MvPowerSeries.constantCoeff_X ()) W.constantCoeff_inverseSeries,
    W.pair_X_inverse_thirdRoot_eq_zero hne h2, zero_mul, neg_zero]

end Domain

section Assembly

/-! ### Assembly: the addition series realizes the group law over the fraction field -/

variable {σ' : Type*} {KK : Type*} [Field KK] [Algebra (MvPowerSeries σ' O) KK]

/-- The base-changed curve over the fraction field of the series ring. -/
private noncomputable def fracCurve (W : WeierstrassCurve O) (σ' : Type*) (KK : Type*)
    [Field KK] [Algebra (MvPowerSeries σ' O) KK] : WeierstrassCurve KK :=
  W.map ((algebraMap (MvPowerSeries σ' O) KK).comp MvPowerSeries.C)

private lemma rho_weierstrass {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ' O) KK
        (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) =
      algebraMap (MvPowerSeries σ' O) KK q ^ 3 +
        (fracCurve W σ' KK).a₁ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₂ * algebraMap (MvPowerSeries σ' O) KK q ^ 2 *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₃ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₄ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₆ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 3 := by
  have h := congrArg (algebraMap (MvPowerSeries σ' O) KK) (W.subst_wSeries_fix hq)
  simp only [mvWStepAt, map_add, map_mul, map_pow] at h
  exact h

variable [IsDomain O] [IsFractionRing (MvPowerSeries σ' O) KK]

/-- The point of the base-changed curve with parameter `q`. -/
private noncomputable def thetaPoint
    (hΔ : (fracCurve W σ' KK).Δ ≠ 0) {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ' KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ' KK)
    (W.rho_weierstrass hq)
    (fun h ↦ W.subst_wSeries_ne_zero hq hq0 ((IsFractionRing.injective (MvPowerSeries σ' O) KK)
      (by rw [h, map_zero])))
    hΔ)

variable [DecidableEq KK] in
/-- The chord addition of parametrized points: `θ(q₁) + θ(q₂) = θ(F(q₁, q₂))`. -/
private lemma thetaPoint_add (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hq₁₂ : q₁ ≠ q₂)
    (hN : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0)
    (hF : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) = 0)
    (hF0 : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  set Λp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries with hΛp
  set Np := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries with hNp
  set Tp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries with hTp
  set w₁ := MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries with hw₁'
  set w₂ := MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries with hw₂'
  set wT := MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.wSeries with hwT'
  -- the six chord hypotheses, transported to the fraction field
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (W.pair_slope_identity h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (W.pair_intercept_identity₁ h₁ h₂)
  have hT₃ : (1 + (fracCurve W σ' KK).a₂ * ρ Λp + (fracCurve W σ' KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ' KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ' KK).a₁ * ρ Λp + (fracCurve W σ' KK).a₂ * ρ Np +
        (fracCurve W σ' KK).a₃ * ρ Λp ^ 2 +
        2 * (fracCurve W σ' KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ' KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (W.pair_T₃_relation h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    exact h
  have hwT : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (W.pair_online h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hA : (1 + (fracCurve W σ' KK).a₂ * ρ Λp + (fracCurve W σ' KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ' KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    have h0 : ρ (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) = 0 := by
      simp only [map_add, map_mul, map_pow, map_one]
      exact h
    have h1 : (1 : MvPowerSeries σ' O) + MvPowerSeries.C W.a₂ * Λp +
        MvPowerSeries.C W.a₄ * Λp ^ 2 + MvPowerSeries.C W.a₆ * Λp ^ 3 = 0 :=
      hinj (by rw [h0, map_zero])
    have h2 := congrArg MvPowerSeries.constantCoeff h1
    have hΛ0 : MvPowerSeries.constantCoeff Λp = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂)
        (by rintro (j | j) <;> simpa) W.constantCoeff_slopeSeries
    simp [hΛ0] at h2
  have hTp0 : Tp ≠ 0 := by
    intro h
    apply hN
    have honline := W.pair_online h₁ h₂
    rw [← hTp, h] at honline
    rw [show (fun _ : Unit ↦ (0 : MvPowerSeries σ' O)) = 0 from rfl,
      MvPowerSeries.subst_zero_eq_C_constantCoeff] at honline
    simp only [show MvPowerSeries.constantCoeff W.wSeries = 0 from
      W.constantCoeff_wSeries, map_zero] at honline
    rw [← hNp, ← hΛp] at honline
    linear_combination -honline
  have hw₁0 : ρ w₁ ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [h, map_zero]))
  have hw₂0 : ρ w₂ ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [h, map_zero]))
  have hTc : MvPowerSeries.constantCoeff Tp = 0 := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hwT0 : ρ wT ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero hTc hTp0 (hinj (by rw [h, map_zero]))
  have hqw : q₁ * w₂ - q₂ * w₁ = Np * (q₁ - q₂) := by
    have i₁ := W.pair_intercept_identity₁ h₁ h₂
    have i₂ := W.pair_intercept_identity₂ h₁ h₂
    rw [← hNp, ← hΛp, ← hw₁'] at i₁
    rw [← hNp, ← hΛp, ← hw₂'] at i₂
    linear_combination q₂ * i₁ - q₁ * i₂
  have hx : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    intro h
    have := hinj (by rw [h, map_zero] : ρ (q₁ * w₂ - q₂ * w₁) = ρ 0)
    rw [hqw] at this
    exact (mul_ne_zero hN (sub_ne_zero.mpr hq₁₂)) this
  -- the Weierstrass equations
  have hwq₁ := W.rho_weierstrass (KK := KK) h₁
  have hwq₂ := W.rho_weierstrass (KK := KK) h₂
  -- apply the point-level chord lemma
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ' KK) hwq₁ hwq₂ hslope hNint hT₃ hwT hA
    hw₁0 hw₂0 hwT0 hx
    (chord_point_nonsingular (fracCurve W σ' KK) hwq₁ hw₁0 hΔ)
    (chord_point_nonsingular (fracCurve W σ' KK) hwq₂ hw₂0 hΔ)
  refine Eq.trans (show W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 =
    Affine.Point.some _ _ h₃ from hadd) ?_
  -- identify the sum with the point of parameter `F(q₁, q₂)`
  set sp := MvPowerSeries.subst (fun _ : Unit ↦ Tp)
    (PowerSeries.invOfUnit W.uSeries 1) with hsp'
  have hu : ρ (MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.uSeries) * ρ sp = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (W.pair_u_mul h₁ h₂)
  have hueq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.uSeries) =
      1 - (fracCurve W σ' KK).a₁ * ρ Tp - (fracCurve W σ' KK).a₃ * ρ wT := by
    have h := congrArg ρ (W.pair_u_eq h₁ h₂)
    simp only [map_sub, map_mul, map_one] at h
    exact h
  have hsp0 : ρ sp ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact one_ne_zero hu.symm
  have hFeq : ρ (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) =
      -(ρ Tp * ρ sp) := by
    have h := congrArg ρ (W.pair_F_eq h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  have hwFeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries) =
      -(ρ wT * ρ sp) := by
    have h := congrArg ρ (W.pair_wF h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  rw [thetaPoint]
  simp only [Affine.Point.some.injEq]
  constructor
  · rw [hFeq, hwFeq]
    field_simp
  · rw [hwFeq, div_eq_div_iff hwT0 (neg_ne_zero.mpr (mul_ne_zero hwT0 hsp0))]
    linear_combination (-(ρ wT)) * hu + (ρ wT * ρ sp) * hueq



/-- The parametrized point of `ι ∘ q` is the negative of the parametrized point of `q`. -/
private lemma thetaPoint_neg (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q : MvPowerSeries σ' O} (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) = 0)
    (hi0 : MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hu : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries) *
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (W.single_u_mul hq)
  have hsp0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
      (PowerSeries.invOfUnit W.uSeries 1)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact one_ne_zero hu.symm
  have hIeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) =
      -(ρ q * ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
        (PowerSeries.invOfUnit W.uSeries 1))) := by
    have h := congrArg ρ (W.single_iota_eq hq)
    simpa only [map_neg, map_mul] using h
  have hwIeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries) =
      -(ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) *
        ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
          (PowerSeries.invOfUnit W.uSeries 1))) := by
    have h := congrArg ρ (W.single_wIota hq)
    simpa only [map_neg, map_mul] using h
  have hueq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries) =
      1 - (fracCurve W σ' KK).a₁ * ρ q -
        (fracCurve W σ' KK).a₃ * ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) := by
    have h := congrArg ρ (W.single_u_eq hq)
    simp only [map_sub, map_mul, map_one] at h
    exact h
  have hw0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ≠ 0 := fun h ↦
    W.subst_wSeries_ne_zero hq hq0
      ((IsFractionRing.injective (MvPowerSeries σ' O) KK) (by rw [h, map_zero]))
  simp only [thetaPoint, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [← hρ]
  constructor
  · rw [hIeq, hwIeq]
    field_simp
  · rw [hwIeq, Affine.negY]
    field_simp
    linear_combination
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) * hueq -
      hu

/-- The parametrized point determines the parameter. -/
private lemma thetaPoint_inj (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [hh, map_zero]))
  have hw₂0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [hh, map_zero]))
  have hw : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) =
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1

/-- The pair intercept is nonzero as soon as the two parameters are distinct and not
mutually inverse: otherwise the two parametrized points would have equal `x`-coordinates. -/
private lemma pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0 := by
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  -- equal x-coordinates
  have hqw : q₁ * MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
      q₂ * MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries = 0 := by
    have i₁ := W.pair_intercept_identity₁ h₁ h₂
    have i₂ := W.pair_intercept_identity₂ h₁ h₂
    rw [h0] at i₁ i₂
    linear_combination q₂ * i₁ - q₁ * i₂
  have hw₁0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [hh, map_zero]))
  have hw₂0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [hh, map_zero]))
  have hx : ρ q₁ / ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) =
      ρ q₂ / ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  -- hence the points agree up to sign
  have hcase := (Affine.Point.X_eq_iff
    (h₁ := (chord_point_nonsingular (fracCurve W σ' KK) (W.rho_weierstrass h₁) hw₁0 hΔ))
    (h₂ := (chord_point_nonsingular (fracCurve W σ' KK) (W.rho_weierstrass h₂) hw₂0 hΔ))).mp hx
  -- data for `ι ∘ q₂`
  have hs0 : MvPowerSeries.subst (fun _ : Unit ↦ q₂)
      (PowerSeries.invOfUnit W.uSeries 1) ≠ 0 := by
    intro hh
    have := W.single_u_mul h₂
    rw [hh, mul_zero] at this
    exact one_ne_zero this.symm
  have hi : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_single h₂) (fun _ ↦ h₂)
      W.constantCoeff_inverseSeries
  have hi0 : MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries ≠ 0 := by
    rw [W.single_iota_eq h₂]
    exact neg_ne_zero.mpr (mul_ne_zero hq₂0 hs0)
  rcases hcase with hc | hc
  · exact hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)
  · have hc' : W.thetaPoint hΔ h₁ hq₁0 = -W.thetaPoint hΔ h₂ hq₂0 := hc
    rw [← W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0] at hc'
    exact hne₂ (W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 hc')

end Assembly

section Universal

/-- The universal Weierstrass curve, over `ℤ[A₁, A₂, A₃, A₄, A₆]`. -/
noncomputable def universal : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

/-- Every Weierstrass curve is a base change of the universal one. -/
theorem exists_map_universal (W : WeierstrassCurve O) :
    ∃ φ : MvPolynomial (Fin 5) ℤ →+* O, universal.map φ = W := by
  refine ⟨(MvPolynomial.aeval ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]).toRingHom, ?_⟩
  ext <;> simp [universal, WeierstrassCurve.map]

private lemma universal_Δ_ne_zero : universal.Δ ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.aeval (R := ℤ) ![0, 0, 0, -1, 0]).toRingHom h
  rw [map_zero, ← WeierstrassCurve.map_Δ] at h2
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, universal, WeierstrassCurve.map, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_succ] at h2
  have hv₂ : (![0, 0, 0, -1, 0] : Fin 5 → ℤ) 2 = 0 := by rfl
  have hv₃ : (![0, 0, 0, -1, 0] : Fin 5 → ℤ) 3 = -1 := by rfl
  have hv₄ : (![0, 0, 0, -1, 0] : Fin 5 → ℤ) 4 = 0 := by rfl
  rw [hv₂, hv₃, hv₄] at h2
  norm_num at h2

/-- Associativity of the addition series for the universal Weierstrass curve.

This is the remaining core: it is proved by identifying the addition series with the group
law of the (elliptic, since `Δ ≠ 0`) curve over the fraction field of
`ℤ[A₁, …, A₆]⟦t₁, t₂, t₃⟧`. -/
private lemma X_ne_X {σ'' : Type*} {O' : Type*} [CommRing O'] [Nontrivial O'] {s t : σ''}
    (h : s ≠ t) : (MvPowerSeries.X s : MvPowerSeries σ'' O') ≠ MvPowerSeries.X t := by
  classical
  intro h0
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h0
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, h] at h1

private lemma X_ne_zero' {σ'' : Type*} {O' : Type*} [CommRing O'] [Nontrivial O'] (s : σ'') :
    (MvPowerSeries.X s : MvPowerSeries σ'' O') ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h0
  simp [MvPowerSeries.coeff_X] at h1

theorem assoc_addSeries_universal :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries =
    MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries := by
  classical
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ))
    with hKK
  -- the discriminant of the base-changed universal curve does not vanish
  have hΔ : (fracCurve universal (Unit ⊕ Unit ⊕ Unit) KK).Δ ≠ 0 := by
    rw [fracCurve, WeierstrassCurve.map_Δ]
    intro h
    have hC : (MvPowerSeries.C universal.Δ :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
      IsFractionRing.injective (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ))
        KK (by rw [RingHom.comp_apply] at h; simpa using h)
    exact universal_Δ_ne_zero (by simpa using congrArg MvPowerSeries.constantCoeff hC)
  -- the three coordinate parameters
  have hc₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hc₂ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hc₃ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inr (Sum.inr ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have h10 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have h20 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ)
    (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have h30 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ)
    (Sum.inr (Sum.inr ()) : Unit ⊕ Unit ⊕ Unit)
  -- the two inner sums
  set F₁₂ := MvPowerSeries.subst (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ())))) universal.addSeries with hF₁₂'
  set F₂₃ := MvPowerSeries.subst (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ())))) universal.addSeries with hF₂₃'
  have hF₁₂c : MvPowerSeries.constantCoeff F₁₂ = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hc₂)
      (by rintro (j | j) <;> simp [MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hF₂₃c : MvPowerSeries.constantCoeff F₂₃ = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₂ hc₃)
      (by rintro (j | j) <;> simp [MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  -- the evaluation `u₁ ↦ X, u₂ ↦ 0, u₃ ↦ 0`
  have hχ : MvPowerSeries.HasSubst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0) : Unit ⊕ Unit ⊕ Unit →
      MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      rintro (j | j)
      · exact PowerSeries.constantCoeff_X
      · simp)
  -- `χ`-evaluations: `F₁₂ ↦ X`, `F₂₃ ↦ 0`, third-variable compositions with `ι ↦ 0`
  have hχF₁₂ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) F₁₂ = PowerSeries.X := by
    rw [hF₁₂', MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₁ hc₂) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
            (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ()))) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          rw [MvPowerSeries.subst_X hχ] <;> rfl]
    exact universal.subst_unitR_addSeries
  have hχF₂₃ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) F₂₃ = 0 := by
    rw [hF₂₃', MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₂ hc₃) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
            (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) s)) =
        (0 : Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          rw [MvPowerSeries.subst_X hχ] <;> rfl]
    simpa [MvPowerSeries.subst_zero_eq_C_constantCoeff,
      universal.constantCoeff_addSeries]
  -- generic: `χ` of `ι` composed with anything `χ`-null is `0`
  have hχι : ∀ q : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ),
      MvPowerSeries.constantCoeff q = 0 →
      MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
        (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) q = 0 →
      MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
        (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
        (MvPowerSeries.subst (fun _ : Unit ↦ q) universal.inverseSeries) = 0 := by
    intro q hqc hq0
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_single hqc) hχ,
      show (fun _ : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) q) =
        (0 : Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun _ ↦ hq0]
    have hcc : MvPowerSeries.constantCoeff universal.inverseSeries = 0 :=
      universal.constantCoeff_inverseSeries
    simp [MvPowerSeries.subst_zero_eq_C_constantCoeff, hcc]
  have hχu₃ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
      (MvPowerSeries.X (Sum.inr (Sum.inr ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 := by
    rw [MvPowerSeries.subst_X hχ]
    rfl
  have hχu₁ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
      (MvPowerSeries.X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = PowerSeries.X := by
    rw [MvPowerSeries.subst_X hχ]
    rfl
  -- the nonvanishing and distinctness facts via `χ`
  have hXPS : (PowerSeries.X : PowerSeries (MvPolynomial (Fin 5) ℤ)) ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp at h1
  have hF₁₂0 : F₁₂ ≠ 0 := by
    intro h
    rw [h, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at hχF₁₂
    exact hXPS hχF₁₂.symm
  have hFne : universal.addSeries ≠ 0 := by
    intro h
    have h2 := universal.subst_unitR_addSeries
    rw [h, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR, map_zero] at h2
    exact hXPS h2.symm
  have hF₂₃0 : F₂₃ ≠ 0 := by
    rw [hF₂₃', subst_pair_X_eq_rename]
    intro h
    refine hFne (MvPowerSeries.rename_injective (⟨Sum.elim (fun _ ↦ Sum.inr (Sum.inl ()))
      (fun _ ↦ Sum.inr (Sum.inr ())), ?_⟩ : Unit ⊕ Unit ↪ Unit ⊕ Unit ⊕ Unit) ?_)
    · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hv
      · rfl
      · exact absurd hv (by simp)
      · exact absurd hv (by simp)
      · rfl
    · rw [map_zero]
      exact h
  -- distinctness via `χ`
  have hne_a : F₁₂ ≠ MvPowerSeries.X (Sum.inr (Sum.inr ())) := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχF₁₂, hχu₃] at h2
    exact hXPS h2
  have hne_b : F₁₂ ≠ MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X (Sum.inr (Sum.inr ()))
      : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      universal.inverseSeries := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχF₁₂, hχι _ hc₃ hχu₃] at h2
    exact hXPS h2
  have hne_c : MvPowerSeries.X (Sum.inl ()) ≠ F₂₃ := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχu₁, hχF₂₃] at h2
    exact hXPS h2
  have hne_d : MvPowerSeries.X (Sum.inl ()) ≠ MvPowerSeries.subst (fun _ : Unit ↦ F₂₃)
      universal.inverseSeries := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχu₁, hχι _ hF₂₃c hχF₂₃] at h2
    exact hXPS h2
  -- the four nonvanishing intercepts
  have hN₁₂ := universal.X_pair_intercept_ne_zero
    (s₁ := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (s₂ := Sum.inr (Sum.inl ())) (by simp)
  have hN₂₃ := universal.X_pair_intercept_ne_zero
    (s₁ := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (s₂ := Sum.inr (Sum.inr ()))
    (by simp)
  have hNL := universal.pair_intercept_ne_zero_of_ne (KK := KK) hΔ hF₁₂c hc₃ hF₁₂0 h30
    hne_a hne_b
  have hNR := universal.pair_intercept_ne_zero_of_ne (KK := KK) hΔ hc₁ hF₂₃c h10 hF₂₃0
    hne_c hne_d
  -- constants and nonvanishing of the two full sums
  have hLc : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))))
      universal.addSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
      (by rintro (j | j) <;> simp [hF₁₂c, MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hRc : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃))
      universal.addSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
      (by rintro (j | j) <;> simp [hF₂₃c, MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hL0 : MvPowerSeries.subst
      (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))))
      universal.addSeries ≠ 0 := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hF₁₂c hc₃) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u
        · simp only [Sum.elim_inl]
          exact hχF₁₂
        · simp only [Sum.elim_inr]
          exact hχu₃,
      universal.subst_unitR_addSeries, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at h2
    exact hXPS h2
  have hR0 : MvPowerSeries.subst
      (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃))
      universal.addSeries ≠ 0 := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₁ hF₂₃c) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u
        · simp only [Sum.elim_inl]
          exact hχu₁
        · simp only [Sum.elim_inr]
          exact hχF₂₃,
      universal.subst_unitR_addSeries, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at h2
    exact hXPS h2
  -- the θ-chain
  have e₁₂ := universal.thetaPoint_add (KK := KK) hΔ hc₁ hc₂ h10 h20
    (X_ne_X (by simp)) hN₁₂ hF₁₂c hF₁₂0
  have e₂₃ := universal.thetaPoint_add (KK := KK) hΔ hc₂ hc₃ h20 h30
    (X_ne_X (by simp)) hN₂₃ hF₂₃c hF₂₃0
  have eL := universal.thetaPoint_add (KK := KK) hΔ hF₁₂c hc₃ hF₁₂0 h30 hne_a hNL hLc hL0
  have eR := universal.thetaPoint_add (KK := KK) hΔ hc₁ hF₂₃c h10 hF₂₃0 hne_c hNR hRc hR0
  have hpts : universal.thetaPoint hΔ hLc hL0 = universal.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  have hkey := universal.thetaPoint_inj hΔ hLc hRc hL0 hR0 hpts
  exact hkey

/-- Associativity of the addition series, for any Weierstrass curve, by reduction to the
universal one. -/
theorem assoc_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ W.addSeries)) W.addSeries =
      MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ W.addSeries)) W.addSeries := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) assoc_addSeries_universal
  rw [MvPowerSeries.map_subst universal.hasSubst_assocLeftFam_addSeries,
    MvPowerSeries.map_subst universal.hasSubst_assocRightFam_addSeries,
    universal.map_assocLeftFam_addSeries φ, universal.map_assocRightFam_addSeries φ,
    universal.map_addSeries φ] at h
  exact h

private lemma universal_inverseSeries_ne_X :
    universal.inverseSeries ≠
      (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [show universal.inverseSeries =
      -(PowerSeries.X * PowerSeries.invOfUnit universal.uSeries 1) from rfl, map_neg,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    show (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) = PowerSeries.X
      from rfl, PowerSeries.coeff_one_X, inv_one, Units.val_one] at h1
  have h2 := congrArg (MvPolynomial.eval (0 : Fin 5 → ℤ)) h1
  rw [map_neg, map_one] at h2
  exact absurd h2 (by decide)

/-- The formal inverse property `F(t, ι(t)) = 0`: the addition series vanishes along the
pair `(t, ι(t))`, for any Weierstrass curve — proved for the universal curve via the chord
geometry (the chord through a point and its inverse has intercept `0`, so its third root
is `0` by Vieta) and transported by naturality. -/
theorem subst_inverseSeries_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) (universal.pair_X_inverse_addSeries_eq_zero
    universal_inverseSeries_ne_X (by norm_num))
  rw [map_zero, MvPowerSeries.map_subst (hasSubst_pair (MvPowerSeries.constantCoeff_X ())
    universal.constantCoeff_inverseSeries), universal.map_addSeries φ] at h
  rw [show (fun s ↦ MvPowerSeries.map φ ((Sum.elim (fun _ ↦ (MvPowerSeries.X () :
      MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ))) fun _ ↦ universal.inverseSeries) s)) =
      Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
        fun _ ↦ (universal.map φ).inverseSeries from funext fun s ↦ by
      rcases s with u | u
      · exact MvPowerSeries.map_X φ ()
      · exact universal.map_inverseSeries φ] at h
  exact h

end Universal

end OnLine

end Chord

/-- The formal group law of a Weierstrass curve: the power series `F(t₁, t₂)` giving the
`t`-coordinate of the sum of the points with parameters `t₁`, `t₂` on the curve
`(t, w(t))`, via the chord construction (Silverman, IV.1.1). One-dimensional, so the index
type is `Unit`. Associativity is proved via the group law of the universal curve over the
fraction field of `ℤ[A₁, …, A₆]⟦t₁, t₂, t₃⟧`. -/
noncomputable def formalGroupLaw (W : WeierstrassCurve O) : FormalGroupLaw O Unit where
  F := fun _ ↦ W.addSeries
  zero_constantCoeff := fun _ ↦ W.constantCoeff_addSeries
  add_zero' := fun _ ↦ W.subst_unitR_addSeries
  zero_add' := fun _ ↦ W.subst_unitL_addSeries
  assoc' := fun _ ↦ W.assoc_addSeries
  comm' := fun _ ↦ by
    rw [show (fun s : Unit ⊕ Unit ↦ (MvPowerSeries.X s.swap : MvPowerSeries (Unit ⊕ Unit) O))
        = (MvPowerSeries.X ∘ Sum.swap) from rfl, ← MvPowerSeries.rename_eq_subst]
    exact W.rename_swap_addSeries



end wSeries

end WeierstrassCurve

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/Eval.lean -/


section

/-!
# Evaluation of the formal group series of a Weierstrass curve

For a Weierstrass curve `W` over a complete adic local ring `O` (the standing setting of the
vendored `p`-adic kit), the fixed-point series `w` and the chord data evaluate at parameters
`t` in the maximal ideal via `ChabautyColeman.MvPSeries.eval`. This file provides that
evaluation layer: the value `W.wEval t`, its defining Weierstrass fixed-point equation, the
factorization `w(t) = t³·v(t)` with `v(t) ≡ 1 mod 𝔪`, the uniqueness of solutions of the
fixed-point equation in `𝔪`, the evaluated chord data (`W.slopeEval`, `W.interceptEval`,
`W.thirdRootEval`, `W.addEval`), and the formal inverse `W.negPoint` on the `𝔪`-points.
-/

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace WeierstrassCurve

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- An element of `1 + 𝔪` in a local ring is a unit. -/
theorem _root_.IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal {u : O}
    (h : u - 1 ∈ maximalIdeal O) : IsUnit u :=
  sub_sub_cancel 1 u ▸ isUnit_one_sub_self_of_mem_nonunits _ (by simpa using neg_mem h)

variable (W : WeierstrassCurve O)

/-- The Weierstrass fixed-point polynomial: the right-hand side of the equation
`w = t³ + a₁tw + a₂t²w + a₃w² + a₄tw² + a₆w³` satisfied by `w = w(t)`. -/
def wPoly (t r : O) : O :=
  t ^ 3 + W.a₁ * t * r + W.a₂ * t ^ 2 * r + W.a₃ * r ^ 2 + W.a₄ * t * r ^ 2 + W.a₆ * r ^ 3

/-- Solutions in `𝔪` of the Weierstrass fixed-point equation at a parameter `t ∈ 𝔪` are
unique: the difference of two solutions is contracted by a factor in `𝔪`. -/
theorem eq_of_wPoly_fixed {t r r' : O} (ht : t ∈ maximalIdeal O) (hr : r ∈ maximalIdeal O)
    (hr' : r' ∈ maximalIdeal O) (h : r = W.wPoly t r) (h' : r' = W.wPoly t r') : r = r' := by
  have hm : W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') + W.a₄ * t * (r + r') +
      W.a₆ * (r ^ 2 + r * r' + r' ^ 2) ∈ maximalIdeal O := by
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ ht
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ht 2 two_pos)
    · exact Ideal.mul_mem_left _ _ (add_mem hr hr')
    · exact Ideal.mul_mem_left _ _ (add_mem hr hr')
    · exact Ideal.mul_mem_left _ _ (add_mem (add_mem (Ideal.pow_mem_of_mem _ hr 2 two_pos)
        (Ideal.mul_mem_right _ _ hr)) (Ideal.pow_mem_of_mem _ hr' 2 two_pos))
  have hkey : (1 - (W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') +
      W.a₄ * t * (r + r') + W.a₆ * (r ^ 2 + r * r' + r' ^ 2))) * (r - r') = 0 := by
    simp only [wPoly] at h h'
    linear_combination h - h'
  have hu : IsUnit (1 - (W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') +
      W.a₄ * t * (r + r') + W.a₆ * (r ^ 2 + r * r' + r' ^ 2))) :=
    IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal (by simpa using neg_mem hm)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hkey)

/-- The leading coefficient `1 + a₂ Λ + a₄ Λ² + a₆ Λ³` of the chord cubic is a unit for
`Λ` in the maximal ideal. -/
lemma isUnit_chordCoeff {Λ : O} (hΛ : Λ ∈ maximalIdeal O) :
    IsUnit (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) := by
  refine IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal ?_
  rw [show 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3 - 1 =
    W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3 by ring]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ hΛ)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hΛ 2 two_pos)))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hΛ 3 (by lia)))

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]

omit W in
lemma hasEval_pairElim {t₁ t₂ : O} (h₁ : t₁ ∈ maximalIdeal O)
    (h₂ : t₂ ∈ maximalIdeal O) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPSeries.hasEval_of_mem (by rintro (j | j) <;> assumption)

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

omit W in
/-- The value at points of `𝔪^k` of a series whose constant coefficient lies in `𝔪^k`
lies in `𝔪^k`. -/
theorem _root_.ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow
    {σ : Type*} [Finite σ] {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀) {k : ℕ}
    (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ k) (h : MvPowerSeries σ O)
    (hcc : MvPowerSeries.constantCoeff h ∈ maximalIdeal O ^ k) :
    MvPSeries.eval z₀ h ∈ maximalIdeal O ^ k := by
  classical
  have htot := MvPSeries.hasSum_eval hz₀ h
  have hval : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff d h * d.prod (fun s e ↦ z₀ s ^ e) ∈ maximalIdeal O ^ k := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hcc
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (hmem i) _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
  have hsum := tsum_mem (IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out k) hval
  rwa [htot.tsum_eq] at hsum

omit W in
/-- The value at points of `𝔪^j` of a series whose coefficients vanish below total degree
`c` lies in `𝔪^(c·j)`. -/
theorem _root_.ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow_mul
    {σ : Type*} [Finite σ] {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀) {j c : ℕ}
    (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ j) (h : MvPowerSeries σ O)
    (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → MvPowerSeries.coeff d h = 0) :
    MvPSeries.eval z₀ h ∈ maximalIdeal O ^ (c * j) := by
  classical
  have htot := MvPSeries.hasSum_eval hz₀ h
  have hval : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff d h * d.prod (fun s e ↦ z₀ s ^ e) ∈ maximalIdeal O ^ (c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hcoeff d hlt, zero_mul]
      exact zero_mem _
    -- the monomial value lies in `𝔪^(j·degree d)`
    have key : ∀ t : Finset σ, (∏ s ∈ t, z₀ s ^ d s) ∈ maximalIdeal O ^ (j * ∑ s ∈ t, d s) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert s t hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs, Nat.mul_add, pow_add]
        exact Ideal.mul_mem_mul (pow_mul (maximalIdeal O) j (d s) ▸
          Ideal.pow_mem_pow (hmem s) (d s)) ih
    refine Ideal.mul_mem_left _ _
      ((Ideal.pow_le_pow_right (by calc c * j ≤ d.degree * j := by gcongr
        _ = j * d.degree := mul_comm _ _)) ?_)
    have hdeg : d.degree = ∑ s ∈ d.support, d s := rfl
    rw [Finsupp.prod, hdeg]
    exact key d.support
  have hsum := tsum_mem (IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out (c * j)) hval
  rwa [htot.tsum_eq] at hsum

omit W in
/-- The value at points of `𝔪^j` of a series whose coefficients lie in `𝔪^a` and vanish
below total degree `c` lies in `𝔪^(a + c·j)`. -/
theorem _root_.ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow_add_mul
    {σ : Type*} [Finite σ] {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀) {j a c : ℕ}
    (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ j) (h : MvPowerSeries σ O)
    (hcoeff : ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d h ∈ maximalIdeal O ^ a)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < c → MvPowerSeries.coeff d h = 0) :
    MvPSeries.eval z₀ h ∈ maximalIdeal O ^ (a + c * j) := by
  classical
  have htot := MvPSeries.hasSum_eval hz₀ h
  have hval : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff d h * d.prod (fun s e ↦ z₀ s ^ e) ∈
        maximalIdeal O ^ (a + c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hlow d hlt, zero_mul]
      exact zero_mem _
    have key : ∀ t : Finset σ, (∏ s ∈ t, z₀ s ^ d s) ∈ maximalIdeal O ^ (j * ∑ s ∈ t, d s) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert s t hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs, Nat.mul_add, pow_add]
        exact Ideal.mul_mem_mul (pow_mul (maximalIdeal O) j (d s) ▸
          Ideal.pow_mem_pow (hmem s) (d s)) ih
    rw [pow_add]
    refine Ideal.mul_mem_mul (hcoeff d)
      ((Ideal.pow_le_pow_right (by calc c * j ≤ d.degree * j := by gcongr
        _ = j * d.degree := mul_comm _ _)) ?_)
    have hdeg : d.degree = ∑ s ∈ d.support, d s := rfl
    rw [Finsupp.prod, hdeg]
    exact key d.support
  have hsum := tsum_mem (IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out (a + c * j)) hval
  rwa [htot.tsum_eq] at hsum

/-- The value of the fixed-point series `w` at a parameter `t`. -/
noncomputable def wEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.wSeries

/-- The value of the unit-part series `v` (with `w = t³·v`) at a parameter `t`. -/
noncomputable def vEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.vSeries

variable {t : O} (ht : t ∈ maximalIdeal O)

include ht

theorem wEval_mem : W.wEval t ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (MvPSeries.hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht)
    W.wSeries (by rw [W.constantCoeff_wSeries_mv]; exact zero_mem _)

/-- The value of `w` satisfies the Weierstrass fixed-point equation. -/
theorem wEval_eq : W.wEval t = W.wPoly t (W.wEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.wSeries_eq
  simp only [map_add, map_mul, map_pow, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_C, MvPSeries.eval_X] at h
  exact h.trans (by rw [wPoly, wEval])

/-- The factorization `w(t) = t³ · v(t)` of the value of `w`. -/
theorem wEval_eq_cube_mul : W.wEval t = t ^ 3 * W.vEval t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.wSeries_eq_X_pow_three_mul
  simp only [map_mul, map_pow, MvPSeries.evalRingHom_apply,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPSeries.eval_X] at h
  exact h

theorem vEval_sub_one_mem : W.vEval t - 1 ∈ maximalIdeal O := by
  have h := MvPSeries.eval_sub_constantCoeff_mem (MvPSeries.hasEval_of_mem fun _ ↦ ht)
    (fun _ ↦ ht) W.vSeries
  rwa [show MvPowerSeries.constantCoeff W.vSeries = PowerSeries.constantCoeff W.vSeries
    from rfl, W.constantCoeff_vSeries] at h

theorem isUnit_vEval : IsUnit (W.vEval t) :=
  IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal (W.vEval_sub_one_mem ht)

omit ht in
theorem wEval_ne_zero [IsDomain O] (ht : t ∈ maximalIdeal O) (ht0 : t ≠ 0) :
    W.wEval t ≠ 0 := by
  rw [W.wEval_eq_cube_mul ht]
  exact mul_ne_zero (pow_ne_zero 3 ht0) (W.isUnit_vEval ht).ne_zero

omit ht

/-!
### Evaluation of the chord data

The values of `u`, its inverse, the formal inverse `ι`, and the two-parameter chord data
(slope, intercept, third root, addition series) at parameters in the maximal ideal, with
the evaluated forms of their defining identities.
-/

/-- The value of the series `u = 1 - a₁t - a₃w(t)` at a parameter `t`. -/
noncomputable def uEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.uSeries

/-- The value of the inverse of the series `u` at a parameter `t`. -/
noncomputable def duEval (t : O) : O :=
  MvPSeries.eval (fun _ : Unit ↦ t) (PowerSeries.invOfUnit W.uSeries 1)

/-- The value of the formal inverse series `ι` at a parameter `t`. -/
noncomputable def iotaEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.inverseSeries

include ht

theorem uEval_eq : W.uEval t = 1 - W.a₁ * t - W.a₃ * W.wEval t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) (show W.uSeries =
    1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * W.wSeries from rfl)
  simp only [map_sub, map_one, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_C, MvPSeries.eval_X] at h
  exact h

theorem uEval_mul_duEval : W.uEval t * W.duEval t = 1 := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one, MvPSeries.evalRingHom_apply] at h
  exact h

theorem isUnit_uEval : IsUnit (W.uEval t) :=
  IsUnit.of_mul_eq_one _ (W.uEval_mul_duEval ht)

theorem isUnit_duEval : IsUnit (W.duEval t) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact W.uEval_mul_duEval ht)

theorem iotaEval_eq : W.iotaEval t = -(t * W.duEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) (show W.inverseSeries =
    -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl)
  simp only [map_neg, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_X] at h
  exact h

theorem iotaEval_mem : W.iotaEval t ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (MvPSeries.hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht)
    W.inverseSeries (by
      rw [show MvPowerSeries.constantCoeff W.inverseSeries =
        PowerSeries.constantCoeff W.inverseSeries from rfl, W.constantCoeff_inverseSeries]
      exact zero_mem _)

theorem iotaEval_ne_zero [IsDomain O] (ht0 : t ≠ 0) : W.iotaEval t ≠ 0 := by
  rw [W.iotaEval_eq ht]
  exact neg_ne_zero.mpr (mul_ne_zero ht0 (W.isUnit_duEval ht).ne_zero)

/-- A nonzero parameter that is its own formal inverse satisfies `a₁ t + a₃ w(t) = 2`. -/
theorem eq_two_of_iotaEval_self [NoZeroDivisors O] (ht0 : t ≠ 0) (h : t = W.iotaEval t) :
    W.a₁ * t + W.a₃ * W.wEval t = 2 := by
  have hd := W.iotaEval_eq ht
  rw [← h] at hd
  have hdu : W.duEval t = -1 := by
    have hkey : t * (1 + W.duEval t) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hkey with h' | h'
    · exact absurd h' ht0
    · linear_combination h'
  have hu1 : W.uEval t = -1 := by
    have h' := W.uEval_mul_duEval ht
    rw [hdu] at h'
    linear_combination -h'
  have h' := W.uEval_eq ht
  rw [hu1] at h'
  linear_combination h'

omit W in
/-- Evaluation of a one-variable substitution is evaluation at the value. -/
theorem eval_subst_single {f : PowerSeries O} (hf : PowerSeries.constantCoeff f = 0)
    (g : PowerSeries O) :
    MvPSeries.eval (fun _ : Unit ↦ t) (PowerSeries.subst f g) =
      MvPSeries.eval (fun _ : Unit ↦ MvPSeries.eval (fun _ : Unit ↦ t) f) g :=
  MvPSeries.eval_subst (MvPSeries.hasEval_of_mem fun _ ↦ ht)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hf) g

theorem wEval_iotaEval : W.wEval (W.iotaEval t) = -(W.wEval t * W.duEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_wSeries
  rw [map_neg, map_mul] at h
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_subst_single ht W.constantCoeff_inverseSeries] at h
  exact h

theorem iotaEval_iotaEval : W.iotaEval (W.iotaEval t) = t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_self
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_subst_single ht W.constantCoeff_inverseSeries] at h
  rw [show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPSeries.eval_X] at h
  exact h

omit ht

/-- The value of the slope series at a pair of parameters. -/
noncomputable def slopeEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.slopeSeries

/-- The value of the intercept series at a pair of parameters. -/
noncomputable def interceptEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.interceptSeries

/-- The value of the third-root series at a pair of parameters. -/
noncomputable def thirdRootEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.thirdRootSeries

/-- The value of the addition series at a pair of parameters. -/
noncomputable def addEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.addSeries

variable {t₁ t₂ : O} (h₁ : t₁ ∈ maximalIdeal O) (h₂ : t₂ ∈ maximalIdeal O)

include h₁ h₂

omit W in
/-- Evaluating a substituted one-variable series at a pair is evaluation at the value. -/
private lemma eval_pair_subst_single {q : MvPowerSeries (Unit ⊕ Unit) O}
    (hq : MvPowerSeries.constantCoeff q = 0) (g : PowerSeries O) :
    MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        (MvPowerSeries.subst (fun _ : Unit ↦ q) g) =
      MvPSeries.eval (fun _ : Unit ↦
        MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) q) g :=
  MvPSeries.eval_subst (hasEval_pairElim h₁ h₂)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hq) g

omit W in
/-- Evaluating a renamed one-variable series at a pair evaluates at the matching entry. -/
private lemma eval_pair_rename (c : Unit → Unit ⊕ Unit) (g : PowerSeries O) :
    MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) (MvPowerSeries.rename c g) =
      MvPSeries.eval (fun _ : Unit ↦ Sum.elim (fun _ ↦ t₁) (fun _ ↦ t₂) (c ())) g := by
  rw [MvPowerSeries.rename_eq_subst]
  rw [MvPSeries.eval_subst (hasEval_pairElim h₁ h₂) (MvPowerSeries.HasSubst.X_comp c) g]
  congr 1
  funext s
  rw [Function.comp_apply, MvPSeries.eval_X]

/-- The evaluated slope identity: `λ̂·(t₂ - t₁) = w(t₂) - w(t₁)`. -/
theorem slopeEval_mul_sub :
    W.slopeEval t₁ t₂ * (t₂ - t₁) = W.wEval t₂ - W.wEval t₁ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂)) W.slopeSeries_mul_sub
  simp only [map_mul, map_sub, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂, eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  exact h

/-- The evaluated intercept identity: `ν̂ = w(t₁) - λ̂·t₁`. -/
theorem interceptEval_eq :
    W.interceptEval t₁ t₂ = W.wEval t₁ - W.slopeEval t₁ t₂ * t₁ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    (show W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inl ()) from rfl)
  simp only [map_sub, map_mul, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inl] at h
  exact h

theorem slopeEval_mem : W.slopeEval t₁ t₂ ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (hasEval_pairElim h₁ h₂)
    (by rintro (j | j) <;> assumption) W.slopeSeries
    (by rw [show MvPowerSeries.constantCoeff W.slopeSeries = 0 from
      W.constantCoeff_slopeSeries]; exact zero_mem _)

theorem thirdRootEval_mem : W.thirdRootEval t₁ t₂ ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (hasEval_pairElim h₁ h₂)
    (by rintro (j | j) <;> assumption) W.thirdRootSeries
    (by rw [W.constantCoeff_thirdRootSeries]; exact zero_mem _)

/-- The evaluated third-root relation, with the inverse of the cubic's leading
coefficient eliminated. -/
theorem thirdRootEval_relation :
    (1 + W.a₂ * W.slopeEval t₁ t₂ + W.a₄ * W.slopeEval t₁ t₂ ^ 2 +
        W.a₆ * W.slopeEval t₁ t₂ ^ 3) * (W.thirdRootEval t₁ t₂ + t₁ + t₂) =
      -(W.a₁ * W.slopeEval t₁ t₂ + W.a₂ * W.interceptEval t₁ t₂ +
        W.a₃ * W.slopeEval t₁ t₂ ^ 2 +
        2 * W.a₄ * W.slopeEval t₁ t₂ * W.interceptEval t₁ t₂ +
        3 * W.a₆ * W.slopeEval t₁ t₂ ^ 2 * W.interceptEval t₁ t₂) := by
  have hE := hasEval_pairElim (t₁ := t₁) (t₂ := t₂) h₁ h₂
  have hT := congrArg (MvPSeries.evalRingHom hE) (show W.thirdRootSeries =
    -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
      (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 from rfl)
  have hD := congrArg (MvPSeries.evalRingHom hE)
    (MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1
      (by simp [show MvPowerSeries.constantCoeff W.slopeSeries = 0 from
        W.constantCoeff_slopeSeries]))
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPSeries.evalRingHom_apply, MvPSeries.eval_X, MvPSeries.eval_C, Sum.elim_inl,
    Sum.elim_inr] at hT hD
  simp only [show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.slopeSeries =
      W.slopeEval t₁ t₂ from rfl,
    show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.interceptSeries =
      W.interceptEval t₁ t₂ from rfl,
    show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.thirdRootSeries =
      W.thirdRootEval t₁ t₂ from rfl] at hT hD
  set Λ := W.slopeEval t₁ t₂
  set N := W.interceptEval t₁ t₂
  set T := W.thirdRootEval t₁ t₂
  set d := MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1)
  clear_value Λ N T d
  linear_combination (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) * hT -
    (W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N) * hD

/-- The evaluated on-line identity: `w(t̂₃) = λ̂·t̂₃ + ν̂`. -/
theorem wEval_thirdRootEval [IsDomain O] :
    W.wEval (W.thirdRootEval t₁ t₂) =
      W.slopeEval t₁ t₂ * W.thirdRootEval t₁ t₂ + W.interceptEval t₁ t₂ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    W.subst_thirdRootSeries_wSeries
  simp only [map_add, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [eval_pair_subst_single h₁ h₂ W.constantCoeff_thirdRootSeries] at h
  exact h

/-- The evaluated addition series is the formal inverse of the evaluated third root. -/
theorem addEval_eq : W.addEval t₁ t₂ = W.iotaEval (W.thirdRootEval t₁ t₂) := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    (show W.addSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.inverseSeries from rfl)
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_pair_subst_single h₁ h₂ W.constantCoeff_thirdRootSeries] at h
  exact h

omit h₁ h₂ in
/-- The addition series deviates from `t₁ + t₂` by `𝔪^(2j)` when both parameters lie in
`𝔪^j`: the formal group law is `t₁ + t₂` to first order. -/
theorem addEval_sub_add_mem {j : ℕ} (hj : j ≠ 0) (h₁ : t₁ ∈ maximalIdeal O ^ j)
    (h₂ : t₂ ∈ maximalIdeal O ^ j) :
    W.addEval t₁ t₂ - (t₁ + t₂) ∈ maximalIdeal O ^ (2 * j) := by
  have h₁' : t₁ ∈ maximalIdeal O := Ideal.pow_le_self hj h₁
  have h₂' : t₂ ∈ maximalIdeal O := Ideal.pow_le_self hj h₂
  have hE := hasEval_pairElim h₁' h₂'
  have heval : W.addEval t₁ t₂ - t₁ - t₂ =
      MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        (W.addSeries - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) := by
    rw [MvPSeries.eval_sub hE, MvPSeries.eval_sub hE, MvPSeries.eval_X, MvPSeries.eval_X]
    rfl
  rw [show W.addEval t₁ t₂ - (t₁ + t₂) = W.addEval t₁ t₂ - t₁ - t₂ by ring, heval]
  exact MvPSeries.eval_mem_maximalIdeal_pow_mul hE (by rintro (u | u) <;> assumption) _
    (fun d hd ↦ W.coeff_addSeries_sub_of_degree_lt hd)

/-- The symmetric evaluated intercept identity: `ν̂ = w(t₂) - λ̂·t₂`. -/
theorem interceptEval_eq' :
    W.interceptEval t₁ t₂ = W.wEval t₂ - W.slopeEval t₁ t₂ * t₂ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂)) W.interceptSeries_eq
  simp only [map_sub, map_mul, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inr] at h
  exact h

omit h₁ h₂ in
@[simp]
theorem wEval_zero : W.wEval 0 = 0 := by
  rw [W.wEval_eq_cube_mul (zero_mem _)]
  ring

omit h₁ h₂ in
@[simp]
theorem iotaEval_zero : W.iotaEval 0 = 0 := by
  rw [W.iotaEval_eq (zero_mem _)]
  ring

/-- The third root does not vanish when the two points have distinct `x`-coordinates
(else the chord would be vertical). -/
theorem thirdRootEval_ne_zero [IsDomain O] (hx : t₁ * W.wEval t₂ ≠ t₂ * W.wEval t₁) :
    W.thirdRootEval t₁ t₂ ≠ 0 := by
  intro h
  have honl := W.wEval_thirdRootEval h₁ h₂
  rw [h, mul_zero, zero_add, W.wEval_zero] at honl
  refine hx ?_
  have hν : W.interceptEval t₁ t₂ * (t₂ - t₁) = t₂ * W.wEval t₁ - t₁ * W.wEval t₂ := by
    linear_combination t₂ * W.interceptEval_eq h₁ h₂ - t₁ * W.interceptEval_eq' h₁ h₂
  rw [← honl, zero_mul] at hν
  linear_combination hν

omit h₂ in
/-- The evaluated formal inverse identity: `F(t, ι(t)) = 0`. -/
theorem addEval_iotaEval : W.addEval t₁ (W.iotaEval t₁) = 0 := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t₁ := MvPSeries.hasEval_of_mem fun _ ↦ h₁
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_addSeries
  rw [map_zero] at h
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [MvPSeries.eval_subst hE (MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    rintro (j | j)
    · exact MvPowerSeries.constantCoeff_X ()
    · exact W.constantCoeff_inverseSeries))] at h
  rw [show (fun s ↦ MvPSeries.eval (fun _ : Unit ↦ t₁)
      ((Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
        fun _ ↦ W.inverseSeries) s)) =
      (Sum.elim (fun _ ↦ t₁) fun _ ↦ W.iotaEval t₁) from funext fun s ↦ by
    rcases s with u | u
    · exact MvPSeries.eval_X _ _
    · rfl] at h
  exact h

omit h₁ h₂

/-- The formal inverse on the `𝔪`-points of the formal group of a Weierstrass curve. -/
noncomputable def negPoint (z : W.formalGroupLaw.Points) : W.formalGroupLaw.Points :=
  fun _ ↦ ⟨W.iotaEval (z ()), W.iotaEval_mem (z ()).2⟩

@[simp]
theorem negPoint_apply_coe (z : W.formalGroupLaw.Points) :
    ((W.negPoint z) () : O) = W.iotaEval (z ()) := rfl

/-- The coordinate of a sum of `𝔪`-points is the evaluated addition series. -/
theorem add_apply_coe_eq_addEval (z z' : W.formalGroupLaw.Points) :
    ((z + z') () : O) = W.addEval (z ()) (z' ()) := rfl

/-- The coordinate of an `m`-fold multiple is the value of the multiplication-by-`m`
series at the parameter. -/
theorem nsmul_apply_coe_eq_eval (z : W.formalGroupLaw.Points) (m : ℕ) :
    ((m • z) () : O) = MvPSeries.eval (fun _ : Unit ↦ (z () : O))
      (W.formalGroupLaw.mulSeries m) := by
  induction m with
  | zero =>
    rw [zero_smul, FormalGroupLaw.mulSeries_zero, MvPSeries.eval_zero,
      FormalGroupLaw.zero_apply_coe]
  | succ m ih =>
    have hE : MvPowerSeries.HasEval (fun _ : Unit ↦ (z () : O)) :=
      MvPSeries.hasEval_of_mem fun _ ↦ (z ()).2
    rw [succ_nsmul', add_apply_coe_eq_addEval, ih, FormalGroupLaw.mulSeries_succ,
      MvPSeries.eval_subst hE (W.formalGroupLaw.hasSubst_mulSeries_pair m), addEval]
    congr 1
    funext i
    rcases i with u | u
    · rw [Sum.elim_inl, Sum.elim_inl, MvPSeries.eval_X]
    · rw [Sum.elim_inr, Sum.elim_inr]

/-- First-order congruence for multiples: the parameter of `m • z` lies in the same
`𝔪`-power level as the parameter of `z` and is congruent to `m` times it modulo the
double level. -/
theorem nsmul_apply_coe_mem_and_sub_mem {z : W.formalGroupLaw.Points} {k : ℕ} (hk : k ≠ 0)
    (hz : (z () : O) ∈ maximalIdeal O ^ k) (m : ℕ) :
    ((m • z) () : O) ∈ maximalIdeal O ^ k ∧
      ((m • z) () : O) - m • (z () : O) ∈ maximalIdeal O ^ (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := W.addEval_sub_add_mem hk hz ih.1
    have hle : maximalIdeal O ^ (2 * k) ≤ maximalIdeal O ^ k :=
      Ideal.pow_le_pow_right (by lia)
    constructor
    · rw [succ_nsmul', add_apply_coe_eq_addEval]
      have h2 : W.addEval (z () : O) ((m • z) () : O) =
          ((z () : O) + ((m • z) () : O)) +
            (W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + ((m • z) () : O))) := by
        ring
      rw [h2]
      exact add_mem (add_mem hz ih.1) (hle h1)
    · rw [succ_nsmul', add_apply_coe_eq_addEval, succ_nsmul']
      have h2 : W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + m • (z () : O)) =
          (W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + ((m • z) () : O))) +
            (((m • z) () : O) - m • (z () : O)) := by
        ring
      rw [h2]
      exact add_mem h1 ih.2

/-- The formal inverse is a right inverse for the addition of `𝔪`-points. -/
theorem add_negPoint (z : W.formalGroupLaw.Points) : z + W.negPoint z = 0 := by
  funext i
  refine Subtype.ext ?_
  rw [show ((z + W.negPoint z) i : O) = W.addEval (z ()) (W.iotaEval (z ())) from rfl,
    W.addEval_iotaEval (z ()).2]
  rfl

end WeierstrassCurve

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/Foundations.lean -/


section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1000000

/-!
# Valuation estimates for the integral model of a Weierstrass curve

This file specializes the formal-group evaluation layer to `O = 𝒪_v` (the valuation ring of an
adic completion) and collects the technical estimates on which the geometric results rest: the
valuation-integrality bookkeeping for the coordinates and coefficients of an integral model, the
parameter-level vanishing of torsion in the kernel of reduction (`points_eq_zero_of_nsmul_*`, via
the scaled formal logarithm), and the compactness and finite-quotient facts used downstream for
the finite-index statements.
-/

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

instance factIsAdic_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩

end IsDedekindDomain.HeightOneSpectrum

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}

private lemma algebraMap_eq_coe (x : v.adicCompletionIntegers K) :
    algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x =
      (x : v.adicCompletion K) := rfl

lemma valued_coe_le_one (x : v.adicCompletionIntegers K) :
    Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 := x.2

/-- The valuation of (the coercion of) a unit of `𝒪_v` is `1`. -/
lemma valued_coe_isUnit {a : v.adicCompletionIntegers K} (ha : IsUnit a) :
    Valued.v ((a : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
  (Valuation.integer.integers (Valued.v)).isUnit_iff_valuation_eq_one.mp ha

/-- Membership in the maximal ideal of `𝒪_v` is the valuation bound `exp (-1)`. -/
lemma mem_maximalIdeal_iff {x : v.adicCompletionIntegers K} :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ exp (-1 : ℤ) := by
  have h := mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)
  rwa [pow_one] at h

/-- An element within distance `exp (-n)` of an integral element is integral. -/
lemma valued_le_one_of_sub {a b : v.adicCompletion K} {n : ℕ}
    (h : Valued.v (a - b) ≤ exp (-(n : ℤ))) (hb : Valued.v b ≤ 1) : Valued.v a ≤ 1 := by
  rw [show a = (a - b) + b by ring]
  refine le_trans (Valued.v.map_add _ _) (max_le (h.trans ?_) hb)
  rw [← exp_zero, exp_le_exp]
  lia

lemma coe_wEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact W₀.wEval_ne_zero hm h0

lemma coe_duEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact (W₀.isUnit_duEval hm).ne_zero

private lemma valued_lhs_eq_rhs {x y : v.adicCompletion K} (hxy : W.Equation x y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) =
      Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg Valued.v (by linear_combination (W.equation_iff x y).mp hxy)

lemma coe_iotaEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -((t : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.iotaEval_eq hm)
  push_cast at h
  exact h

lemma coe_wEval_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval (W₀.iotaEval t) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -(((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_iotaEval hm)
  push_cast at h
  exact h

lemma coe_uEval_mul_duEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
      ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_mul_duEval hm)
  push_cast at h
  exact h

section

include hW

lemma coe_a₁ : ((W₀.a₁ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₁ := by
  rw [← hW, WeierstrassCurve.map_a₁, algebraMap_eq_coe]

lemma coe_a₂ : ((W₀.a₂ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₂ := by
  rw [← hW, WeierstrassCurve.map_a₂, algebraMap_eq_coe]

lemma coe_a₃ : ((W₀.a₃ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₃ := by
  rw [← hW, WeierstrassCurve.map_a₃, algebraMap_eq_coe]

lemma coe_a₄ : ((W₀.a₄ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₄ := by
  rw [← hW, WeierstrassCurve.map_a₄, algebraMap_eq_coe]

lemma coe_a₆ : ((W₀.a₆ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₆ := by
  rw [← hW, WeierstrassCurve.map_a₆, algebraMap_eq_coe]

lemma valued_a₁ : Valued.v W.a₁ ≤ 1 := coe_a₁ hW ▸ valued_coe_le_one W₀.a₁
lemma valued_a₂ : Valued.v W.a₂ ≤ 1 := coe_a₂ hW ▸ valued_coe_le_one W₀.a₂
lemma valued_a₃ : Valued.v W.a₃ ≤ 1 := coe_a₃ hW ▸ valued_coe_le_one W₀.a₃
lemma valued_a₄ : Valued.v W.a₄ ≤ 1 := coe_a₄ hW ▸ valued_coe_le_one W₀.a₄
private lemma valued_a₆ : Valued.v W.a₆ ≤ 1 := coe_a₆ hW ▸ valued_coe_le_one W₀.a₆

/-- For `v(x) > 1`, the right-hand side of the Weierstrass equation has valuation `v(x)³`. -/
private lemma valued_rhs_eq {x : v.adicCompletion K} (hA1 : 1 < Valued.v x) :
    Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = Valued.v x ^ 3 := by
  set A := Valued.v x
  have h1 : Valued.v (W.a₂ * x ^ 2) ≤ A ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (valued_a₂ hW) le_rfl).trans_eq (one_mul _)
  have h2 : Valued.v (W.a₄ * x) ≤ A ^ 2 := by
    rw [map_mul]
    exact ((mul_le_mul' (valued_a₄ hW) le_rfl).trans_eq (one_mul _)).trans
      (le_self_pow hA1.le (by lia))
  have h3 : Valued.v W.a₆ ≤ A ^ 2 :=
    (valued_a₆ hW).trans (hA1.le.trans (le_self_pow hA1.le (by lia)))
  have hlow : Valued.v (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆)) < A ^ 3 :=
    lt_of_le_of_lt ((Valued.v.map_add _ _).trans
      (max_le h1 ((Valued.v.map_add _ _).trans (max_le h2 h3))))
      (pow_lt_pow_right₀ hA1 (by lia))
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hlow), map_pow]

/-- For integral `x`, the right-hand side of the Weierstrass equation is integral. -/
private lemma valued_rhs_le {x : v.adicCompletion K} (hA1 : Valued.v x ≤ 1) :
    Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) ≤ 1 := by
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ (le_trans (Valued.v.map_add _ _)
    (max_le ?_ (le_trans (Valued.v.map_add _ _) (max_le ?_ (valued_a₆ hW))))))
  · rw [map_pow]
    exact pow_le_one' hA1 3
  · rw [map_mul, map_pow]
    exact mul_le_one' (valued_a₂ hW) (pow_le_one' hA1 2)
  · rw [map_mul]
    exact mul_le_one' (valued_a₄ hW) hA1

/-- When `v(y)` dominates `v(x)` and exceeds `1`, the left-hand side of the Weierstrass
equation has valuation `v(y)²`. -/
private lemma valued_lhs_eq {x y : v.adicCompletion K} (hAB : Valued.v x < Valued.v y)
    (hB1 : 1 < Valued.v y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = Valued.v y ^ 2 := by
  set B := Valued.v y
  have h2 : Valued.v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * B ≤ 1 * Valued.v x * B :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) le_rfl) le_rfl
      _ = Valued.v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : Valued.v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc Valued.v W.a₃ * B ≤ 1 * B := mul_le_mul' (valued_a₃ hW) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _
    (by rw [map_pow]; exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h2 h3)), map_pow]

/-- A common bound `C ≥ 1` on `v(x)` and `v(y)` bounds the left-hand side of the
Weierstrass equation by `C²`. -/
private lemma valued_lhs_le {x y : v.adicCompletion K} {C : ℤᵐ⁰} (hxC : Valued.v x ≤ C)
    (hyC : Valued.v y ≤ C) (h1C : 1 ≤ C) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ (le_trans (Valued.v.map_add _ _)
    (max_le ?_ ?_)))
  · rw [map_pow]
    exact pow_le_pow_left' hyC 2
  · rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * Valued.v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc Valued.v W.a₃ * Valued.v y ≤ 1 * C := mul_le_mul' (valued_a₃ hW) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)

/-- No point on the curve has `v(x) = exp 1`: an `x`-pole has even order. -/
lemma valued_ne_exp_one {x y : v.adicCompletion K} (hxy : W.Equation x y) :
    Valued.v x ≠ exp (1 : ℤ) := by
  intro hA1
  have hval := valued_lhs_eq_rhs hxy
  have hRHS : Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = exp (3 : ℤ) := by
    rw [valued_rhs_eq hW (by rw [hA1, ← exp_zero, exp_lt_exp]; lia), hA1, ← exp_nsmul,
      nsmul_eq_mul]
    norm_num
  rcases le_or_gt (Valued.v y) (exp 1) with hB1 | hB1
  · -- `v(y) ≤ exp 1` bounds the left-hand side by `exp 2 < exp 3`
    have hle := valued_lhs_le hW hA1.le hB1 (by rw [← exp_zero, exp_le_exp]; lia)
    rw [hval, hRHS, show (exp 1 : ℤᵐ⁰) ^ 2 = exp (2 : ℤ) by
      rw [← exp_nsmul, nsmul_eq_mul]; norm_num, exp_le_exp] at hle
    lia
  · -- `v(y) > exp 1` gives `v(y)² = exp 3`, impossible by parity
    have hB3 : Valued.v y ^ 2 = exp (3 : ℤ) := by
      rw [← valued_lhs_eq hW (hA1 ▸ hB1) ((by rw [← exp_zero, exp_lt_exp]; lia :
        (1 : ℤᵐ⁰) < exp (1 : ℤ)).trans hB1), hval, hRHS]
    obtain ⟨b, hb⟩ : ∃ b : ℤ, Valued.v y = exp b :=
      ⟨_, (exp_log (exp_pos.trans hB1).ne').symm⟩
    rw [hb, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hB3
    push_cast at hB3
    lia

/-- On an affine point of the kernel of reduction, `v(y)² = v(x)³`; in particular `y ≠ 0`,
and the parameter `-x/y` and the value `-1/y` lie in the maximal ideal. -/
lemma valued_of_mem {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    y ≠ 0 ∧ Valued.v (-x / y) ≤ exp (-1 : ℤ) ∧ Valued.v (-1 / y) ≤ exp (-1 : ℤ) := by
  have hA1 : (1 : ℤᵐ⁰) < Valued.v x :=
    lt_of_lt_of_le (by rw [← exp_zero]; exact exp_lt_exp.mpr (by lia)) hx
  have hval := valued_lhs_eq_rhs hxy
  have hRHS := valued_rhs_eq hW hA1
  -- `v(y) ≤ v(x)` would bound the left-hand side by `v(x)² < v(x)³`
  have hBA : Valued.v x < Valued.v y := by
    by_contra hle
    push Not at hle
    have h := valued_lhs_le hW le_rfl hle hA1.le
    rw [hval, hRHS] at h
    exact absurd h (not_le.mpr (pow_lt_pow_right₀ hA1 (by lia)))
  have hB1 : (1 : ℤᵐ⁰) < Valued.v y := hA1.trans hBA
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hB1
  have hBA3 : Valued.v y ^ 2 = Valued.v x ^ 3 := by
    rw [← valued_lhs_eq hW hBA hB1, hval, hRHS]
  -- pass to exponents
  obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v x = exp a :=
    ⟨_, (exp_log (zero_lt_one.trans hA1).ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, Valued.v y = exp b :=
    ⟨_, (exp_log (zero_lt_one.trans hB1).ne').symm⟩
  have h2a : (2 : ℤ) ≤ a := by rwa [ha, exp_le_exp] at hx
  have h23 : 2 * b = 3 * a := by
    rw [ha, hb, ← exp_nsmul, ← exp_nsmul, exp_inj] at hBA3
    push_cast [nsmul_eq_mul] at hBA3
    exact hBA3
  refine ⟨hy0, ?_, ?_⟩
  · rw [map_div₀, Valuation.map_neg, ha, hb, ← exp_sub, exp_le_exp]
    lia
  · rw [map_div₀, Valuation.map_neg, map_one, hb, ← exp_zero, ← exp_sub, exp_le_exp]
    lia

/-- An affine point outside the kernel of reduction has integral coordinates: the only
poles on a Weierstrass curve with integral coefficients have even order at `x`. -/
lemma integral_of_not_mem {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : ¬ exp (2 : ℤ) ≤ Valued.v x) :
    Valued.v x ≤ 1 ∧ Valued.v y ≤ 1 := by
  have hA1 : Valued.v x ≤ 1 := by
    rcases eq_or_ne (Valued.v x) 0 with h0 | h0
    · exact h0 ▸ WithZero.zero_le _
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v x = exp a := ⟨_, (exp_log h0).symm⟩
      have ha1 : a ≤ 1 := by
        by_contra hlt
        exact hx (ha ▸ exp_le_exp.mpr (by lia))
      rcases eq_or_lt_of_le ha1 with h1 | h1
      · exact absurd (by rw [ha, h1]) (valued_ne_exp_one hW hxy)
      · rw [ha, ← exp_zero, exp_le_exp]
        lia
  refine ⟨hA1, ?_⟩
  by_contra hB1
  push Not at hB1
  have h := valued_rhs_le hW hA1
  rw [← valued_lhs_eq_rhs hxy, valued_lhs_eq hW (hA1.trans_lt hB1) hB1] at h
  exact absurd h (not_le.mpr (one_lt_pow₀ hB1 (by lia)))

/-- The coerced Weierstrass fixed-point equation for the value of `w`. -/
lemma coe_wEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 +
        W.a₁ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₂ * (t : v.adicCompletion K) ^ 2 *
          ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₃ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₄ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₆ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_eq hm)
  rw [wPoly] at h
  push_cast at h
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at h
  exact h

/-- The coerced form of the evaluated `u`-series. -/
lemma coe_uEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      1 - W.a₁ * t - W.a₃ *
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_eq hm)
  push_cast at h
  rw [coe_a₁ hW, coe_a₃ hW] at h
  exact h

/-- The coerced chord-cubic leading coefficient does not vanish. -/
lemma coe_chordCoeff_ne_zero {Λ : v.adicCompletionIntegers K}
    (hΛ : Λ ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    (1 : v.adicCompletion K) +
      W.a₂ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) +
      W.a₄ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
      W.a₆ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 ≠ 0 := by
  intro hc
  apply (W₀.isUnit_chordCoeff hΛ).ne_zero
  refine Subtype.coe_injective ?_
  push_cast
  rw [coe_a₂ hW, coe_a₄ hW, coe_a₆ hW]
  exact hc

/-- Near a `2`-torsion base point `(x₀, y₀)`, the second factor of the finite-difference
identity `(y - negY x₀ y₀) * (y - y₀) = (x - x₀) * (…)` is congruent to the negative of the
partial derivative in `x` at the base point, hence has the same valuation `exp c`. -/
lemma valued_num_of_two_torsion {x₀ y₀ x y : v.adicCompletion K} {c : ℤ} {s : ℕ}
    (hx₀ : Valued.v x₀ ≤ 1)
    (hc : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = exp c)
    (hsc : 1 - c ≤ (s : ℤ)) (hx : Valued.v (x - x₀) ≤ exp (-(s : ℤ)))
    (hy : Valued.v (y - y₀) ≤ exp (-(s : ℤ))) :
    Valued.v (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) = exp c := by
  have hdiff : Valued.v ((x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) -
      -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄))) ≤ exp (-(s : ℤ)) := by
    rw [show (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) -
        -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) =
        (x - x₀) * (x + 2 * x₀ + W.a₂) - W.a₁ * (y - y₀) by ring]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_mul' hx ?_) (by rw [mul_one])
      refine le_trans (Valued.v.map_add _ _) (max_le (le_trans (Valued.v.map_add _ _)
        (max_le (valued_le_one_of_sub hx hx₀) ?_)) (valued_a₂ hW))
      calc Valued.v (2 * x₀) ≤ Valued.v 2 * Valued.v x₀ := le_of_eq (map_mul _ _ _)
        _ ≤ 1 * 1 := mul_le_mul' (valued_coe_le_one 2) hx₀
        _ = 1 := one_mul 1
    · rw [map_mul]
      exact le_trans (mul_le_mul' (valued_a₁ hW) hy) (by rw [one_mul])
  rw [show x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y =
      -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) +
      ((x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) -
        -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄))) by ring,
    Valuation.map_add_eq_of_lt_left, Valuation.map_neg, hc]
  refine lt_of_le_of_lt hdiff ?_
  rw [Valuation.map_neg, hc, exp_lt_exp]
  lia

end

/-- Lower bound for the valuation of the chord slope towards the negative of the base
point, from the product form of the numerator valuation supplied by the finite-difference
identity. -/
lemma exp_one_le_valued_slope {x₀ y₀ x y : v.adicCompletion K} {c : ℤ} {s : ℕ}
    (hxx : x ≠ x₀) (hsc : 1 - c ≤ (s : ℤ)) (hy : Valued.v (y - y₀) ≤ exp (-(s : ℤ)))
    (hprod : Valued.v (y - W.negY x₀ y₀) * Valued.v (y - y₀) = Valued.v (x - x₀) * exp c) :
    exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀)) := by
  obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
    ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
  obtain ⟨dy, hdy⟩ : ∃ dy : ℤ, Valued.v (y - y₀) = exp dy := by
    refine ⟨_, (exp_log fun h0 ↦ ?_).symm⟩
    rw [h0, mul_zero, hdx] at hprod
    exact mul_ne_zero exp_ne_zero exp_ne_zero hprod.symm
  obtain ⟨nv, hnv⟩ : ∃ nv : ℤ, Valued.v (y - W.negY x₀ y₀) = exp nv := by
    refine ⟨_, (exp_log fun h0 ↦ ?_).symm⟩
    rw [h0, zero_mul, hdx] at hprod
    exact mul_ne_zero exp_ne_zero exp_ne_zero hprod.symm
  rw [hnv, hdy, hdx, ← exp_add, ← exp_add, exp_inj] at hprod
  have hdy' : dy ≤ -(s : ℤ) := by rwa [hdy, exp_le_exp] at hy
  rw [map_div₀, hnv, hdx, ← exp_sub, exp_le_exp]
  lia

/-- The formal inverse preserves the valuation of the parameter. -/
private lemma valued_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    Valued.v ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v (t : v.adicCompletion K) := by
  rw [coe_iotaEval_eq hm, Valuation.map_neg, map_mul,
    valued_coe_isUnit (W₀.isUnit_duEval hm), mul_one]

/-- The valuation of (the coercion of) `w(t)` is `v(t)³`. -/
private lemma valued_coe_wEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    Valued.v ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v (t : v.adicCompletion K) ^ 3 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_eq_cube_mul hm)
  push_cast at h
  rw [h, map_mul, map_pow, valued_coe_isUnit (W₀.isUnit_vEval hm), mul_one]

private lemma ne_of_valued_lt {a b : v.adicCompletionIntegers K}
    (h : Valued.v (a : v.adicCompletion K) < Valued.v (b : v.adicCompletion K)) : a ≠ b :=
  fun he ↦ h.ne (by rw [he])

/-- A parameter of valuation smaller than that of `2` is not its own formal inverse. -/
private lemma ne_iotaEval_self {s : v.adicCompletionIntegers K}
    (hsm : s ∈ maximalIdeal (v.adicCompletionIntegers K)) (hs0 : s ≠ 0)
    (h2 : Valued.v (s : v.adicCompletion K) <
      Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    s ≠ W₀.iotaEval s := by
  intro h
  have hws_le : Valued.v ((W₀.wEval s : v.adicCompletionIntegers K) : v.adicCompletion K) ≤
      Valued.v (s : v.adicCompletion K) := by
    rw [valued_coe_wEval hsm]
    calc Valued.v (s : v.adicCompletion K) ^ 3
        = Valued.v (s : v.adicCompletion K) * Valued.v (s : v.adicCompletion K) ^ 2 :=
          pow_succ' _ 2
      _ ≤ Valued.v (s : v.adicCompletion K) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' (valued_coe_le_one s) 2)
      _ = Valued.v (s : v.adicCompletion K) := mul_one _
  have hcoe2 := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.eq_two_of_iotaEval_self hsm hs0 h)
  push_cast at hcoe2
  have hval2 : Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K) ≤
      Valued.v (s : v.adicCompletion K) := by
    rw [← hcoe2]
    refine le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' (valued_coe_le_one _) le_rfl).trans_eq (one_mul _)
    · rw [map_mul]
      calc Valued.v (W₀.a₃ : v.adicCompletion K) *
            Valued.v ((W₀.wEval s : v.adicCompletionIntegers K) : v.adicCompletion K)
          ≤ 1 * Valued.v (s : v.adicCompletion K) :=
            mul_le_mul' (valued_coe_le_one _) hws_le
        _ = Valued.v (s : v.adicCompletion K) := one_mul _
  exact absurd (lt_of_le_of_lt hval2 h2) (lt_irrefl _)

/-- An auxiliary parameter in `𝔪` avoiding a given nonzero parameter, its formal inverse,
and its own formal inverse: any high enough power of a uniformizer works. -/
private lemma exists_aux_param [CharZero K] {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ∃ s : v.adicCompletionIntegers K, s ∈ maximalIdeal (v.adicCompletionIntegers K) ∧
      s ≠ 0 ∧ s ≠ t ∧ s ≠ W₀.iotaEval t ∧ s ≠ W₀.iotaEval s := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have h20 : ((2 : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    exact_mod_cast (two_ne_zero : (2 : v.adicCompletion K) ≠ 0)
  -- an auxiliary parameter `s = π^k` of very small valuation
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπv : Valued.v ((π : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-1) := by
    have h := v.valued_irreducible_adicCompletionIntegers hπ
    rwa [algebraMap_eq_coe] at h
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact h0
  obtain ⟨m, htv⟩ : ∃ m : ℤ, Valued.v (t :
      v.adicCompletion K) = exp m := ⟨_, (exp_log ht0').symm⟩
  have hm1 : m ≤ -1 := by
    have h := mem_maximalIdeal_iff.mp hm
    rwa [htv, exp_le_exp] at h
  obtain ⟨c, h2v⟩ : ∃ c : ℤ, Valued.v ((2 : v.adicCompletionIntegers K) :
      v.adicCompletion K) = exp c := ⟨_, (exp_log (by simp [h20])).symm⟩
  have hc0 : c ≤ 0 := by
    have h := valued_coe_le_one (2 : v.adicCompletionIntegers K)
    rwa [h2v, ← exp_zero, exp_le_exp] at h
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, (k : ℤ) = max (-m) (-c) + 1 :=
    ⟨(max (-m) (-c) + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨s, hsdef⟩ : ∃ s : v.adicCompletionIntegers K, s = π ^ k := ⟨_, rfl⟩
  have hsv : Valued.v ((s : v.adicCompletionIntegers K) : v.adicCompletion K) =
      exp (-(k : ℤ)) := by
    rw [hsdef]
    push_cast
    rw [map_pow, hπv, ← exp_nsmul, nsmul_eq_mul]
    congr 1
    ring
  have hks : -(k : ℤ) < m := by omega
  have hkc : -(k : ℤ) < c := by omega
  have hsm : s ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    mem_maximalIdeal_iff.mpr (by rw [hsv, exp_le_exp]; lia)
  have hs0 : s ≠ 0 := by
    rw [hsdef]
    exact pow_ne_zero _ hπ.ne_zero
  refine ⟨s, hsm, hs0, ?_, ?_, ?_⟩
  · exact ne_of_valued_lt (by rw [hsv, htv, exp_lt_exp]; exact hks)
  · refine ne_of_valued_lt ?_
    rw [valued_iotaEval hm, hsv, htv, exp_lt_exp]
    exact hks
  · exact ne_iotaEval_self hsm hs0 (by rw [hsv, h2v, exp_lt_exp]; exact hkc)

private lemma ne_of_coe_ne {z z' : W₀.formalGroupLaw.Points}
    (h : (z () : v.adicCompletionIntegers K) ≠ (z' () : v.adicCompletionIntegers K)) :
    z ≠ z' :=
  fun h' ↦ h (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h')

/-- An auxiliary point of the formal group avoiding a given nonzero point `z`, its formal
inverse, and its own formal inverse (so that all sums involved in doubling `z` are chord
cases). -/
lemma exists_aux_point [CharZero K] {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    ∃ u : W₀.formalGroupLaw.Points, (u () : v.adicCompletionIntegers K) ≠ 0 ∧
      u ≠ z ∧ u ≠ W₀.negPoint z ∧ W₀.negPoint u ≠ z ∧ W₀.negPoint u ≠ W₀.negPoint z ∧
      (u () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (u ()) := by
  obtain ⟨s, hsm, hs0, hst, hsιt, hsιs⟩ := exists_aux_param (z ()).2 h0
  -- naming the point gives it the type `Points` syntactically, so `rw` can pass through
  -- `negPoint u` (a term of type `Unit → maximalIdeal _` is only defeq to `Points`)
  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨s, hsm⟩
  refine ⟨u, hs0, ne_of_coe_ne hst, ne_of_coe_ne ?_, ne_of_coe_ne ?_, ne_of_coe_ne ?_, hsιs⟩
  · rw [W₀.negPoint_apply_coe]
    exact hsιt
  · rw [W₀.negPoint_apply_coe]
    exact fun h ↦ hsιt ((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h))
  · rw [W₀.negPoint_apply_coe, W₀.negPoint_apply_coe]
    exact fun h ↦ hst (((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h)).trans
      (W₀.iotaEval_iotaEval (z ()).2))

/-- The valuation of the `x`-coordinate `t/w(t)` is `v(t)⁻²`. -/
theorem valued_formalPoint_x
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    Valued.v ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K)) =
      (Valued.v (t : v.adicCompletion K))⁻¹ ^ 2 := by
  have hvE : Valued.v ((W₀.vEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
    valued_coe_isUnit (W₀.isUnit_vEval ht)
  have hw : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 * ((W₀.vEval t : v.adicCompletionIntegers K) :
        v.adicCompletion K) := by
    rw [W₀.wEval_eq_cube_mul ht]
    push_cast
    rfl
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ht0
  rw [map_div₀, hw, map_mul, map_pow, hvE, mul_one, inv_pow, pow_succ',
    div_mul_eq_div_div, div_self ht0', one_div]

/-- The parameter of a sum of `𝔪`-points lies in every `𝔪`-power containing both
parameters (evaluation of the addition series preserves the level). -/
lemma add_param_mem_pow {z z' : W₀.formalGroupLaw.Points} {n : ℕ}
    (hz : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1))
    (hz' : (z' () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1)) :
    ((z + z') () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
  rw [W₀.add_apply_coe_eq_addEval]
  refine MvPSeries.eval_mem_maximalIdeal_pow (hasEval_pairElim (z ()).2 (z' ()).2)
    (by rintro (j | j) <;> assumption) W₀.addSeries ?_
  rw [W₀.constantCoeff_addSeries]
  exact zero_mem _

/-- For a nonzero parameter `t ∈ 𝔪`, membership in `𝔪^(n+1)` is the pole condition on
the `x`-coordinate of the associated point. -/
private lemma exists_pi_pow_factor {π t : v.adicCompletionIntegers K} {n : ℕ}
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π})
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1)) :
    ∃ s ∈ maximalIdeal (v.adicCompletionIntegers K), t = π ^ n * s := by
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht
  obtain ⟨u, hu⟩ := ht
  refine ⟨π * u, ?_, by rw [hu, pow_succ]; ring⟩
  rw [hmax]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)

private lemma points_ne_zero_param {z : W₀.formalGroupLaw.Points} (hz0 : z ≠ 0) :
    (z () : v.adicCompletionIntegers K) ≠ 0 :=
  fun h ↦ hz0 (funext fun i ↦ by cases i; exact Subtype.ext h)

/-- A point of the formal group killed by a prime different from the residue
characteristic is trivial. -/
lemma points_eq_zero_of_nsmul_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hqp : q ≠ p) {z : W₀.formalGroupLaw.Points} (hz : q • z = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨k, hk1, hkv⟩ := ChabautyColeman.exists_valued_eq_exp_neg (z ()).2
    (points_ne_zero_param hz0)
  have htk : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ k :=
    (v.mem_maximalIdeal_pow_iff (K := K)).mpr hkv.le
  have hcong := (W₀.nsmul_apply_coe_mem_and_sub_mem (Nat.one_le_iff_ne_zero.mp hk1) htk q).2
  rw [hz, FormalGroupLaw.zero_apply_coe, zero_sub, nsmul_eq_mul] at hcong
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem
    fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm).exists_left_inv
  have ht2k : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (2 * k) := by
    rw [show (z () : v.adicCompletionIntegers K) = u * ((q : v.adicCompletionIntegers K) *
      (z () : v.adicCompletionIntegers K)) by rw [← mul_assoc, hu, one_mul]]
    exact Ideal.mul_mem_left _ _ (by simpa using neg_mem hcong)
  have hle := (v.mem_maximalIdeal_pow_iff (K := K)).mp ht2k
  rw [hkv, exp_le_exp] at hle
  push_cast at hle
  lia

/-- The multiplication-by-`p` series splits as `p·X + A + B` with `A` supported in
degrees `≥ 2` prime to `p` with coefficients divisible by `p`, and `B` supported in
degrees divisible by `p`. -/
private lemma exists_mulSeries_split [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ∃ A B : MvPowerSeries Unit (v.adicCompletionIntegers K),
      W₀.formalGroupLaw.mulSeries p = MvPowerSeries.C (p : v.adicCompletionIntegers K) *
          MvPowerSeries.X () + (A + B) ∧
      (∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d A ∈
        Ideal.span {(p : v.adicCompletionIntegers K)}) ∧
      (∀ d : Unit →₀ ℕ, d.degree < 2 → MvPowerSeries.coeff d A = 0) ∧
      (∀ d : Unit →₀ ℕ, d.degree < p → MvPowerSeries.coeff d B = 0) := by
  obtain ⟨A, hA⟩ : ∃ A : MvPowerSeries Unit (v.adicCompletionIntegers K),
      ∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d A = if 2 ≤ d () ∧ ¬ p ∣ d () then
        MvPowerSeries.coeff d (W₀.formalGroupLaw.mulSeries p) else 0 :=
    ⟨fun d ↦ if 2 ≤ d () ∧ ¬ p ∣ d () then
      MvPowerSeries.coeff d (W₀.formalGroupLaw.mulSeries p) else 0, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries Unit (v.adicCompletionIntegers K),
      ∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d B = if 2 ≤ d () ∧ p ∣ d () then
        MvPowerSeries.coeff d (W₀.formalGroupLaw.mulSeries p) else 0 :=
    ⟨fun d ↦ if 2 ≤ d () ∧ p ∣ d () then
      MvPowerSeries.coeff d (W₀.formalGroupLaw.mulSeries p) else 0, fun _ ↦ rfl⟩
  have hdeg : ∀ d : Unit →₀ ℕ, d.degree = d () := fun d ↦ by
    rw [show d = Finsupp.single () (d ()) from Finsupp.ext fun i ↦ by cases i; simp,
      Finsupp.degree_single, Finsupp.single_eq_same]
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · refine MvPowerSeries.ext fun d ↦ ?_
    have hd : d = Finsupp.single () (d ()) := Finsupp.ext fun i ↦ by cases i; simp
    rw [map_add, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, hA, hB]
    rcases Nat.lt_or_ge (d ()) 2 with h2 | h2
    · rcases (show d () = 0 ∨ d () = 1 by lia) with h0 | h1
      · have hd0 : d = 0 := hd.trans (by rw [h0, Finsupp.single_zero])
        subst hd0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          W₀.formalGroupLaw.constantCoeff_mulSeries p,
          if_neg (show ¬((0 : Unit →₀ ℕ) = Finsupp.single () 1) from fun hc ↦
            one_ne_zero (Finsupp.single_eq_zero.mp hc.symm)),
          if_neg (show ¬(2 ≤ (0 : Unit →₀ ℕ) () ∧ ¬ p ∣ (0 : Unit →₀ ℕ) ()) from by simp),
          if_neg (show ¬(2 ≤ (0 : Unit →₀ ℕ) () ∧ p ∣ (0 : Unit →₀ ℕ) ()) from by simp)]
        ring
      · have hd1 : d = Finsupp.single () 1 := hd.trans (by rw [h1])
        subst hd1
        rw [ChabautyColeman.coeff_single_mulSeries, if_pos rfl,
          if_neg (show ¬(2 ≤ (Finsupp.single () 1 : Unit →₀ ℕ) () ∧
            ¬ p ∣ (Finsupp.single () 1 : Unit →₀ ℕ) ()) from by simp),
          if_neg (show ¬(2 ≤ (Finsupp.single () 1 : Unit →₀ ℕ) () ∧
            p ∣ (Finsupp.single () 1 : Unit →₀ ℕ) ()) from by simp)]
        ring
    · rw [if_neg (show ¬(d = Finsupp.single () 1) from fun hc ↦ by
        rw [hc, Finsupp.single_eq_same] at h2; lia), mul_zero]
      rcases Classical.em (p ∣ d ()) with hdvd | hdvd
      · rw [if_neg (show ¬(2 ≤ d () ∧ ¬ p ∣ d ()) from by tauto),
          if_pos (⟨h2, hdvd⟩ : 2 ≤ d () ∧ p ∣ d ())]
        ring
      · rw [if_pos (⟨h2, hdvd⟩ : 2 ≤ d () ∧ ¬ p ∣ d ()),
          if_neg (show ¬(2 ≤ d () ∧ p ∣ d ()) from by tauto)]
        ring
  · intro d
    rw [hA]
    split_ifs with h
    · exact ChabautyColeman.coeff_mulSeries_mem_span W₀.formalGroupLaw hp hpmem h.2
    · exact zero_mem _
  · intro d hlow
    rw [hdeg] at hlow
    rw [hA, if_neg fun hc ↦ absurd hc.1 (by omega)]
  · intro d hlow
    rw [hdeg] at hlow
    rw [hB, if_neg fun hc ↦ absurd (Nat.le_of_dvd (by omega) hc.2) (by omega)]

/-- The absolute ramification index of the residue characteristic: `v(p) = exp(-e)` with
`1 ≤ e`, and `e ≤ p - 2` under the ramification condition `p ∉ 𝔪^(p-1)`. -/
private lemma exists_ramificationBound [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1)) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ p - 2 ∧
      Valued.v (((p : v.adicCompletionIntegers K) : v.adicCompletionIntegers K) :
        v.adicCompletion K) = exp (-(e : ℤ)) ∧
      (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hp0 : (p : v.adicCompletionIntegers K) ≠ 0 := fun h ↦ hp.ne_zero (by
    have hchar : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    have h' := congrArg (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) h
    rw [map_natCast, map_zero] at h'
    exact_mod_cast h')
  obtain ⟨e, he1, hev⟩ := ChabautyColeman.exists_valued_eq_exp_neg hpmem hp0
  refine ⟨e, he1, ?_, hev, (v.mem_maximalIdeal_pow_iff (K := K)).mpr hev.le⟩
  by_contra hlt
  exact hpram ((v.mem_maximalIdeal_pow_iff (K := K)).mpr (by
    rw [hev, exp_le_exp]
    have := hp.two_le
    omega))

/-- A point of the formal group killed by the residue characteristic `p` is trivial
under the ramification condition `p ∉ 𝔪^(p-1)` (that is, `e < p − 1`): the value
`ψ_p(t) = p·t + A(t) + B(t)` cannot vanish, since `v(p·t)` beats both tails. -/
lemma points_eq_zero_of_nsmul_residueChar [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {z : W₀.formalGroupLaw.Points} (hz : p • z = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨k, hk1, hkv⟩ := ChabautyColeman.exists_valued_eq_exp_neg (z ()).2
    (points_ne_zero_param hz0)
  have htk : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ k :=
    (v.mem_maximalIdeal_pow_iff (K := K)).mpr hkv.le
  obtain ⟨e, he1, hele, hev, hpe⟩ := exists_ramificationBound hp hpmem hpram
  -- the vanishing of `ψ_p(t)` and the two tail estimates
  have h0 : MvPSeries.eval (fun _ : Unit ↦ (z () : v.adicCompletionIntegers K))
      (W₀.formalGroupLaw.mulSeries p) = 0 := by
    rw [← W₀.nsmul_apply_coe_eq_eval, hz, FormalGroupLaw.zero_apply_coe]
  obtain ⟨A, B, hsplit, hAmem, hAlow, hBlow⟩ := exists_mulSeries_split (W₀ := W₀) hp hpmem
  have hE : MvPowerSeries.HasEval (fun _ : Unit ↦ (z () : v.adicCompletionIntegers K)) :=
    MvPSeries.hasEval_of_mem fun _ ↦ (z ()).2
  have hevalA := MvPSeries.eval_mem_maximalIdeal_pow_add_mul hE (a := e) (c := 2)
    (fun _ ↦ htk) A (fun d ↦
      ((Ideal.span_singleton_le_iff_mem _).mpr hpe) (hAmem d)) hAlow
  have hevalB := MvPSeries.eval_mem_maximalIdeal_pow_mul hE (c := p) (fun _ ↦ htk) B hBlow
  -- hence `p·t` lies one level too deep
  have hpt : (p : v.adicCompletionIntegers K) * (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (e + k + 1) := by
    have hple : maximalIdeal (v.adicCompletionIntegers K) ^ (p * k) ≤
        maximalIdeal (v.adicCompletionIntegers K) ^ (e + k + 1) :=
      Ideal.pow_le_pow_right (by
        have h2 := hp.two_le
        have hmul : p - 1 ≤ (p - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
        have hdist : (p - 1) * k = p * k - k := by rw [Nat.sub_mul, one_mul]
        omega)
    have hale : maximalIdeal (v.adicCompletionIntegers K) ^ (e + 2 * k) ≤
        maximalIdeal (v.adicCompletionIntegers K) ^ (e + k + 1) :=
      Ideal.pow_le_pow_right (by omega)
    have hsum := congrArg (MvPSeries.eval
      (fun _ : Unit ↦ (z () : v.adicCompletionIntegers K))) hsplit
    rw [h0, MvPSeries.eval_add hE, MvPSeries.eval_add hE, MvPSeries.eval_mul hE,
      MvPSeries.eval_C, MvPSeries.eval_X] at hsum
    rw [show (p : v.adicCompletionIntegers K) * (z () : v.adicCompletionIntegers K)
      = -(MvPSeries.eval (fun _ : Unit ↦ (z () : v.adicCompletionIntegers K)) A
        + MvPSeries.eval (fun _ : Unit ↦ (z () : v.adicCompletionIntegers K)) B) by
      linear_combination -hsum]
    exact neg_mem (add_mem (hale hevalA) (hple hevalB))
  -- contradiction with the exact valuation `v(p·t) = exp (-(e+k))`
  have hle := (v.mem_maximalIdeal_pow_iff (K := K)).mp hpt
  rw [MulMemClass.coe_mul, map_mul, hev, hkv, ← exp_add, exp_le_exp] at hle
  push_cast at hle
  omega

lemma param_pow_iff {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) (n : ℕ) :
    t ∈ maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      exp (2 * (n + 1) : ℤ) ≤ Valued.v ((t : v.adicCompletion K) /
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  rw [valued_formalPoint_x hm h0, mem_maximalIdeal_pow_iff]
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact h0
  obtain ⟨m, hmv⟩ : ∃ m : ℤ, Valued.v (t : v.adicCompletion K) = exp m :=
    ⟨_, (exp_log ht0').symm⟩
  rw [hmv, ← exp_neg, ← exp_nsmul, exp_le_exp, exp_le_exp, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> lia

end WeierstrassCurve.Affine

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/Filtration.lean -/


section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 1000000

/-!
# The formal point, the filtration, and the structure of `E(K_v)`

Building on the valuation estimates, this file constructs the point `(t/w(t), -1/w(t))` of
`E(K_v)` attached to an `𝔪`-point of the formal group (`formalPoint`), proves the parametrization
is additive, and defines the filtration `E_{n+1}(K_v)` of points whose `x`-coordinate has a pole
of order at least `2(n+1)`.  It then proves torsion-freeness of the kernel of reduction `E₁(K_v)`
under the standard ramification condition, that every filtration step has finite index, and the
structure theorem: `E(K_v)` has a finite-index subgroup isomorphic to `(𝒪_v, +)`.
-/

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}

variable [W.IsElliptic]

include hW in
/-- The parametrized point of the kernel of reduction attached to a parameter `t ∈ 𝔪`,
`t ≠ 0`, is nonsingular. -/
theorem formalPoint_nonsingular
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    W.Nonsingular ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K))
      (-1 / (W₀.wEval t : v.adicCompletion K)) := by
  exact W.chord_point_nonsingular (coe_wEval_eq hW ht) (coe_wEval_ne_zero ht ht0)
    W.isUnit_Δ.ne_zero

variable [DecidableEq (v.adicCompletion K)]

/-- The point of the kernel of reduction attached to an `𝔪`-point of the formal group of
the integral model `W₀`: the parameter `t` gives the affine point `(t/w(t), -1/w(t))`,
and `t = 0` gives the point at infinity. -/
noncomputable def formalPoint (z : W₀.formalGroupLaw.Points) : W.Point :=
  if h0 : (z () : v.adicCompletionIntegers K) = 0 then 0
  else .some _ _ (formalPoint_nonsingular hW (z ()).2 h0)

@[simp]
lemma formalPoint_of_param_eq_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) = 0) : formalPoint hW z = 0 :=
  by simp [formalPoint, h0]

lemma formalPoint_of_param_ne_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    formalPoint hW z = .some _ _ (formalPoint_nonsingular hW (z ()).2 h0) :=
  by simp [formalPoint, h0]

/-- The parametrization of the kernel of reduction is injective. -/
theorem formalPoint_injective : Function.Injective (formalPoint hW) := by
  intro z z' h
  have key : (z () : v.adicCompletionIntegers K) = z' () := by
    rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0 <;>
      rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
    · rw [h0, h0']
    · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      exact absurd h.symm (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_eq_zero hW h0'] at h
      exact absurd h (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      simp only [Point.some.injEq] at h
      obtain ⟨hX, hY⟩ := h
      have hw0 := coe_wEval_ne_zero (W₀ := W₀) (z ()).2 h0
      have hw0' := coe_wEval_ne_zero (W₀ := W₀) (z' ()).2 h0'
      have hw : ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
        field_simp at hY
        exact (neg_injective hY).symm
      rw [hw, div_eq_div_iff hw0' hw0'] at hX
      exact_mod_cast mul_right_cancel₀ hw0' hX
  funext i
  exact Subtype.ext key

/-- Every affine point with a pole of order at least `2` at `x` comes from a parameter
in `𝔪`. -/
theorem exists_formalPoint_eq_some {x y : v.adicCompletion K} (h : W.Nonsingular x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = .some x y h := by
  obtain ⟨hy0, hs, hr⟩ := valued_of_mem hW h.left hx
  have hexp1 : (exp (-1 : ℤ) : ℤᵐ⁰) ≤ 1 := by
    rw [← exp_zero, exp_le_exp]
    lia
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    simp at hx
  set t : v.adicCompletionIntegers K :=
    ⟨-x / y, by rw [mem_adicCompletionIntegers]; exact hs.trans hexp1⟩ with htdef
  set r : v.adicCompletionIntegers K :=
    ⟨-1 / y, by rw [mem_adicCompletionIntegers]; exact hr.trans hexp1⟩ with hrdef
  have htm : t ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hs
  have hrm : r ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hr
  have ht0 : t ≠ 0 := by
    intro hteq
    have h0 : (-x / y : v.adicCompletion K) = 0 := congrArg Subtype.val hteq
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.elim hx0 hy0
  -- `-1/y` satisfies the Weierstrass fixed-point equation at the parameter `-x/y`
  have hfixK : (-1 / y : v.adicCompletion K) =
      (-x / y) ^ 3 + W.a₁ * (-x / y) * (-1 / y) + W.a₂ * (-x / y) ^ 2 * (-1 / y) +
        W.a₃ * (-1 / y) ^ 2 + W.a₄ * (-x / y) * (-1 / y) ^ 2 + W.a₆ * (-1 / y) ^ 3 := by
    have heq := (W.equation_iff x y).mp h.left
    field_simp
    linear_combination -heq
  have hfixO : r = W₀.wPoly t r := by
    refine Subtype.coe_injective ?_
    rw [wPoly]
    push_cast
    rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW]
    exact hfixK
  have huniq : W₀.wEval t = r :=
    W₀.eq_of_wPoly_fixed htm (W₀.wEval_mem htm) hrm (W₀.wEval_eq htm) hfixO
  -- naming the point gives it the type `Points` syntactically, so `rw` can pass through
  -- `formalPoint hW u` (a term of type `Unit → maximalIdeal _` is only defeq to `Points`)
  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨t, htm⟩
  refine ⟨u, ?_⟩
  rw [formalPoint_of_param_ne_zero hW ht0]
  simp only [Point.some.injEq]
  have hrcoe : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = -1 / y := by
    rw [huniq]
  constructor
  · rw [hrcoe]
    show (-x / y) / (-1 / y) = x
    field_simp
  · rw [hrcoe]
    show -1 / (-1 / y) = y
    field_simp

theorem formalPoint_eq_zero_iff {z : W₀.formalGroupLaw.Points} :
    formalPoint hW z = 0 ↔ (z () : v.adicCompletionIntegers K) = 0 := by
  refine ⟨fun h ↦ ?_, formalPoint_of_param_eq_zero hW⟩
  by_contra h0
  rw [formalPoint_of_param_ne_zero hW h0] at h
  exact absurd h (by simp)

include hW in
/-- The parametrization intertwines the formal inverse with negation of points. -/
theorem formalPoint_negPoint (z : W₀.formalGroupLaw.Points) :
    formalPoint hW (W₀.negPoint z) = -formalPoint hW z := by
  rcases eq_or_ne ((z ()) : v.adicCompletionIntegers K) 0 with h0 | h0
  · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_eq_zero hW
      (by rw [W₀.negPoint_apply_coe, h0, W₀.iotaEval_zero]), neg_zero]
  · have hm := (z ()).2
    have hι0 : W₀.iotaEval (z () : v.adicCompletionIntegers K) ≠ 0 :=
      W₀.iotaEval_ne_zero hm h0
    rw [formalPoint_of_param_ne_zero hW h0,
      formalPoint_of_param_ne_zero hW (by rw [W₀.negPoint_apply_coe]; exact hι0),
      Point.neg_some]
    simp only [Point.some.injEq, W₀.negPoint_apply_coe]
    have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
    have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hm
    constructor
    · rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm]
      field_simp
    · rw [coe_wEval_iotaEval hm, Affine.negY]
      field_simp
      linear_combination -coe_uEval_mul_duEval hm +
        ((W₀.duEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) *
          coe_uEval_eq hW hm

include hW in
/-- The chord addition at the level of parameters: for `t₁, t₂ ∈ 𝔪` nonzero with distinct
`x`-coordinates and nonvanishing third root `T`, the sum of the parametrized points is the
point with parameter `ι̂(T)`. -/
private lemma paramPoint_add {t₁ t₂ : v.adicCompletionIntegers K}
    (hm : t₁ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hm' : t₂ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (h0 : t₁ ≠ 0) (h0' : t₂ ≠ 0)
    (hx : ((t₁ : v.adicCompletion K)) *
        ((W₀.wEval t₂ : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((t₂ : v.adicCompletion K)) *
        ((W₀.wEval t₁ : v.adicCompletionIntegers K) : v.adicCompletion K))
    (hT0 : W₀.thirdRootEval t₁ t₂ ≠ 0)
    (hιm : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hι0 : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ≠ 0) :
    (.some _ _ (formalPoint_nonsingular hW hm h0) : W.Point) +
        .some _ _ (formalPoint_nonsingular hW hm' h0') =
      .some _ _ (formalPoint_nonsingular hW hιm hι0) := by
  have hTm : W₀.thirdRootEval t₁ t₂ ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.thirdRootEval_mem hm hm'
  -- coerced hypotheses for the field-level chord lemma
  have hslope := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.slopeEval_mul_sub hm hm')
  have hNc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.interceptEval_eq hm hm')
  have hT₃c := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.thirdRootEval_relation hm hm')
  have hwTc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_thirdRootEval hm hm')
  push_cast at hslope hNc hT₃c hwTc
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at hT₃c
  have hAc := coe_chordCoeff_ne_zero hW (W₀.slopeEval_mem hm hm')
  have hw₁0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hw₂0 := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hwT0 := coe_wEval_ne_zero (W₀ := W₀) hTm hT0
  obtain ⟨h₃, hsum⟩ := W.chord_point_add (coe_wEval_eq hW hm) (coe_wEval_eq hW hm')
    hslope hNc hT₃c hwTc hAc hw₁0 hw₂0 hwT0 (sub_ne_zero.mpr hx)
    (formalPoint_nonsingular hW hm h0) (formalPoint_nonsingular hW hm' h0')
  rw [hsum]
  simp only [Point.some.injEq]
  -- identify the chord point with the parametrized point at `ι̂(T)`
  have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hTm
  constructor
  · rw [coe_iotaEval_eq hTm, coe_wEval_iotaEval hTm]
    field_simp
  · rw [coe_wEval_iotaEval hTm]
    field_simp
    linear_combination coe_uEval_mul_duEval hTm -
      ((W₀.duEval (W₀.thirdRootEval t₁ t₂) : v.adicCompletionIntegers K) :
        v.adicCompletion K) * coe_uEval_eq hW hTm

include hW in
/-- The chord case of additivity: two nonzero parameters whose points have distinct
`x`-coordinates. -/
private lemma formalPoint_add_of_x_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  have hm := (z ()).2
  have hm' := (z' ()).2
  -- the third root does not vanish (else the chord would be vertical)
  have hT0 : W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K) ≠ 0 :=
    W₀.thirdRootEval_ne_zero hm hm' fun hc ↦ hx (by
      have := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K)) hc
      push_cast at this
      exact this)
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hιm : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.iotaEval_mem hTm
  have hι0 : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ≠ 0 := W₀.iotaEval_ne_zero hTm hT0
  have hpcoe : ((z + z') () : v.adicCompletionIntegers K) =
      W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
        (z' () : v.adicCompletionIntegers K)) := by
    rw [W₀.add_apply_coe_eq_addEval, W₀.addEval_eq hm hm']
  have hp0 : ((z + z') () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [hpcoe]
    exact hι0
  rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
    formalPoint_of_param_ne_zero hW hp0,
    paramPoint_add hW hm hm' h0 h0' hx hT0 hιm hι0]
  simp only [hpcoe]

include hW in
/-- Two nonzero parameters whose points share their `x`-coordinate agree up to the formal
inverse. -/
private lemma eq_or_eq_negPoint_of_x_cond {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    z' = z ∨ z' = W₀.negPoint z := by
  have hm := (z ()).2
  have hm' := (z' ()).2
  have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hWT0' := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hns := formalPoint_nonsingular hW hm h0
  have hns' := formalPoint_nonsingular hW hm' h0'
  have hxeq : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
      ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [div_eq_div_iff hWT0' hWT0]
    linear_combination -hx
  rcases W.Y_eq_of_X_eq hns'.left hns.left hxeq with hy | hy
  · left
    refine formalPoint_injective hW ?_
    rw [formalPoint_of_param_ne_zero hW h0', formalPoint_of_param_ne_zero hW h0]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩
  · right
    refine formalPoint_injective hW ?_
    rw [formalPoint_negPoint hW, formalPoint_of_param_ne_zero hW h0',
      formalPoint_of_param_ne_zero hW h0, Point.neg_some]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩

include hW in
/-- Additivity of the parametrization when the parameters are distinct and not related by
the formal inverse. -/
private lemma formalPoint_add_of_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hne : z' ≠ z) (hnneg : z' ≠ W₀.negPoint z) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  refine formalPoint_add_of_x_ne hW h0 h0' fun hx ↦ ?_
  rcases eq_or_eq_negPoint_of_x_cond hW h0 h0' hx with h | h
  · exact hne h
  · exact hnneg h

include hW in
/-- If additivity holds for a pair whose second point is not the negative of the first,
the parameter of the sum does not vanish. -/
private lemma add_param_ne_zero {z w : W₀.formalGroupLaw.Points}
    (hc : formalPoint hW (z + w) = formalPoint hW z + formalPoint hW w)
    (hne : w ≠ W₀.negPoint z) :
    ((z + w) () : v.adicCompletionIntegers K) ≠ 0 := by
  intro h
  rw [formalPoint_of_param_eq_zero hW h] at hc
  refine hne (formalPoint_injective hW ?_)
  rw [formalPoint_negPoint hW]
  exact eq_neg_of_add_eq_zero_right hc.symm

variable [CharZero K]

include hW in
/-- The doubling case of additivity, via an auxiliary point of very small valuation
(which turns all needed additions into chord cases). -/
private lemma formalPoint_add_self {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h2t : (z () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (z ())) :
    formalPoint hW (z + z) = formalPoint hW z + formalPoint hW z := by
  obtain ⟨u, hu0, hune, hunneg, hnune, hnunneg, huιu⟩ := exists_aux_point h0
  have hnu0 : ((W₀.negPoint u) () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [W₀.negPoint_apply_coe]
    exact W₀.iotaEval_ne_zero (u ()).2 hu0
  have c1 : formalPoint hW (z + u) = formalPoint hW z + formalPoint hW u :=
    formalPoint_add_of_ne hW h0 hu0 hune hunneg
  have c2 : formalPoint hW (z + W₀.negPoint u) =
      formalPoint hW z + formalPoint hW (W₀.negPoint u) :=
    formalPoint_add_of_ne hW h0 hnu0 hnune hnunneg
  have hcne : z + W₀.negPoint u ≠ z + u := by
    intro h
    have h' := congrArg (formalPoint hW) h
    rw [c1, c2] at h'
    have h3 := congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW (add_left_cancel h'))
    change ((W₀.negPoint u) () : v.adicCompletionIntegers K) =
      (u () : v.adicCompletionIntegers K) at h3
    rw [W₀.negPoint_apply_coe] at h3
    exact huιu h3.symm
  have hcnneg : z + W₀.negPoint u ≠ W₀.negPoint (z + u) := by
    intro h
    have h' := congrArg (formalPoint hW) h
    simp only [c1, c2, formalPoint_negPoint hW, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPoint_negPoint hW] at h''
    exact h2t (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW h''))
  have c3 : formalPoint hW ((z + u) + (z + W₀.negPoint u)) =
      formalPoint hW (z + u) + formalPoint hW (z + W₀.negPoint u) :=
    formalPoint_add_of_ne hW (add_param_ne_zero hW c1 hunneg)
      (add_param_ne_zero hW c2 hnunneg) hcne hcnneg
  have hkey : (z + u) + (z + W₀.negPoint u) = z + z := by
    rw [add_add_add_comm, W₀.add_negPoint, add_zero]
  rw [← hkey, c3, c1, c2, formalPoint_negPoint hW]
  abel

include hW in
/-- The parametrization of the kernel of reduction is additive. -/
theorem formalPoint_add (z z' : W₀.formalGroupLaw.Points) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · have hz : z = 0 := funext fun _ ↦ Subtype.ext h0
    rw [hz, zero_add, formalPoint_of_param_eq_zero hW (z := 0) (by simp), zero_add]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
  · have hz' : z' = 0 := funext fun _ ↦ Subtype.ext h0'
    rw [hz', add_zero, formalPoint_of_param_eq_zero hW (z := 0) (by simp), add_zero]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (W₀.iotaEval (z ())) with hinv | hinv
  · have hz' : z' = W₀.negPoint z := funext fun _ ↦ Subtype.ext hinv
    rw [hz', W₀.add_negPoint, formalPoint_of_param_eq_zero hW (z := 0) (by simp),
      formalPoint_negPoint hW, add_neg_cancel]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (z () : v.adicCompletionIntegers K)
    with heqp | hnep
  · have hz' : z' = z := funext fun _ ↦ Subtype.ext heqp
    rw [hz']
    exact formalPoint_add_self hW h0 fun h ↦ hinv (heqp.trans h)
  · exact formalPoint_add_of_ne hW h0 h0'
      (fun h ↦ hnep (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))
      (fun h ↦ hinv (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))

/-- For an elliptic curve `W` over `K_v` with an integral model `W₀` and `n : ℕ`, the
subgroup `E_{n+1}(K_v)` of points `(x, y)` with `exp (2 * (n + 1)) ≤ v(x)` (a pole of order
at least `2(n + 1)` at `x`, together with `0`); this is the kernel of reduction modulo
`𝔪^(n+1)`, isomorphic to the group `Ê(𝔪^(n+1))` of points of the formal group of `W₀`
(Silverman, VII.2.2).  Closure under addition comes from the formal group: both summands
are parametrized by `𝔪^(n+1)`-parameters, and the addition series preserves that level. -/
def filtration (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : AddSubgroup W.Point where
  carrier := {P | match P with
    | .zero => True
    | .some x _ _ => exp (2 * (n + 1) : ℤ) ≤ Valued.v x}
  zero_mem' := trivial
  neg_mem' {P} hP := by
    match P with
    | .zero => exact hP
    | .some x y h => rw [Point.neg_some]; exact hP
  add_mem' {P Q} hP hQ := by
    match P, Q with
    | .zero, Q =>
      rw [show (Point.zero : W.Point) = 0 from rfl, zero_add]
      exact hQ
    | .some x₁ y₁ h₁, .zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, add_zero]
      exact hP
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
      obtain ⟨z, hz⟩ := exists_formalPoint_eq_some hW h₁
        (le_trans (exp_le_exp.mpr (by lia)) hP)
      obtain ⟨z', hz'⟩ := exists_formalPoint_eq_some hW h₂
        (le_trans (exp_le_exp.mpr (by lia)) hQ)
      have h0 : (z () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz
        exact absurd hz (by simp)
      have h0' : (z' () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz'
        exact absurd hz' (by simp)
      have hx₁ : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₁ := by
        have hz2 := hz
        rw [formalPoint_of_param_ne_zero hW h0] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hx₂ : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₂ := by
        have hz2 := hz'
        rw [formalPoint_of_param_ne_zero hW h0'] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hzm : (z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z ()).2 h0 n).mpr (by rw [hx₁]; exact hP)
      have hzm' : (z' () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z' ()).2 h0' n).mpr (by rw [hx₂]; exact hQ)
      have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = formalPoint hW (z + z') := by
        rw [formalPoint_add hW, hz, hz']
      have hsm := add_param_mem_pow hzm hzm'
      rcases eq_or_ne (((z + z') ()) : v.adicCompletionIntegers K) 0 with hs0 | hs0
      · rw [hsum, formalPoint_of_param_eq_zero hW hs0]
        trivial
      · rw [hsum, formalPoint_of_param_ne_zero hW hs0]
        exact (param_pow_iff ((z + z') ()).2 hs0 n).mp hsm

variable {hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W}
  {n : ℕ}

@[simp]
lemma zero_mem_filtration : (0 : W.Point) ∈ filtration hW n := trivial

@[simp]
lemma some_mem_filtration {x y : v.adicCompletion K} {h : W.Nonsingular x y} :
    (.some x y h : W.Point) ∈ filtration hW n ↔ exp (2 * (n + 1) : ℤ) ≤ Valued.v x := Iff.rfl

/-- The filtration correspondence: the parameter lies in `𝔪^(n+1)` exactly when the
associated point lies in the filtration step `E_{n+1}(K_v)`. -/
theorem mem_pow_iff_formalPoint_mem_filtration (z : W₀.formalGroupLaw.Points) (n : ℕ) :
    (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      formalPoint hW z ∈ filtration hW n := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · simp [h0]
  · rw [formalPoint_of_param_ne_zero hW h0, some_mem_filtration]
    exact param_pow_iff (z ()).2 h0 n

/-- Every point of the kernel of reduction comes from a parameter in `𝔪`: the
parametrization by the `𝔪`-points of the formal group is surjective onto
`filtration hW 0`. -/
theorem formalPoint_surjective {P : W.Point} (hP : P ∈ filtration hW 0) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = P := by
  match P with
  | .zero => exact ⟨0, formalPoint_of_param_eq_zero hW (z := 0) (by simp)⟩
  | .some x y h =>
    rw [some_mem_filtration] at hP
    exact exists_formalPoint_eq_some hW h (le_trans (exp_le_exp.mpr (by lia)) hP)

/-- The `𝔪`-points of the formal group law of an integral model `W₀` of `W` are the kernel
of reduction `E₁(K_v) = filtration hW 0`, via `z ↦ (x, y)` with `x = z/w(z)`,
`y = -1/w(z)`; the equivalence matches the filtration by valuation on both sides
(Silverman, VII.2.2). -/
theorem exists_points_equiv_filtration :
    ∃ θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0,
      ∀ (z : W₀.formalGroupLaw.Points) (n : ℕ),
        ((z () : v.adicCompletionIntegers K) ∈
            maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
          ((θ z : filtration hW 0) : W.Point) ∈ filtration hW n) := by
  have hmap : ∀ z : W₀.formalGroupLaw.Points, formalPoint hW z ∈ filtration hW 0 :=
    fun z ↦ (mem_pow_iff_formalPoint_mem_filtration z 0).mp (by
      rw [pow_one]
      exact (z ()).2)
  let f : W₀.formalGroupLaw.Points →+ filtration hW 0 :=
    { toFun := fun z ↦ ⟨formalPoint hW z, hmap z⟩
      map_zero' := Subtype.ext (formalPoint_of_param_eq_zero hW (z := 0) (by simp))
      map_add' := fun z z' ↦ Subtype.ext (formalPoint_add hW z z') }
  refine ⟨AddEquiv.ofBijective f
    ⟨fun z z' h ↦ formalPoint_injective hW (congrArg Subtype.val h), fun P ↦ ?_⟩,
    fun z n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := formalPoint_surjective P.2
    exact ⟨z, Subtype.ext hz⟩
  · exact mem_pow_iff_formalPoint_mem_filtration z n


/-- The filtration is decreasing. -/
theorem filtration_anti {m n : ℕ} (hmn : m ≤ n) : filtration hW n ≤ filtration hW m := by
  intro P hP
  match P with
  | .zero => trivial
  | .some x y h =>
    rw [some_mem_filtration] at hP ⊢
    refine le_trans (exp_le_exp.mpr ?_) hP
    lia

/-- If the chord slope towards the negative of the base point has valuation at least
`exp 1`, the difference of the two (integral) points lies in the kernel of reduction. -/
lemma sub_mem_filtration_of_slope {x₀ y₀ x y : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hxI : Valued.v x ≤ 1)
    (hs : exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀))) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have ha₁ : Valued.v W.a₁ ≤ 1 := valued_a₁ hW
  have ha₂ : Valued.v W.a₂ ≤ 1 := valued_a₂ hW
  rw [sub_eq_add_neg, Point.neg_some,
    Point.add_some (fun hc ↦ hxx hc.1), some_mem_filtration]
  rw [Affine.slope_of_X_ne hxx, Affine.addX]
  set L : v.adicCompletion K := (y - W.negY x₀ y₀) / (x - x₀) with hL
  have hL1 : (1 : ℤᵐ⁰) < Valued.v L :=
    lt_of_lt_of_le (by rw [← exp_zero, exp_lt_exp]; lia) hs
  have hbig : ∀ c : ℤᵐ⁰, c ≤ 1 → c < Valued.v L ^ 2 := fun c hc ↦
    lt_of_le_of_lt hc (by
      calc (1 : ℤᵐ⁰) < Valued.v L := hL1
        _ = Valued.v L ^ 1 := (pow_one _).symm
        _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia))
  have hrest : Valued.v (W.a₁ * L - W.a₂ - x - x₀) < Valued.v L ^ 2 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt ?_ (hbig _ ha₂))) (hbig _ hxI))) (hbig _ hx₀))
    rw [map_mul]
    calc Valued.v W.a₁ * Valued.v L ≤ 1 * Valued.v L := mul_le_mul' ha₁ le_rfl
      _ = Valued.v L ^ 1 := by rw [one_mul, pow_one]
      _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia)
  rw [show L ^ 2 + W.a₁ * L - W.a₂ - x - x₀ = L ^ 2 + (W.a₁ * L - W.a₂ - x - x₀) by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hrest), map_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left' hs 2)
  rw [← exp_nsmul, nsmul_eq_mul]
  norm_num

end WeierstrassCurve.Affine
end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/Mathlib/AdicValuation.lean -/
set_option maxHeartbeats 2000000

/-!
# The residue map on `v`-integral elements of the fraction field

Let `R` be a Dedekind domain with fraction field `K` and let `v` be a height-one prime of `R`.
An element of `K` of `v`-adic valuation at most `1` is congruent to an element of `R` modulo
elements of valuation `< 1` (`exists_valuation_sub_lt_of_integer`), and the class in
`R ⧸ v.asIdeal` of such an approximant does not depend on its choice.  This file packages the
resulting *residue map* as a ring homomorphism
`residueHom : (v.valuation K).integer →+* R ⧸ v.asIdeal`
on the subring of `v`-integral elements of `K`, extending `Ideal.Quotient.mk v.asIdeal`
(`residueHom_algebraMap`); an unfolding requires only *some* approximant (`residueHom_eq`).

It also provides the `R`-algebra structure on `(v.valuation K).integer` and the `Field`
instance on `R ⧸ v.asIdeal` (the ideal is maximal).
-/

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/- Adapted from Iwasawalib/NumberTheory/LocalCFT/AdicResidueField.lean,
   copyright (c) 2026 The Iwasawalib contributors, Apache 2.0. -/
theorem exists_valuation_sub_lt_of_integer (k : K)
    (hk : v.valuation K k ≤ 1) :
    ∃ a : R, v.valuation K (algebraMap R K a - k) < 1 := by
  classical
  obtain ⟨n, d, hd⟩ := exists_primeCompl_mul_eq_of_integer v k hk
  letI : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hdq : (Ideal.Quotient.mk v.asIdeal d : R ⧸ v.asIdeal) ≠ 0 := by
    intro h
    exact d.2 ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk v.asIdeal n) / (Ideal.Quotient.mk v.asIdeal d))
  refine ⟨a, ?_⟩
  have hmem : a * d.1 - n ∈ v.asIdeal := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, map_mul, ha, div_mul_cancel₀ _ hdq, sub_self]
  have hval : v.valuation K (algebraMap R K (a * d.1 - n)) < 1 := by
    exact (v.valuation_lt_one_iff_mem (K := K) _).mpr hmem
  have hdval : v.valuation K (algebraMap R K (d : R)) = 1 := by
    rw [v.valuation_of_algebraMap (K := K)]
    exact (v.intValuation_eq_one_iff_mem_primeCompl d.1).mpr d.2
  have heq : (algebraMap R K a - k) * algebraMap R K (d : R) =
      algebraMap R K (a * d.1 - n) := by
    rw [sub_mul, map_sub, map_mul]
    rw [hd]
  rw [← heq, map_mul, hdval, mul_one] at hval
  exact hval

/- Implementation note (upstreaming): Mathlib deliberately keeps `Ideal.Quotient.field` a *local*
instance (cf. `RingTheory/DedekindDomain/Different.lean`, `RingTheory/Artinian/Module.lean`),
since maximality of a general ideal is not inferable.  Here the ideal is `v.asIdeal` for a
height-one prime `v` of a Dedekind domain, whose maximality is an instance
(`HeightOneSpectrum.isMaximal`), so the `Field` instance is keyed on `v` and safe to make global;
be prepared to demote it to a local instance if upstream review prefers that. -/
noncomputable instance : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _

noncomputable instance : Algebra R (v.valuation K).integer :=
  ((algebraMap R K).codRestrict (v.valuation K).integer fun r ↦ v.valuation_le_one r).toAlgebra

instance : IsScalarTower R (v.valuation K).integer K :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp] lemma coe_algebraMap_integer (r : R) :
    ((algebraMap R (v.valuation K).integer r : (v.valuation K).integer) : K)
      = algebraMap R K r := rfl

/-- The distinguished `R`-approximant of a `v`-integral element of `K` (an element of `R`
congruent to it modulo valuation `< 1`).  Implementation detail of `residueHom`; use that (and
`residueHom_eq`) instead. -/
noncomputable def residueAux (x : (v.valuation K).integer) : R :=
  (v.exists_valuation_sub_lt_of_integer (x : K) (show v.valuation K x ≤ 1 from x.2)).choose

private lemma valuation_sub_residueAux_lt (x : (v.valuation K).integer) :
    v.valuation K (algebraMap R K (residueAux v x) - x) < 1 :=
  (v.exists_valuation_sub_lt_of_integer (x : K) (show v.valuation K x ≤ 1 from x.2)).choose_spec

/-- Two `R`-approximants of the same `v`-integral element agree modulo `v`. -/
private lemma mk_eq_mk_of_close {x : (v.valuation K).integer} {a b : R}
    (ha : v.valuation K (algebraMap R K a - x) < 1)
    (hb : v.valuation K (algebraMap R K b - x) < 1) :
    Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← intValuation_lt_one_iff_mem, ← valuation_of_algebraMap (K := K),
    Algebra.cast, map_sub (algebraMap R K)]
  calc v.valuation K (algebraMap R K a - algebraMap R K b)
      = v.valuation K ((algebraMap R K a - x) - (algebraMap R K b - x)) := by ring_nf
    _ ≤ max (v.valuation K (algebraMap R K a - x)) (v.valuation K (algebraMap R K b - x)) :=
        Valuation.map_sub _ _ _
    _ < 1 := max_lt ha hb

/-- An approximant of a `v`-integral element is itself `v`-integral in `K`. -/
private lemma valuation_le_one_of_close {x : (v.valuation K).integer} {a : R}
    (ha : v.valuation K (algebraMap R K a - x) < 1) :
    v.valuation K (algebraMap R K a) ≤ 1 := by
  calc v.valuation K (algebraMap R K a)
      = v.valuation K ((algebraMap R K a - x) + x) := by ring_nf
    _ ≤ max (v.valuation K (algebraMap R K a - x)) (v.valuation K x) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le ha.le x.2

/-- The **residue map** on the `v`-integral elements of `K`, with values in the residue field
`R ⧸ v.asIdeal`: the class of any `R`-approximant within valuation `< 1`.  It extends
`Ideal.Quotient.mk v.asIdeal` (`residueHom_algebraMap`). -/
noncomputable def residueHom : (v.valuation K).integer →+* R ⧸ v.asIdeal where
  toFun x := Ideal.Quotient.mk v.asIdeal (residueAux v x)
  map_one' := by
    rw [mk_eq_mk_of_close v (valuation_sub_residueAux_lt v 1) (b := 1) (by simp), map_one]
  map_mul' x y := by
    rw [← map_mul]
    refine mk_eq_mk_of_close v (valuation_sub_residueAux_lt v (x * y)) ?_
    have hx := valuation_sub_residueAux_lt v x
    have hy := valuation_sub_residueAux_lt v y
    calc v.valuation K (algebraMap R K (residueAux v x * residueAux v y) - (x * y : _))
        = v.valuation K (algebraMap R K (residueAux v x) * (algebraMap R K (residueAux v y) - y)
            + (y : K) * (algebraMap R K (residueAux v x) - x)) := by push_cast; ring_nf
      _ ≤ max (v.valuation K (algebraMap R K (residueAux v x)
              * (algebraMap R K (residueAux v y) - y)))
            (v.valuation K ((y : K) * (algebraMap R K (residueAux v x) - x))) :=
          Valuation.map_add _ _ _
      _ < 1 := by
          rw [map_mul, map_mul]
          refine max_lt (lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hy)
            (lt_of_le_of_lt (mul_le_of_le_one_left' y.2) hx)
          exact valuation_le_one_of_close v hx
  map_zero' := by
    rw [mk_eq_mk_of_close v (valuation_sub_residueAux_lt v 0) (b := 0) (by simp), map_zero]
  map_add' x y := by
    rw [← map_add]
    refine mk_eq_mk_of_close v (valuation_sub_residueAux_lt v (x + y)) ?_
    have hx := valuation_sub_residueAux_lt v x
    have hy := valuation_sub_residueAux_lt v y
    calc v.valuation K (algebraMap R K (residueAux v x + residueAux v y) - (x + y : _))
        = v.valuation K ((algebraMap R K (residueAux v x) - x)
            + (algebraMap R K (residueAux v y) - y)) := by push_cast; ring_nf
      _ ≤ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt hx hy

/-- Unfolding lemma for `residueHom`: the residue of `x` is the class of *any* `R`-approximant
of `x` within valuation `< 1`. -/
lemma residueHom_eq {x : (v.valuation K).integer} {a : R}
    (h : v.valuation K (algebraMap R K a - x) < 1) :
    residueHom v x = Ideal.Quotient.mk v.asIdeal a :=
  mk_eq_mk_of_close v (valuation_sub_residueAux_lt v x) h

@[simp] lemma residueHom_algebraMap (r : R) :
    residueHom v (algebraMap R (v.valuation K).integer r) = Ideal.Quotient.mk v.asIdeal r :=
  residueHom_eq v (by simp)

end IsDedekindDomain.HeightOneSpectrum

#print axioms IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_of_integer
#print axioms IsDedekindDomain.HeightOneSpectrum.residueHom

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/WeierstrassFormalGroup/Reduction.lean -/


section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The point-level reduction map over the completion

For a good integral model `W₀` of `W` over `𝒪_v` (good reduction: `[W₀.IsElliptic]`), the
reduction map `E(K_v) → Ẽ(k_v)` sends a point with integral coordinates to their residues and a
point of the kernel of reduction (a pole at `x`) to the point at infinity.

This file is the completion-level *engine* behind reduction at a prime of a Dedekind domain `R`
with fraction field `K`: the user-facing API `red`/`redHom : E(K) →+ Ẽ(R ⧸ v.asIdeal)` lives in
`EllipticCurves.ReductionAtPrime`, which identifies it with the maps built here along the base
change `E(K) → E(K_v)`.

## Main definitions and statements

* `WeierstrassCurve.Affine.adicRed`, `WeierstrassCurve.Affine.adicRedHom`: the reduction
  map/homomorphism `E(K_v) →+ Ẽ(k_v)`.
* `WeierstrassCurve.Affine.adicRed_eq_zero_iff`: the kernel of `adicRed` is the filtration step
  `E₁(K_v)`.
* `WeierstrassCurve.Affine.sub_mem_filtration_of_red_eq`: the congruence criterion — two points
  with equal reduction differ by an element of `E₁(K_v)`.
* `WeierstrassCurve.Affine.eq_zero_of_prime_power_of_adicRed_eq_zero`: prime-power torsion away
  from the residue characteristic injects under reduction.
-/

open IsLocalRing

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)

local notation:max "res" x:max => IsLocalRing.residue (v.adicCompletionIntegers K) x

/-- The reduction `Ẽ` of the integral model `W₀` modulo the maximal ideal, a Weierstrass curve
over the residue field `k_v`; under good reduction (`[W₀.IsElliptic]`, assumed for all results
below about `adicRed`) it is again elliptic. -/
noncomputable abbrev adicRedCurve (W₀ : WeierstrassCurve (v.adicCompletionIntegers K)) :
    Affine (ResidueField (v.adicCompletionIntegers K)) :=
  (W₀.map (IsLocalRing.residue (v.adicCompletionIntegers K))).toAffine

include hW in
/-- An integral solution of the Weierstrass equation over `K_v` is a solution over `𝒪_v`. -/
lemma equation_integral {x y : v.adicCompletion K} (h : W.Equation x y)
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    (W₀.toAffine).Equation (⟨x, hx⟩ : v.adicCompletionIntegers K) ⟨y, hy⟩ := by
  have hinj : Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
    IsFractionRing.injective (v.adicCompletionIntegers K) (v.adicCompletion K)
  rw [← hW] at h
  exact ((W₀.toAffine).map_equation
    (f := algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    (x := (⟨x, hx⟩ : v.adicCompletionIntegers K))
    (y := (⟨y, hy⟩ : v.adicCompletionIntegers K)) hinj).mp h

include hW in
/-- `W.negY` of integral coordinates is the coercion of `W₀.negY`. -/
private lemma coe_negY {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    W.negY x y = ((W₀.toAffine).negY (⟨x, hx⟩ : v.adicCompletionIntegers K) ⟨y, hy⟩ :
      v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_negY (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x, hx⟩ ⟨y, hy⟩

include hW in
/-- `W.negY` of integral coordinates is integral. -/
private lemma valued_negY_le {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1)
    (hy : Valued.v y ≤ 1) : Valued.v (W.negY x y) ≤ 1 := by
  rw [coe_negY hW hx hy]; exact valued_coe_le_one _

include hW in
/-- Reduction commutes with `negY` on integral coordinates. -/
private lemma redCoord_negY {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1)
    (hn : Valued.v (W.negY x y) ≤ 1) :
    IsLocalRing.residue _ ⟨W.negY x y, hn⟩
      = (adicRedCurve W₀).negY (IsLocalRing.residue _ ⟨x, hx⟩) (IsLocalRing.residue _ ⟨y, hy⟩) := by
  have hsub : (⟨W.negY x y, hn⟩ : v.adicCompletionIntegers K)
      = (W₀.toAffine).negY ⟨x, hx⟩ ⟨y, hy⟩ := Subtype.ext (coe_negY hW hx hy)
  rw [hsub]
  exact ((W₀.toAffine).map_negY (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x, hx⟩ ⟨y, hy⟩).symm

include hW in
/-- `W.addX` of integral coordinates is the coercion of `W₀.addX`. -/
private lemma coe_addX {x₁ x₂ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1) (h₂ : Valued.v x₂ ≤ 1)
    (hℓ : Valued.v ℓ ≤ 1) :
    W.addX x₁ x₂ ℓ = ((W₀.toAffine).addX (⟨x₁, h₁⟩ : v.adicCompletionIntegers K) ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩ :
      v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_addX (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩

include hW in
/-- `W.addY` of integral coordinates is the coercion of `W₀.addY`. -/
private lemma coe_addY {x₁ x₂ y₁ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hℓ : Valued.v ℓ ≤ 1) :
    W.addY x₁ x₂ y₁ ℓ = ((W₀.toAffine).addY (⟨x₁, h₁⟩ : v.adicCompletionIntegers K) ⟨x₂, h₂⟩
      ⟨y₁, hy₁⟩ ⟨ℓ, hℓ⟩ : v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_addY (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x₁, h₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩

include hW in
/-- Reduction commutes with `addX` on integral coordinates. -/
private lemma redCoord_addX {x₁ x₂ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hℓ : Valued.v ℓ ≤ 1) (hs : Valued.v (W.addX x₁ x₂ ℓ) ≤ 1) :
    IsLocalRing.residue _ ⟨W.addX x₁ x₂ ℓ, hs⟩ = (adicRedCurve W₀).addX
      (IsLocalRing.residue _ ⟨x₁, h₁⟩) (IsLocalRing.residue _ ⟨x₂, h₂⟩)
      (IsLocalRing.residue _ ⟨ℓ, hℓ⟩) := by
  have hsub : (⟨W.addX x₁ x₂ ℓ, hs⟩ : v.adicCompletionIntegers K)
      = (W₀.toAffine).addX ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩ := Subtype.ext (coe_addX hW h₁ h₂ hℓ)
  rw [hsub]
  exact ((W₀.toAffine).map_addX (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩).symm

include hW in
/-- Reduction commutes with `addY` on integral coordinates. -/
private lemma redCoord_addY {x₁ x₂ y₁ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hℓ : Valued.v ℓ ≤ 1)
    (hs : Valued.v (W.addY x₁ x₂ y₁ ℓ) ≤ 1) :
    IsLocalRing.residue _ ⟨W.addY x₁ x₂ y₁ ℓ, hs⟩ = (adicRedCurve W₀).addY
      (IsLocalRing.residue _ ⟨x₁, h₁⟩) (IsLocalRing.residue _ ⟨x₂, h₂⟩)
      (IsLocalRing.residue _ ⟨y₁, hy₁⟩) (IsLocalRing.residue _ ⟨ℓ, hℓ⟩) := by
  have hsub : (⟨W.addY x₁ x₂ y₁ ℓ, hs⟩ : v.adicCompletionIntegers K)
      = (W₀.toAffine).addY ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨y₁, hy₁⟩ ⟨ℓ, hℓ⟩ :=
    Subtype.ext (coe_addY hW h₁ h₂ hy₁ hℓ)
  rw [hsub]
  exact ((W₀.toAffine).map_addY (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x₁, h₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩).symm

include hW in
private lemma res_a₁ : IsLocalRing.residue _ ⟨W.a₁, valued_a₁ hW⟩ = (adicRedCurve W₀).a₁ := by
  rw [show (⟨W.a₁, valued_a₁ hW⟩ : v.adicCompletionIntegers K) = W₀.a₁ from
    Subtype.ext (coe_a₁ hW).symm]
  exact (W₀.map_a₁ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₂ : IsLocalRing.residue _ ⟨W.a₂, valued_a₂ hW⟩ = (adicRedCurve W₀).a₂ := by
  rw [show (⟨W.a₂, valued_a₂ hW⟩ : v.adicCompletionIntegers K) = W₀.a₂ from
    Subtype.ext (coe_a₂ hW).symm]
  exact (W₀.map_a₂ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₃ : IsLocalRing.residue _ ⟨W.a₃, valued_a₃ hW⟩ = (adicRedCurve W₀).a₃ := by
  rw [show (⟨W.a₃, valued_a₃ hW⟩ : v.adicCompletionIntegers K) = W₀.a₃ from
    Subtype.ext (coe_a₃ hW).symm]
  exact (W₀.map_a₃ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₄ : IsLocalRing.residue _ ⟨W.a₄, valued_a₄ hW⟩ = (adicRedCurve W₀).a₄ := by
  rw [show (⟨W.a₄, valued_a₄ hW⟩ : v.adicCompletionIntegers K) = W₀.a₄ from
    Subtype.ext (coe_a₄ hW).symm]
  exact (W₀.map_a₄ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

-- Rewrite the underlying element of an integral point before reducing. The ascription on the
-- transported proof is load-bearing: without it the `▸` elaborates against the subtype's
-- membership predicate, and `rw` no longer sees through the resulting term.
private lemma res_congr {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1) (h : a = b) :
    res (⟨a, ha⟩ : v.adicCompletionIntegers K) = res ⟨b, (h ▸ ha : Valued.v b ≤ 1)⟩ :=
  congrArg _ (Subtype.ext h)

/-- Residue of a difference of integral elements. -/
private lemma res_sub {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1)
    (hab : Valued.v (a - b) ≤ 1) :
    res (⟨a - b, hab⟩ : v.adicCompletionIntegers K) = res ⟨a, ha⟩ - res ⟨b, hb⟩ := by
  rw [show (⟨a - b, hab⟩ : v.adicCompletionIntegers K) = ⟨a, ha⟩ - ⟨b, hb⟩ from
    Subtype.ext (by push_cast; ring), map_sub]

/-- Reduction commutes with division by a residue-unit denominator (field-element form). -/
private lemma residue_div' {p q : v.adicCompletion K} (hp : Valued.v p ≤ 1) (hq : Valued.v q ≤ 1)
    (hqu : res (⟨q, hq⟩ : v.adicCompletionIntegers K) ≠ 0) (hpq : Valued.v (p / q) ≤ 1) :
    res (⟨p / q, hpq⟩ : v.adicCompletionIntegers K) = res ⟨p, hp⟩ / res ⟨q, hq⟩ := by
  have hq0 : (q : v.adicCompletion K) ≠ 0 := fun h ↦ hqu <| by
    rw [show (⟨q, hq⟩ : v.adicCompletionIntegers K) = 0 from Subtype.ext (by push_cast; exact h),
      map_zero]
  rw [eq_div_iff hqu, ← map_mul]
  congr 1
  apply Subtype.ext
  push_cast
  field_simp

include hW in
/-- Residue of the finite-difference numerator. -/
private lemma res_ficoNum {x₁ x₂ y₁ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1)
    (hN : Valued.v (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) ≤ 1) :
    res (⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁, hN⟩ :
        v.adicCompletionIntegers K)
      = res ⟨x₁, h₁⟩ ^ 2 + res ⟨x₁, h₁⟩ * res ⟨x₂, h₂⟩ + res ⟨x₂, h₂⟩ ^ 2
        + (adicRedCurve W₀).a₂ * (res ⟨x₁, h₁⟩ + res ⟨x₂, h₂⟩) + (adicRedCurve W₀).a₄
        - (adicRedCurve W₀).a₁ * res ⟨y₁, hy₁⟩ := by
  rw [← res_a₁ hW, ← res_a₂ hW, ← res_a₄ hW,
    show (⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁, hN⟩ :
        v.adicCompletionIntegers K)
      = ⟨x₁, h₁⟩ ^ 2 + ⟨x₁, h₁⟩ * ⟨x₂, h₂⟩ + ⟨x₂, h₂⟩ ^ 2
        + ⟨W.a₂, valued_a₂ hW⟩ * (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩) + ⟨W.a₄, valued_a₄ hW⟩
        - ⟨W.a₁, valued_a₁ hW⟩ * ⟨y₁, hy₁⟩ from Subtype.ext (by push_cast; ring)]
  simp only [map_add, map_sub, map_mul, map_pow]

/-- Valuation of a difference of integral elements is `≤ 1`. -/
private lemma valued_sub_le {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 :=
  (Valued.v.map_sub _ _).trans (max_le ha hb)

-- An integral element is not in the kernel-of-reduction range `exp 2 ≤ v x`.
private lemma not_exp_two_le_of_le_one {a : v.adicCompletion K} (ha : Valued.v a ≤ 1) :
    ¬ exp (2 : ℤ) ≤ Valued.v a := fun hc ↦
  absurd (hc.trans ha) (by rw [not_le, ← exp_zero]; exact exp_lt_exp.mpr (by lia))

include hW in
/-- The finite-difference numerator of integral coordinates is integral. -/
private lemma valued_ficoNum_le {x₁ x₂ y₁ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) :
    Valued.v (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) ≤ 1 := by
  rw [show x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
      = ((⟨x₁, h₁⟩ ^ 2 + ⟨x₁, h₁⟩ * ⟨x₂, h₂⟩ + ⟨x₂, h₂⟩ ^ 2
          + ⟨W.a₂, valued_a₂ hW⟩ * (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩) + ⟨W.a₄, valued_a₄ hW⟩
          - ⟨W.a₁, valued_a₁ hW⟩ * ⟨y₁, hy₁⟩ : v.adicCompletionIntegers K) :
        v.adicCompletion K) from by push_cast; ring]
  exact valued_coe_le_one _

/-- At a nonsingular point of a Weierstrass curve, one of the two partial derivatives of the
Weierstrass polynomial is nonzero. -/
lemma nonsingular_deriv_disj {F : Type*} [Field F] {E' : Affine F} {a b : F}
    (h : E'.Nonsingular a b) :
    E'.a₁ * b - (3 * a ^ 2 + 2 * E'.a₂ * a + E'.a₄) ≠ 0 ∨ b - E'.negY a b ≠ 0 := by
  rcases ((E'.nonsingular_iff' a b).mp h).2 with h1 | h2
  · exact Or.inl h1
  · refine Or.inr fun hc ↦ h2 ?_
    rw [Affine.negY] at hc
    linear_combination hc

/-- `v x = 1` for an `x ≤ 1` whose reduction is a unit (avoids the subtype-coe unification). -/
private lemma valued_eq_one_of_residue_ne {a : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (h : res (⟨a, ha⟩ : v.adicCompletionIntegers K) ≠ 0) : Valued.v a = 1 :=
  valued_coe_isUnit (a := (⟨a, ha⟩ : v.adicCompletionIntegers K))
    ((residue_ne_zero_iff_isUnit (⟨a, ha⟩ : v.adicCompletionIntegers K)).mp h)

/-- An integral element with nonzero reduction is nonzero. -/
private lemma ne_zero_of_residue_ne {a : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (h : res (⟨a, ha⟩ : v.adicCompletionIntegers K) ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h (map_zero _)

include hW in
-- The chord/tangent denominator `y₁ - negY x₂ y₂` has nonzero residue when the reduced points
-- are not opposite with equal `x`-residues.
private lemma residue_sub_negY_ne_zero {x₂ y₁ y₂ : v.adicCompletion K} (hx₂ : Valued.v x₂ ≤ 1)
    (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hYne : res (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K)
      ≠ (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩)) :
    res (⟨y₁ - W.negY x₂ y₂, valued_sub_le hy₁ (valued_negY_le hW hx₂ hy₂)⟩ :
      v.adicCompletionIntegers K) ≠ 0 := by
  rw [res_sub hy₁ (valued_negY_le hW hx₂ hy₂) _, redCoord_negY hW hx₂ hy₂ _]
  exact sub_ne_zero.mpr hYne

include hW in
-- Points whose reductions are not opposite are themselves not opposite.
private lemma not_eq_and_eq_negY {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hne : ¬ (res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩ ∧
      res ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩))) :
    ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
  intro ⟨ex, ey⟩
  refine hne ⟨congrArg (IsLocalRing.residue _) (Subtype.ext ex), ?_⟩
  rw [show (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K)
      = ⟨W.negY x₂ y₂, valued_negY_le hW hx₂ hy₂⟩ from Subtype.ext ey,
    redCoord_negY hW hx₂ hy₂ _]

section

variable [DecidableEq (v.adicCompletion K)]

/-- On the curve, the chord/tangent slope is the finite-difference quotient
`N / (y₁ - negY x₂ y₂)`; valid in the honest-tangent case too, where `y₁ = y₂`. -/
private lemma slope_eq_div {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hc₁ : W.Equation x₁ y₁)
    (hc₂ : W.Equation x₂ y₂) (hD0 : y₁ - W.negY x₂ y₂ ≠ 0) :
    W.slope x₁ x₂ y₁ y₂
      = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
        / (y₁ - W.negY x₂ y₂) := by
  by_cases hxx : x₁ = x₂
  · have hyne : y₁ ≠ W.negY x₂ y₂ := sub_ne_zero.mp hD0
    rw [W.slope_of_Y_ne hxx hyne, ← hxx,
      ← (W.Y_eq_of_X_eq hc₁ hc₂ hxx).resolve_right hyne]
    ring
  · rw [W.slope_of_X_ne hxx, div_eq_div_iff (sub_ne_zero.mpr hxx) hD0, Affine.negY]
    linear_combination (W.equation_iff x₁ y₁).mp hc₁ - (W.equation_iff x₂ y₂).mp hc₂

variable [DecidableEq (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]

include hW in
/-- **Reduction commutes with the chord/tangent slope**, off the reduced anti-diagonal.
Mathlib's `map_slope` cannot apply (the residue map is not an injective field hom), so the
secant/tangent branch is chosen by the *reduced* points: the finite-difference identity turns a
`K_v`-secant that reduces to a tangent into a genuine tangent downstairs. -/
lemma red_slope {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hc₁ : W.Equation x₁ y₁) (hc₂ : W.Equation x₂ y₂) (hℓ : Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1)
    (hne : ¬ (res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩ ∧
      res ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩))) :
    res (⟨W.slope x₁ x₂ y₁ y₂, hℓ⟩ : v.adicCompletionIntegers K) = (adicRedCurve W₀).slope
      (res ⟨x₁, hx₁⟩) (res ⟨x₂, hx₂⟩) (res ⟨y₁, hy₁⟩) (res ⟨y₂, hy₂⟩) := by
  by_cases hXeq : res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩
  · -- tangent: `x₁, x₂` reduce equal; the reduced slope is the tangent form
    have hYne : res (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K)
        ≠ (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩) := fun h ↦ hne ⟨hXeq, h⟩
    have hDu := residue_sub_negY_ne_zero hW hx₂ hy₁ hy₂ hYne
    have hD0 : y₁ - W.negY x₂ y₂ ≠ 0 := ne_zero_of_residue_ne _ hDu
    have hYeq : res (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K) = res ⟨y₂, hy₂⟩ :=
      ((adicRedCurve W₀).Y_eq_of_X_eq (Equation.map _ (equation_integral hW hc₁ hx₁ hy₁))
        (Equation.map _ (equation_integral hW hc₂ hx₂ hy₂)) hXeq).resolve_right hYne
    rw [res_congr hℓ (W.slope_eq_div hc₁ hc₂ hD0),
      residue_div' (valued_ficoNum_le hW hx₁ hx₂ hy₁) _ hDu, res_ficoNum hW hx₁ hx₂ hy₁,
      res_sub hy₁ (valued_negY_le hW hx₂ hy₂) _, redCoord_negY hW hx₂ hy₂ _,
      (adicRedCurve W₀).slope_of_Y_ne hXeq hYne, ← hXeq, ← hYeq]
    ring
  · -- secant: `x₁, x₂` reduce distinct, so `x₁ - x₂` is a unit
    have hxx : x₁ ≠ x₂ := fun h ↦ hXeq (congrArg (IsLocalRing.residue _) (Subtype.ext h))
    have hden : Valued.v (x₁ - x₂) ≤ 1 := valued_sub_le hx₁ hx₂
    have hnum : Valued.v (y₁ - y₂) ≤ 1 := valued_sub_le hy₁ hy₂
    have hdenu : res (⟨x₁ - x₂, hden⟩ : v.adicCompletionIntegers K) ≠ 0 := by
      rw [res_sub hx₁ hx₂ hden]; exact sub_ne_zero.mpr hXeq
    rw [res_congr hℓ (W.slope_of_X_ne hxx),
      residue_div' hnum hden hdenu, res_sub hx₁ hx₂ hden, res_sub hy₁ hy₂ hnum,
      (adicRedCurve W₀).slope_of_X_ne hXeq]

include hW in
/-- Off the reduced anti-diagonal, the chord/tangent slope of two integral points is integral. -/
lemma valued_slope_le {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hc₁ : W.Equation x₁ y₁) (hc₂ : W.Equation x₂ y₂)
    (hne : ¬ (res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩ ∧
      res ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩))) :
    Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1 := by
  by_cases hXeq : res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩
  · have hDu := residue_sub_negY_ne_zero hW hx₂ hy₁ hy₂ (fun h ↦ hne ⟨hXeq, h⟩)
    rw [slope_eq_div hc₁ hc₂ (ne_zero_of_residue_ne _ hDu), map_div₀,
      valued_coe_isUnit ((residue_ne_zero_iff_isUnit _).mp hDu), div_one]
    exact valued_ficoNum_le hW hx₁ hx₂ hy₁
  · have hxx : x₁ ≠ x₂ := fun h ↦ hXeq (congrArg (IsLocalRing.residue _) (Subtype.ext h))
    have hdenu : res (⟨x₁ - x₂, valued_sub_le hx₁ hx₂⟩ : v.adicCompletionIntegers K) ≠ 0 := by
      rw [res_sub hx₁ hx₂ _]; exact sub_ne_zero.mpr hXeq
    rw [W.slope_of_X_ne hxx, map_div₀,
      valued_coe_isUnit ((residue_ne_zero_iff_isUnit _).mp hdenu), div_one]
    exact valued_sub_le hy₁ hy₂

end

section

variable [W.IsElliptic] [DecidableEq (v.adicCompletion K)] [CharZero K]

include hW in
/-- If the tangent slope at an integral point whose reduction is `2`-torsion is large
(`≥ exp 1`), the point's double lies in the kernel of reduction. -/
private lemma add_self_mem_filtration_of_slope {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ : y₀ ≠ W.negY x₀ y₀)
    (hs : exp (1 : ℤ) ≤ Valued.v (W.slope x₀ x₀ y₀ y₀)) :
    (.some x₀ y₀ h₀ : W.Point) + .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have ha₁ : Valued.v W.a₁ ≤ 1 := valued_a₁ hW
  have ha₂ : Valued.v W.a₂ ≤ 1 := valued_a₂ hW
  rw [Point.add_some (fun hc ↦ hψ hc.2), some_mem_filtration, Affine.addX]
  set L : v.adicCompletion K := W.slope x₀ x₀ y₀ y₀ with hL
  have hL1 : (1 : ℤᵐ⁰) < Valued.v L := lt_of_lt_of_le (by rw [← exp_zero, exp_lt_exp]; lia) hs
  have hbig : ∀ c : ℤᵐ⁰, c ≤ 1 → c < Valued.v L ^ 2 := fun c hc ↦
    lt_of_le_of_lt hc (by
      calc (1 : ℤᵐ⁰) < Valued.v L := hL1
        _ = Valued.v L ^ 1 := (pow_one _).symm
        _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia))
  have hrest : Valued.v (W.a₁ * L - W.a₂ - x₀ - x₀) < Valued.v L ^ 2 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt ?_ (hbig _ ha₂))) (hbig _ hx₀))) (hbig _ hx₀))
    rw [map_mul]
    calc Valued.v W.a₁ * Valued.v L ≤ 1 * Valued.v L := mul_le_mul' ha₁ le_rfl
      _ = Valued.v L ^ 1 := by rw [one_mul, pow_one]
      _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia)
  rw [show L ^ 2 + W.a₁ * L - W.a₂ - x₀ - x₀ = L ^ 2 + (W.a₁ * L - W.a₂ - x₀ - x₀) by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hrest), map_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left' hs 2)
  rw [← exp_nsmul, nsmul_eq_mul]
  norm_num

include hW in
/-- Two integral points with equal coordinates differ by `0`, hence lie in every filtration
step. -/
private lemma sub_mem_filtration_of_eq {x y x₀ y₀ : v.adicCompletion K} (h : W.Nonsingular x y)
    (h₀ : W.Nonsingular x₀ y₀) (hx : x = x₀) (hy : y = y₀) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rw [show (.some x y h : W.Point) = .some x₀ y₀ h₀ by subst hx hy; rfl, sub_self]
  exact zero_mem _

end

variable [W₀.IsElliptic]

include hW in
/-- The reduced coordinates of an integral point are nonsingular on the smooth curve `Ẽ`. -/
lemma adicRed_nonsingular {x y : v.adicCompletion K} (h : W.Equation x y)
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    (adicRedCurve W₀).Nonsingular (IsLocalRing.residue _ ⟨x, hx⟩)
      (IsLocalRing.residue _ ⟨y, hy⟩) := by
  rw [← equation_iff_nonsingular]
  exact Equation.map (IsLocalRing.residue (v.adicCompletionIntegers K))
    (equation_integral hW h hx hy)

include hW in
/-- The point-level reduction map. `0 ↦ 0`; an affine point with a pole of order `≥ 2` at `x`
(the kernel of reduction) ↦ `0`; otherwise the coordinatewise reduction. -/
noncomputable def adicRed : W.Point → (adicRedCurve W₀).Point
  | .zero => 0
  | .some x y h =>
      if hx : exp (2 : ℤ) ≤ Valued.v x then 0
      else
        .some (IsLocalRing.residue _ ⟨x, (integral_of_not_mem hW h.left hx).1⟩)
              (IsLocalRing.residue _ ⟨y, (integral_of_not_mem hW h.left hx).2⟩)
              (adicRed_nonsingular hW h.left (integral_of_not_mem hW h.left hx).1
                (integral_of_not_mem hW h.left hx).2)

@[simp] lemma adicRed_zero : adicRed hW (0 : W.Point) = 0 := rfl

include hW in
/-- Unfolding lemma for `adicRed` on a kernel point. -/
lemma adicRed_some_of_mem {x y : v.adicCompletion K} {h : W.Nonsingular x y}
    (hx : exp (2 : ℤ) ≤ Valued.v x) : adicRed hW (.some x y h) = 0 :=
  by simp only [adicRed, dif_pos hx]

include hW in
/-- Unfolding lemma for `adicRed` on an integral (non-kernel) point. -/
lemma adicRed_some_of_not_mem {x y : v.adicCompletion K} {h : W.Nonsingular x y}
    (hx : ¬ exp (2 : ℤ) ≤ Valued.v x) :
    adicRed hW (.some x y h)
      = .some (IsLocalRing.residue _ ⟨x, (integral_of_not_mem hW h.left hx).1⟩)
          (IsLocalRing.residue _ ⟨y, (integral_of_not_mem hW h.left hx).2⟩)
          (adicRed_nonsingular hW h.left (integral_of_not_mem hW h.left hx).1
            (integral_of_not_mem hW h.left hx).2) :=
  by simp only [adicRed, dif_neg hx]

include hW in
/-- `adicRed` commutes with negation. -/
lemma adicRed_neg (P : W.Point) : adicRed hW (-P) = - adicRed hW P := by
  match P with
  | .zero => rfl
  | .some x y h =>
      by_cases hx : exp (2 : ℤ) ≤ Valued.v x
      · rw [Point.neg_some, adicRed_some_of_mem hW hx, adicRed_some_of_mem hW hx]; simp
      · rw [Point.neg_some, adicRed_some_of_not_mem hW hx, adicRed_some_of_not_mem hW hx,
          Point.neg_some, Point.some.injEq]
        exact ⟨rfl, redCoord_negY hW _ _ _⟩

include hW in
/-- At an integral nonsingular point, one of the two partial derivatives of the Weierstrass
polynomial reduces to a unit (has valuation `1`). -/
private lemma unit_deriv {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1) :
    Valued.v (y₀ - W.negY x₀ y₀) = 1 ∨
      Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = 1 := by
  have hnegYint : Valued.v (W.negY x₀ y₀) ≤ 1 := valued_negY_le hW hx₀ hy₀
  have hψint : Valued.v (y₀ - W.negY x₀ y₀) ≤ 1 := valued_sub_le hy₀ hnegYint
  -- the integral model of the `x`-derivative `φ = a₁ y - (3 x² + 2 a₂ x + a₄)` at the point
  set φ₀ : v.adicCompletionIntegers K :=
    ⟨W.a₁, valued_a₁ hW⟩ * ⟨y₀, hy₀⟩ - (⟨x₀, hx₀⟩ ^ 2 + ⟨x₀, hx₀⟩ ^ 2 + ⟨x₀, hx₀⟩ ^ 2
      + (⟨W.a₂, valued_a₂ hW⟩ * ⟨x₀, hx₀⟩ + ⟨W.a₂, valued_a₂ hW⟩ * ⟨x₀, hx₀⟩)
      + ⟨W.a₄, valued_a₄ hW⟩) with hφ₀
  have hφint : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) ≤ 1 := by
    rw [show W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = (φ₀ : v.adicCompletion K)
      from by rw [hφ₀]; push_cast; ring]
    exact valued_coe_le_one _
  have hresψ : res (⟨y₀ - W.negY x₀ y₀, hψint⟩ : v.adicCompletionIntegers K)
      = res ⟨y₀, hy₀⟩ - (adicRedCurve W₀).negY (res ⟨x₀, hx₀⟩) (res ⟨y₀, hy₀⟩) := by
    rw [res_sub hy₀ hnegYint hψint, redCoord_negY hW hx₀ hy₀ hnegYint]
  have hresφ : res (⟨W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄), hφint⟩ :
        v.adicCompletionIntegers K)
      = (adicRedCurve W₀).a₁ * res ⟨y₀, hy₀⟩
        - (3 * res ⟨x₀, hx₀⟩ ^ 2 + 2 * (adicRedCurve W₀).a₂ * res ⟨x₀, hx₀⟩
          + (adicRedCurve W₀).a₄) := by
    rw [← res_a₁ hW, ← res_a₂ hW, ← res_a₄ hW,
      show (⟨W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄), hφint⟩ : v.adicCompletionIntegers K)
        = φ₀ from Subtype.ext (by rw [hφ₀]; push_cast; ring), hφ₀]
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  rcases nonsingular_deriv_disj (adicRed_nonsingular hW h₀.left hx₀ hy₀) with hφ | hψ
  · exact Or.inr (valued_eq_one_of_residue_ne hφint (fun h ↦ hφ (hresφ.symm.trans h)))
  · exact Or.inl (valued_eq_one_of_residue_ne hψint (fun h ↦ hψ (hresψ.symm.trans h)))

variable [W.IsElliptic] [DecidableEq (v.adicCompletion K)] [CharZero K]

include hW in
/-- The kernel of `adicRed` is exactly the kernel of reduction `E₁(K_v) = filtration hW 0`. -/
lemma adicRed_eq_zero_iff {P : W.Point} : adicRed hW P = 0 ↔ P ∈ filtration hW 0 := by
  match P with
  | .zero => exact iff_of_true rfl zero_mem_filtration
  | .some x y h =>
      rw [some_mem_filtration]
      by_cases hx : exp (2 : ℤ) ≤ Valued.v x
      · exact iff_of_true (adicRed_some_of_mem hW hx) (le_trans (exp_le_exp.mpr (by lia)) hx)
      · refine iff_of_false ?_ (fun hc ↦ hx (le_trans (exp_le_exp.mpr (by lia)) hc))
        rw [adicRed_some_of_not_mem hW hx]; exact Point.some_ne_zero _

include hW in
-- The `2`-torsion escape: if the tangent denominator `ψ = y₀ - negY x₀ y₀` at an integral point
-- is small (the point reduces to `2`-torsion) but nonzero, the point's double lies in the kernel
-- of reduction.
private lemma add_self_mem_filtration_of_sub_negY_small {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1)
    (hψsmall : Valued.v (y₀ - W.negY x₀ y₀) ≤ exp (-1 : ℤ)) (hψ0 : y₀ - W.negY x₀ y₀ ≠ 0) :
    (.some x₀ y₀ h₀ : W.Point) + .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hφ1 : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = 1 := by
    rcases unit_deriv hW h₀ hx₀ hy₀ with hψ1 | hφ1
    · exact absurd hψsmall (by rw [hψ1, ← exp_zero, exp_le_exp]; lia)
    · exact hφ1
  have hψne : y₀ ≠ W.negY x₀ y₀ := fun hc ↦ hψ0 (sub_eq_zero.mpr hc)
  refine add_self_mem_filtration_of_slope hW h₀ hx₀ hψne ?_
  rw [W.slope_of_Y_ne rfl hψne, map_div₀]
  obtain ⟨dψ, hdψ⟩ : ∃ dψ : ℤ, Valued.v (y₀ - W.negY x₀ y₀) = exp dψ :=
    ⟨_, (exp_log (by simpa using hψ0)).symm⟩
  have hnumφ : Valued.v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) = 1 := by
    rw [show 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀
        = -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) by ring, Valuation.map_neg, hφ1]
  have hdψ' : dψ ≤ -1 := by rwa [hdψ, exp_le_exp] at hψsmall
  rw [hnumφ, hdψ, ← exp_zero, ← exp_sub, exp_le_exp]
  lia

include hW in
-- The secant case of `exists_level_one_sub_mem`: congruent points with distinct `x`-coordinates
-- differ by a kernel-of-reduction element, since the secant slope is large.
private lemma sub_mem_filtration_of_close_of_X_ne {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1)
    {x y : v.adicCompletion K} (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx : Valued.v (x - x₀) ≤ exp (-1 : ℤ)) (hy : Valued.v (y - y₀) ≤ exp (-1 : ℤ)) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  refine sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀) ?_
  rcases unit_deriv hW h₀ hx₀ hy₀ with hψ1 | hφ1
  · -- `ψ` a unit: the numerator `y - negY x₀ y₀` is a unit
    have hnum : Valued.v (y - W.negY x₀ y₀) = 1 := by
      rw [show y - W.negY x₀ y₀ = (y₀ - W.negY x₀ y₀) + (y - y₀) by ring,
        Valuation.map_add_eq_of_lt_left, hψ1]
      refine lt_of_le_of_lt hy ?_
      rw [hψ1, ← exp_zero, exp_lt_exp]; lia
    obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
      ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
    have hdx' : dx ≤ -1 := by rwa [hdx, exp_le_exp] at hx
    rw [map_div₀, hnum, hdx, ← exp_zero, ← exp_sub, exp_le_exp]
    lia
  · -- `φ` a unit: use the finite-difference identity for the numerator
    have hid : (y - W.negY x₀ y₀) * (y - y₀) = (x - x₀) *
        (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) := by
      rw [Affine.negY]
      linear_combination (W.equation_iff x y).mp h.left - (W.equation_iff x₀ y₀).mp h₀.left
    have hval := congrArg Valued.v hid
    rw [map_mul, map_mul, valued_num_of_two_torsion hW hx₀ (hφ1.trans exp_zero.symm)
      (by norm_num) hx hy] at hval
    exact exp_one_le_valued_slope hxx (by norm_num) hy hval

include hW in
/-- Two integral points whose coordinates are congruent modulo `𝔪` (differ by elements of
valuation `≤ exp (-1)`) differ by a kernel-of-reduction element. -/
private lemma exists_level_one_sub_mem {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1) {x y : v.adicCompletion K}
    (h : W.Nonsingular x y) (hx : Valued.v (x - x₀) ≤ exp (-1 : ℤ))
    (hy : Valued.v (y - y₀) ≤ exp (-1 : ℤ)) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rcases eq_or_ne x x₀ with heq | hxx
  · -- `x = x₀`: the coordinates agree, so compare the `y`-coordinates
    subst x
    rcases W.Y_eq_of_X_eq h.left h₀.left rfl with hy' | hy'
    · exact sub_mem_filtration_of_eq hW h h₀ rfl hy'
    · have hψsmall : Valued.v (y₀ - W.negY x₀ y₀) ≤ exp (-1 : ℤ) := by
        rw [show y₀ - W.negY x₀ y₀ = -(y - y₀) by rw [hy']; ring, Valuation.map_neg]; exact hy
      rcases eq_or_ne (y₀ - W.negY x₀ y₀) 0 with hψ0 | hψ0
      · refine sub_mem_filtration_of_eq hW h h₀ rfl ?_
        rw [hy', ← sub_eq_zero, show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring,
          hψ0, neg_zero]
      · -- `Q` reduces to `2`-torsion and `P = -Q`, so `P - Q = -(Q + Q)` is in the kernel
        have hP : (.some x₀ y h : W.Point) = -.some x₀ y₀ h₀ := by
          rw [Point.neg_some]; subst hy'; rfl
        rw [hP, show -(.some x₀ y₀ h₀ : W.Point) - .some x₀ y₀ h₀
            = -(.some x₀ y₀ h₀ + .some x₀ y₀ h₀) by abel]
        exact neg_mem (add_self_mem_filtration_of_sub_negY_small hW h₀ hx₀ hy₀ hψsmall hψ0)
  · exact sub_mem_filtration_of_close_of_X_ne hW h₀ hx₀ hy₀ h hxx hx hy

include hW in
/-- **Congruence criterion**: equal reductions of two points differ by a kernel-of-reduction
element. -/
lemma sub_mem_filtration_of_red_eq {P Q : W.Point} (hPQ : adicRed hW P = adicRed hW Q) :
    P - Q ∈ filtration hW 0 := by
  by_cases hQ0 : Q ∈ filtration hW 0
  · exact AddSubgroup.sub_mem _
      ((adicRed_eq_zero_iff hW).mp (hPQ.trans ((adicRed_eq_zero_iff hW).mpr hQ0))) hQ0
  · have hP0 : P ∉ filtration hW 0 := fun h ↦ hQ0
      ((adicRed_eq_zero_iff hW).mp (hPQ.symm.trans ((adicRed_eq_zero_iff hW).mpr h)))
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd zero_mem_filtration hP0
    rcases Q with _ | ⟨x₀, y₀, h₀⟩
    · exact absurd zero_mem_filtration hQ0
    have hPm : ¬ exp (2 : ℤ) ≤ Valued.v x := fun hc ↦ hP0 (some_mem_filtration.mpr hc)
    have hQm : ¬ exp (2 : ℤ) ≤ Valued.v x₀ := fun hc ↦ hQ0 (some_mem_filtration.mpr hc)
    obtain ⟨hxi, hyi⟩ := integral_of_not_mem hW hxy.left hPm
    obtain ⟨hxi₀, hyi₀⟩ := integral_of_not_mem hW h₀.left hQm
    rw [adicRed_some_of_not_mem hW hPm, adicRed_some_of_not_mem hW hQm, Point.some.injEq] at hPQ
    refine exists_level_one_sub_mem hW h₀ hxi₀ hyi₀ hxy ?_ ?_
    · refine mem_maximalIdeal_iff (x := ⟨x - x₀, valued_sub_le hxi hxi₀⟩) |>.mp
        (residue_eq_zero_iff _ |>.mp ?_)
      rw [res_sub hxi hxi₀ (valued_sub_le hxi hxi₀), hPQ.1, sub_self]
    · refine mem_maximalIdeal_iff (x := ⟨y - y₀, valued_sub_le hyi hyi₀⟩) |>.mp
        (residue_eq_zero_iff _ |>.mp ?_)
      rw [res_sub hyi hyi₀ (valued_sub_le hyi hyi₀), hPQ.2, sub_self]

include hW in
/-- Prime-power torsion away from the residue characteristic injects into
the reduced curve, without a bound on the ramification index. -/
lemma eq_zero_of_prime_power_of_adicRed_eq_zero {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hqp : q ≠ p) (n : ℕ) {P : W.Point}
    (hP : (q ^ n) • P = 0) (h0 : adicRed hW P = 0) : P = 0 := by
  have hfil : P ∈ filtration hW 0 := (adicRed_eq_zero_iff hW).mp h0
  obtain ⟨θ, _⟩ := exists_points_equiv_filtration (hW := hW)
  let z : W₀.formalGroupLaw.Points := θ.symm ⟨P, hfil⟩
  have hz : (q ^ n) • z = 0 := by
    have hf : (q ^ n) • (⟨P, hfil⟩ : filtration hW 0) = 0 :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hP)
    have h := congrArg θ.symm hf
    simpa only [map_nsmul, map_zero, z] using h
  have htors : ∀ m : ℕ, ∀ w : W₀.formalGroupLaw.Points,
      (q ^ m) • w = 0 → w = 0 := by
    intro m
    induction m with
    | zero => intro w hw; simpa only [pow_zero, one_nsmul] using hw
    | succ m ih =>
      intro w hw
      have hqm : q • ((q ^ m) • w) = 0 := by
        simpa only [pow_succ, mul_comm q (q ^ m), mul_nsmul] using hw
      have hm : (q ^ m) • w = 0 :=
        points_eq_zero_of_nsmul_prime_ne hp hq hpmem hqp hqm
      exact ih w hm
  have hz0 : z = 0 := htors n z hz
  have hzero := congrArg θ hz0
  rw [θ.apply_symm_apply, map_zero] at hzero
  exact congrArg Subtype.val hzero

variable [DecidableEq (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]

include hW in
/-- **Additivity of `adicRed` on the good, reduced-non-opposite locus.** Two integral points whose
reductions are not opposite have an integral sum, and `adicRed` respects that sum. -/
private lemma adicRed_add_of_reduced_ne_neg {x₁ x₂ y₁ y₂ : v.adicCompletion K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : ¬ exp (2 : ℤ) ≤ Valued.v x₁) (hQ : ¬ exp (2 : ℤ) ≤ Valued.v x₂)
    (hne : adicRed hW (.some x₁ y₁ h₁) ≠ - adicRed hW (.some x₂ y₂ h₂)) :
    ((.some x₁ y₁ h₁ : W.Point) + .some x₂ y₂ h₂ ∉ filtration hW 0) ∧
      adicRed hW (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
        = adicRed hW (.some x₁ y₁ h₁) + adicRed hW (.some x₂ y₂ h₂) := by
  obtain ⟨hx₁, hy₁⟩ := integral_of_not_mem hW h₁.left hP
  obtain ⟨hx₂, hy₂⟩ := integral_of_not_mem hW h₂.left hQ
  have hne_res : ¬ (res (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = res ⟨x₂, hx₂⟩ ∧
      res ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (res ⟨x₂, hx₂⟩) (res ⟨y₂, hy₂⟩)) := fun ⟨e1, e2⟩ ↦
    hne (by rw [adicRed_some_of_not_mem hW hP, adicRed_some_of_not_mem hW hQ, Point.neg_some,
      Point.some.injEq]; exact ⟨e1, e2⟩)
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := not_eq_and_eq_negY hW hx₁ hx₂ hy₁ hy₂ hne_res
  have hℓ : Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1 :=
    valued_slope_le hW hx₁ hx₂ hy₁ hy₂ h₁.left h₂.left hne_res
  have haXint : Valued.v (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [coe_addX hW hx₁ hx₂ hℓ]; exact valued_coe_le_one _
  have haYint : Valued.v (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [coe_addY hW hx₁ hx₂ hy₁ hℓ]; exact valued_coe_le_one _
  have hsum : (.some x₁ y₁ h₁ : W.Point) + .some x₂ y₂ h₂
      = .some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))
        (nonsingular_add h₁ h₂ hxy) := Point.add_some hxy
  have hslope := red_slope hW hx₁ hx₂ hy₁ hy₂ h₁.left h₂.left hℓ hne_res
  have hgate := not_exp_two_le_of_le_one haXint
  refine ⟨by rw [hsum, some_mem_filtration]; exact hgate, ?_⟩
  rw [hsum, adicRed_some_of_not_mem hW hgate, adicRed_some_of_not_mem hW hP,
    adicRed_some_of_not_mem hW hQ, Point.add_some hne_res, Point.some.injEq]
  exact ⟨(redCoord_addX hW hx₁ hx₂ hℓ haXint).trans (by rw [hslope]),
    (redCoord_addY hW hx₁ hx₂ hy₁ hℓ haYint).trans (by rw [hslope])⟩

include hW in
/-- **Additivity of `adicRed` off the kernel of reduction.** Two points not in `E₁(K_v)`
have `adicRed (P + Q) = adicRed P + adicRed Q`. -/
private lemma adicRed_add_of_not_mem {P Q : W.Point} (hP : P ∉ filtration hW 0)
    (hQ : Q ∉ filtration hW 0) : adicRed hW (P + Q) = adicRed hW P + adicRed hW Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd zero_mem_filtration hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd zero_mem_filtration hQ
  have hPm : ¬ exp (2 : ℤ) ≤ Valued.v x₁ := fun hc ↦ hP (some_mem_filtration.mpr hc)
  have hQm : ¬ exp (2 : ℤ) ≤ Valued.v x₂ := fun hc ↦ hQ (some_mem_filtration.mpr hc)
  by_cases hop : adicRed hW (.some x₁ y₁ h₁) = - adicRed hW (.some x₂ y₂ h₂)
  · rw [hop, neg_add_cancel, adicRed_eq_zero_iff hW, ← sub_neg_eq_add]
    exact sub_mem_filtration_of_red_eq hW (hop.trans (adicRed_neg hW _).symm)
  · exact (adicRed_add_of_reduced_ne_neg hW h₁ h₂ hPm hQm hop).2

include hW in
/-- Adding a kernel-of-reduction point does not change the reduction. -/
private lemma adicRed_add_of_mem_left {P : W.Point} (hP : P ∈ filtration hW 0) (Q : W.Point) :
    adicRed hW (P + Q) = adicRed hW Q := by
  by_cases hQ : Q ∈ filtration hW 0
  · rw [(adicRed_eq_zero_iff hW).mpr (add_mem hP hQ), (adicRed_eq_zero_iff hW).mpr hQ]
  · have hPQ : P + Q ∉ filtration hW 0 := fun h ↦ hQ (by simpa using AddSubgroup.sub_mem _ h hP)
    have hnQ : -Q ∉ filtration hW 0 := fun h ↦ hQ (by simpa using neg_mem h)
    have key := adicRed_add_of_not_mem hW hPQ hnQ
    rwa [show P + Q + -Q = P from by abel, adicRed_neg, (adicRed_eq_zero_iff hW).mpr hP, eq_comm,
      add_neg_eq_zero] at key

include hW in
/-- **`adicRed` is additive.** -/
lemma adicRed_add (P Q : W.Point) : adicRed hW (P + Q) = adicRed hW P + adicRed hW Q := by
  by_cases hP : P ∈ filtration hW 0
  · rw [adicRed_add_of_mem_left hW hP, (adicRed_eq_zero_iff hW).mpr hP, zero_add]
  · by_cases hQ : Q ∈ filtration hW 0
    · rw [add_comm P Q, adicRed_add_of_mem_left hW hQ, (adicRed_eq_zero_iff hW).mpr hQ, add_zero]
    · exact adicRed_add_of_not_mem hW hP hQ

include hW in
/-- The reduction homomorphism `E(K_v) →+ Ẽ(k_v)` over the completion.  For the reduction
homomorphism over the global field, see `redHom` in `EllipticCurves.ReductionAtPrime`. -/
noncomputable def adicRedHom : W.Point →+ (adicRedCurve W₀).Point :=
  AddMonoidHom.mk' (adicRed hW) (adicRed_add hW)

@[simp] lemma coe_adicRedHom : ⇑(adicRedHom hW) = adicRed hW := rfl

include hW in
/-- Reduction distinguishes points of `q`-power torsion when `q` differs
from the residue characteristic. -/
lemma eq_of_prime_power_of_adicRed_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hqp : q ≠ p) (n : ℕ) {P Q : W.Point}
    (hP : (q ^ n) • P = 0) (hQ : (q ^ n) • Q = 0)
    (hred : adicRed hW P = adicRed hW Q) : P = Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_prime_power_of_adicRed_eq_zero hW hp hq hpmem hqp n
  · rw [nsmul_sub, hP, hQ, sub_self]
  · rw [← coe_adicRedHom hW, map_sub, coe_adicRedHom hW, hred, sub_self]

end WeierstrassCurve.Affine

end

/- Source: .workspace/tmp/NT0413Port/EllipticCurves/ReductionAtPrime.lean -/
/- Adapted from EllipticCurves.ReductionAtPrime (upstream EllipticCurves project). -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-!
# Reduction of points modulo a prime of the base ring

Let `E` be an elliptic curve over the fraction field `K` of a Dedekind domain `R`, let `v` be a
maximal ideal (height-one prime) of `R`, and let `W₀` be an integral model of `E` over `R`
(`hE : W₀.map (algebraMap R K) = E`) whose reduction modulo `v` is again elliptic — *good
reduction* at `v`, the instance hypothesis `[(redCurve v W₀).IsElliptic]`.  This file defines the
reduced curve `redCurve v W₀` over the residue field `R ⧸ v.asIdeal` and the reduction
homomorphism `redHom v hE : E(K) →+ Ẽ(R ⧸ v.asIdeal)` — a point with `v`-integral coordinates
maps to their residues (via `residueHom v`), a point with a pole at `v` maps to `0` — with **no
completions in the definitions or statements**.

The completion `K_v` enters only through proofs: `adicRed_pointMap` identifies `red v hE` with
the reduction map `adicRed` of the base-changed curve over `K_v` (where the formal-group
machinery of `EllipticCurves.WeierstrassFormalGroup` lives), and additivity, injectivity on
torsion, and preservation of the order of torsion points are transported back along it.

## Main definitions and statements

* `WeierstrassCurve.Affine.redCurve`: the reduction `Ẽ` of `W₀` modulo `v`, a Weierstrass curve
  over `R ⧸ v.asIdeal`.
* `WeierstrassCurve.Affine.red`, `WeierstrassCurve.Affine.redHom`: the reduction map
  `E(K) →+ Ẽ(R ⧸ v.asIdeal)`.
* `WeierstrassCurve.Affine.nsmul_eq_zero_of_red_nsmul_eq_zero`: if the reduction of a torsion
  point is `m`-torsion, so is the point itself — under the standard ramification condition on
  the residue characteristic `p`, namely `(p : R) ∈ v.asIdeal` and `(p : R) ∉ v.asIdeal ^ (p - 1)`
  (that is, `e ≤ p - 2` for the ramification index `e`, e.g. `p` odd and `v` unramified).
* `WeierstrassCurve.Affine.addOrderOf_red`: under the same condition, reduction preserves the
  order of a torsion point.
* `WeierstrassCurve.Affine.addOrderOf_dvd_natCard_red`: consequently, the order of a torsion
  point divides the number of points of the reduction.
-/

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

namespace WeierstrassCurve.Affine

/- Point base-change helpers adapted from EllipticCurves.SelmerGroup. -/
section PointMapHelpers

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    (W : Affine K)

private lemma baseChange_self : (W.baseChange K).toAffine = W := by
  change W.map (algebraMap K K) = W
  rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
  exact W.map_id

private lemma nonsingular_baseChange {x y : K} :
    (W.baseChange L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) ↔
      W.Nonsingular x y :=
  W.map_nonsingular x y (algebraMap K L).injective

private def Point.congr {W₁ W₂ : Affine K} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h
  exact AddEquiv.refl _

private lemma Point.congr_some {W₁ W₂ : Affine K} (h : W₁ = W₂) {x y : K}
    (hp : W₁.Nonsingular x y) :
    Point.congr h (Point.some x y hp) = Point.some x y (h ▸ hp) := by
  subst h
  rfl

private noncomputable def pointMap : W.Point →+ (W.baseChange L).toAffine.Point :=
  (Point.map (W' := W) (Algebra.ofId K L)).comp
    (Point.congr (baseChange_self W).symm).toAddMonoidHom

private lemma pointMap_some {x y : K} (h : W.Nonsingular x y) :
    pointMap (L := L) W (Point.some x y h) =
      Point.some (W' := (W.baseChange L).toAffine) (algebraMap K L x) (algebraMap K L y)
        ((nonsingular_baseChange (L := L) W).mpr h) := by
  rw [pointMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.congr_some,
    Point.map_some]
  rfl

private lemma pointMap_injective : Function.Injective (pointMap (L := L) W) := by
  rw [pointMap]
  exact (Point.map_injective _).comp (Point.congr _).injective

end PointMapHelpers

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {E : Affine K} {W₀ : WeierstrassCurve R}
  (hE : W₀.map (algebraMap R K) = E)

/-- The reduction `Ẽ` of the integral model `W₀` modulo the prime `v`, a Weierstrass curve over
the residue field `R ⧸ v.asIdeal`: the base change of `W₀` along
`algebraMap R (R ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal`.  *Good reduction* of `W₀` at `v`
is the instance hypothesis `[(redCurve v W₀).IsElliptic]`. -/
noncomputable abbrev redCurve (W₀ : WeierstrassCurve R) : Affine (R ⧸ v.asIdeal) :=
  (W₀.toAffine.baseChange (R ⧸ v.asIdeal)).toAffine

/-! ### The reduction map, defined over `K`

The definition of `red` needs three facts about a point of `E(K)` with `v`-integral
`x`-coordinate: its `y`-coordinate is `v`-integral, the residues of its coordinates satisfy the
reduced Weierstrass equation, and (under good reduction) they are a nonsingular point of `Ẽ`.
The first is transported from the completion (`integral_of_not_mem`); the others are proved
directly from `residueHom`. -/

include hE in
/-- The base change to `𝒪_v` of an integral model of `E` over `R` is an integral model of the
base change of `E` to `K_v`. -/
lemma map_baseChange_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
      = (E.baseChange (v.adicCompletion K)).toAffine := by
  rw [← hE]
  change _ = (W₀.map (algebraMap R K)).map (algebraMap K (v.adicCompletion K))
  rw [map_map, map_map, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

/-- The valuation of the image in the completion is the `v`-adic valuation (an unprimed form of
`valuedAdicCompletion_eq_valuation'` with the coercion spelled as `algebraMap`). -/
private lemma valued_algebraMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

/-- A `v`-integral element of `K` has no pole of order `≥ 2` in the completion. -/
private lemma not_exp_two_le {x : K} (hx : v.valuation K x ≤ 1) :
    ¬ exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
  rw [valued_algebraMap v]
  intro hc
  exact absurd (hx.trans_lt (lt_of_lt_of_le (by rw [← exp_zero]; exact exp_lt_exp.mpr (by lia))
    hc)) (lt_irrefl _)

/-- The ramification hypotheses on the residue characteristic transfer to the completion. -/
private lemma natCast_mem_maximalIdeal_pow_iff {p k : ℕ} :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ k ↔
      (p : R) ∈ v.asIdeal ^ k := by
  rw [show ((p : ℕ) : v.adicCompletionIntegers K)
      = algebraMap R (v.adicCompletionIntegers K) (p : R) from (map_natCast _ p).symm,
    algebraMap_mem_maximalIdeal_pow_iff]

private lemma natCast_mem_maximalIdeal {p : ℕ} (hpmem : (p : R) ∈ v.asIdeal) :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) := by
  have h1 := (natCast_mem_maximalIdeal_pow_iff (K := K) v (p := p) (k := 1)).mpr
    (by rwa [pow_one])
  rwa [pow_one] at h1

include hE in
/-- The `y`-coordinate of a point of `E(K)` whose `x`-coordinate is `v`-integral is itself
`v`-integral. -/
lemma valuation_le_one_of_equation {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) : v.valuation K y ≤ 1 := by
  have hW := map_baseChange_adicCompletionIntegers v hE
  have hEq : (E.baseChange (v.adicCompletion K)).toAffine.Equation
      (algebraMap K (v.adicCompletion K) x) (algebraMap K (v.adicCompletion K) y) :=
    Equation.map (algebraMap K (v.adicCompletion K)) hxy
  have h := (integral_of_not_mem hW hEq (not_exp_two_le v hx)).2
  rwa [valued_algebraMap v] at h

include hE in
/-- The residues of the coordinates of a `v`-integral point of `E(K)` satisfy the reduced
Weierstrass equation. -/
lemma equation_residueHom {x y : K} (hxy : E.Equation x y) (hx : v.valuation K x ≤ 1)
    (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Equation (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) := by
  -- the equation over the subring of `v`-integral elements of `K`
  have hinj : Function.Injective (algebraMap ((v.valuation K).integer) K) :=
    Subtype.val_injective
  have hcurveK : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (algebraMap ((v.valuation K).integer) K) = E := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map
      (algebraMap ((v.valuation K).integer) K) = E
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq R ((v.valuation K).integer) K]
    exact hE
  have hOeq : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).Equation
      (⟨x, hx⟩ : (v.valuation K).integer) ⟨y, hy⟩ := by
    refine ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine.map_equation
      _ _ hinj).mp ?_
    rw [hcurveK]
    exact hxy
  -- push the equation through the residue map
  have hcurveRes : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (residueHom v) = redCurve v W₀ := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map (residueHom v)
      = W₀.map (algebraMap R (R ⧸ v.asIdeal))
    rw [WeierstrassCurve.map_map]
    exact congrArg W₀.map (RingHom.ext fun r ↦ v.residueHom_algebraMap r)
  have h := Equation.map (residueHom v) hOeq
  rwa [hcurveRes] at h

include hE in
/-- Under good reduction, the residues of the coordinates of a `v`-integral point of `E(K)` are
a nonsingular point of the reduced curve. -/
lemma nonsingular_residueHom [(redCurve v W₀).IsElliptic] {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Nonsingular (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) :=
  (redCurve v W₀).equation_iff_nonsingular.mp (equation_residueHom v hE hxy hx hy)

section

variable [(redCurve v W₀).IsElliptic]

include hE in
/-- The reduction map `E(K) → Ẽ(R ⧸ v.asIdeal)` at the prime `v`, for an integral model `W₀`
of `E` over `R` with good reduction at `v`: a point with `v`-integral coordinates reduces
coordinatewise (via `residueHom v`), and a point with a pole at `v` (the kernel of reduction)
maps to the point at infinity. -/
noncomputable def red : E.Point → (redCurve v W₀).Point
  | .zero => 0
  | .some x y h =>
      if hx : v.valuation K x ≤ 1 then
        .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx))
      else 0

@[simp] lemma red_zero : red v hE (0 : E.Point) = 0 := rfl

include hE in
/-- Unfolding lemma for `red` at a `v`-integral point. -/
lemma red_some_of_le {x y : K} {h : E.Nonsingular x y} (hx : v.valuation K x ≤ 1) :
    red v hE (.some x y h)
      = .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx)) :=
  dif_pos hx

include hE in
/-- Unfolding lemma for `red` at a point with a pole at `v`. -/
lemma red_some_of_not_le {x y : K} {h : E.Nonsingular x y} (hx : ¬ v.valuation K x ≤ 1) :
    red v hE (.some x y h) = 0 :=
  dif_neg hx

end

/-! ### Transport from the completion

The following identifies `red v hE` with the reduction map `adicRed` of the base-changed curve
over the completion `K_v`, along the base change of points `E(K) → E(K_v)` and the residue field
isomorphism `R ⧸ v.asIdeal ≃+* 𝒪_v ⧸ 𝔪_v`.  All group-theoretic properties of `red` follow.
The group structures on the point sets require decidable equality of the base fields
(`[DecidableEq K]`, `[DecidableEq (R ⧸ v.asIdeal)]` in the public statements); the corresponding
instances on the completion and its residue field appear only in private lemmas and are
discharged with `classical` in the proofs of the public ones. -/

section Transport

/- `𝒪_v ⧸ 𝔪_v` as an algebra over `R` (via `𝒪_v`) and over `R ⧸ v.asIdeal` (via the residue
field isomorphism), used only in this section. -/
noncomputable local instance : Algebra R (ResidueField (v.adicCompletionIntegers K)) :=
  ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
    (algebraMap R (v.adicCompletionIntegers K))).toAlgebra

noncomputable local instance :
    Algebra (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom.toAlgebra

local instance : IsScalarTower R (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (v.residueFieldEquivAdicCompletionIntegers_mk r).symm

local instance : IsScalarTower R R (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The residue field isomorphism as an `R`-algebra homomorphism. -/
private noncomputable def residueFieldAlgHom :
    (R ⧸ v.asIdeal) →ₐ[R] ResidueField (v.adicCompletionIntegers K) :=
  { (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom with
    commutes' := fun r ↦ v.residueFieldEquivAdicCompletionIntegers_mk r }

/-- The reduced curve over `R ⧸ v.asIdeal`, base changed to `𝒪_v ⧸ 𝔪_v`, is the reduction of the
base-changed integral model. -/
private lemma baseChange_redCurve :
    (W₀.toAffine.baseChange (ResidueField (v.adicCompletionIntegers K))).toAffine
      = adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K))) := by
  change W₀.map (algebraMap R (ResidueField (v.adicCompletionIntegers K)))
    = (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (IsLocalRing.residue (v.adicCompletionIntegers K))
  rw [map_map]
  rfl

/-- The residue field isomorphism intertwines the two residue maps: `residueHom v` over `K` and
the residue map of `𝒪_v` on the image of a `v`-integral element in the completion. -/
private lemma residueFieldAlgHom_residueHom {x : K} (hx : v.valuation K x ≤ 1)
    (hx' : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1) :
    residueFieldAlgHom v (residueHom v ⟨x, hx⟩)
      = IsLocalRing.residue (v.adicCompletionIntegers K)
          ⟨algebraMap K (v.adicCompletion K) x, hx'⟩ := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer x hx
  have ha1 : v.valuation K (algebraMap R K a - x) < 1 := lt_of_lt_of_eq ha Units.val_one
  rw [residueHom_eq v ha1,
    show residueFieldAlgHom v (Ideal.Quotient.mk v.asIdeal a)
      = IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) a) from
      v.residueFieldEquivAdicCompletionIntegers_mk a]
  refine Ideal.Quotient.eq.mpr ?_
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).mpr ?_
  refine lt_of_eq_of_lt ?_ ha1
  calc Valued.v ((algebraMap R (v.adicCompletionIntegers K) a
        - (⟨algebraMap K (v.adicCompletion K) x, hx'⟩ : v.adicCompletionIntegers K) :
        v.adicCompletionIntegers K) : v.adicCompletion K)
      = Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - x)) := by
        congr 1
        change algebraMap K (v.adicCompletion K) (algebraMap R K a)
          - algebraMap K (v.adicCompletion K) x = _
        rw [map_sub]
    _ = v.valuation K (algebraMap R K a - x) := v.valuedAdicCompletion_eq_valuation' _

section

variable [DecidableEq (R ⧸ v.asIdeal)]

/-- The transport of points of the reduced curve along the residue field isomorphism. -/
private noncomputable def resPointHom
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    (redCurve v W₀).Point →+
      (adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K)))).Point :=
  (Point.congr (baseChange_redCurve v)).toAddMonoidHom.comp
    (Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v))

private lemma resPointHom_injective
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    Function.Injective (resPointHom (K := K) v (W₀ := W₀)) := fun a b h ↦ by
  have h' : (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) a)
      = (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) b) := h
  exact Point.map_injective (residueFieldAlgHom (K := K) v)
    ((Point.congr (baseChange_redCurve v)).injective h')

end

variable [(redCurve v W₀).IsElliptic]

/-- Good reduction transfers to the base-changed integral model over `𝒪_v`. -/
private local instance isElliptic_map_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).IsElliptic := by
  have hΔ : Ideal.Quotient.mk v.asIdeal W₀.Δ ≠ 0 := by
    have h1 : IsUnit ((W₀.map (algebraMap R (R ⧸ v.asIdeal))).Δ) := (redCurve v W₀).isUnit_Δ
    rw [map_Δ] at h1
    exact h1.ne_zero
  rw [isElliptic_iff, map_Δ]
  refine (residue_ne_zero_iff_isUnit _).mp fun h0 ↦ ?_
  exact hΔ ((v.residueFieldEquivAdicCompletionIntegers (K := K)).injective
    (by rw [v.residueFieldEquivAdicCompletionIntegers_mk, h0, map_zero]; rfl))

private lemma isElliptic_baseChange_adicCompletion [E.IsElliptic] :
    (E.baseChange (v.adicCompletion K)).toAffine.IsElliptic :=
  inferInstanceAs ((E.map (algebraMap K (v.adicCompletion K))).IsElliptic)

variable [DecidableEq (R ⧸ v.asIdeal)] [DecidableEq K]

include hE in
/-- **Compatibility of the two reduction maps**: reducing over `K` and transporting to the
residue field of `𝒪_v` is reduction over `K_v` after base change of the point. -/
private lemma adicRed_pointMap [DecidableEq (v.adicCompletion K)]
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] (P : E.Point) :
    adicRed (map_baseChange_adicCompletionIntegers v hE)
        (pointMap (L := v.adicCompletion K) E P)
      = resPointHom v (red v hE P) := by
  match P with
  | .zero =>
      change adicRed (map_baseChange_adicCompletionIntegers v hE)
        (pointMap (L := v.adicCompletion K) E 0) = resPointHom v (red v hE 0)
      rw [red_zero, map_zero, map_zero, adicRed_zero]
  | .some x y h =>
      rw [pointMap_some]
      by_cases hx : v.valuation K x ≤ 1
      · -- integral point: both maps reduce coordinatewise
        rw [red_some_of_le v hE hx, adicRed_some_of_not_mem _ (not_exp_two_le v hx)]
        rw [resPointHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.map_some,
          Point.congr_some, Point.some.injEq]
        exact ⟨(residueFieldAlgHom_residueHom v hx _).symm,
          (residueFieldAlgHom_residueHom v _ _).symm⟩
      · -- pole: both maps give the point at infinity
        have hx' : exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
          by_contra h2
          refine hx ?_
          have h1 := (integral_of_not_mem (map_baseChange_adicCompletionIntegers v hE)
            (Equation.map (algebraMap K (v.adicCompletion K)) h.left) h2).1
          rwa [valued_algebraMap v] at h1
        rw [red_some_of_not_le v hE hx, map_zero, adicRed_some_of_mem _ hx']

/-! ### The reduction homomorphism and its behaviour on torsion -/

variable [E.IsElliptic] [CharZero K]

include hE in
/-- **The reduction map is additive.** -/
lemma red_add (P Q : E.Point) : red v hE (P + Q) = red v hE P + red v hE Q := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  apply resPointHom_injective (K := K) v
  rw [map_add, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE,
    map_add, adicRed_add]

include hE in
/-- **The reduction homomorphism** `E(K) →+ Ẽ(R ⧸ v.asIdeal)` at a prime `v` of good
reduction. -/
noncomputable def redHom : E.Point →+ (redCurve v W₀).Point :=
  AddMonoidHom.mk' (red v hE) (red_add v hE)

@[simp] lemma coe_redHom : ⇑(redHom v hE) = red v hE := rfl

include hE in
lemma redHom_some_eq_zero_iff {x y : K} {h : E.Nonsingular x y} :
    redHom v hE (.some x y h) = 0 ↔ ¬ v.valuation K x ≤ 1 := by
  rw [coe_redHom]
  constructor
  · intro hz hx
    rw [red_some_of_le v hE hx] at hz
    exact Point.some_ne_zero _ hz
  · exact red_some_of_not_le v hE

include hE in
/-- Prime-power torsion away from the residue characteristic has trivial
kernel under global reduction. -/
lemma eq_zero_of_prime_power_of_redHom_eq_zero {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpmem : (p : R) ∈ v.asIdeal) (hqp : q ≠ p) (n : ℕ)
    {P : E.Point} (hP : (q ^ n) • P = 0) (h0 : redHom v hE P = 0) : P = 0 := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  apply pointMap_injective (L := v.adicCompletion K) E
  rw [map_zero]
  apply eq_zero_of_prime_power_of_adicRed_eq_zero
    (map_baseChange_adicCompletionIntegers v hE) hp hq
    (natCast_mem_maximalIdeal (K := K) v hpmem) hqp n
  · rw [← map_nsmul, hP, map_zero]
  · rw [adicRed_pointMap v hE]
    rw [show red v hE P = 0 by
      simpa only [← coe_redHom v hE] using h0, map_zero]

end Transport
end WeierstrassCurve.Affine

/- Source: .workspace/tmp/NT0394FiniteCount.lean -/

namespace NT0394FiniteCount

def W {F : Type*} [Field F] (D : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, D, 0⟩

private theorem char_sum_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hcard : Fintype.card F % 4 = 3) (D : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + D * x) = 0 := by
  classical
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (FiniteField.isSquare_neg_one_iff.not.mpr (by simp [hcard]))
  have hpair : ∀ x : F, quadraticChar F ((-x) ^ 3 + D * (-x)) =
      -quadraticChar F (x ^ 3 + D * x) := by
    intro x
    have he : (-x) ^ 3 + D * (-x) = (-1) * (x ^ 3 + D * x) := by ring
    rw [he, map_mul, hneg, neg_one_mul]
  have hequiv : (∑ x : F, quadraticChar F ((-x) ^ 3 + D * (-x))) =
      ∑ x : F, quadraticChar F (x ^ 3 + D * x) :=
    Fintype.sum_equiv (Equiv.neg F)
      (fun x : F => quadraticChar F ((-x) ^ 3 + D * (-x)))
      (fun x : F => quadraticChar F (x ^ 3 + D * x)) (fun _ => rfl)
  simp_rw [hpair] at hequiv
  rw [Finset.sum_neg_distrib] at hequiv
  omega

#print axioms char_sum_zero

private theorem equation_iff {F : Type*} [Field F] (D x y : F) :
    (W D).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + D * x := by
  simp [W, WeierstrassCurve.Affine.equation_iff]

private theorem affine_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hcard : Fintype.card F % 4 = 3) (D : F) :
    Fintype.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + D * xy.1} =
      Fintype.card F := by
  let e : {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + D * xy.1} ≃
      (Σ x : F, {y : F // y ^ 2 = x ^ 3 + D * x}) := {
    toFun := fun xy => ⟨xy.val.1, ⟨xy.val.2, xy.property⟩⟩
    invFun := fun xy => ⟨(xy.1, xy.2.val), xy.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_sigma] at he
  have hcardInt : (Fintype.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + D * xy.1} : ℤ) =
      Fintype.card F := by
    rw [he, Nat.cast_sum]
    have hf (x : F) : (Fintype.card {y : F // y ^ 2 = x ^ 3 + D * x} : ℤ) =
        quadraticChar F (x ^ 3 + D * x) + 1 := by
      simpa only [Set.toFinset_card] using quadraticChar_card_sqrts hF (x ^ 3 + D * x)
    simp_rw [hf]
    rw [Finset.sum_add_distrib, char_sum_zero hF hcard D]
    simp
  exact_mod_cast hcardInt

theorem card_points {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hcard : Fintype.card F % 4 = 3) (D : F)
    [((W D).toAffine).IsElliptic] :
    Nat.card (W D).toAffine.Point = Fintype.card F + 1 := by
  have he : (W D).toAffine.Point ≃
      Option {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + D * xy.1} :=
    (W D).toAffine.pointEquiv |>.trans
      (Equiv.subtypeEquivProp (by ext xy; exact equation_iff D xy.1 xy.2)).optionCongr
  rw [Nat.card_congr he, Finite.card_option, Nat.card_eq_fintype_card,
    affine_card hF hcard D]

#print axioms card_points

private theorem elliptic_zmod (D : ℤ) (hD : D ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : max 64 D.natAbs < p) :
    ((W (D : ZMod p)).toAffine).IsElliptic := by
  have hDmod : (D : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have hdiv : p ∣ D.natAbs := Int.natCast_dvd.mp hd
    have hlt : D.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hdiv).not_gt hlt
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hlt : 2 < p := by omega
    exact (Nat.le_of_dvd (by decide) hd).not_gt hlt
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hz
    have hlt : 8 < p := by omega
    exact (Nat.le_of_dvd (by decide) hd).not_gt hlt
  constructor
  apply isUnit_iff_ne_zero.mpr
  simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    h2, h8, hDmod]

theorem card_points_zmod (D : ℤ) (hD : D ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp4 : p % 4 = 3) (hp : max 64 D.natAbs < p) :
    Nat.card (W (D : ZMod p)).toAffine.Point = p + 1 := by
  letI : ((W (D : ZMod p)).toAffine).IsElliptic := elliptic_zmod D hD p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  simpa only [ZMod.card] using card_points hF (by simpa only [ZMod.card] using hp4)
    (D : ZMod p)

#print axioms card_points_zmod

private theorem prime_in_residue_above (q a B : ℕ) [NeZero q]
    (ha : IsUnit (a : ZMod q)) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ B < p := by
  obtain ⟨p, ⟨hp, hres⟩, hbound⟩ :=
    (Nat.infinite_setOf_prime_and_eq_mod ha).exists_gt B
  exact ⟨p, hp, (ZMod.natCast_eq_natCast_iff' p a q).mp hres, hbound⟩

theorem prime_mod_four_and_ell (ell B : ℕ) (hell : ell.Prime) (hodd : ell ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p % ell = 1 ∧ B < p := by
  let q := 4 * ell
  let a := 2 * ell + 1
  letI : NeZero q := ⟨by dsimp [q]; exact mul_ne_zero (by decide) hell.ne_zero⟩
  have hellodd : ell % 2 = 1 := by
    have hh := hell.eq_two_or_odd
    rcases hh with hh | hh
    · exact (hodd hh).elim
    · simpa only [Nat.odd_iff] using hh
  have ha4 : a % 4 = 3 := by
    dsimp [a]
    omega
  have haell : a % ell = 1 := by
    dsimp [a]
    have h1 : 1 < ell := hell.one_lt
    simp [Nat.add_mod, Nat.mod_eq_of_lt h1]
  have hunit : IsUnit (a : ZMod q) := by
    apply (ZMod.isUnit_iff_coprime a q).mpr
    have hcop4 : a.Coprime 4 := by
      change a.Coprime (2 ^ 2)
      apply (Nat.coprime_pow_right_iff (by decide : 0 < 2) a 2).mpr
      apply Nat.coprime_comm.mp
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hcopell : a.Coprime ell := by
      apply Nat.coprime_comm.mp
      exact (hell.coprime_iff_not_dvd).mpr (by omega)
    exact hcop4.mul_right hcopell
  obtain ⟨p, hp, hres, hbound⟩ := prime_in_residue_above q a B hunit
  refine ⟨p, hp, ?_, ?_, hbound⟩
  · have hh := congrArg (fun n : ℕ => n % 4) hres
    have hd : 4 ∣ q := by dsimp [q]; exact dvd_mul_right 4 ell
    simpa only [Nat.mod_mod_of_dvd _ hd, ha4] using hh
  · have hh := congrArg (fun n : ℕ => n % ell) hres
    have hd : ell ∣ q := by dsimp [q]; exact dvd_mul_left ell 4
    simpa only [Nat.mod_mod_of_dvd _ hd, haell] using hh

#print axioms prime_mod_four_and_ell

theorem prime_excluding_odd_torsion (ell B : ℕ) (hell : ell.Prime) (hodd : ell ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ ell ∣ p + 1 ∧ B < p := by
  obtain ⟨p, hp, hp4, hpell, hbound⟩ := prime_mod_four_and_ell ell B hell hodd
  refine ⟨p, hp, hp4, ?_, hbound⟩
  intro hdvd
  have hz : (p + 1) % ell = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hell2 : 2 < ell := by
    have hh := hell.two_le
    omega
  have hmod : (p + 1) % ell = 2 := by
    rw [Nat.add_mod, hpell]
    simp [Nat.mod_eq_of_lt hell2]
  omega

#print axioms prime_excluding_odd_torsion

theorem prime_excluding_eight (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ 8 ∣ p + 1 ∧ B < p := by
  letI : NeZero 8 := ⟨by decide⟩
  obtain ⟨p, hp, hp8, hbound⟩ := prime_in_residue_above 8 3 B (by decide)
  refine ⟨p, hp, ?_, ?_, hbound⟩
  · omega
  · intro hd
    have hz : (p + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega

#print axioms prime_excluding_eight

end NT0394FiniteCount

/- Source: .workspace/tmp/nt0394-local.lean -/

set_option maxHeartbeats 100000

namespace NT0394Local

open WeierstrassCurve

def curve (D : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := D
  a₆ := 0

private theorem nonsingular_zero (D : ℤ) (hD : D ≠ 0) :
    (curve D).toAffine.Nonsingular 0 0 := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve]
  exact_mod_cast (Ne.symm hD)

noncomputable def twoPoint (D : ℤ) (hD : D ≠ 0) :
    (curve D).toAffine.Point := .some 0 0 (nonsingular_zero D hD)

theorem twoPoint_order (D : ℤ) (hD : D ≠ 0) :
    2 • twoPoint D hD = 0 := by
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, curve])

theorem twoPoint_torsion (D : ℤ) (hD : D ≠ 0) :
    twoPoint D hD ∈ AddCommGroup.torsion (curve D).toAffine.Point := by
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨2, by omega, twoPoint_order D hD⟩

private theorem nonsingular_neg_root (d : ℤ) (hd : d ≠ 0) :
    (curve (-d ^ 2)).toAffine.Nonsingular (d : ℚ) 0 := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve]
  constructor
  · ring
  · have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hs : (2 : ℚ) * (d : ℚ) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hdq)
    convert hs.symm using 1 <;> ring

noncomputable def negRootPoint (d : ℤ) (hd : d ≠ 0) :
    (curve (-d ^ 2)).toAffine.Point :=
  .some d 0 (nonsingular_neg_root d hd)

theorem negRootPoint_order (d : ℤ) (hd : d ≠ 0) :
    2 • negRootPoint d hd = 0 := by
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, curve])

theorem negRootPoint_torsion (d : ℤ) (hd : d ≠ 0) :
    negRootPoint d hd ∈ AddCommGroup.torsion (curve (-d ^ 2)).toAffine.Point := by
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨2, by omega, negRootPoint_order d hd⟩

private theorem nonsingular_four_root (d : ℤ) (hd : d ≠ 0) :
    (curve (4 * d ^ 4)).toAffine.Nonsingular
      ((2 : ℚ) * (d : ℚ) ^ 2) ((4 : ℚ) * (d : ℚ) ^ 3) := by
  rw [Affine.nonsingular_iff]
  constructor
  · rw [Affine.equation_iff]
    dsimp [curve]
    push_cast
    ring
  · right
    dsimp [curve]
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have h8 : (8 : ℚ) * (d : ℚ) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 hdq)
    intro heq
    simp only [zero_mul, sub_zero] at heq
    apply h8
    calc
      (8 : ℚ) * (d : ℚ) ^ 3 = 4 * d ^ 3 - -(4 * d ^ 3) := by ring
      _ = 0 := sub_eq_zero.mpr heq

noncomputable def fourPoint (d : ℤ) (hd : d ≠ 0) :
    (curve (4 * d ^ 4)).toAffine.Point :=
  .some (2 * d ^ 2) (4 * d ^ 3) (nonsingular_four_root d hd)

private theorem fourPoint_slope (d : ℤ) (hd : d ≠ 0) :
    (curve (4 * d ^ 4)).toAffine.slope
      (2 * d ^ 2) (2 * d ^ 2) (4 * d ^ 3) (4 * d ^ 3) =
      (2 : ℚ) * d := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hden : (8 : ℚ) * (d : ℚ) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hdq)
  have hy : (4 : ℚ) * (d : ℚ) ^ 3 ≠
      (curve (4 * d ^ 4)).toAffine.negY (2 * d ^ 2) (4 * d ^ 3) := by
    simp only [Affine.negY, curve, zero_mul, sub_zero]
    intro heq
    apply hden
    linear_combination heq
  rw [Affine.slope_of_Y_ne rfl hy]
  simp only [curve, Affine.negY, zero_mul, sub_zero]
  push_cast
  field_simp
  ring

private theorem fourPoint_addX (d : ℤ) :
    (curve (4 * d ^ 4)).toAffine.addX
      (2 * d ^ 2) (2 * d ^ 2) ((2 : ℚ) * d) = 0 := by
  simp only [Affine.addX, curve]
  ring

private theorem fourPoint_addY (d : ℤ) :
    (curve (4 * d ^ 4)).toAffine.addY
      (2 * d ^ 2) (2 * d ^ 2) (4 * d ^ 3) ((2 : ℚ) * d) = 0 := by
  simp only [Affine.addY, Affine.addX, Affine.negAddY, Affine.negY, curve]
  ring

/-- Sanity check that the constructed point remains cheap to elaborate. -/
example (d : ℤ) (hd : d ≠ 0) : fourPoint d hd = fourPoint d hd := rfl

example (d : ℤ) (hd : d ≠ 0) :
    fourPoint d hd + fourPoint d hd = fourPoint d hd + fourPoint d hd := rfl

example (d : ℤ) (hd : d ≠ 0) :
    twoPoint (4 * d ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)) =
      twoPoint (4 * d ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)) := rfl

theorem fourPoint_double (d : ℤ) (hd : d ≠ 0) :
    2 • fourPoint d hd =
      .some 0 0 (nonsingular_zero (4 * d ^ 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd))) := by
  rw [two_nsmul]
  unfold fourPoint
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hy : (4 : ℚ) * (d : ℚ) ^ 3 ≠
      (curve (4 * d ^ 4)).toAffine.negY (2 * d ^ 2) (4 * d ^ 3) := by
    simp only [Affine.negY, curve, zero_mul, sub_zero]
    intro heq
    have : (8 : ℚ) * (d : ℚ) ^ 3 = 0 := by linear_combination heq
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hdq)) this
  rw [Affine.Point.add_self_of_Y_ne hy]
  simp only [Affine.Point.some.injEq]
  rw [fourPoint_slope d hd]
  rw [fourPoint_addX d, fourPoint_addY d]
  exact ⟨rfl, rfl⟩

theorem fourPoint_addOrderOf (d : ℤ) (hd : d ≠ 0) :
    addOrderOf (fourPoint d hd) = 4 := by
  have hD : 4 * d ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)
  have h2 : 2 • fourPoint d hd = twoPoint (4 * d ^ 4) hD :=
    fourPoint_double d hd
  have h2ne : 2 • fourPoint d hd ≠ 0 := by
    rw [h2]
    exact Affine.Point.some_ne_zero (nonsingular_zero (4 * d ^ 4) hD)
  have h4 : 4 • fourPoint d hd = 0 := by
    change (2 * 2) • fourPoint d hd = 0
    rw [mul_nsmul, h2]
    exact twoPoint_order (4 * d ^ 4) hD
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by norm_num) h4
  intro p hp hpdvd
  have hp2 : p = 2 := by
    have hprime := hp.two_le
    have hp4 : p ≤ 4 := Nat.le_of_dvd (by norm_num) hpdvd
    interval_cases p
    · rfl
    · norm_num at hpdvd
    · norm_num at hp
  subst p
  simpa using h2ne

theorem two_torsion_coordinates (D : ℤ) (P : (curve D).toAffine.Point)
    (h2 : 2 • P = 0) :
    P = 0 ∨ ∃ x : ℚ, ∃ h : (curve D).toAffine.Nonsingular x 0,
      P = .some x 0 h ∧ (x = 0 ∨ x ^ 2 = -(D : ℚ)) := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
      right
      have hy : y = (curve D).toAffine.negY x y := by
        by_contra hne
        have hne0 := Affine.Point.add_self_of_Y_ne hne (h₁ := h)
        rw [two_nsmul, hne0] at h2
        exact (Affine.Point.some_ne_zero _) h2
      have hy0 : y = 0 := by
        simp only [Affine.negY, curve, zero_mul, sub_zero] at hy
        linarith
      subst y
      have heq := h.1
      rw [Affine.equation_iff] at heq
      simp only [curve, zero_mul, zero_add, zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0)] at heq
      refine ⟨x, h, rfl, ?_⟩
      have hmul : x * (x ^ 2 + (D : ℚ)) = 0 := by
        nlinarith [heq]
      rcases mul_eq_zero.mp hmul with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by linarith)

theorem half_zero_x_square (D : ℤ) (hD : D ≠ 0) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y)
    (hdouble : 2 • (Affine.Point.some x y h) = twoPoint D hD) :
    x ^ 2 = (D : ℚ) := by
  have hy : y ≠ (curve D).toAffine.negY x y := by
    intro heq
    have hz := Affine.Point.add_self_of_Y_eq heq (h₁ := h)
    rw [two_nsmul, hz] at hdouble
    exact (Affine.Point.some_ne_zero (nonsingular_zero D hD)) hdouble.symm
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [hy0, Affine.negY, curve]
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at hdouble
  have hx : (curve D).toAffine.addX x x
      ((curve D).toAffine.slope x x y y) = 0 :=
    (Affine.Point.some.inj hdouble).1
  have hcurve := (Affine.equation_iff x y).mp h.1
  simp only [curve, zero_mul, add_zero, zero_add] at hcurve
  have hslope : (curve D).toAffine.slope x x y y =
      (3 * x ^ 2 + (D : ℚ)) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.negY, curve, zero_mul, sub_zero]
    ring
  rw [hslope] at hx
  simp only [Affine.addX, curve, zero_mul, sub_zero] at hx
  have hy2 : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
  field_simp at hx
  have hcurvemul := congrArg (fun t : ℚ => 8 * x * t) hcurve
  have hsq : (x ^ 2 - (D : ℚ)) ^ 2 = 0 := by
    nlinarith [hx, hcurvemul]
  nlinarith [hsq]

theorem half_zero_x_integral (D : ℤ) (hD : D ≠ 0) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y)
    (hdouble : 2 • (Affine.Point.some x y h) = twoPoint D hD) :
    ∃ m : ℤ, (m : ℚ) = x ∧ m ^ 2 = D := by
  have hx := half_zero_x_square D hD h hdouble
  have hint : _root_.IsIntegral ℤ (x ^ 2) := hx.symm ▸ isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (A := ℚ) (n := 2) (by norm_num) hint
  change (m : ℚ) = x at hm
  refine ⟨m, hm, ?_⟩
  have hmx : (m : ℚ) ^ 2 = (D : ℚ) := hm ▸ hx
  exact_mod_cast hmx

theorem double_x_square (D : ℤ) {r s x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y)
    (hr : (curve D).toAffine.Nonsingular r s)
    (hdouble : 2 • (Affine.Point.some x y h) = .some r s hr) :
    ∃ s : ℚ, r = s ^ 2 := by
  have hy : y ≠ (curve D).toAffine.negY x y := by
    intro heq
    have hz := Affine.Point.add_self_of_Y_eq heq (h₁ := h)
    rw [two_nsmul, hz] at hdouble
    exact (Affine.Point.some_ne_zero hr) hdouble.symm
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [hy0, Affine.negY, curve]
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at hdouble
  have hx : (curve D).toAffine.addX x x
      ((curve D).toAffine.slope x x y y) = r :=
    (Affine.Point.some.inj hdouble).1
  have hcurve := (Affine.equation_iff x y).mp h.1
  simp only [curve, zero_mul, add_zero] at hcurve
  have hslope : (curve D).toAffine.slope x x y y =
      (3 * x ^ 2 + (D : ℚ)) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.negY, curve, zero_mul, sub_zero]
    ring
  rw [hslope] at hx
  simp only [Affine.addX, curve, zero_mul, sub_zero] at hx
  have hy2 : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
  have hratio : (x ^ 2 - (D : ℚ)) ^ 2 = 4 * r * y ^ 2 := by
    field_simp at hx
    have hcurvemul := congrArg (fun t : ℚ => 8 * x * t) hcurve
    nlinarith [hx, hcurvemul]
  refine ⟨(x ^ 2 - (D : ℚ)) / (2 * y), ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 hy2)).mpr
  nlinarith [hratio]

theorem half_any_root_square (D : ℤ) {r x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y)
    (hr : (curve D).toAffine.Nonsingular r 0)
    (hdouble : 2 • (Affine.Point.some x y h) = .some r 0 hr) :
    ∃ s : ℚ, r = s ^ 2 :=
  double_x_square D h hr hdouble

private theorem rational_square_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hsq : IsSquare (2 : ℚ) := ⟨q, by nlinarith [hq]⟩
  exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)

theorem no_half_neg_root (d : ℤ) (hd : d ≠ 0)
    (P : (curve (-d ^ 2)).toAffine.Point) :
    2 • P ≠ negRootPoint d hd := by
  intro hdouble
  cases P with
  | zero =>
      have hz : (0 : (curve (-d ^ 2)).toAffine.Point) = negRootPoint d hd := by
        simpa using hdouble
      exact (Affine.Point.some_ne_zero (nonsingular_neg_root d hd)) hz.symm
  | some x y h =>
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hy : y ≠ (curve (-d ^ 2)).toAffine.negY x y := by
        intro heq
        have hz := Affine.Point.add_self_of_Y_eq heq (h₁ := h)
        rw [two_nsmul, hz] at hdouble
        exact (Affine.Point.some_ne_zero (nonsingular_neg_root d hd)) hdouble.symm
      have hy0 : y ≠ 0 := by
        intro hy0
        apply hy
        simp [hy0, Affine.negY, curve]
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at hdouble
      have hxy := Affine.Point.some.inj hdouble
      let ell := (curve (-d ^ 2)).toAffine.slope x x y y
      have hx : ell ^ 2 = 2 * x + (d : ℚ) := by
        have hh := hxy.1
        change (curve (-d ^ 2)).toAffine.addX x x ell = (d : ℚ) at hh
        simp only [Affine.addX, curve, zero_mul, sub_zero] at hh
        linear_combination hh
      have hY : y = ell * (x - (d : ℚ)) := by
        have hh := hxy.2
        change (curve (-d ^ 2)).toAffine.addY x x y ell = 0 at hh
        rw [Affine.addY, Affine.negAddY, Affine.negY] at hh
        rw [hxy.1] at hh
        simp only [curve, zero_mul, sub_zero] at hh
        linear_combination -hh
      have hcurve := (Affine.equation_iff x y).mp h.1
      simp only [curve, zero_mul, add_zero] at hcurve
      have hcur : y ^ 2 = x * (x - (d : ℚ)) * (x + (d : ℚ)) := by
        push_cast at hcurve
        nlinarith [hcurve]
      have hxne : x ≠ (d : ℚ) := by
        intro heq
        have hy2 : y ^ 2 = 0 := by rw [heq] at hcur; nlinarith [hcur]
        exact hy0 (sq_eq_zero_iff.mp hy2)
      have hysq : y ^ 2 = ell ^ 2 * (x - (d : ℚ)) ^ 2 := by
        rw [hY]
        ring
      have hxm := congrArg (fun t : ℚ => t * (x - (d : ℚ)) ^ 2) hx
      have hpoly : (x - (d : ℚ)) *
          (x ^ 2 - 2 * (d : ℚ) * x - (d : ℚ) ^ 2) = 0 := by
        nlinarith [hcur, hysq, hxm]
      have hinner : x ^ 2 - 2 * (d : ℚ) * x - (d : ℚ) ^ 2 = 0 :=
        (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hxne)
      have hratio : ((x - (d : ℚ)) / (d : ℚ)) ^ 2 = 2 := by
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero 2 hdq)).mpr
        nlinarith [hinner]
      exact rational_square_ne_two _ hratio

theorem no_half_nonzero_root (D r : ℤ) (hr : r ≠ 0)
    (hDr : D = -r ^ 2) (P : (curve D).toAffine.Point)
    (hroot : (curve D).toAffine.Nonsingular (r : ℚ) 0) :
    2 • P ≠ .some r 0 hroot := by
  subst D
  exact no_half_neg_root r hr P

theorem no_half_zero_neg (d : ℤ) (hd : d ≠ 0)
    (P : (curve (-d ^ 2)).toAffine.Point) :
    2 • P ≠ twoPoint (-d ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hd)) := by
  intro hdouble
  cases P with
  | zero =>
      have hz : (0 : (curve (-d ^ 2)).toAffine.Point) =
          twoPoint (-d ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hd)) := by
            simpa using hdouble
      exact (Affine.Point.some_ne_zero _) hz.symm
  | some x y h =>
      have hx := half_zero_x_square (-d ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 hd)) h hdouble
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      push_cast at hx
      nlinarith [sq_nonneg x, sq_pos_of_ne_zero hdq]

theorem four_smul_zero_imp_two_smul_zero_neg (d : ℤ) (hd : d ≠ 0)
    (P : (curve (-d ^ 2)).toAffine.Point) (h4 : 4 • P = 0) :
    2 • P = 0 := by
  have hD : -d ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hd)
  have h2P : 2 • (2 • P) = 0 := by
    simpa only [mul_nsmul] using h4
  rcases two_torsion_coordinates (-d ^ 2) (2 • P) h2P with hz | ⟨x, h, hP, hx⟩
  · exact hz
  rcases hx with hx | hx
  · subst x
    exact False.elim ((no_half_zero_neg d hd P) (by simpa only [twoPoint] using hP))
  · have hxsq : x ^ 2 = (d : ℚ) ^ 2 := by
      push_cast at hx
      nlinarith [hx]
    have hmul : (x - (d : ℚ)) * (x + (d : ℚ)) = 0 := by nlinarith [hxsq]
    rcases mul_eq_zero.mp hmul with heq | heq
    · have hxeq : x = (d : ℚ) := by linarith
      subst x
      exact False.elim ((no_half_nonzero_root (-d ^ 2) d hd rfl P h) hP)
    · have hxeq : x = (-d : ℚ) := by push_cast; linarith
      subst x
      exact False.elim ((no_half_nonzero_root (-d ^ 2) (-d)
        (neg_ne_zero.mpr hd) (by ring) P h) hP)

theorem pow_two_smul_zero_imp_two_smul_zero_neg (d : ℤ) (hd : d ≠ 0)
    (P : (curve (-d ^ 2)).toAffine.Point) (n : ℕ)
    (hn : (2 ^ n) • P = 0) : 2 • P = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
        have hP : P = 0 := by simpa using hn
        simp [hP]
    | 1 => simpa using hn
    | k + 2 =>
        have h4 : 4 • ((2 ^ k) • P) = 0 := by
          calc
            4 • ((2 ^ k) • P) = (4 * 2 ^ k) • P := by
              conv_rhs => rw [mul_nsmul]
              exact smul_comm 4 (2 ^ k) P
            _ = (2 ^ (k + 2)) • P := by congr 1; ring
            _ = 0 := hn
        have h2 := four_smul_zero_imp_two_smul_zero_neg d hd ((2 ^ k) • P) h4
        have hnext : (2 ^ (k + 1)) • P = 0 := by
          have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by
            rw [pow_succ]
            omega
          calc
            (2 ^ (k + 1)) • P = 2 • ((2 ^ k) • P) := by
              conv_lhs => rw [hp, mul_nsmul]
              exact smul_comm (2 ^ k) 2 P
            _ = 0 := h2
        exact ih (k + 1) (by omega) hnext

theorem two_torsion_positive_unique (D : ℤ) (hD : 0 < D)
    (P : (curve D).toAffine.Point) (h2 : 2 • P = 0) :
    P = 0 ∨ P = twoPoint D (ne_of_gt hD) := by
  rcases two_torsion_coordinates D P h2 with hz | ⟨x, h, hP, hx⟩
  · exact Or.inl hz
  right
  rcases hx with hx | hx
  · subst x
    simpa only [twoPoint] using hP
  · have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    nlinarith [sq_nonneg x]

theorem half_zero_four_coordinates (d : ℤ) (hd : d ≠ 0) {x y : ℚ}
    (h : (curve (4 * d ^ 4)).toAffine.Nonsingular x y)
    (hdouble : 2 • (.some x y h : (curve (4 * d ^ 4)).toAffine.Point) =
      twoPoint (4 * d ^ 4) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd))) :
    x = 2 * (d : ℚ) ^ 2 ∧
      (y = 4 * (d : ℚ) ^ 3 ∨ y = -(4 * (d : ℚ) ^ 3)) := by
  have hx := half_zero_x_square (4 * d ^ 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)) h hdouble
  push_cast at hx
  have hcurve := (Affine.equation_iff x y).mp h.1
  simp only [curve, zero_mul, add_zero] at hcurve
  push_cast at hcurve
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hd6 : 0 < ((d : ℚ) ^ 2) ^ 3 := pow_pos (sq_pos_of_ne_zero hdq) 3
  have hmul : (x - 2 * (d : ℚ) ^ 2) *
      (x + 2 * (d : ℚ) ^ 2) = 0 := by nlinarith [hx]
  have hxeq : x = 2 * (d : ℚ) ^ 2 := by
    rcases mul_eq_zero.mp hmul with heq | heq
    · linarith
    · have hneg : x = -(2 * (d : ℚ) ^ 2) := by linarith
      rw [hneg] at hcurve
      nlinarith [sq_nonneg y, hd6]
  constructor
  · exact hxeq
  · rw [hxeq] at hcurve
    have hymul : (y - 4 * (d : ℚ) ^ 3) *
        (y + 4 * (d : ℚ) ^ 3) = 0 := by nlinarith [hcurve]
    rcases mul_eq_zero.mp hymul with hy | hy
    · left; linarith
    · right; linarith

theorem no_half_fourPoint (d : ℤ) (hd : d ≠ 0)
    (P : (curve (4 * d ^ 4)).toAffine.Point) :
    2 • P ≠ fourPoint d hd := by
  intro hdouble
  cases P with
  | zero =>
      have hz : (0 : (curve (4 * d ^ 4)).toAffine.Point) = fourPoint d hd := by
        simpa using hdouble
      exact (Affine.Point.some_ne_zero (nonsingular_four_root d hd)) hz.symm
  | some x y h =>
      have hs := double_x_square (4 * d ^ 4) h
        (nonsingular_four_root d hd) hdouble
      obtain ⟨s, hs⟩ := hs
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hratio : (s / (d : ℚ)) ^ 2 = 2 := by
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero 2 hdq)).mpr
        nlinarith [hs]
      exact rational_square_ne_two _ hratio

theorem no_half_four_x (d : ℤ) (hd : d ≠ 0) (s : ℚ)
    (hr : (curve (4 * d ^ 4)).toAffine.Nonsingular (2 * (d : ℚ) ^ 2) s)
    (P : (curve (4 * d ^ 4)).toAffine.Point) :
    2 • P ≠ .some (2 * (d : ℚ) ^ 2) s hr := by
  intro hdouble
  cases P with
  | zero =>
      rw [two_nsmul] at hdouble
      change (0 : (curve (4 * d ^ 4)).toAffine.Point) + 0 =
        .some (2 * (d : ℚ) ^ 2) s hr at hdouble
      rw [zero_add] at hdouble
      exact (Affine.Point.some_ne_zero hr) hdouble.symm
  | some x y h =>
      obtain ⟨q, hq⟩ := double_x_square (4 * d ^ 4) h hr hdouble
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hratio : (q / (d : ℚ)) ^ 2 = 2 := by
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero 2 hdq)).mpr
        nlinarith [hq]
      exact rational_square_ne_two _ hratio

theorem eight_smul_zero_imp_four_smul_zero_four (d : ℤ) (hd : d ≠ 0)
    (P : (curve (4 * d ^ 4)).toAffine.Point) (h8 : 8 • P = 0) :
    4 • P = 0 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hd4 : 0 < (d ^ 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hd2)
  have hD : 0 < 4 * d ^ 4 := by nlinarith [hd4]
  have h2four : 2 • (4 • P) = 0 := by
    calc
      2 • (4 • P) = (2 * 4) • P := by
        conv_rhs => rw [mul_nsmul]
        exact smul_comm 2 4 P
      _ = 0 := by norm_num at h8 ⊢; exact h8
  rcases two_torsion_positive_unique (4 * d ^ 4) hD (4 • P) h2four with hz | ht
  · exact hz
  have h2double : 2 • (2 • P) =
      twoPoint (4 * d ^ 4) (ne_of_gt hD) := by
    calc
      2 • (2 • P) = 4 • P := by norm_num [← mul_nsmul]
      _ = twoPoint (4 * d ^ 4) (ne_of_gt hD) := ht
  cases h2P : 2 • P with
  | zero =>
      have hz : (0 : (curve (4 * d ^ 4)).toAffine.Point) =
          twoPoint (4 * d ^ 4) (ne_of_gt hD) := by
        simpa [h2P] using h2double
      exact False.elim ((Affine.Point.some_ne_zero _) hz.symm)
  | some x y h =>
      have hhalf : 2 • (.some x y h : (curve (4 * d ^ 4)).toAffine.Point) =
          twoPoint (4 * d ^ 4)
            (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)) := by
        simpa [h2P] using h2double
      obtain ⟨hx, _⟩ := half_zero_four_coordinates d hd h hhalf
      subst x
      exact False.elim ((no_half_four_x d hd y h P) h2P)

theorem pow_two_smul_zero_imp_four_smul_zero_four (d : ℤ) (hd : d ≠ 0)
    (P : (curve (4 * d ^ 4)).toAffine.Point) (n : ℕ)
    (hn : (2 ^ n) • P = 0) : 4 • P = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
        have hP : P = 0 := by simpa using hn
        simp [hP]
    | 1 =>
        have h2 : 2 • P = 0 := by simpa using hn
        calc
          4 • P = 2 • (2 • P) := by norm_num [← mul_nsmul]
          _ = 0 := by rw [h2, nsmul_zero]
    | 2 => simpa using hn
    | k + 3 =>
        have h8 : 8 • ((2 ^ k) • P) = 0 := by
          calc
            8 • ((2 ^ k) • P) = (8 * 2 ^ k) • P := by
              conv_rhs => rw [mul_nsmul]
              exact smul_comm 8 (2 ^ k) P
            _ = (2 ^ (k + 3)) • P := by congr 1; ring
            _ = 0 := hn
        have h4 := eight_smul_zero_imp_four_smul_zero_four d hd ((2 ^ k) • P) h8
        have hnext : (2 ^ (k + 2)) • P = 0 := by
          have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
          calc
            (2 ^ (k + 2)) • P = 4 • ((2 ^ k) • P) := by
              conv_lhs => rw [hp, mul_nsmul]
              exact smul_comm (2 ^ k) 4 P
            _ = 0 := h4
        exact ih (k + 2) (by omega) hnext

private theorem int_sq_eq_two_cube (m n : ℤ) (hm : m ≠ 0)
    (h : n ^ 2 = 2 * m ^ 3) :
    ∃ d : ℤ, m = 2 * d ^ 2 := by
  have hn2 : (2 : ℤ) ∣ n ^ 2 := ⟨m ^ 3, h⟩
  have hn : (2 : ℤ) ∣ n := Int.prime_two.dvd_of_dvd_pow hn2
  obtain ⟨t, ht⟩ := hn
  have hm3 : (2 : ℤ) ∣ m ^ 3 := by
    refine ⟨t ^ 2, ?_⟩
    rw [ht] at h
    nlinarith [h]
  have hm2 : (2 : ℤ) ∣ m := Int.prime_two.dvd_of_dvd_pow hm3
  obtain ⟨k, hk⟩ := hm2
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : ((n : ℚ) / (2 * (m : ℚ))) ^ 2 = (k : ℚ) := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hmq))).mpr
    have hcast : (n : ℚ) ^ 2 = 2 * (m : ℚ) ^ 3 := by exact_mod_cast h
    have hkq : (m : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
    rw [hkq] at hcast ⊢
    nlinarith [hcast]
  have hs : IsSquare (k : ℚ) := ⟨_, by simpa [pow_two] using hq.symm⟩
  obtain ⟨d, hd⟩ := Rat.isSquare_intCast_iff.mp hs
  refine ⟨d, ?_⟩
  nlinarith [hk, hd]

theorem half_zero_implies_four_fourth (D : ℤ) (hD : D ≠ 0) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y)
    (hdouble : 2 • (Affine.Point.some x y h) = twoPoint D hD) :
    ∃ d : ℤ, d ≠ 0 ∧ D = 4 * d ^ 4 := by
  obtain ⟨m, hm, hm2⟩ := half_zero_x_integral D hD h hdouble
  have hcurve := (Affine.equation_iff x y).mp h.1
  simp only [curve, zero_mul, add_zero] at hcurve
  have hy2 : y ^ 2 = ((2 * m ^ 3 : ℤ) : ℚ) := by
    have hDq : (D : ℚ) = (m : ℚ) ^ 2 := by exact_mod_cast hm2.symm
    rw [← hm, hDq] at hcurve
    push_cast
    nlinarith [hcurve]
  have hyint : _root_.IsIntegral ℤ (y ^ 2) := hy2.symm ▸ isIntegral_algebraMap
  obtain ⟨n, hn⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (A := ℚ) (n := 2) (by norm_num) hyint
  change (n : ℚ) = y at hn
  have hnm : n ^ 2 = 2 * m ^ 3 := by
    have hcast : ((n ^ 2 : ℤ) : ℚ) = ((2 * m ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [hn]
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hy2
    exact_mod_cast hcast
  have hmne : m ≠ 0 := by
    intro heq
    rw [heq] at hm2
    simp at hm2
    exact hD hm2.symm
  obtain ⟨d, hmd⟩ := int_sq_eq_two_cube m n hmne hnm
  have hd : d ≠ 0 := by
    intro heq
    rw [heq] at hmd
    simp at hmd
    exact hmne hmd
  refine ⟨d, hd, ?_⟩
  rw [← hm2, hmd]
  ring

theorem nonzero_root_integral (D : ℤ) {r : ℚ}
    (hr : r ^ 2 = -(D : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = r ∧ D = -m ^ 2 := by
  have hint : _root_.IsIntegral ℤ (r ^ 2) := hr.symm ▸ isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (A := ℚ) (n := 2) (by norm_num) hint
  change (m : ℚ) = r at hm
  refine ⟨m, hm, ?_⟩
  have hcast : (m : ℚ) ^ 2 = -(D : ℚ) := hm ▸ hr
  exact_mod_cast (show (D : ℚ) = -((m : ℚ) ^ 2) by linarith)

theorem no_half_nonzero_two_root (D : ℤ) (hD : D ≠ 0) {r : ℚ}
    (hr : (curve D).toAffine.Nonsingular r 0)
    (hrsq : r ^ 2 = -(D : ℚ))
    (P : (curve D).toAffine.Point) :
    2 • P ≠ .some r 0 hr := by
  obtain ⟨m, hm, hDm⟩ := nonzero_root_integral D hrsq
  have hmne : m ≠ 0 := by
    intro heq
    rw [heq] at hDm
    simpa using hD hDm
  subst D
  subst r
  exact no_half_nonzero_root (-m ^ 2) m hmne rfl P hr

theorem four_smul_zero_imp_two_smul_zero_unless_fourth (D : ℤ) (hD : D ≠ 0)
    (hnot : ¬ ∃ d : ℤ, d ≠ 0 ∧ D = 4 * d ^ 4)
    (P : (curve D).toAffine.Point) (h4 : 4 • P = 0) :
    2 • P = 0 := by
  have h2P : 2 • (2 • P) = 0 := by
    simpa only [mul_nsmul] using h4
  rcases two_torsion_coordinates D (2 • P) h2P with hz | ⟨x, h, hP, hx⟩
  · exact hz
  rcases hx with hx | hx
  · subst x
    have hdouble : 2 • P = twoPoint D hD := by simpa only [twoPoint] using hP
    cases P with
    | zero =>
        have hz : (0 : (curve D).toAffine.Point) = twoPoint D hD := by
          simpa using hdouble
        exact False.elim ((Affine.Point.some_ne_zero _) hz.symm)
    | some x y h =>
        exact False.elim (hnot (half_zero_implies_four_fourth D hD h hdouble))
  · exact False.elim ((no_half_nonzero_two_root D hD h hx P) hP)

theorem pow_two_smul_zero_imp_two_smul_zero_unless_fourth
    (D : ℤ) (hD : D ≠ 0)
    (hnot : ¬ ∃ d : ℤ, d ≠ 0 ∧ D = 4 * d ^ 4)
    (P : (curve D).toAffine.Point) (n : ℕ)
    (hn : (2 ^ n) • P = 0) : 2 • P = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
        have hP : P = 0 := by simpa using hn
        simp [hP]
    | 1 => simpa using hn
    | k + 2 =>
        have h4 : 4 • ((2 ^ k) • P) = 0 := by
          calc
            4 • ((2 ^ k) • P) = (4 * 2 ^ k) • P := by
              conv_rhs => rw [mul_nsmul]
              exact smul_comm 4 (2 ^ k) P
            _ = (2 ^ (k + 2)) • P := by congr 1; ring
            _ = 0 := hn
        have h2 := four_smul_zero_imp_two_smul_zero_unless_fourth D hD hnot
          ((2 ^ k) • P) h4
        have hnext : (2 ^ (k + 1)) • P = 0 := by
          have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by
            rw [pow_succ]
            omega
          calc
            (2 ^ (k + 1)) • P = 2 • ((2 ^ k) • P) := by
              conv_lhs => rw [hp, mul_nsmul]
              exact smul_comm (2 ^ k) 2 P
            _ = 0 := h2
        exact ih (k + 1) (by omega) hnext

private theorem nonsingular_neg_root_minus (d : ℤ) (hd : d ≠ 0) :
    (curve (-d ^ 2)).toAffine.Nonsingular (-(d : ℚ)) 0 := by
  convert nonsingular_neg_root (-d) (neg_ne_zero.mpr hd) using 1 <;> ring

noncomputable def negRootPointMinus (d : ℤ) (hd : d ≠ 0) :
    (curve (-d ^ 2)).toAffine.Point :=
  .some (-(d : ℚ)) 0 (nonsingular_neg_root_minus d hd)

theorem two_torsion_neg_enumeration (d : ℤ) (hd : d ≠ 0)
    (P : (curve (-d ^ 2)).toAffine.Point) (h2 : 2 • P = 0) :
    P = 0 ∨ P = twoPoint (-d ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hd)) ∨
      P = negRootPoint d hd ∨ P = negRootPointMinus d hd := by
  rcases two_torsion_coordinates (-d ^ 2) P h2 with hz | ⟨x, h, hP, hx⟩
  · exact Or.inl hz
  right
  rcases hx with hx | hx
  · left
    subst x
    simpa only [twoPoint] using hP
  · have hxsq : x ^ 2 = (d : ℚ) ^ 2 := by
      push_cast at hx
      nlinarith [hx]
    have hmul : (x - (d : ℚ)) * (x + (d : ℚ)) = 0 := by nlinarith [hxsq]
    rcases mul_eq_zero.mp hmul with heq | heq
    · have hxeq : x = (d : ℚ) := by linarith
      subst x
      exact Or.inr (Or.inl (by simpa only [negRootPoint] using hP))
    · have hxeq : x = -(d : ℚ) := by linarith
      subst x
      exact Or.inr (Or.inr (by simpa only [negRootPointMinus] using hP))

theorem two_torsion_no_negative_square (D : ℤ) (hD : D ≠ 0)
    (hnot : ¬ ∃ d : ℤ, D = -d ^ 2)
    (P : (curve D).toAffine.Point) (h2 : 2 • P = 0) :
    P = 0 ∨ P = twoPoint D hD := by
  rcases two_torsion_coordinates D P h2 with hz | ⟨x, h, hP, hx⟩
  · exact Or.inl hz
  rcases hx with hx | hx
  · right
    subst x
    simpa only [twoPoint] using hP
  · obtain ⟨m, _, hm⟩ := nonzero_root_integral D hx
    exact False.elim (hnot ⟨m, hm⟩)

end NT0394Local

#print axioms NT0394Local.twoPoint_torsion
#print axioms NT0394Local.negRootPoint_torsion
#print axioms NT0394Local.fourPoint
#print axioms NT0394Local.fourPoint_double
#print axioms NT0394Local.fourPoint_addOrderOf
#print axioms NT0394Local.two_torsion_coordinates
#print axioms NT0394Local.half_zero_x_square
#print axioms NT0394Local.half_zero_x_integral
#print axioms NT0394Local.no_half_neg_root
#print axioms NT0394Local.no_half_nonzero_root
#print axioms NT0394Local.no_half_zero_neg
#print axioms NT0394Local.four_smul_zero_imp_two_smul_zero_neg
#print axioms NT0394Local.pow_two_smul_zero_imp_two_smul_zero_neg
#print axioms NT0394Local.two_torsion_positive_unique
#print axioms NT0394Local.half_zero_four_coordinates
#print axioms NT0394Local.double_x_square
#print axioms NT0394Local.no_half_fourPoint
#print axioms NT0394Local.no_half_four_x
#print axioms NT0394Local.eight_smul_zero_imp_four_smul_zero_four
#print axioms NT0394Local.pow_two_smul_zero_imp_four_smul_zero_four
#print axioms NT0394Local.int_sq_eq_two_cube
#print axioms NT0394Local.half_zero_implies_four_fourth
#print axioms NT0394Local.nonzero_root_integral
#print axioms NT0394Local.no_half_nonzero_two_root
#print axioms NT0394Local.four_smul_zero_imp_two_smul_zero_unless_fourth
#print axioms NT0394Local.pow_two_smul_zero_imp_two_smul_zero_unless_fourth
#print axioms NT0394Local.two_torsion_neg_enumeration
#print axioms NT0394Local.two_torsion_no_negative_square

/- Source: .workspace/tmp/NT0394QuotientBridge.lean -/

namespace NT0394QuotientBridge

open IsDedekindDomain

noncomputable def v (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp⟩

lemma asIdeal_eq_span (p : ℕ) (hp : p.Prime) :
    (v p hp).asIdeal = Ideal.span {(p : ℤ)} := by
  have he : Rat.IsIntegralClosure.intEquiv ℤ = RingEquiv.refl ℤ := by
    ext n
    simp
  simp [v, Rat.HeightOneSpectrum.primesEquiv, he, Ideal.map_span]

noncomputable def quotientEquivZMod (p : ℕ) (hp : p.Prime) :
    (ℤ ⧸ (v p hp).asIdeal) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (asIdeal_eq_span p hp)).trans
    (Int.quotientSpanNatEquivZMod p)

def W₀ (D : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, D, 0⟩

lemma model_over_rat (D : ℤ) :
    (W₀ D).map (algebraMap ℤ ℚ) =
      (⟨0, 0, 0, (D : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  ext <;> simp [W₀]

lemma quotient_card (p : ℕ) (hp : p.Prime) :
    Nat.card (ℤ ⧸ (v p hp).asIdeal) = p := by
  rw [Nat.card_congr (quotientEquivZMod p hp).toEquiv]
  exact Nat.card_zmod p

lemma elliptic_mod_quotient (D : ℤ) (hD : D ≠ 0) (p : ℕ) (hp : p.Prime)
    (hlarge : max 64 D.natAbs < p) :
    letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
    ((NT0394FiniteCount.W (D : ℤ ⧸ (v p hp).asIdeal)).toAffine).IsElliptic := by
  letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
  let e := quotientEquivZMod p hp
  have hDq : (D : ℤ ⧸ (v p hp).asIdeal) ≠ 0 := by
    intro hz
    have hh : (D : ZMod p) = 0 := by
      have he := congrArg e hz
      simpa [e, quotientEquivZMod, asIdeal_eq_span,
        Int.quotientSpanNatEquivZMod_comp_Quotient_mk] using he
    have hdiv : p ∣ D.natAbs := Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hh)
    have hlt : D.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hlarge
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hdiv).not_gt hlt
  have h2 : (2 : ℤ ⧸ (v p hp).asIdeal) ≠ 0 := by
    intro hz
    have hh : (2 : ZMod p) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg e hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    exact (Nat.le_of_dvd (by decide : 0 < 2) hd).not_gt (by omega : 2 < p)
  have h8 : (8 : ℤ ⧸ (v p hp).asIdeal) ≠ 0 := by
    intro hz
    have hh : (8 : ZMod p) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg e hz
    have hd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hh
    exact (Nat.le_of_dvd (by decide : 0 < 8) hd).not_gt (by omega : 8 < p)
  constructor
  apply isUnit_iff_ne_zero.mpr
  simp [NT0394FiniteCount.W, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    h2, h8, hDq]

theorem quotient_curve_card (D : ℤ) (hD : D ≠ 0) (p : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 3) (hlarge : max 64 D.natAbs < p) :
    letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
    Nat.card (NT0394FiniteCount.W (D : ℤ ⧸ (v p hp).asIdeal)).toAffine.Point =
      p + 1 := by
  letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let e := quotientEquivZMod p hp
  letI : Fintype (ℤ ⧸ (v p hp).asIdeal) :=
    Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  letI : ((NT0394FiniteCount.W (D : ℤ ⧸ (v p hp).asIdeal)).toAffine).IsElliptic :=
    elliptic_mod_quotient D hD p hp hlarge
  have hcard : Fintype.card (ℤ ⧸ (v p hp).asIdeal) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact quotient_card p hp
  have hchar : ringChar (ℤ ⧸ (v p hp).asIdeal) ≠ 2 := by
    intro hz
    have heven := (FiniteField.even_card_iff_char_two).mp hz
    rw [hcard] at heven
    omega
  rw [NT0394FiniteCount.card_points hchar (by rw [hcard]; exact hp4)
    (D : ℤ ⧸ (v p hp).asIdeal), hcard]

end NT0394QuotientBridge

/- Source: .workspace/tmp/NT0394ReductionOrder.lean -/

namespace NT0394ReductionOrder

theorem prime_order_dvd_card_of_kernel_trivial
    {G H : Type*} [AddGroup G] [AddGroup H] [Finite H]
    (f : G →+ H) (ell : ℕ) (hell : ell.Prime) (P : G)
    (hP : addOrderOf P = ell)
    (hker : ∀ Q : G, addOrderOf Q = ell → f Q = 0 → Q = 0) :
    ell ∣ Nat.card H := by
  have hnonzero : f P ≠ 0 := by
    intro hz
    have hzero := hker P hP hz
    have horder : addOrderOf P = 1 := hzero ▸ addOrderOf_zero
    have hell1 := hell.one_lt
    omega
  have hdiv : addOrderOf (f P) ∣ ell := by
    rw [← hP]
    exact addOrderOf_map_dvd f P
  have horder : addOrderOf (f P) = ell := by
    rcases (Nat.dvd_prime hell).mp hdiv with heq | heq
    · have hz : f P = 0 := AddMonoid.addOrderOf_eq_one_iff.mp heq
      exact False.elim (hnonzero hz)
    · exact heq
  rw [← horder]
  exact addOrderOf_dvd_natCard (f P)

#print axioms prime_order_dvd_card_of_kernel_trivial

end NT0394ReductionOrder

/- Source: .workspace/tmp/NT0400CardArithmetic.lean -/

namespace NT0400CardArithmetic


theorem power_two_of_no_odd_prime_divisor (n : ℕ) (hn : n ≠ 0)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ n) :
    ∃ e : ℕ, n = 2 ^ e := by
  obtain ⟨e, m, hm, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      exact hm hqm
    exact hodd q hq hq2 (heq ▸ dvd_mul_of_dvd_right hqm _)
  exact ⟨e, by simpa [hm1] using heq⟩

theorem point_power_two_of_prime_order_exclusion
    (G : Type*) [AddGroup G] (P : G) (hP : addOrderOf P ≠ 0)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ∃ Q : G, addOrderOf Q = q) :
    ∃ e : ℕ, addOrderOf P = 2 ^ e := by
  apply power_two_of_no_odd_prime_divisor (addOrderOf P) hP
  intro q hq hq2 hqdiv
  have hQ : addOrderOf ((addOrderOf P / q) • P) = q := by
    have hdivpos : addOrderOf P / q ≠ 0 := by
      have hqpos : 0 < q := hq.pos
      have hqle : q ≤ addOrderOf P := Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hqdiv
      exact (Nat.div_pos hqle hqpos).ne'
    rw [addOrderOf_nsmul' P hdivpos, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hqdiv)]
    exact Nat.div_div_self hqdiv hP
  exact hodd q hq hq2 ⟨_, hQ⟩

theorem dvd_four_of_no_odd_prime_and_not_eight (n : ℕ) (hn : n ≠ 0)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ n)
    (h8 : ¬ 8 ∣ n) : n ∣ 4 := by
  obtain ⟨e, m, hm, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      exact hm hqm
    exact hodd q hq hq2 (heq ▸ dvd_mul_of_dvd_right hqm _)
  subst m
  subst n
  have he : e < 3 := by
    by_contra hne
    have hge : 3 ≤ e := by omega
    apply h8
    simpa using (pow_dvd_pow 2 hge)
  interval_cases e <;> norm_num at *

theorem card_dvd_four_of_prime_order_exclusion (G : Type*) [AddGroup G] [Finite G]
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 →
      ¬ ∃ P : G, addOrderOf P = q)
    (h8 : ¬ 8 ∣ Nat.card G) : Nat.card G ∣ 4 := by
  have hne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  apply dvd_four_of_no_odd_prime_and_not_eight (Nat.card G) hne _ h8
  intro q hq hq2 hdvd
  letI : Fact q.Prime := ⟨hq⟩
  have hp : ∃ P : G, addOrderOf P = q := by
    letI : Fintype G := Fintype.ofFinite G
    exact exists_prime_addOrderOf_dvd_card q (by simpa only [Nat.card_eq_fintype_card] using hdvd)
  exact hodd q hq hq2 hp

theorem card_dvd_four_of_power_kernel_reduction
    (G H : Type*) [AddGroup G] [AddGroup H] [Finite G] [Finite H]
    (f : G →+ H)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ∃ P : G, addOrderOf P = q)
    (hker : ∀ n : ℕ, ∀ P : G, (2 ^ n) • P = 0 → f P = 0 → P = 0)
    (h8 : ¬ 8 ∣ Nat.card H) : Nat.card G ∣ 4 := by
  have hcardodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ Nat.card G := by
    intro q hq hq2 hdvd
    letI : Fact q.Prime := ⟨hq⟩
    letI : Fintype G := Fintype.ofFinite G
    exact hodd q hq hq2 (exists_prime_addOrderOf_dvd_card q
      (by simpa only [Nat.card_eq_fintype_card] using hdvd))
  obtain ⟨e, hcard⟩ := power_two_of_no_odd_prime_divisor (Nat.card G)
    Nat.card_pos.ne' hcardodd
  have hinj : Function.Injective f := by
    intro P Q hPQ
    have hz : f (P - Q) = 0 := by simp [hPQ]
    have hsmul : (2 ^ e) • (P - Q) = 0 := by
      rw [← hcard]
      letI : Fintype G := Fintype.ofFinite G
      simpa only [Nat.card_eq_fintype_card] using
        (card_nsmul_eq_zero : Fintype.card G • (P - Q) = 0)
    exact sub_eq_zero.mp (hker e (P - Q) hsmul hz)
  have hdiv : Nat.card G ∣ Nat.card H := AddSubgroup.card_dvd_of_injective f hinj
  have h8G : ¬ 8 ∣ Nat.card G := fun h => h8 (h.trans hdiv)
  exact card_dvd_four_of_prime_order_exclusion G hodd h8G

theorem card_dvd_four_of_torsion_reduction
    (G H : Type*) [AddGroup G] [AddGroup H] [Finite H]
    (f : G →+ H)
    (hfin : ∀ P : G, addOrderOf P ≠ 0)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ∃ P : G, addOrderOf P = q)
    (hker : ∀ n : ℕ, ∀ P : G, (2 ^ n) • P = 0 → f P = 0 → P = 0)
    (h8 : ¬ 8 ∣ Nat.card H) : Nat.card G ∣ 4 := by
  have hinj : Function.Injective f := by
    intro P Q hPQ
    have hpower := point_power_two_of_prime_order_exclusion G (P - Q) (hfin _) hodd
    obtain ⟨e, he⟩ := hpower
    have hsmul : (2 ^ e) • (P - Q) = 0 := by
      rw [← he]
      exact addOrderOf_nsmul_eq_zero (P - Q)
    have hz : f (P - Q) = 0 := by simp [hPQ]
    exact sub_eq_zero.mp (hker e (P - Q) hsmul hz)
  letI : Finite G := Finite.of_injective f hinj
  exact card_dvd_four_of_power_kernel_reduction G H f hodd hker h8

#print axioms dvd_four_of_no_odd_prime_and_not_eight
#print axioms point_power_two_of_prime_order_exclusion
#print axioms card_dvd_four_of_prime_order_exclusion
#print axioms card_dvd_four_of_power_kernel_reduction
#print axioms card_dvd_four_of_torsion_reduction

end NT0400CardArithmetic

/- Source: .workspace/tmp/NT0400GroupGlue.lean -/

namespace NT0400GroupGlue

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem equiv_zmod_four_of_order_four
    (hcard : Nat.card G ∣ 4) (g : G) (hg : addOrderOf g = 4) :
    Nonempty (G ≃+ ZMod 4) := by
  have hge : 4 ≤ Nat.card G := by
    rw [← hg]
    exact addOrderOf_le_card
  have hc : Nat.card G = 4 := by
    have hpos : 0 < Nat.card G := Finite.card_pos
    have hle : Nat.card G ≤ 4 := Nat.le_of_dvd (by decide) hcard
    omega
  letI : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card g (hg.trans hc.symm)
  exact ⟨addEquivOfAddCyclicCardEq (G := G) (G' := ZMod 4) (by simpa using hc)⟩

theorem equiv_zmod_two_of_card_two (hcard : Nat.card G = 2) :
    Nonempty (G ≃+ ZMod 2) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : IsAddCyclic G := by
    exact isAddCyclic_of_prime_card hcard
  exact ⟨addEquivOfAddCyclicCardEq (G := G) (G' := ZMod 2) (by simpa using hcard)⟩

theorem equiv_klein_of_card_four_and_two_torsion
    (hcard : Nat.card G = 4) (h2 : ∀ g : G, (2 : ℕ) • g = 0) :
    Nonempty (G ≃+ (ZMod 2 × ZMod 2)) := by
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : IsAddKleinFour G := {
    card_four := hcard
    exponent_two := by
      apply (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr
      intro g hg
      exact addOrderOf_eq_prime (h2 g) hg }
  exact IsAddKleinFour.nonempty_addEquiv

theorem card_four_of_three_nonzero
    (hcard : Nat.card G ∣ 4) (a b c : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card G = 4 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hs : ({0, a, b, c} : Finset G).card = 4 := by
    simp [hc, hab, hac, hbc, ha.symm, hb.symm, hc.symm]
  have hge : 4 ≤ Nat.card G := by
    calc
      4 = ({0, a, b, c} : Finset G).card := hs.symm
      _ ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Nat.card G := Nat.card_eq_fintype_card.symm
  have hle : Nat.card G ≤ 4 := Nat.le_of_dvd (by decide) hcard
  omega

theorem card_two_of_unique_nonzero
    (hcard : Nat.card G ∣ 4) (a : G) (ha : a ≠ 0)
    (huniq : ∀ g : G, g ≠ 0 → g = a) : Nat.card G = 2 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hle : Nat.card G ≤ 2 := by
    have hu : (Finset.univ : Finset G) = {0, a} := by
      ext g
      by_cases hg : g = 0
      · simp [hg]
      · simp [huniq g hg, ha]
    have hh : Nat.card G = 2 := by
      calc
        Nat.card G = (Finset.univ : Finset G).card := Nat.card_eq_fintype_card
        _ = ({0, a} : Finset G).card := congrArg Finset.card hu
        _ = 2 := by simp [ha.symm]
    omega
  have hge : 2 ≤ Nat.card G := by
    have hs : ({0, a} : Finset G).card = 2 := by simp [ha.symm]
    calc
      2 = ({0, a} : Finset G).card := hs.symm
      _ ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Nat.card G := Nat.card_eq_fintype_card.symm
  omega

end NT0400GroupGlue

#print axioms NT0400GroupGlue.equiv_zmod_four_of_order_four
#print axioms NT0400GroupGlue.equiv_zmod_two_of_card_two
#print axioms NT0400GroupGlue.equiv_klein_of_card_four_and_two_torsion
#print axioms NT0400GroupGlue.card_four_of_three_nonzero
#print axioms NT0400GroupGlue.card_two_of_unique_nonzero

/- Source: .workspace/tmp/NT0400FourthPowerFree.lean -/

namespace NT0400FourthPowerFree

def FourthPowerFree (b : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ b)

theorem four_times_fourth_eq_four (b d : ℤ) (hb : FourthPowerFree b)
    (heq : b = 4 * d ^ 4) : b = 4 := by
  have hunit : IsUnit d := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro q hq hqd
    have hqdInt : (q : ℤ) ∣ d := (Int.natCast_dvd).mpr hqd
    have hqpow : ((q : ℤ) ^ 4) ∣ d ^ 4 := pow_dvd_pow_of_dvd hqdInt 4
    have hqb : ((q : ℤ) ^ 4) ∣ b := by
      rw [heq]
      exact dvd_mul_of_dvd_right hqpow 4
    exact hb q hq hqb
  rcases Int.isUnit_iff.mp hunit with hd | hd <;> simp [heq, hd]

end NT0400FourthPowerFree

#print axioms NT0400FourthPowerFree.four_times_fourth_eq_four

/- Source: .workspace/tmp/NT0400CurveGlue.lean -/

namespace NT0400CurveGlue

open NT0394Local

noncomputable def torsion (b : ℤ) : AddSubgroup (curve b).toAffine.Point :=
  AddCommGroup.torsion _

private theorem point_mem_torsion_of_order (b : ℤ)
    (P : (curve b).toAffine.Point) (h : addOrderOf P ≠ 0) : P ∈ torsion b := by
  exact addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero h)

theorem four_branch (hcard : Nat.card (torsion 4) ∣ 4) :
    Nonempty ((torsion 4) ≃+ ZMod 4) := by
  let P := fourPoint 1 (by decide : (1 : ℤ) ≠ 0)
  have hP : addOrderOf P = 4 := fourPoint_addOrderOf 1 (by decide)
  have hPnonzero : addOrderOf P ≠ 0 := by rw [hP]; decide
  have hmem : P ∈ torsion 4 := point_mem_torsion_of_order 4 P hPnonzero
  let Q : torsion 4 := ⟨P, hmem⟩
  have hQ : addOrderOf Q = 4 := by simpa [Q] using hP
  have hcard_ne : Nat.card (torsion 4) ≠ 0 := by
    intro hz
    simp [hz] at hcard
  letI : Finite (torsion 4) := Nat.finite_of_card_ne_zero hcard_ne
  exact NT0400GroupGlue.equiv_zmod_four_of_order_four hcard Q hQ

theorem negative_square_branch (d : ℤ) (hd : d ≠ 0)
    (hcard : Nat.card (torsion (-d ^ 2)) ∣ 4) :
    Nonempty ((torsion (-d ^ 2)) ≃+ (ZMod 2 × ZMod 2)) := by
  let b : ℤ := -d ^ 2
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hd)
  let P₀ := twoPoint b hb
  let Ppos := negRootPoint d hd
  let Pneg := negRootPointMinus d hd
  have hP₀ : 2 • P₀ = 0 := twoPoint_order b hb
  have hPpos : 2 • Ppos = 0 := negRootPoint_order d hd
  have hPneg : 2 • Pneg = 0 := by
    rw [two_nsmul]
    unfold Pneg negRootPointMinus
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp [curve, WeierstrassCurve.Affine.negY]
  have hmem (P : (curve b).toAffine.Point) (hP : 2 • P = 0) : P ∈ torsion b := by
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨2, by decide, hP⟩
  let Q₀ : torsion b := ⟨P₀, hmem P₀ hP₀⟩
  let Qpos : torsion b := ⟨Ppos, hmem Ppos hPpos⟩
  let Qneg : torsion b := ⟨Pneg, hmem Pneg hPneg⟩
  have hne0 : Q₀ ≠ 0 := by intro h; exact (WeierstrassCurve.Affine.Point.some_ne_zero _) (congrArg Subtype.val h)
  have hnep : Qpos ≠ 0 := by intro h; exact (WeierstrassCurve.Affine.Point.some_ne_zero _) (congrArg Subtype.val h)
  have hnem : Qneg ≠ 0 := by intro h; exact (WeierstrassCurve.Affine.Point.some_ne_zero _) (congrArg Subtype.val h)
  have hdiff0p : Q₀ ≠ Qpos := by
    intro h
    have he := congrArg (fun P : (curve b).toAffine.Point => P.xRep 0) (congrArg Subtype.val h)
    simp [Q₀, Qpos, P₀, Ppos, twoPoint, negRootPoint,
      WeierstrassCurve.Affine.Point.xRep] at he
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    exact hdq he.symm
  have hdiff0m : Q₀ ≠ Qneg := by
    intro h
    have he := congrArg (fun P : (curve b).toAffine.Point => P.xRep 0) (congrArg Subtype.val h)
    simp [Q₀, Qneg, P₀, Pneg, twoPoint, negRootPointMinus,
      WeierstrassCurve.Affine.Point.xRep] at he
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    exact hdq (by exact_mod_cast he)
  have hdiffpm : Qpos ≠ Qneg := by
    intro h
    have he := congrArg (fun P : (curve b).toAffine.Point => P.xRep 0) (congrArg Subtype.val h)
    simp [Qpos, Qneg, Ppos, Pneg, negRootPoint, negRootPointMinus,
      WeierstrassCurve.Affine.Point.xRep] at he
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    exact hdq (by linarith : (d : ℚ) = 0)
  have hcard_ne : Nat.card (torsion b) ≠ 0 := by
    intro hz
    have hh : Nat.card (torsion (-d ^ 2)) = 0 := by simpa only [b] using hz
    rw [hh] at hcard
    norm_num at hcard
  letI : Finite (torsion b) := Nat.finite_of_card_ne_zero hcard_ne
  letI : Fintype (torsion b) := Fintype.ofFinite _
  have hc : Nat.card (torsion b) = 4 :=
    NT0400GroupGlue.card_four_of_three_nonzero hcard Q₀ Qpos Qneg
      hne0 hnep hnem hdiff0p hdiff0m hdiffpm
  have h2 : ∀ Q : torsion b, (2 : ℕ) • Q = 0 := by
    intro Q
    have h4 : (4 : ℕ) • Q = 0 := by
      rw [← hc]
      simpa only [Nat.card_eq_fintype_card] using
        (card_nsmul_eq_zero : Fintype.card (torsion b) • Q = 0)
    have h4P : (4 : ℕ) • (Q : (curve b).toAffine.Point) = 0 := by
      have hh := congrArg (fun R : torsion b => (R : (curve b).toAffine.Point)) h4
      simpa using hh
    have h2P := pow_two_smul_zero_imp_two_smul_zero_neg d hd
      (Q : (curve b).toAffine.Point) 2 (by simpa [b] using h4P)
    apply Subtype.ext
    simpa using h2P
  exact NT0400GroupGlue.equiv_klein_of_card_four_and_two_torsion hc h2

theorem otherwise_branch (b : ℤ) (hb : b ≠ 0)
    (hcard : Nat.card (torsion b) ∣ 4)
    (hnot4 : ¬ ∃ d : ℤ, d ≠ 0 ∧ b = 4 * d ^ 4)
    (hnotneg : ¬ ∃ d : ℤ, b = -d ^ 2) :
    Nonempty ((torsion b) ≃+ ZMod 2) := by
  have hcard_ne : Nat.card (torsion b) ≠ 0 := by
    intro hz
    rw [hz] at hcard
    norm_num at hcard
  letI : Finite (torsion b) := Nat.finite_of_card_ne_zero hcard_ne
  letI : Fintype (torsion b) := Fintype.ofFinite _
  let P := twoPoint b hb
  have hP : (2 : ℕ) • P = 0 := twoPoint_order b hb
  have hmem : P ∈ torsion b := by
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨2, by decide, hP⟩
  let Q : torsion b := ⟨P, hmem⟩
  have hQ : Q ≠ 0 := by
    intro hz
    exact (WeierstrassCurve.Affine.Point.some_ne_zero _) (congrArg Subtype.val hz)
  have h2 (R : torsion b) : (2 : ℕ) • R = 0 := by
    have h4 : (4 : ℕ) • R = 0 := by
      have hdvd : Nat.card (torsion b) ∣ 4 := hcard
      have hn : Nat.card (torsion b) • R = 0 := by
        simpa only [Nat.card_eq_fintype_card] using
          (card_nsmul_eq_zero : Fintype.card (torsion b) • R = 0)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
        ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn).trans hdvd)
    have h4P : (4 : ℕ) • (R : (curve b).toAffine.Point) = 0 := by
      simpa using congrArg (fun T : torsion b => (T : (curve b).toAffine.Point)) h4
    have h2P := four_smul_zero_imp_two_smul_zero_unless_fourth b hb hnot4
      (R : (curve b).toAffine.Point) h4P
    apply Subtype.ext
    simpa using h2P
  have huniq (R : torsion b) (hR : R ≠ 0) : R = Q := by
    have h2P : (2 : ℕ) • (R : (curve b).toAffine.Point) = 0 := by
      simpa using congrArg (fun T : torsion b => (T : (curve b).toAffine.Point)) (h2 R)
    rcases two_torsion_no_negative_square b hb hnotneg
      (R : (curve b).toAffine.Point) h2P with hz | hz
    · exact False.elim (hR (Subtype.ext hz))
    · exact Subtype.ext hz
  have hc : Nat.card (torsion b) = 2 :=
    NT0400GroupGlue.card_two_of_unique_nonzero hcard Q hQ huniq
  exact NT0400GroupGlue.equiv_zmod_two_of_card_two hc

end NT0400CurveGlue

#check NT0394Local.fourPoint_addOrderOf

/- Source: .workspace/tmp/NT0400ReductionBridge.lean -/

namespace NT0400ReductionBridge

open NT0394Local NT0394QuotientBridge

private theorem model_eq_curve (D : ℤ) :
    (W₀ D).map (algebraMap ℤ ℚ) = (curve D).toAffine := by
  rfl

private theorem prime_mem (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∈ (v p hp).asIdeal := by
  rw [asIdeal_eq_span]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem elliptic_rat (D : ℤ) (hD : D ≠ 0) :
    ((curve D).toAffine).IsElliptic := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  constructor
  apply isUnit_iff_ne_zero.mpr
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, hDq]

theorem prime_power_kernel (D : ℤ) (hD : D ≠ 0)
    (p q n : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hlarge : max 64 D.natAbs < p) (hqp : q ≠ p)
    (P : (curve D).toAffine.Point)
    (hP : (q ^ n) • P = 0) :
    letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
    letI : DecidableEq (ℤ ⧸ (v p hp).asIdeal) := Classical.decEq _
    letI : ((curve D).toAffine).IsElliptic := elliptic_rat D hD
    letI : ((WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D))).IsElliptic :=
      elliptic_mod_quotient D hD p hp hlarge
    WeierstrassCurve.Affine.redHom (v p hp) (model_eq_curve D) P = 0 → P = 0 := by
  classical
  letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
  letI : DecidableEq (ℤ ⧸ (v p hp).asIdeal) := Classical.decEq _
  letI : ((curve D).toAffine).IsElliptic := elliptic_rat D hD
  letI : ((WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D))).IsElliptic :=
    elliptic_mod_quotient D hD p hp hlarge
  intro hz
  exact WeierstrassCurve.Affine.eq_zero_of_prime_power_of_redHom_eq_zero
    (v p hp) (model_eq_curve D) hp hq (prime_mem p hp) hqp n hP hz

#print axioms prime_power_kernel

theorem no_odd_prime_order (D : ℤ) (hD : D ≠ 0)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ ∃ P : (curve D).toAffine.Point, addOrderOf P = q := by
  rintro ⟨P, hP⟩
  obtain ⟨p, hp, hp4, hnotdiv, hlarge⟩ :=
    NT0394FiniteCount.prime_excluding_odd_torsion q
      (max (max 64 D.natAbs) q) hq hq2
  have hbound : max 64 D.natAbs < p :=
    lt_of_le_of_lt (le_max_left _ _) hlarge
  have hqp : q ≠ p := by omega
  classical
  letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
  letI : DecidableEq (ℤ ⧸ (v p hp).asIdeal) := Classical.decEq _
  letI : ((curve D).toAffine).IsElliptic := elliptic_rat D hD
  letI : ((WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D))).IsElliptic :=
    elliptic_mod_quotient D hD p hp hbound
  have hcard : Nat.card
      (WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D)).Point = p + 1 := by
    exact quotient_curve_card D hD p hp hp4 hbound
  letI : Finite (WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D)).Point :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  let f := WeierstrassCurve.Affine.redHom (v p hp) (model_eq_curve D)
  have hk : ∀ Q : (curve D).toAffine.Point,
      addOrderOf Q = q → f Q = 0 → Q = 0 := by
    intro Q hQ hz
    have hsmul : (q ^ 1) • Q = 0 := by
      rw [pow_one, ← hQ]
      exact addOrderOf_nsmul_eq_zero Q
    exact prime_power_kernel D hD p q 1 hp hq hbound hqp Q hsmul hz
  have hdiv := NT0394ReductionOrder.prime_order_dvd_card_of_kernel_trivial
    f q hq P hP hk
  rw [hcard] at hdiv
  exact hnotdiv hdiv

#print axioms no_odd_prime_order

theorem torsion_card_dvd_four (D : ℤ) (hD : D ≠ 0) :
    Nat.card (AddCommGroup.torsion (curve D).toAffine.Point) ∣ 4 := by
  obtain ⟨p, hp, hp4, hnot8, hlarge⟩ :=
    NT0394FiniteCount.prime_excluding_eight (max 64 D.natAbs)
  classical
  letI : Field (ℤ ⧸ (v p hp).asIdeal) := Ideal.Quotient.field (v p hp).asIdeal
  letI : DecidableEq (ℤ ⧸ (v p hp).asIdeal) := Classical.decEq _
  letI : ((curve D).toAffine).IsElliptic := elliptic_rat D hD
  letI : ((WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D))).IsElliptic :=
    elliptic_mod_quotient D hD p hp hlarge
  have hcard : Nat.card
      (WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D)).Point = p + 1 := by
    exact quotient_curve_card D hD p hp hp4 hlarge
  letI : Finite (WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D)).Point :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  let G := AddCommGroup.torsion (curve D).toAffine.Point
  let H := (WeierstrassCurve.Affine.redCurve (v p hp) (W₀ D)).Point
  let f : G →+ H :=
    (WeierstrassCurve.Affine.redHom (v p hp) (model_eq_curve D)).comp
      (AddSubgroup.subtype G)
  have hfin : ∀ P : G, addOrderOf P ≠ 0 := by
    intro P
    have hP : IsOfFinAddOrder (P : (curve D).toAffine.Point) := P.property
    have h := (addOrderOf_pos_iff.mpr hP)
    have heq := addOrderOf_injective (AddSubgroup.subtype G) Subtype.coe_injective P
    exact (heq ▸ h).ne'
  have hodd : ∀ q : ℕ, q.Prime → q ≠ 2 →
      ¬ ∃ P : G, addOrderOf P = q := by
    intro q hq hq2 ⟨P, hP⟩
    apply no_odd_prime_order D hD q hq hq2
    refine ⟨(P : (curve D).toAffine.Point), ?_⟩
    have heq := addOrderOf_injective (AddSubgroup.subtype G) Subtype.coe_injective P
    exact heq ▸ hP
  have hker : ∀ n : ℕ, ∀ P : G, (2 ^ n) • P = 0 → f P = 0 → P = 0 := by
    intro n P hP hz
    have hP' : (2 ^ n) • (P : (curve D).toAffine.Point) = 0 := by
      simpa using congrArg (fun Q : G => (Q : (curve D).toAffine.Point)) hP
    have hz' : WeierstrassCurve.Affine.redHom
        (v p hp) (model_eq_curve D) (P : (curve D).toAffine.Point) = 0 := hz
    have hneq : (2 : ℕ) ≠ p := by omega
    have hzero := prime_power_kernel D hD p 2 n hp Nat.prime_two
      hlarge hneq P hP' hz'
    exact Subtype.ext hzero
  have h8H : ¬ 8 ∣ Nat.card H := by
    rw [hcard]
    exact hnot8
  exact NT0400CardArithmetic.card_dvd_four_of_torsion_reduction
    G H f hfin hodd hker h8H

#print axioms torsion_card_dvd_four

end NT0400ReductionBridge

/- Source: .workspace/tmp/NT0400FinalAdapter.lean -/

namespace SilvermanTate_Ex4_9

open NT0394Local

def FourthPowerFree (b : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ b)

def W (b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, (b : ℚ), 0⟩

noncomputable def Φ (b : ℤ) : AddSubgroup (W b).toAffine.Point :=
  AddCommGroup.torsion (W b).toAffine.Point

private theorem curve_eq_W (b : ℤ) : curve b = W b := rfl

theorem statement_a (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b) :
    Nat.card (Φ b) ∣ 4 := by
  exact NT0400ReductionBridge.torsion_card_dvd_four b hb

theorem statement_b_four (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h : b = 4) : Nonempty (Φ b ≃+ ZMod 4) := by
  subst b
  exact NT0400CurveGlue.four_branch
    (NT0400ReductionBridge.torsion_card_dvd_four 4 (by decide))

theorem statement_b_square (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h4 : b ≠ 4) (h : ∃ k : ℤ, -b = k ^ 2) :
    Nonempty (Φ b ≃+ (ZMod 2 × ZMod 2)) := by
  obtain ⟨k, hk⟩ := h
  have hbneg : b = -k ^ 2 := by linarith
  have hk0 : k ≠ 0 := by
    intro hz
    subst k
    simp at hbneg
    exact hb hbneg
  subst b
  exact NT0400CurveGlue.negative_square_branch k hk0
    (NT0400ReductionBridge.torsion_card_dvd_four (-k ^ 2)
      (neg_ne_zero.mpr (pow_ne_zero 2 hk0)))

theorem statement_b_otherwise (b : ℤ) (hb : b ≠ 0) (hb4 : FourthPowerFree b)
    (h4 : b ≠ 4) (h : ¬ ∃ k : ℤ, -b = k ^ 2) :
    Nonempty (Φ b ≃+ ZMod 2) := by
  have hnot4 : ¬ ∃ d : ℤ, d ≠ 0 ∧ b = 4 * d ^ 4 := by
    rintro ⟨d, hd, heq⟩
    have heq4 := NT0400FourthPowerFree.four_times_fourth_eq_four b d hb4 heq
    exact h4 heq4
  have hnotneg : ¬ ∃ d : ℤ, b = -d ^ 2 := by
    rintro ⟨d, hd⟩
    apply h
    exact ⟨d, by linarith⟩
  exact NT0400CurveGlue.otherwise_branch b hb
    (NT0400ReductionBridge.torsion_card_dvd_four b hb) hnot4 hnotneg

#print axioms statement_a
#print axioms statement_b_four
#print axioms statement_b_square
#print axioms statement_b_otherwise

end SilvermanTate_Ex4_9
end

/- Inlined verified source: .workspace/tmp/NT0220TopologyInline.lean -/
section
/- @problem
id:          NT-0174
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P203
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch7_P203.lean
status:      in-review
targets:     ex_7_6_a, ex_7_6_b, ex_7_6_c, ex_7_6_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/184
upstream:
reviewed_by:
defects:
-/

namespace GTM106Arith_Ch7_P203

open ValuativeRel
open LeanNTBench.EllipticCurve
open scoped WeierstrassCurve.Projective

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace GTM106.NumberTheoryBenchmark.Ch7

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private def normalizedVectors (N : ℕ) (i : Fin (N + 1)) :
    Set (Fin (N + 1) → K) :=
  {v | (∀ j, v j ∈ 𝒪[K]) ∧ valuation K (v i) = 1}

private theorem normalizedVectors_compact (N : ℕ) (i : Fin (N + 1)) :
    IsCompact (normalizedVectors K N i) := by
  have hc : IsCompact {v : Fin (N + 1) → K | ∀ j, v j ∈ 𝒪[K]} := by
    convert (isCompact_univ_pi (fun _ : Fin (N + 1) =>
      IsNonarchimedeanLocalField.isCompact_closedBall K 1)) using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      (valuation K).mem_integer_iff]
  have hs : IsClosed {x : K | valuation K x = 1} := by
    convert (valuation K).isClosed_sphere 1 using 1
    ext x
    exact (valuation K).restrict_eq_one_iff.symm
  have ht : IsClosed {v : Fin (N + 1) → K | valuation K (v i) = 1} :=
    hs.preimage (show Continuous (fun v : Fin (N + 1) → K => v i) from continuous_apply i)
  have heq : normalizedVectors K N i =
      {v : Fin (N + 1) → K | ∀ j, v j ∈ 𝒪[K]} ∩
        {v | valuation K (v i) = 1} := by
    ext v
    rfl
  rw [heq]
  exact hc.inter_right ht

private theorem normalizedVectors_nonzero (N : ℕ) (i : Fin (N + 1))
    (v : normalizedVectors K N i) : (v.1 : Fin (N + 1) → K) ≠ 0 := by
  intro hv
  have hi := v.2.2
  simp [hv] at hi

private noncomputable def normalizedVectorsToProjective (N : ℕ) (i : Fin (N + 1)) :
    normalizedVectors K N i → Projectivization K (Fin (N + 1) → K) :=
  fun v => Projectivization.mk K v.1 (normalizedVectors_nonzero K N i v)

private theorem normalizedVectorsToProjective_continuous (N : ℕ) (i : Fin (N + 1)) :
    @Continuous _ _ _ (projectiveTopology K N)
      (normalizedVectorsToProjective K N i) := by
  let f : normalizedVectors K N i → {v : Fin (N + 1) → K // v ≠ 0} :=
    fun v => ⟨v.1, normalizedVectors_nonzero K N i v⟩
  have hf : Continuous f := by
    exact continuous_subtype_val.subtype_mk _
  letI : TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
    projectiveTopology K N
  change Continuous (fun v => Projectivization.mk K (f v).1 (f v).2)
  exact continuous_coinduced_rng.comp hf

private theorem normalizedVectorsToProjective_surjective_union (N : ℕ) :
    (⋃ i : Fin (N + 1), Set.range (normalizedVectorsToProjective K N i)) =
      Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let v := p.rep
  have hv : v ≠ 0 := p.rep_nonzero
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Fin (N + 1))).exists_max_image
    (fun j => valuation K (v j)) Finset.univ_nonempty
  have hvi : v i ≠ 0 := by
    intro h
    have hzero : ∀ j, v j = 0 := by
      intro j
      have hj := hi j (Finset.mem_univ j)
      simp [h] at hj
      exact hj
    exact hv (funext hzero)
  let w : Fin (N + 1) → K := fun j => v j / v i
  have hwi : valuation K (w i) = 1 := by
    simp [w, hvi]
  have hwint : ∀ j, w j ∈ 𝒪[K] := by
    intro j
    apply (valuation K).mem_integer_iff (w j) |>.2
    simp only [w, map_div₀]
    exact (div_le_one₀ ((valuation K).pos_iff.mpr hvi)).mpr
      (hi j (Finset.mem_univ j))
  let wn : normalizedVectors K N i := ⟨w, hwint, hwi⟩
  refine ⟨i, wn, ?_⟩
  dsimp [normalizedVectorsToProjective]
  rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(v i)⁻¹, ?_⟩
  ext j
  change (v i)⁻¹ * v j = v j / v i
  rw [div_eq_mul_inv, mul_comm]

/-- Silverman VII, Exercise 7.6(a): projective space over a local field is
compact in the quotient topology of its homogeneous coordinates. -/
theorem ex_7_6_a (N : ℕ) :
    @CompactSpace (Projectivization K (Fin (N + 1) → K))
      (projectiveTopology K N) := by
  letI : TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
    projectiveTopology K N
  apply isCompact_univ_iff.mp
  rw [← normalizedVectorsToProjective_surjective_union K N]
  apply isCompact_iUnion
  intro i
  letI : CompactSpace (normalizedVectors K N i) :=
    isCompact_iff_compactSpace.mp (normalizedVectors_compact K N i)
  exact isCompact_range (normalizedVectorsToProjective_continuous K N i)

/-- The homogeneous Weierstrass equation cuts out a closed subset of the
nonzero coordinate vectors. -/
private theorem weierstrassEquation_closed_nonzero
    (W : WeierstrassCurve K) :
    IsClosed {v : {v : Fin 3 → K // v ≠ 0} |
      W.toProjective.Equation v.1} := by
  letI : IsTopologicalDivisionRing K := inferInstance
  haveI : T2Space K := by
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hc : Continuous
      (fun v : Fin 3 → K => MvPolynomial.eval v W.toProjective.polynomial) :=
    MvPolynomial.continuous_eval _
  have hs : IsClosed {v : Fin 3 → K | W.toProjective.Equation v} := by
    change IsClosed {v : Fin 3 → K |
      MvPolynomial.eval v W.toProjective.polynomial = 0}
    exact isClosed_eq hc continuous_const
  exact hs.preimage continuous_subtype_val

private theorem weierstrassEquation_closed_projective
    (W : WeierstrassCurve K) :
    @IsClosed (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | W.toProjective.Equation p.rep} := by
  rw [projectiveTopology, isClosed_coinduced]
  convert weierstrassEquation_closed_nonzero K W using 1
  ext v
  change W.toProjective.Equation
      (Projectivization.mk K v.1 v.2).rep ↔
    W.toProjective.Equation v.1
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  exact (W.toProjective.equation_smul v.1 u.isUnit)

private theorem weierstrassEmbedding_range_eq_equation
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Set.range (weierstrassEmbedding K W) =
      {p : Projectivization K (Fin 3 → K) |
        W.toProjective.Equation p.rep} := by
  ext p
  constructor
  · rintro ⟨P, rfl⟩
    cases P with
    | zero =>
      change W.toProjective.Equation
        (Projectivization.mk K ![(0 : K), 1, 0] _).rep
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
          intro h
          have := congrArg (fun v : Fin 3 → K => v 1) h
          simp at this)
      rw [← hu]
      exact (W.toProjective.equation_smul ![(0 : K), 1, 0] u.isUnit).mpr
        W.toProjective.equation_zero
    | some x y h =>
      change W.toProjective.Equation
        (Projectivization.mk K ![x, y, 1] _).rep
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro hz
          have := congrArg (fun v : Fin 3 → K => v 2) hz
          simp at this)
      rw [← hu]
      exact (W.toProjective.equation_smul ![x, y, 1] u.isUnit).mpr
        ((W.toProjective.equation_some x y).mpr h.1)
  · intro hp
    let v := p.rep
    have hv : v ≠ 0 := p.rep_nonzero
    by_cases hz : v 2 = 0
    · have hx : v 0 = 0 :=
        W.toProjective.X_eq_zero_of_Z_eq_zero hp hz
      have hy : v 1 ≠ 0 := by
        intro hy
        apply hv
        funext j
        fin_cases j <;> simpa [hx, hy, hz]
      have heq : p = weierstrassEmbedding K W 0 := by
        rw [← p.mk_rep]
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨v 1, ?_⟩
        ext j
        fin_cases j <;> simp [Pi.smul_apply, v, hx, hz]
      exact ⟨0, heq.symm⟩
    · let x : K := v 0 / v 2
      let y : K := v 1 / v 2
      have hxy : W.toAffine.Equation x y :=
        (W.toProjective.equation_of_Z_ne_zero hz).mp hp
      let P : W.toAffine.Point := .some x y
        ((W.toAffine.equation_iff_nonsingular).mp hxy)
      refine ⟨P, ?_⟩
      change Projectivization.mk K ![x, y, 1] _ = p
      rw [← p.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨(v 2)⁻¹, ?_⟩
      ext j
      fin_cases j <;> simp [Pi.smul_apply, x, y, v, hz, div_eq_mul_inv, mul_comm]

theorem weierstrassPoint_compact
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @CompactSpace W.toAffine.Point (pointTopology K W) := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : CompactSpace (Projectivization K (Fin 3 → K)) :=
    ex_7_6_a K 2
  have hclosed : IsClosed (Set.range (weierstrassEmbedding K W)) := by
    rw [weierstrassEmbedding_range_eq_equation K W]
    exact weierstrassEquation_closed_projective K W
  have hemb : Topology.IsClosedEmbedding (weierstrassEmbedding K W) := by
    exact ⟨(weierstrassEmbedding_injective K W).isEmbedding_induced, hclosed⟩
  exact hemb.compactSpace

private theorem isOpen_valuation_lt_one :
    IsOpen {x : K | valuation K x < 1} := by
  convert (valuation K).isOpen_ball 1 using 1
  ext x
  simpa using (valuation K).restrict_lt_iff_lt_embedding (x := x) (g := 1) |>.symm

private theorem residue_fiber_open (a : 𝓀[K]) :
    IsOpen {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = a} := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
  have hker : IsOpen {y : 𝒪[K] |
      IsLocalRing.residue 𝒪[K] y = 0} := by
    have heq : {y : 𝒪[K] | IsLocalRing.residue 𝒪[K] y = 0} =
        (Subtype.val : 𝒪[K] → K) ⁻¹' {z : K | valuation K z < 1} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      rw [IsLocalRing.residue_eq_zero_iff]
      rw [IsLocalRing.mem_maximalIdeal]
      rw [mem_nonunits_iff]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
    rw [heq]
    exact (isOpen_valuation_lt_one K).preimage continuous_subtype_val
  letI : IsTopologicalAddGroup 𝒪[K] := inferInstance
  have hcoset : IsOpen ((fun z : 𝒪[K] => x + z) '' {y : 𝒪[K] |
      IsLocalRing.residue 𝒪[K] y = 0}) :=
    (Homeomorph.addLeft x).isOpenMap _ hker
  convert hcoset using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - x, ?_, by simp⟩
    simp [map_sub, hy]
  · rintro ⟨z, hz, rfl⟩
    simpa [map_add, hz]

private theorem field_residue_fiber_open (a : 𝓀[K]) :
    IsOpen {x : K | ∃ (hx : x ∈ 𝒪[K]),
      IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]) = a} := by
  have hi : IsOpen (𝒪[K] : Set K) := (valuation K).isOpen_integer
  let S : Set 𝒪[K] := {x | IsLocalRing.residue 𝒪[K] x = a}
  have hs : IsOpen S := residue_fiber_open K a
  have himage : IsOpen ((Subtype.val : 𝒪[K] → K) '' S) :=
    hi.isOpenMap_subtype_val S hs
  convert himage using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨⟨x, hx⟩, hr, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

private theorem field_residue_pair_fiber_open (a b : 𝓀[K]) :
    IsOpen {p : K × K |
      (∃ (hx : p.1 ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
      (∃ (hy : p.2 ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} := by
  exact ((field_residue_fiber_open K a).preimage continuous_fst).inter
    ((field_residue_fiber_open K b).preimage continuous_snd)

private theorem smooth_residue_pair_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    IsOpen {p : K × K |
      ∃ (a b : 𝓀[K]),
        (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
        (∃ (hx : p.1 ∈ 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
        (∃ (hy : p.2 ∈ 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} := by
  classical
  have heq :
      {p : K × K |
        ∃ (a b : 𝓀[K]),
          (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
          (∃ (hx : p.1 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
          (∃ (hy : p.2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)} =
      ⋃ a : 𝓀[K], ⋃ b : 𝓀[K],
        if (W.reduction 𝒪[K]).toAffine.Nonsingular a b then
          {p : K × K |
            (∃ (hx : p.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨p.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : p.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨p.2, hy⟩ : 𝒪[K]) = b)}
        else ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    aesop
  rw [heq]
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro b
  split_ifs
  · exact field_residue_pair_fiber_open K a b
  · exact isOpen_empty

private theorem projective_z_ne_zero_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 2 ≠ 0} := by
  rw [projectiveTopology, isOpen_coinduced]
  have hs : IsOpen {v : Fin 3 → K | v 2 ≠ 0} := by
    haveI : T2Space K := by
      letI : IsTopologicalDivisionRing K := inferInstance
      apply IsTopologicalAddGroup.t2Space_of_zero_sep
      intro x hx
      refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
      · rw [IsValuativeTopology.mem_nhds_zero_iff]
        exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
          intro y hy
          exact hy⟩
      · simp
    exact (isOpen_ne (x := (0 : K))).preimage
      (show Continuous (fun v : Fin 3 → K => v 2) from continuous_apply 2)
  have ht : IsOpen {v : {v : Fin 3 → K // v ≠ 0} | v.1 2 ≠ 0} :=
    hs.preimage continuous_subtype_val
  convert ht using 1
  ext v
  change (Projectivization.mk K v.1 v.2).rep 2 ≠ 0 ↔ v.1 2 ≠ 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def]

private theorem projective_y_ne_zero_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 1 ≠ 0} := by
  rw [projectiveTopology, isOpen_coinduced]
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hs : IsOpen {v : Fin 3 → K | v 1 ≠ 0} :=
    (isOpen_ne (x := (0 : K))).preimage
      (show Continuous (fun v : Fin 3 → K => v 1) from continuous_apply 1)
  have ht : IsOpen {v : {v : Fin 3 → K // v ≠ 0} | v.1 1 ≠ 0} :=
    hs.preimage continuous_subtype_val
  convert ht using 1
  ext v
  change (Projectivization.mk K v.1 v.2).rep 1 ≠ 0 ↔ v.1 1 ≠ 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def]

private theorem projective_affine_coord_continuous (j : Fin 3) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0}
      K
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => p.1.rep j / p.1.rep 2) := by
  let π : {v : Fin 3 → K // v ≠ 0} →
      Projectivization K (Fin 3 → K) :=
    fun v => Projectivization.mk K v.1 v.2
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have hπ : Topology.IsQuotientMap π := by
    refine ⟨?_, rfl⟩
    intro p
    exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩
  have hopen : IsOpen {p : Projectivization K (Fin 3 → K) |
      p.rep 2 ≠ 0} := projective_z_ne_zero_open K
  have hπ' := hπ.restrictPreimage_isOpen hopen
  let f : {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} → K :=
    fun p => p.1.rep j / p.1.rep 2
  change Continuous f
  rw [hπ'.continuous_iff]
  have hcont : Continuous
      (fun v : {v : {v : Fin 3 → K // v ≠ 0} |
          π v ∈ {p | p.rep 2 ≠ 0}} => v.1.1 j / v.1.1 2) := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply Continuous.div
    · exact (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply 2).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro v
      have hz := v.2
      change (π v.1).rep 2 ≠ 0 at hz
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
      rw [← hu] at hz
      simpa [Pi.smul_apply, Units.smul_def] using hz
  convert hcont using 1
  funext v
  change (π v.1).rep j / (π v.1).rep 2 =
    v.1.1 j / v.1.1 2
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem projective_affine_xy_continuous :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0}
      (K × K)
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => (p.1.rep 0 / p.1.rep 2, p.1.rep 1 / p.1.rep 2)) := by
  letI : TopologicalSpace
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} :=
    TopologicalSpace.induced Subtype.val (projectiveTopology K 2)
  exact (projective_affine_coord_continuous K 0).prodMk
    (projective_affine_coord_continuous K 1)

private theorem point_affine_branch_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 2 ≠ 0}
  have hU : IsOpen U := projective_z_ne_zero_open K
  have hxy : Continuous
      (fun p : U => (p.1.rep 0 / p.1.rep 2,
        p.1.rep 1 / p.1.rep 2)) :=
    projective_affine_xy_continuous K
  have hres : IsOpen {p : U |
      (p.1.rep 0 / p.1.rep 2,
        p.1.rep 1 / p.1.rep 2) ∈
          {q : K × K | ∃ (a b : 𝓀[K]),
            (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
            (∃ (hx : q.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : q.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.2, hy⟩ : 𝒪[K]) = b)}} :=
    (smooth_residue_pair_open K W).preimage hxy
  have himage : IsOpen ((Subtype.val : U → Projectivization K (Fin 3 → K)) ''
      {p : U |
        (p.1.rep 0 / p.1.rep 2, p.1.rep 1 / p.1.rep 2) ∈
          {q : K × K | ∃ (a b : 𝓀[K]),
            (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
            (∃ (hx : q.1 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.1, hx⟩ : 𝒪[K]) = a) ∧
            (∃ (hy : q.2 ∈ 𝒪[K]),
              IsLocalRing.residue 𝒪[K] (⟨q.2, hy⟩ : 𝒪[K]) = b)}}) :=
    hU.isOpenMap_subtype_val _ hres
  have hpull := himage.preimage
    (show Continuous (weierstrassEmbedding K W) from continuous_induced_dom)
  convert hpull using 1
  ext P
  cases P with
  | zero =>
    have hz : (weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.zero)).rep 2 = 0 := by
      change
        (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 = 0
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 1) he
          simp at this)
      rw [← hu]
      simp [Pi.smul_apply, Units.smul_def]
    constructor
    · rintro ⟨x, y, h, heq, _, _⟩
      cases heq
    · rintro ⟨q, hq, heq⟩
      have hqz : q.1.rep 2 ≠ 0 := q.2
      exact (hqz (heq ▸ hz)).elim
  | some x y h =>
    have hcoords :
        (weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)).rep 0 /
          (weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)).rep 2 = x ∧
        (weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)).rep 1 /
          (weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)).rep 2 = y := by
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      change
        (Projectivization.mk K ![x, y, 1] _).rep 0 /
          (Projectivization.mk K ![x, y, 1] _).rep 2 = x ∧
        (Projectivization.mk K ![x, y, 1] _).rep 1 /
          (Projectivization.mk K ![x, y, 1] _).rep 2 = y
      rw [← hu]
      simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]
    have hz : (weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.some x y h)).rep 2 ≠ 0 := by
      change (Projectivization.mk K ![x, y, 1] _).rep 2 ≠ 0
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu]
      simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
    change
      (∃ (x' y' : K) (h' : W.toAffine.Nonsingular x' y'),
        (WeierstrassCurve.Affine.Point.some x y h) = .some x' y' h' ∧
        x' ∈ 𝒪[K] ∧
        IsNonsingularReduced K W
          (pointReduction K W (.some x y h))) ↔
      ∃ q : U,
        (∃ (a b : 𝓀[K]),
          (W.reduction 𝒪[K]).toAffine.Nonsingular a b ∧
          (∃ (hx : q.1.rep 0 / q.1.rep 2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K]
              (⟨q.1.rep 0 / q.1.rep 2, hx⟩ : 𝒪[K]) = a) ∧
          (∃ (hy : q.1.rep 1 / q.1.rep 2 ∈ 𝒪[K]),
            IsLocalRing.residue 𝒪[K]
              (⟨q.1.rep 1 / q.1.rep 2, hy⟩ : 𝒪[K]) = b)) ∧
        q.1 = weierstrassEmbedding K W (.some x y h)
    constructor
    · rintro ⟨x', y', h', heq, hx', hs⟩
      have hxx : x' = x := by
        cases heq
        rfl
      have hyy : y' = y := by
        cases heq
        rfl
      subst x'
      subst y'
      have hy : y ∈ 𝒪[K] := y_mem_integer_of_x_mem_integer K W h.1 hx'
      let xi : 𝒪[K] := ⟨x, hx'⟩
      let yi : 𝒪[K] := ⟨y, hy⟩
      have hsxy :
          (W.reduction 𝒪[K]).toAffine.Nonsingular
            (IsLocalRing.residue 𝒪[K] xi)
            (IsLocalRing.residue 𝒪[K] yi) := by
        simpa [pointReduction, hx', IsNonsingularReduced, xi, yi] using hs
      refine ⟨⟨weierstrassEmbedding K W (.some x y h), hz⟩, ?_, rfl⟩
      refine ⟨_, _, hsxy, ?_, ?_⟩
      · rw [hcoords.1]
        exact ⟨hx', rfl⟩
      · rw [hcoords.2]
        exact ⟨hy, rfl⟩
    · rintro ⟨q, ⟨a, b, hsab, hxa, hyb⟩, hq⟩
      rw [hq, hcoords.1] at hxa
      rw [hq, hcoords.2] at hyb
      obtain ⟨hx, hra⟩ := hxa
      obtain ⟨hy, hrb⟩ := hyb
      refine ⟨x, y, h, rfl, hx, ?_⟩
      have hsxy :
          (W.reduction 𝒪[K]).toAffine.Nonsingular
            (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        rw [hra, hrb]
        exact hsab
      simpa [pointReduction, hx, IsNonsingularReduced] using hsxy

private theorem projective_y_coord_continuous (j : Fin 3) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0}
      K
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => p.1.rep j / p.1.rep 1) := by
  let π : {v : Fin 3 → K // v ≠ 0} →
      Projectivization K (Fin 3 → K) :=
    fun v => Projectivization.mk K v.1 v.2
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have hπ : Topology.IsQuotientMap π := by
    refine ⟨?_, rfl⟩
    intro p
    exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩
  have hopen : IsOpen {p : Projectivization K (Fin 3 → K) |
      p.rep 1 ≠ 0} := projective_y_ne_zero_open K
  have hπ' := hπ.restrictPreimage_isOpen hopen
  let f : {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0} → K :=
    fun p => p.1.rep j / p.1.rep 1
  change Continuous f
  rw [hπ'.continuous_iff]
  have hcont : Continuous
      (fun v : {v : {v : Fin 3 → K // v ≠ 0} |
          π v ∈ {p | p.rep 1 ≠ 0}} => v.1.1 j / v.1.1 1) := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply Continuous.div
    · exact (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro v
      have hz := v.2
      change (π v.1).rep 1 ≠ 0 at hz
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
      rw [← hu] at hz
      simpa [Pi.smul_apply, Units.smul_def] using hz
  convert hcont using 1
  funext v
  change (π v.1).rep j / (π v.1).rep 1 =
    v.1.1 j / v.1.1 1
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K v.1.1 v.1.2
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem projective_infinity_neighborhood_open :
    @IsOpen (Projectivization K (Fin 3 → K)) (projectiveTopology K 2)
      {p | p.rep 1 ≠ 0 ∧
        valuation K (p.rep 0 / p.rep 1) < 1 ∧
        valuation K (p.rep 2 / p.rep 1) < 1} := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 1 ≠ 0}
  have hU : IsOpen U := projective_y_ne_zero_open K
  have h0 : @IsOpen U (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      {p | valuation K (p.1.rep 0 / p.1.rep 1) < 1} :=
    (isOpen_valuation_lt_one K).preimage (projective_y_coord_continuous K 0)
  have h2 : @IsOpen U (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      {p | valuation K (p.1.rep 2 / p.1.rep 1) < 1} :=
    (isOpen_valuation_lt_one K).preimage (projective_y_coord_continuous K 2)
  have hsub := h0.inter h2
  have himage : IsOpen ((Subtype.val : U → Projectivization K (Fin 3 → K)) ''
      {p : U | valuation K (p.1.rep 0 / p.1.rep 1) < 1 ∧
        valuation K (p.1.rep 2 / p.1.rep 1) < 1}) :=
    hU.isOpenMap_subtype_val _ hsub
  convert himage using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hp, h0p, h2p⟩
    exact ⟨⟨p, hp⟩, ⟨h0p, h2p⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, hq.1, hq.2⟩

private theorem infinity_neighborhood_reduces_zero
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : let p := weierstrassEmbedding K W P
      p.rep 1 ≠ 0 ∧
        valuation K (p.rep 0 / p.rep 1) < 1 ∧
        valuation K (p.rep 2 / p.rep 1) < 1) :
    pointReduction K W P = 0 := by
  cases P with
  | zero =>
    rfl
  | some x y h =>
    have hy0 : y ≠ 0 := by
      dsimp [weierstrassEmbedding] at hP
      obtain ⟨hy, _, _⟩ := hP
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu] at hy
      simpa [Pi.smul_apply, Units.smul_def] using hy
    have hxyz : valuation K (1 / y) < 1 := by
      dsimp [weierstrassEmbedding] at hP
      obtain ⟨_, _, hz⟩ := hP
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
          intro he
          have := congrArg (fun v : Fin 3 → K => v 2) he
          simp at this)
      rw [← hu] at hz
      change valuation K ((u : K) * 1 / ((u : K) * y)) < 1 at hz
      rw [mul_div_mul_left (1 : K) y u.ne_zero] at hz
      exact hz
    have hxy : x ∉ 𝒪[K] := by
      intro hx
      have hy := y_mem_integer_of_x_mem_integer K W h.1 hx
      have hyval : valuation K y ≤ 1 := hy
      have hquot : 1 < valuation K y := by
        have hvalpos : 0 < valuation K y := (valuation K).pos_iff.mpr hy0
        rw [one_div, map_inv₀] at hxyz
        exact (inv_lt_one₀ hvalpos).mp hxyz
      exact (not_lt_of_ge hyval) hquot
    simp [pointReduction, hxy]

private theorem point_infinity_neighborhood_open
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  exact (projective_infinity_neighborhood_open K).preimage
    (show @Continuous _ _ (pointTopology K W) (projectiveTopology K 2)
      (weierstrassEmbedding K W) from continuous_induced_dom)

theorem reduction_kernel_open
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | pointReduction K W P = 0} := by
  have heq : {P : W.toAffine.Point | pointReduction K W P = 0} =
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} := by
    ext P
    constructor
    · intro hP
      cases P with
      | zero =>
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.zero)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
            intro h
            have := congrArg (fun v : Fin 3 → K => v 1) h
            simp at this)
        have hp : p.rep = u • ![(0 : K), 1, 0] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
        constructor <;> rw [hp] <;>
          simp [Pi.smul_apply, Units.smul_def]
      | some x y h =>
        have hx : x ∉ 𝒪[K] := by
          intro hx
          simp [pointReduction, hx] at hP
        have hval := valuation_x_lt_valuation_y_of_nonintegral_x K W h.1 hx
        have hxgt : 1 < valuation K x := lt_of_not_ge hx
        have hygt : 1 < valuation K y := hxgt.trans hval
        have hy : y ≠ 0 := by
          intro heq
          simp [heq] at hygt
        have hxy : valuation K (x / y) < 1 := by
          rw [map_div₀]
          exact (div_lt_one₀ (zero_lt_one.trans hygt)).mpr hval
        have hzy : valuation K (1 / y) < 1 := by
          simpa [one_div] using inv_lt_one_of_one_lt₀ hygt
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.some x y h)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
            intro heq
            have := congrArg (fun v : Fin 3 → K => v 2) heq
            simp at this)
        have hp : p.rep = u • ![x, y, 1] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using mul_ne_zero u.ne_zero hy
        constructor
        · rw [hp]
          change valuation K ((u : K) * x / ((u : K) * y)) < 1
          rw [mul_div_mul_left x y u.ne_zero]
          exact hxy
        · rw [hp]
          change valuation K ((u : K) * 1 / ((u : K) * y)) < 1
          rw [mul_div_mul_left (1 : K) y u.ne_zero]
          exact hzy
    · intro hP
      exact infinity_neighborhood_reduces_zero K W P hP
  rw [heq]
  exact point_infinity_neighborhood_open K W

private theorem smooth_reduction_open_of_affine_branch
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (hAffine : @IsOpen W.toAffine.Point (pointTopology K W)
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)}) :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | IsNonsingularReduced K W (pointReduction K W P)} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  have hInf := point_infinity_neighborhood_open K W
  have heq :
      {P : W.toAffine.Point |
        IsNonsingularReduced K W (pointReduction K W P)} =
      {P | let p := weierstrassEmbedding K W P
        p.rep 1 ≠ 0 ∧
          valuation K (p.rep 0 / p.rep 1) < 1 ∧
          valuation K (p.rep 2 / p.rep 1) < 1} ∪
      {P | ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = .some x y h ∧
        x ∈ 𝒪[K] ∧
        IsNonsingularReduced K W (pointReduction K W P)} := by
    ext P
    constructor
    · intro hs
      cases P with
      | zero =>
        left
        let p := weierstrassEmbedding K W
          (WeierstrassCurve.Affine.Point.zero)
        obtain ⟨u, hu⟩ :=
          Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
            intro h
            have := congrArg (fun v : Fin 3 → K => v 1) h
            simp at this)
        have hp : p.rep = u • ![(0 : K), 1, 0] := hu.symm
        constructor
        · rw [hp]
          simpa [Pi.smul_apply, Units.smul_def] using u.ne_zero
        constructor <;> rw [hp] <;>
          simp [Pi.smul_apply, Units.smul_def]
      | some x y h =>
        by_cases hx : x ∈ 𝒪[K]
        · right
          exact ⟨x, y, h, rfl, hx, hs⟩
        · left
          have hnorm :=
            nonintegral_x_normalized_coordinates K W h.1 hx
          obtain ⟨hy, hxi, hzi, hresx, hresz⟩ := hnorm
          have hvalx : valuation K (x / y) < 1 := by
            have hstrict : (⟨x / y, hxi⟩ : 𝒪[K]) ∈
                IsLocalRing.maximalIdeal 𝒪[K] :=
              (IsLocalRing.residue_eq_zero_iff _).mp hresx
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
              Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hstrict
            exact hstrict
          have hvalz : valuation K (1 / y) < 1 := by
            have hstrict : (⟨1 / y, hzi⟩ : 𝒪[K]) ∈
                IsLocalRing.maximalIdeal 𝒪[K] :=
              (IsLocalRing.residue_eq_zero_iff _).mp hresz
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
              Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hstrict
            exact hstrict
          let p := weierstrassEmbedding K W
            (WeierstrassCurve.Affine.Point.some x y h)
          obtain ⟨u, hu⟩ :=
            Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
              intro he
              have := congrArg (fun v : Fin 3 → K => v 2) he
              simp at this)
          have hp : p.rep = u • ![x, y, 1] := hu.symm
          constructor
          · rw [hp]
            simpa [Pi.smul_apply, Units.smul_def, hy] using
              mul_ne_zero u.ne_zero hy
          constructor
          · rw [hp]
            change valuation K ((u : K) * x / ((u : K) * y)) < 1
            rw [mul_div_mul_left x y u.ne_zero]
            exact hvalx
          · rw [hp]
            change valuation K ((u : K) * 1 / ((u : K) * y)) < 1
            rw [mul_div_mul_left (1 : K) y u.ne_zero]
            exact hvalz
    · rintro (hInf | hAff)
      · have hzero := infinity_neighborhood_reduces_zero K W P hInf
        simp [hzero, IsNonsingularReduced]
      · rcases hAff with ⟨x, y, h, rfl, _, hs⟩
        exact hs
  rw [heq]
  exact hInf.union hAffine

private theorem finite_quotient_of_open_smooth
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (E₀ : AddSubgroup W.toAffine.Point)
    (hopen : @IsOpen W.toAffine.Point (pointTopology K W) (E₀ : Set _))
    (htrans : ∀ P : W.toAffine.Point,
      @Continuous _ _ (pointTopology K W) (pointTopology K W)
        (fun Q : W.toAffine.Point => Q + P)) :
    Finite (W.toAffine.Point ⧸ E₀) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : CompactSpace W.toAffine.Point := weierstrassPoint_compact K W
  haveI : SeparatelyContinuousAdd W.toAffine.Point := by
    constructor
    · intro P
      simpa [add_comm] using htrans P
    · intro P
      exact htrans P
  exact AddSubgroup.quotient_finite_of_isOpen E₀ hopen

private theorem affine_point_section_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let f : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} →
      {v : Fin 3 → K // v ≠ 0} := fun xy =>
    ⟨![xy.1.1, xy.1.2, 1], by
      intro hz
      have h := congrArg (fun v : Fin 3 → K => v 2) hz
      simp at h⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_const
  apply continuous_induced_rng.mpr
  change Continuous
    (fun xy : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} =>
      Projectivization.mk K (f xy).1 (f xy).2)
  exact continuous_coinduced_rng.comp hf

private theorem point_affine_xy_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Continuous
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0}
      (K × K)
      (TopologicalSpace.induced Subtype.val (pointTopology K W))
      inferInstance
      (fun P => ((weierstrassEmbedding K W P.1).rep 0 /
          (weierstrassEmbedding K W P.1).rep 2,
        (weierstrassEmbedding K W P.1).rep 1 /
          (weierstrassEmbedding K W P.1).rep 2)) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let f : {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} →
      {p : Projectivization K (Fin 3 → K) | p.rep 2 ≠ 0} :=
    fun P => ⟨weierstrassEmbedding K W P.1, P.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (show Continuous (weierstrassEmbedding K W) from
      continuous_induced_dom).comp continuous_subtype_val
  exact (projective_affine_xy_continuous K).comp hf

private theorem embedding_some_xy
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y : K) (h : W.toAffine.Nonsingular x y) :
    (weierstrassEmbedding K W (.some x y h)).rep 2 ≠ 0 ∧
      (weierstrassEmbedding K W (.some x y h)).rep 0 /
        (weierstrassEmbedding K W (.some x y h)).rep 2 = x ∧
      (weierstrassEmbedding K W (.some x y h)).rep 1 /
        (weierstrassEmbedding K W (.some x y h)).rep 2 = y := by
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
      intro he
      have hz := congrArg (fun v : Fin 3 → K => v 2) he
      simp at hz)
  change (Projectivization.mk K ![x, y, 1] _).rep 2 ≠ 0 ∧
    (Projectivization.mk K ![x, y, 1] _).rep 0 /
      (Projectivization.mk K ![x, y, 1] _).rep 2 = x ∧
    (Projectivization.mk K ![x, y, 1] _).rep 1 /
      (Projectivization.mk K ![x, y, 1] _).rep 2 = y
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, u.ne_zero]

private theorem embedding_zero_z_eq_zero
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (weierstrassEmbedding K W 0).rep 2 = 0 := by
  obtain ⟨u, hu⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![(0 : K), 1, 0] (by
      intro heq
      have := congrArg (fun v : Fin 3 → K => v 1) heq
      simp at this)
  change (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 = 0
  rw [← hu]
  simp [Pi.smul_apply]

private noncomputable def affinePointChartHomeomorph
    (W : WeierstrassCurve K) [W.IsElliptic] :
    @Homeomorph {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0}
      inferInstance (TopologicalSpace.induced Subtype.val (pointTopology K W)) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let f : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} →
      {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} :=
    fun xy => ⟨WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2,
      (embedding_some_xy K W xy.1.1 xy.1.2 xy.2).1⟩
  let g : {P : W.toAffine.Point | (weierstrassEmbedding K W P).rep 2 ≠ 0} →
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
    | ⟨.zero, h⟩ => False.elim (h (embedding_zero_z_eq_zero K W))
    | ⟨.some x y hp, _⟩ => ⟨(x, y), hp⟩
  have hfg : Function.LeftInverse g f := by
    intro xy
    rfl
  have hgf : Function.RightInverse g f := by
    intro ⟨P, hP⟩
    cases P with
    | zero => exact False.elim (hP (embedding_zero_z_eq_zero K W))
    | some x y hp => apply Subtype.ext; rfl
  have hf : Continuous f := (affine_point_section_continuous K W).subtype_mk _
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    have heq : (fun P => (g P).1) =
        (fun P : {P : W.toAffine.Point |
            (weierstrassEmbedding K W P).rep 2 ≠ 0} =>
          ((weierstrassEmbedding K W P.1).rep 0 /
              (weierstrassEmbedding K W P.1).rep 2,
            (weierstrassEmbedding K W P.1).rep 1 /
              (weierstrassEmbedding K W P.1).rep 2)) := by
      funext P
      obtain ⟨P, hP⟩ := P
      cases P with
      | zero => exact False.elim (hP (embedding_zero_z_eq_zero K W))
      | some x y hp =>
        obtain ⟨_, hx, hy⟩ := embedding_some_xy K W x y hp
        simp [g, hx, hy]
    rw [heq]
    exact point_affine_xy_continuous K W
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

private theorem affine_translation_of_x_ne_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX xy.1.1 x₂
          (W.toAffine.slope xy.1.1 x₂ xy.1.2 y₂))
        (W.toAffine.addY xy.1.1 x₂ xy.1.2
          (W.toAffine.slope xy.1.1 x₂ xy.1.2 y₂))
        (W.toAffine.nonsingular_add xy.2.1 h₂
          (fun h => xy.2.2 h.1))) := by
  letI : IsTopologicalDivisionRing K := inferInstance
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let x : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => xy.1.1
  let y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => xy.1.2
  have hxc : Continuous x := continuous_fst.comp continuous_subtype_val
  have hyc : Continuous y := continuous_snd.comp continuous_subtype_val
  let s : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.slope (x xy) x₂ (y xy) y₂
  have hsc : Continuous s := by
    have heq : s = fun xy => (y xy - y₂) / (x xy - x₂) := by
      funext xy
      exact W.toAffine.slope_of_X_ne xy.2.2
    rw [heq]
    apply Continuous.div (hyc.sub continuous_const)
      (hxc.sub continuous_const)
    intro xy
    exact sub_ne_zero.mpr xy.2.2
  let X : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.addX (x xy) x₂ (s xy)
  have hX : Continuous X := by
    dsimp [X, WeierstrassCurve.Affine.addX]
    fun_prop
  let Y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} → K :=
    fun xy => W.toAffine.addY (x xy) x₂ (y xy) (s xy)
  have hY : Continuous Y := by
    dsimp [Y, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
    fun_prop
  let F : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂} →
      {uv : K × K // W.toAffine.Nonsingular uv.1 uv.2} :=
    fun xy => ⟨(X xy, Y xy), W.toAffine.nonsingular_add xy.2.1 h₂
      (fun h => xy.2.2 h.1)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact hX.prodMk hY
  exact (affine_point_section_continuous K W).comp hF

private theorem affine_translation_of_x_ne_continuous'
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧ xy.1 ≠ x₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  convert affine_translation_of_x_ne_continuous K W x₂ y₂ h₂ using 1
  funext xy
  exact (WeierstrassCurve.Affine.Point.add_some
    (fun h => xy.2.2 h.1))

private theorem smooth_reduction_neg
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P)) :
    IsNonsingularReduced K W (pointReduction K W (-P)) := by
  cases P with
  | zero => simpa [pointReduction, IsNonsingularReduced]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hx : x ∈ 𝒪[K]
    · have hy : y ∈ 𝒪[K] := y_mem_integer_of_x_mem_integer K W h.1 hx
      have hny : W.toAffine.negY x y ∈ 𝒪[K] :=
        y_mem_integer_of_x_mem_integer K W
          ((W.toAffine.equation_neg x y).mpr h.1) hx
      have hr :
          IsLocalRing.residue 𝒪[K] (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) =
            (W.reduction 𝒪[K]).toAffine.negY
              (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
              (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        let xi : 𝒪[K] := ⟨x, hx⟩
        let yi : 𝒪[K] := ⟨y, hy⟩
        let U := W.integralModel 𝒪[K]
        have heq : U.toAffine.negY xi yi =
            (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) := by
          apply Subtype.ext
          change -y - (algebraMap 𝒪[K] K U.a₁) * x -
            algebraMap 𝒪[K] K U.a₃ = -y - W.a₁ * x - W.a₃
          rw [show algebraMap 𝒪[K] K U.a₁ = W.a₁ from
              W.integralModel_a₁_eq 𝒪[K],
            show algebraMap 𝒪[K] K U.a₃ = W.a₃ from
              W.integralModel_a₃_eq 𝒪[K]]
        rw [← heq]
        change IsLocalRing.residue 𝒪[K] (U.toAffine.negY xi yi) =
          (U.map (IsLocalRing.residue 𝒪[K])).toAffine.negY
            (IsLocalRing.residue 𝒪[K] xi)
            (IsLocalRing.residue 𝒪[K] yi)
        simp [WeierstrassCurve.Affine.negY]
      have hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
          (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
          (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
        simpa [pointReduction, hx, IsNonsingularReduced] using hP
      have hn := ((W.reduction 𝒪[K]).toAffine.nonsingular_neg _ _).mpr hs
      rw [← hr] at hn
      simpa [pointReduction, hx, IsNonsingularReduced] using hn
    · simp [pointReduction, hx, IsNonsingularReduced]

private theorem integral_secant_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hres : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  classical
  let d : 𝒪[K] := (⟨x₁, hx₁⟩ : 𝒪[K]) - (⟨x₂, hx₂⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d ≠ 0 := by
    simpa [d, map_sub, sub_ne_zero] using hres
  have hdu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).mp hrd
  have hdval : valuation K (x₁ - x₂) = 1 := by
    have h := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hdu
    simpa [d] using h
  have hne : x₁ ≠ x₂ := by
    intro heq
    simp [heq] at hdval
  have hnum : valuation K (y₁ - y₂) ≤ 1 :=
    show y₁ - y₂ ∈ 𝒪[K] from sub_mem hy₁ hy₂
  rw [W.toAffine.slope_of_X_ne hne]
  apply ((valuation K).mem_integer_iff _).2
  rw [map_div₀, hdval, div_one]
  exact hnum

-- The finite-difference identity also computes the tangent branch when the
-- two x-coordinates coincide.
private theorem slope_eq_div_of_nonopposite
    (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hden : y₁ - W.toAffine.negY x₂ y₂ ≠ 0) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) /
        (y₁ - W.toAffine.negY x₂ y₂) := by
  by_cases hxx : x₁ = x₂
  · have hyne : y₁ ≠ W.toAffine.negY x₂ y₂ := sub_ne_zero.mp hden
    rw [W.toAffine.slope_of_Y_ne hxx hyne, ← hxx,
      ← (W.toAffine.Y_eq_of_X_eq hc₁ hc₂ hxx).resolve_right hyne]
    ring
  · rw [W.toAffine.slope_of_X_ne hxx,
      div_eq_div_iff (sub_ne_zero.mpr hxx) hden, WeierstrassCurve.Affine.negY]
    linear_combination (W.toAffine.equation_iff x₁ y₁).mp hc₁ -
      (W.toAffine.equation_iff x₂ y₂).mp hc₂

private theorem chord_cross_identity
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ - W.toAffine.negY x₂ y₂) =
      (x₁ - x₂) *
        (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) := by
  rw [WeierstrassCurve.Affine.negY]
  linear_combination (W.toAffine.equation_iff x₁ y₁).mp hc₁ -
    (W.toAffine.equation_iff x₂ y₂).mp hc₂

private theorem tangent_pole_is_inverse_point
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hD : y₁ - W.toAffine.negY x₂ y₂ = 0)
    (hN : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
      W.a₄ - W.a₁ * y₁ ≠ 0) :
    x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ := by
  have hcross := chord_cross_identity K W hc₁ hc₂
  have hprod : (x₁ - x₂) *
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
        W.a₄ - W.a₁ * y₁) = 0 := by
    rw [← hcross, hD, mul_zero]
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hN)
  · exact sub_eq_zero.mp hD

private theorem secant_pole_is_inverse_point
    (W : WeierstrassCurve K) {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hD : x₁ - x₂ = 0) (hN : y₁ - y₂ ≠ 0) :
    x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ := by
  have hx : x₁ = x₂ := sub_eq_zero.mp hD
  have hy : y₁ ≠ y₂ := sub_ne_zero.mp hN
  exact ⟨hx, (W.toAffine.Y_eq_of_X_eq hc₁ hc₂ hx).resolve_left hy⟩

private theorem affine_translation_of_nonopposite_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
        xy.2 ≠ W.toAffine.negY x₂ y₂}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  letI : IsTopologicalDivisionRing K := inferInstance
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let x : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K := fun xy => xy.1.1
  let y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K := fun xy => xy.1.2
  have hxc : Continuous x := continuous_fst.comp continuous_subtype_val
  have hyc : Continuous y := continuous_snd.comp continuous_subtype_val
  let s : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.slope (x xy) x₂ (y xy) y₂
  have hsc : Continuous s := by
    have heq : s = fun xy =>
        ((x xy) ^ 2 + (x xy) * x₂ + x₂ ^ 2 +
          W.a₂ * ((x xy) + x₂) + W.a₄ - W.a₁ * (y xy)) /
        ((y xy) - W.toAffine.negY x₂ y₂) := by
      funext xy
      exact slope_eq_div_of_nonopposite K W xy.2.1.1 h₂.1
        (sub_ne_zero.mpr xy.2.2)
    rw [heq]
    apply Continuous.div (by fun_prop) (hyc.sub continuous_const)
    intro xy
    exact sub_ne_zero.mpr xy.2.2
  let X : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.addX (x xy) x₂ (s xy)
  have hX : Continuous X := by
    dsimp [X, WeierstrassCurve.Affine.addX]
    fun_prop
  let Y : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} → K :=
    fun xy => W.toAffine.addY (x xy) x₂ (y xy) (s xy)
  have hY : Continuous Y := by
    dsimp [Y, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
    fun_prop
  let F : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} →
      {uv : K × K // W.toAffine.Nonsingular uv.1 uv.2} :=
    fun xy => ⟨(X xy, Y xy), W.toAffine.nonsingular_add xy.2.1 h₂
      (fun h => xy.2.2 h.2)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact hX.prodMk hY
  have hEq : (fun xy : {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2 ∧
      xy.2 ≠ W.toAffine.negY x₂ y₂} =>
        WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2.1 +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      (fun xy => WeierstrassCurve.Affine.Point.some (X xy) (Y xy) (F xy).2) := by
    funext xy
    exact WeierstrassCurve.Affine.Point.add_some (fun h => xy.2.2 h.2)
  rw [hEq]
  exact (affine_point_section_continuous K W).comp hF

private def additionPoleA (W : WeierstrassCurve K)
    (x x₂ N D : K) : K :=
  N ^ 2 + W.a₁ * N * D - (W.a₂ + x + x₂) * D ^ 2

private def additionPoleVector (W : WeierstrassCurve K)
    (x y x₂ N D : K) : Fin 3 → K :=
  ![D * additionPoleA K W x x₂ N D,
    -N * (additionPoleA K W x x₂ N D - x * D ^ 2) - y * D ^ 3 -
      W.a₁ * additionPoleA K W x x₂ N D * D - W.a₃ * D ^ 3,
    D ^ 3]

private theorem additionPoleVector_eq_smul
    (W : WeierstrassCurve K) (x y x₂ N D : K) (hD : D ≠ 0) :
    additionPoleVector K W x y x₂ N D =
      D ^ 3 • ![W.toAffine.addX x x₂ (N / D),
        W.toAffine.addY x x₂ y (N / D), 1] := by
  ext i
  fin_cases i <;>
    simp [additionPoleVector, additionPoleA, Pi.smul_apply,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  all_goals field_simp
  all_goals ring

private theorem additionPoleVector_at_pole
    (W : WeierstrassCurve K) (x y x₂ N : K) :
    additionPoleVector K W x y x₂ N 0 = ![0, -N ^ 3, 0] := by
  ext i
  fin_cases i <;> simp [additionPoleVector, additionPoleA] <;> ring

private theorem additionPoleVector_nonzero
    (W : WeierstrassCurve K) (x y x₂ N D : K)
    (h : N ≠ 0 ∨ D ≠ 0) : additionPoleVector K W x y x₂ N D ≠ 0 := by
  intro hz
  rcases h with hN | hD
  · by_cases hD' : D = 0
    · subst D
      rw [additionPoleVector_at_pole] at hz
      have hY := congrArg (fun v : Fin 3 → K => v 1) hz
      change -N ^ 3 = 0 at hY
      exact hN (eq_zero_of_pow_eq_zero (neg_eq_zero.mp hY))
    · have hZ := congrArg (fun v : Fin 3 → K => v 2) hz
      change D ^ 3 = 0 at hZ
      exact hD' (eq_zero_of_pow_eq_zero hZ)
  · have hZ := congrArg (fun v : Fin 3 → K => v 2) hz
    change D ^ 3 = 0 at hZ
    exact hD (eq_zero_of_pow_eq_zero hZ)

private theorem embedding_add_eq_poleVector_of_den_ne
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x y x₂ y₂ N D : K)
    (h₁ : W.toAffine.Nonsingular x y)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hnotinv : ¬ (x = x₂ ∧ y = W.toAffine.negY x₂ y₂))
    (hD : D ≠ 0)
    (hslope : W.toAffine.slope x x₂ y y₂ = N / D) :
    weierstrassEmbedding K W
        (WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (additionPoleVector K W x y x₂ N D)
        (additionPoleVector_nonzero K W x y x₂ N D (Or.inr hD)) := by
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [hslope]
  let v : Fin 3 → K := ![W.toAffine.addX x x₂ (N / D),
    W.toAffine.addY x x₂ y (N / D), 1]
  have hv : v ≠ 0 := by
    intro hz
    have hZ := congrArg (fun w : Fin 3 → K => w 2) hz
    simp [v] at hZ
  change Projectivization.mk K v hv =
    Projectivization.mk K (additionPoleVector K W x y x₂ N D) _
  symm
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨D ^ 3, (additionPoleVector_eq_smul K W x y x₂ N D hD).symm⟩

private theorem poleVector_represents_zero
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y x₂ N : K) (hN : N ≠ 0) :
    Projectivization.mk K (additionPoleVector K W x y x₂ N 0)
      (additionPoleVector_nonzero K W x y x₂ N 0 (Or.inl hN)) =
      weierstrassEmbedding K W 0 := by
  simp only [additionPoleVector_at_pole]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨-N ^ 3, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply]

private theorem continuous_projectivization_mk
    {X : Type*} [TopologicalSpace X]
    (v : X → Fin 3 → K) (hv : ∀ p, v p ≠ 0)
    (hc : Continuous v) :
    @Continuous X (Projectivization K (Fin 3 → K)) _
      (projectiveTopology K 2)
      (fun p => Projectivization.mk K (v p) (hv p)) := by
  let f : X → {w : Fin 3 → K // w ≠ 0} := fun p => ⟨v p, hv p⟩
  have hf : Continuous f := hc.subtype_mk _
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  change Continuous (fun p => Projectivization.mk K (f p).1 (f p).2)
  exact continuous_coinduced_rng.comp hf

private theorem additionPoleVector_continuous
    {X : Type*} [TopologicalSpace X]
    (W : WeierstrassCurve K) (x y N D : X → K) (x₂ : K)
    (hx : Continuous x) (hy : Continuous y)
    (hN : Continuous N) (hD : Continuous D) :
    Continuous (fun p => additionPoleVector K W (x p) (y p) x₂ (N p) (D p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [additionPoleVector, additionPoleA] <;> fun_prop

private theorem tangent_numerator_ne_zero_of_self_inverse
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (h : W.toAffine.Nonsingular x y)
    (hself : y = W.toAffine.negY x y) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y ≠ 0 := by
  rcases ((W.toAffine.nonsingular_iff' x y).mp h).2 with hx | hy
  · intro hn
    apply hx
    linear_combination -hn
  · exfalso
    apply hy
    rw [WeierstrassCurve.Affine.negY] at hself
    linear_combination hself

private theorem additionPoleChart_continuous
    (W : WeierstrassCurve K) (x₂ : K)
    (N D : K × K → K) (hN : Continuous N) (hD : Continuous D) :
    @Continuous
      {p : K × K // N p ≠ 0 ∨ D p ≠ 0}
      (Projectivization K (Fin 3 → K)) inferInstance
      (projectiveTopology K 2)
      (fun p => Projectivization.mk K
        (additionPoleVector K W p.1.1 p.1.2 x₂ (N p.1) (D p.1))
        (additionPoleVector_nonzero K W p.1.1 p.1.2 x₂
          (N p.1) (D p.1) p.2)) := by
  let U := {p : K × K // N p ≠ 0 ∨ D p ≠ 0}
  let v : U → Fin 3 → K := fun p =>
    additionPoleVector K W p.1.1 p.1.2 x₂ (N p.1) (D p.1)
  have hv : ∀ p : U, v p ≠ 0 := by
    intro p
    exact additionPoleVector_nonzero K W p.1.1 p.1.2 x₂ (N p.1) (D p.1) p.2
  have hvc : Continuous v :=
    additionPoleVector_continuous K W
      (fun p : U => p.1.1) (fun p : U => p.1.2)
      (N ∘ Subtype.val) (D ∘ Subtype.val) x₂
      (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)
      (hN.comp continuous_subtype_val) (hD.comp continuous_subtype_val)
  exact continuous_projectivization_mk K v hv hvc

private theorem affine_translation_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (N D : K × K → K) (hN : Continuous N) (hD : Continuous D)
    (hinvD : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      x = x₂ ∧ y = W.toAffine.negY x₂ y₂ → D (x, y) = 0)
    (hslope : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      D (x, y) ≠ 0 → W.toAffine.slope x x₂ y y₂ = N (x, y) / D (x, y))
    (hpole : ∀ {x y : K}, W.toAffine.Nonsingular x y →
      N (x, y) ≠ 0 → D (x, y) = 0 →
        x = x₂ ∧ y = W.toAffine.negY x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | N xy.1 ≠ 0 ∨ D xy.1 ≠ 0} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} :=
    {xy | N xy.1 ≠ 0 ∨ D xy.1 ≠ 0}
  let f : U → {p : K × K // N p ≠ 0 ∨ D p ≠ 0} :=
    fun xy => ⟨xy.1.1, xy.2⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hchart : Continuous (fun xy : U => Projectivization.mk K
      (additionPoleVector K W xy.1.1.1 xy.1.1.2 x₂
        (N xy.1.1) (D xy.1.1))
      (additionPoleVector_nonzero K W xy.1.1.1 xy.1.1.2 x₂
        (N xy.1.1) (D xy.1.1) xy.2)) := by
    exact (additionPoleChart_continuous K W x₂ N D hN hD).comp hf
  have heq : (fun xy : U => weierstrassEmbedding K W
      (WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.1.2 xy.1.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) =
      (fun xy : U => Projectivization.mk K
        (additionPoleVector K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) (D xy.1.1))
        (additionPoleVector_nonzero K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) (D xy.1.1) xy.2)) := by
    funext xy
    by_cases hd : D xy.1.1 = 0
    · have hn : N xy.1.1 ≠ 0 := xy.2.resolve_right (by simpa using hd)
      obtain ⟨hx, hy⟩ := hpole xy.1.2 hn hd
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
      simpa only [hd] using
        (poleVector_represents_zero K W xy.1.1.1 xy.1.1.2 x₂
          (N xy.1.1) hn).symm
    · have hnotinv : ¬ (xy.1.1.1 = x₂ ∧
          xy.1.1.2 = W.toAffine.negY x₂ y₂) := by
        intro hi
        exact hd (hinvD xy.1.2 hi)
      exact embedding_add_eq_poleVector_of_den_ne K W
        xy.1.1.1 xy.1.1.2 x₂ y₂ (N xy.1.1) (D xy.1.1)
        xy.1.2 h₂ hnotinv hd (hslope xy.1.2 hd)
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun xy : U => weierstrassEmbedding K W
    (WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.1.2 xy.1.2 +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
  rw [heq]
  exact hchart

private theorem affine_translation_secant_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | xy.1.2 - y₂ ≠ 0 ∨ xy.1.1 - x₂ ≠ 0} := by
  apply affine_translation_pole_continuousOn K W x₂ y₂ h₂
    (fun q => q.2 - y₂) (fun q => q.1 - x₂)
    (by fun_prop) (by fun_prop)
  · intro x y _ ⟨hx, _⟩
    simp [hx]
  · intro x y _ hd
    exact W.toAffine.slope_of_X_ne (sub_ne_zero.mp hd)
  · intro x y h hn hd
    exact secant_pole_is_inverse_point K W h.1 h₂.1 hd hn

private theorem affine_translation_tangent_pole_continuousOn
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {xy | xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
          W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0 ∨
        xy.1.2 - W.toAffine.negY x₂ y₂ ≠ 0} := by
  apply affine_translation_pole_continuousOn K W x₂ y₂ h₂
    (fun q => q.1 ^ 2 + q.1 * x₂ + x₂ ^ 2 +
      W.a₂ * (q.1 + x₂) + W.a₄ - W.a₁ * q.2)
    (fun q => q.2 - W.toAffine.negY x₂ y₂)
    (by fun_prop) (by fun_prop)
  · intro x y _ ⟨_, hy⟩
    simp [hy]
  · intro x y h hd
    exact slope_eq_div_of_nonopposite K W h.1 h₂.1 hd
  · intro x y h hn hd
    exact tangent_pole_is_inverse_point K W h.1 h₂.1 hd hn

private theorem affine_translation_continuous
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @Continuous
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
      W.toAffine.Point inferInstance (pointTopology K W)
      (fun xy => WeierstrassCurve.Affine.Point.some xy.1.1 xy.1.2 xy.2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let X := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  let S : Set X := {xy | xy.1.2 - y₂ ≠ 0 ∨ xy.1.1 - x₂ ≠ 0}
  let T : Set X := {xy | xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
      W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0 ∨
    xy.1.2 - W.toAffine.negY x₂ y₂ ≠ 0}
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  have hSopen : IsOpen S := by
    have hxc : Continuous (fun xy : X => xy.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hyc : Continuous (fun xy : X => xy.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact ((isOpen_ne (x := (0 : K))).preimage (hyc.sub continuous_const)).union
      ((isOpen_ne (x := (0 : K))).preimage (hxc.sub continuous_const))
  have hTopen : IsOpen T := by
    have hxc : Continuous (fun xy : X => xy.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hyc : Continuous (fun xy : X => xy.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hNc : Continuous (fun xy : X => xy.1.1 ^ 2 + xy.1.1 * x₂ +
        x₂ ^ 2 + W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2) := by
      fun_prop
    exact ((isOpen_ne (x := (0 : K))).preimage hNc).union
      ((isOpen_ne (x := (0 : K))).preimage (hyc.sub continuous_const))
  have hcover (xy : X) : xy ∈ S ∨ xy ∈ T := by
    by_cases hs : xy ∈ S
    · exact Or.inl hs
    · right
      have hy : xy.1.2 = y₂ := by
        have hn : ¬ (xy.1.2 - y₂ ≠ 0) := fun h => hs (Or.inl h)
        exact sub_eq_zero.mp (of_not_not hn)
      have hx : xy.1.1 = x₂ := by
        have hn : ¬ (xy.1.1 - x₂ ≠ 0) := fun h => hs (Or.inr h)
        exact sub_eq_zero.mp (of_not_not hn)
      by_cases hself : y₂ = W.toAffine.negY x₂ y₂
      · left
        have hn := tangent_numerator_ne_zero_of_self_inverse K W h₂ hself
        change xy.1.1 ^ 2 + xy.1.1 * x₂ + x₂ ^ 2 +
          W.a₂ * (xy.1.1 + x₂) + W.a₄ - W.a₁ * xy.1.2 ≠ 0
        rw [hx, hy]
        convert hn using 1 <;> ring
      · right
        exact sub_ne_zero.mpr (hy.trans_ne hself)
  have hS := affine_translation_secant_pole_continuousOn K W x₂ y₂ h₂
  have hT := affine_translation_tangent_pole_continuousOn K W x₂ y₂ h₂
  apply continuous_iff_continuousAt.mpr
  intro xy
  rcases hcover xy with hs | ht
  · exact hS.continuousAt (hSopen.mem_nhds hs)
  · exact hT.continuousAt (hTopen.mem_nhds ht)

private theorem translation_continuousOn_affine_points
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousOn W.toAffine.Point W.toAffine.Point
      (pointTopology K W) (pointTopology K W)
      (fun Q => Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      {Q | (weierstrassEmbedding K W Q).rep 2 ≠ 0} := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  let E := affinePointChartHomeomorph K W
  have hpair := affine_translation_continuous K W x₂ y₂ h₂
  have hcomp : Continuous (fun Q : {Q : W.toAffine.Point |
      (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
      WeierstrassCurve.Affine.Point.some
        (E.symm Q).1.1 (E.symm Q).1.2 (E.symm Q).2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) :=
    hpair.comp E.symm.continuous
  have heq : (fun Q : {Q : W.toAffine.Point |
      (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
      Q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      (fun Q => WeierstrassCurve.Affine.Point.some
        (E.symm Q).1.1 (E.symm Q).1.2 (E.symm Q).2 +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
    funext Q
    have hQ := congrArg Subtype.val (E.apply_symm_apply Q)
    exact congrArg
      (fun R : W.toAffine.Point => R +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hQ.symm
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun Q : {Q : W.toAffine.Point |
    (weierstrassEmbedding K W Q).rep 2 ≠ 0} =>
    Q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
  rw [heq]
  exact hcomp

private noncomputable def infinityAdditionVector
    (W : WeierstrassCurve K) (x₂ y₂ u v : K) : Fin 3 → K :=
  W.toProjective.addXYZ ![u, 1, v] ![x₂, y₂, 1]

private theorem infinityAdditionVector_at_zero
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    infinityAdditionVector K W x₂ y₂ 0 0 = ![x₂, y₂, 1] := by
  change W.toProjective.addXYZ ![(0 : K), 1, 0] ![x₂, y₂, 1] = _
  rw [W.toProjective.addXYZ_of_Z_eq_zero_left
    (W.toProjective.equation_zero) (by simp)]
  simp [Pi.smul_apply]

private theorem infinityAdditionVector_continuous
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    Continuous (fun uv : K × K =>
      infinityAdditionVector K W x₂ y₂ uv.1 uv.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [infinityAdditionVector,
    WeierstrassCurve.Projective.addXYZ,
    WeierstrassCurve.Projective.addX,
    WeierstrassCurve.Projective.addY,
    WeierstrassCurve.Projective.negY,
    WeierstrassCurve.Projective.negAddY,
    WeierstrassCurve.Projective.addZ,
    WeierstrassCurve.Projective.addU] <;> fun_prop

private theorem infinityAdditionVector_chart_continuous
    (W : WeierstrassCurve K) (x₂ y₂ : K) :
    @Continuous
      {p : Projectivization K (Fin 3 → K) | p.rep 1 ≠ 0}
      (Fin 3 → K)
      (TopologicalSpace.induced Subtype.val (projectiveTopology K 2))
      inferInstance
      (fun p => infinityAdditionVector K W x₂ y₂
        (p.1.rep 0 / p.1.rep 1) (p.1.rep 2 / p.1.rep 1)) := by
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  have h := (infinityAdditionVector_continuous K W x₂ y₂).comp
    ((projective_y_coord_continuous K 0).prodMk
      (projective_y_coord_continuous K 2))
  simpa only [Function.comp_def] using h

private theorem projective_y_normalization
    (p : Projectivization K (Fin 3 → K)) (hy : p.rep 1 ≠ 0) :
    Projectivization.mk K
        ![p.rep 0 / p.rep 1, 1, p.rep 2 / p.rep 1]
        (by
          intro hz
          have := congrArg (fun v : Fin 3 → K => v 1) hz
          simp at this) = p := by
  rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(p.rep 1)⁻¹, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply, div_eq_mul_inv, hy, mul_comm]

private theorem projectiveClass_eq_iff_mk
    (v w : Fin 3 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    (⟦v⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦w⟧ ↔
      Projectivization.mk K v hv = Projectivization.mk K w hw := by
  rw [Quotient.eq, Projectivization.mk_eq_mk_iff K v w hv hw]
  exact MulAction.mem_orbit_iff

private noncomputable def affinePointVector
    (W : WeierstrassCurve K) : W.toAffine.Point → Fin 3 → K
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

private theorem affinePointVector_nonzero
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    affinePointVector K W P ≠ 0 := by
  cases P with
  | zero =>
    intro h
    have := congrArg (fun v : Fin 3 → K => v 1) h
    simp [affinePointVector] at this
  | some x y hp =>
    intro h
    have := congrArg (fun v : Fin 3 → K => v 2) h
    simp [affinePointVector] at this

private theorem affinePointVector_embedding
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    Projectivization.mk K (affinePointVector K W P)
      (affinePointVector_nonzero K W P) = weierstrassEmbedding K W P := by
  cases P <;> rfl

private theorem affinePointVector_pointClass
    (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    (WeierstrassCurve.Projective.Point.fromAffine P).point =
      (⟦affinePointVector K W P⟧ :
        WeierstrassCurve.Projective.PointClass K) := by
  cases P <;> rfl

private theorem infinityAdditionVector_represents_sum
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (Q : W.toAffine.Point)
    (hy : (weierstrassEmbedding K W Q).rep 1 ≠ 0)
    (hsep : 1 ≠ y₂ *
      ((weierstrassEmbedding K W Q).rep 2 /
        (weierstrassEmbedding K W Q).rep 1))
    (hv : infinityAdditionVector K W x₂ y₂
      ((weierstrassEmbedding K W Q).rep 0 /
        (weierstrassEmbedding K W Q).rep 1)
      ((weierstrassEmbedding K W Q).rep 2 /
        (weierstrassEmbedding K W Q).rep 1) ≠ 0) :
    weierstrassEmbedding K W
      (Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K
        (infinityAdditionVector K W x₂ y₂
          ((weierstrassEmbedding K W Q).rep 0 /
            (weierstrassEmbedding K W Q).rep 1)
          ((weierstrassEmbedding K W Q).rep 2 /
            (weierstrassEmbedding K W Q).rep 1)) hv := by
  let p := weierstrassEmbedding K W Q
  let n : Fin 3 → K := ![p.rep 0 / p.rep 1, 1, p.rep 2 / p.rep 1]
  have hn0 : n ≠ 0 := by
    intro hz
    have := congrArg (fun v : Fin 3 → K => v 1) hz
    simp [n] at this
  have hnclass : (⟦n⟧ : WeierstrassCurve.Projective.PointClass K) =
      ⟦affinePointVector K W Q⟧ := by
    apply (projectiveClass_eq_iff_mk K n (affinePointVector K W Q)
      hn0 (affinePointVector_nonzero K W Q)).2
    exact (projective_y_normalization K p hy).trans
      (affinePointVector_embedding K W Q).symm
  have hnot : ¬ n ≈ ![x₂, y₂, 1] := by
    apply WeierstrassCurve.Projective.not_equiv_of_Y_ne
    simpa [n, p] using hsep
  let P : W.toAffine.Point := .some x₂ y₂ h₂
  have hQclass :
      (WeierstrassCurve.Projective.Point.fromAffine Q).point =
        (⟦n⟧ : WeierstrassCurve.Projective.PointClass K) := by
    rw [affinePointVector_pointClass K W Q]
    exact hnclass.symm
  have hPclass :
      (WeierstrassCurve.Projective.Point.fromAffine P).point =
        (⟦![x₂, y₂, 1]⟧ : WeierstrassCurve.Projective.PointClass K) := by
    rfl
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective
  have hadd : WeierstrassCurve.Projective.Point.fromAffine (Q + P) =
      WeierstrassCurve.Projective.Point.fromAffine Q +
        WeierstrassCurve.Projective.Point.fromAffine P := by
    change e.symm (Q + P) = e.symm Q + e.symm P
    exact map_add e.symm Q P
  have hclass :
      (WeierstrassCurve.Projective.Point.fromAffine (Q + P)).point =
        (⟦infinityAdditionVector K W x₂ y₂
          (p.rep 0 / p.rep 1) (p.rep 2 / p.rep 1)⟧ :
          WeierstrassCurve.Projective.PointClass K) := by
    rw [hadd, WeierstrassCurve.Projective.Point.add_point,
      hQclass, hPclass, WeierstrassCurve.Projective.addMap_eq,
      WeierstrassCurve.Projective.add_of_not_equiv hnot]
    rfl
  rw [affinePointVector_pointClass K W (Q + P)] at hclass
  have hmk := (projectiveClass_eq_iff_mk K
    (affinePointVector K W (Q + P))
    (infinityAdditionVector K W x₂ y₂
      (p.rep 0 / p.rep 1) (p.rep 2 / p.rep 1))
    (affinePointVector_nonzero K W (Q + P)) hv).1 hclass
  exact (affinePointVector_embedding K W (Q + P)).symm.trans hmk

private theorem embedding_zero_y_chart
    (W : WeierstrassCurve K) :
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 ≠ 0 ∧
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 0 /
      (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 = 0 ∧
    (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
      (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1 = 0 := by
  change (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 ≠ 0 ∧
    (Projectivization.mk K ![(0 : K), 1, 0] _).rep 0 /
      (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 = 0 ∧
    (Projectivization.mk K ![(0 : K), 1, 0] _).rep 2 /
      (Projectivization.mk K ![(0 : K), 1, 0] _).rep 1 = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K
    ![(0 : K), 1, 0] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 1) h
      simp at this)
  rw [← hu]
  simp [Pi.smul_apply, Units.smul_def, u.ne_zero]

private theorem infinity_translation_continuousAt_zero
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (x₂ y₂ : K) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    @ContinuousAt W.toAffine.Point W.toAffine.Point
      (pointTopology K W) (pointTopology K W)
      (fun Q => Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) 0 := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
    projectiveTopology K 2
  let U : Set (Projectivization K (Fin 3 → K)) := {p | p.rep 1 ≠ 0}
  have hUopen : IsOpen U := projective_y_ne_zero_open K
  let f : U → Fin 3 → K := fun p =>
    infinityAdditionVector K W x₂ y₂
      (p.1.rep 0 / p.1.rep 1) (p.1.rep 2 / p.1.rep 1)
  have hf : Continuous f := infinityAdditionVector_chart_continuous K W x₂ y₂
  haveI : T2Space K := by
    letI : IsTopologicalDivisionRing K := inferInstance
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    refine ⟨{y : K | valuation K y < valuation K x}, ?_, ?_⟩
    · rw [IsValuativeTopology.mem_nhds_zero_iff]
      exact ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hx), by
        intro y hy
        exact hy⟩
    · simp
  let V : Set U := {p | y₂ * (p.1.rep 2 / p.1.rep 1) ≠ 1 ∧ f p 2 ≠ 0}
  have hVopen : IsOpen V := by
    have hleft : Continuous (fun p : U => y₂ * (p.1.rep 2 / p.1.rep 1)) :=
      continuous_const.mul (projective_y_coord_continuous K 2)
    have hright : Continuous (fun p : U => f p 2) :=
      (continuous_apply 2).comp hf
    exact ((isOpen_ne (x := (1 : K))).preimage hleft).inter
      ((isOpen_ne (x := (0 : K))).preimage hright)
  let T : Set W.toAffine.Point :=
    (weierstrassEmbedding K W) ⁻¹' (Subtype.val '' V)
  have hTopen : IsOpen T := by
    exact (hUopen.isOpenMap_subtype_val V hVopen).preimage continuous_induced_dom
  have hO : (0 : W.toAffine.Point) ∈ T := by
    have hz := embedding_zero_y_chart K W
    let p : U := ⟨weierstrassEmbedding K W (0 : W.toAffine.Point), hz.1⟩
    refine ⟨p, ?_, rfl⟩
    constructor
    · change y₂ *
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1) ≠ 1
      rw [hz.2.2]
      simpa using (zero_ne_one : (0 : K) ≠ 1)
    · change infinityAdditionVector K W x₂ y₂
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 0 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1)
        ((weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 2 /
          (weierstrassEmbedding K W (0 : W.toAffine.Point)).rep 1) 2 ≠ 0
      rw [hz.2.1, hz.2.2, infinityAdditionVector_at_zero]
      simp
  let lift : T → U := fun q =>
    ⟨weierstrassEmbedding K W q.1, by
      obtain ⟨p, _, hp⟩ := q.2
      exact hp ▸ p.2⟩
  have hlift : Continuous lift := by
    apply Continuous.subtype_mk
    exact (show Continuous (weierstrassEmbedding K W) from
      continuous_induced_dom).comp continuous_subtype_val
  have hliftV (q : T) : lift q ∈ V := by
    obtain ⟨p, hp, hpeq⟩ := q.2
    have heq : lift q = p := Subtype.ext hpeq.symm
    rw [heq]
    exact hp
  have hfv : Continuous (fun q : T => f (lift q)) := hf.comp hlift
  have hv (q : T) : f (lift q) ≠ 0 := by
    intro hzero
    have hz := congrArg (fun w : Fin 3 → K => w 2) hzero
    exact (hliftV q).2 (by simpa using hz)
  have hchart : Continuous (fun q : T =>
      Projectivization.mk K (f (lift q)) (hv q)) :=
    continuous_projectivization_mk K _ hv hfv
  have heq (q : T) :
      weierstrassEmbedding K W
        (q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (f (lift q)) (hv q) := by
    apply infinityAdditionVector_represents_sum K W x₂ y₂ h₂ q.1
    · exact (lift q).2
    · exact (hliftV q).1.symm
  have hcont : ContinuousOn
      (fun Q : W.toAffine.Point =>
        Q + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) T := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun q : T => weierstrassEmbedding K W
      (q.1 + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
    simpa only [heq] using hchart
  exact hcont.continuousAt (hTopen.mem_nhds hO)

private theorem residue_negY
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x y : K} (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K])
    (hny : W.toAffine.negY x y ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])) := by
  let xi : 𝒪[K] := ⟨x, hx⟩
  let yi : 𝒪[K] := ⟨y, hy⟩
  let U := W.integralModel 𝒪[K]
  have heq : U.toAffine.negY xi yi =
      (⟨W.toAffine.negY x y, hny⟩ : 𝒪[K]) := by
    apply Subtype.ext
    change -y - (algebraMap 𝒪[K] K U.a₁) * x -
      algebraMap 𝒪[K] K U.a₃ = -y - W.a₁ * x - W.a₃
    rw [show algebraMap 𝒪[K] K U.a₁ = W.a₁ from
        W.integralModel_a₁_eq 𝒪[K],
      show algebraMap 𝒪[K] K U.a₃ = W.a₃ from
        W.integralModel_a₃_eq 𝒪[K]]
  rw [← heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.negY xi yi) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.negY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] yi)
  simp [WeierstrassCurve.Affine.negY]

private theorem integral_slope_of_reduced_nonopposite_y
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hres : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) -
    (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d ≠ 0 := by
    have heq : IsLocalRing.residue 𝒪[K] d =
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
      rw [show IsLocalRing.residue 𝒪[K] d =
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
          IsLocalRing.residue 𝒪[K]
            (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
      rw [residue_negY K W hx₂ hy₂ hny]
    rw [heq]
    exact sub_ne_zero.mpr hres
  have hdu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).mp hrd
  have hdval : valuation K (y₁ - W.toAffine.negY x₂ y₂) = 1 := by
    have h := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hdu
    simpa [d] using h
  have hden : y₁ - W.toAffine.negY x₂ y₂ ≠ 0 := by
    intro heq
    have hzero : valuation K (y₁ - W.toAffine.negY x₂ y₂) = 0 := by rw [heq]; simp
    exact one_ne_zero (hdval.symm.trans hzero)
  have ha₁ : W.a₁ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    rw [← heq]
    exact U.a₁.property
  have ha₂ : W.a₂ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    rw [← heq]
    exact U.a₂.property
  have ha₄ : W.a₄ ∈ 𝒪[K] := by
    let U := W.integralModel 𝒪[K]
    have heq : (U.a₄ : K) = W.a₄ := W.integralModel_a₄_eq 𝒪[K]
    rw [← heq]
    exact U.a₄.property
  have hn : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) +
      W.a₄ - W.a₁ * y₁ ∈ 𝒪[K] := by
    exact sub_mem (add_mem (add_mem (add_mem
      (add_mem (pow_mem hx₁ _) (mul_mem hx₁ hx₂)) (pow_mem hx₂ _))
      (mul_mem ha₂ (add_mem hx₁ hx₂))) ha₄) (mul_mem ha₁ hy₁)
  rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hden]
  apply ((valuation K).mem_integer_iff _).2
  rw [map_div₀, hdval, div_one]
  exact hn

private theorem integral_slope_of_reduced_nonopposite
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]
    {x₁ x₂ y₁ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hne : ¬ (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
      IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
          (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K] := by
  by_cases hxres : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])
  · exact integral_slope_of_reduced_nonopposite_y K W hc₁ hc₂ hx₁ hy₁ hx₂ hy₂
      (fun hyres => hne ⟨hxres, hyres⟩)
  · exact integral_secant_slope_of_distinct_reduced_x K W hx₁ hy₁ hx₂ hy₂ hxres

private theorem slope_integral_of_addX_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ ℓ : K} (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hs : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K]) : ℓ ∈ 𝒪[K] := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let si : 𝒪[K] := ⟨W.toAffine.addX x₁ x₂ ℓ, hs⟩
  let a : 𝒪[K] := U.a₁
  let c : 𝒪[K] := -(U.a₂ + xi + xj + si)
  let p : Polynomial (𝒪[K]) :=
    Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c
  have hp : p.Monic := (Polynomial.isMonicOfDegree_add_add_two a c).monic
  have heval : Polynomial.aeval ℓ p = 0 := by
    have hxi : algebraMap 𝒪[K] K xi = x₁ := rfl
    have hxj : algebraMap 𝒪[K] K xj = x₂ := rfl
    have hsi : algebraMap 𝒪[K] K si = W.toAffine.addX x₁ x₂ ℓ := rfl
    have ha₁ : algebraMap 𝒪[K] K U.a₁ = W.a₁ :=
      W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : algebraMap 𝒪[K] K U.a₂ = W.a₂ :=
      W.integralModel_a₂_eq 𝒪[K]
    simp [p, a, c, hxi, hxj, hsi, ha₁, ha₂,
      WeierstrassCurve.Affine.addX]
    ring
  exact (Valuation.integer.integers (valuation K)).mem_of_integral
    ⟨p, hp, heval⟩

private theorem quotient_nonintegral_of_unit_numerator
    {n d : K} (hn : valuation K n = 1)
    (hd : valuation K d < 1) (hd0 : d ≠ 0) :
    n / d ∉ 𝒪[K] := by
  have hdpos : 0 < valuation K d := (valuation K).pos_iff.mpr hd0
  have hq : 1 < valuation K (n / d) := by
    rw [map_div₀, hn]
    exact (one_lt_div₀ hdpos).mpr hd
  exact not_le.mpr hq

private theorem smooth_add_of_nonintegral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K]) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  have hxsum : W.toAffine.addX x₁ x₂
      (W.toAffine.slope x₁ x₂ y₁ y₂) ∉ 𝒪[K] := by
    intro hsum
    exact hℓ (slope_integral_of_addX_integral K W hx₁ hx₂ hsum)
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simpa only [pointReduction, dif_neg hxsum, IsNonsingularReduced]

private theorem slope_nonintegral_of_equal_reduced_x_distinct_y
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K] := by
  have hxx : x₁ ≠ x₂ := by
    intro heq
    rcases W.toAffine.Y_eq_of_X_eq hc₁ hc₂ heq with hyy | hneg
    · exact hyr (by simpa [hyy])
    · exact hnotinv ⟨heq, hneg⟩
  let d : 𝒪[K] := (⟨x₁, hx₁⟩ : 𝒪[K]) - (⟨x₂, hx₂⟩ : 𝒪[K])
  let n : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) - (⟨y₂, hy₂⟩ : 𝒪[K])
  have hrd : IsLocalRing.residue 𝒪[K] d = 0 := by
    simpa [d, map_sub, sub_eq_zero] using hxr
  have hrn : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    simpa [n, map_sub, sub_ne_zero] using hyr
  have hdnu : ¬ IsUnit d := by
    intro hdu
    exact (IsLocalRing.residue_ne_zero_iff_isUnit d).mpr hdu hrd
  have hnunit : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hrn
  have hdval : valuation K (x₁ - x₂) < 1 := by
    have := (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hdnu
    simpa [d] using this
  have hnval : valuation K (y₁ - y₂) = 1 := by
    have := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnunit
    simpa [n] using this
  rw [W.toAffine.slope_of_X_ne hxx]
  exact quotient_nonintegral_of_unit_numerator K hnval hdval (sub_ne_zero.mpr hxx)

private theorem tangent_numerator_ne_zero_at_smooth_self_inverse
    {F : Type*} [Field F] (V : WeierstrassCurve F)
    {x y : F} (h : V.toAffine.Nonsingular x y)
    (hself : y = V.toAffine.negY x y) :
    3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ - V.a₁ * y ≠ 0 := by
  rcases ((V.toAffine.nonsingular_iff' x y).mp h).2 with hx | hy
  · intro hn
    apply hx
    linear_combination -hn
  · exfalso
    apply hy
    rw [WeierstrassCurve.Affine.negY] at hself
    linear_combination hself

private theorem smooth_add_of_equal_reduced_x_distinct_y
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  exact smooth_add_of_nonintegral_slope K W h₁ h₂ hx₁ hx₂ hnotinv
    (slope_nonintegral_of_equal_reduced_x_distinct_y K W
      h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hxr hyr hnotinv)

private theorem tangent_numerator_unit_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x y : K} (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K])))
    (hself : IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]))) :
    valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = 1 := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x, hx⟩
  let yi : 𝒪[K] := ⟨y, hy⟩
  let n : 𝒪[K] := 3 * xi ^ 2 + 2 * U.a₂ * xi + U.a₄ - U.a₁ * yi
  have hnval : (n : K) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    change 3 * x ^ 2 + 2 * (algebraMap 𝒪[K] K U.a₂) * x +
      algebraMap 𝒪[K] K U.a₄ - (algebraMap 𝒪[K] K U.a₁) * y = _
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K],
      W.integralModel_a₄_eq 𝒪[K]]
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
  have hnred0 : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    rw [hnred]
    exact tangent_numerator_ne_zero_at_smooth_self_inverse
      (W.reduction 𝒪[K]) hs hself
  have hnu : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hnred0
  rw [← hnval]
  exact ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnu

private theorem chord_numerator_unit_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hself : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))) :
    valuation K (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) = 1 := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let n : 𝒪[K] := xi ^ 2 + xi * xj + xj ^ 2 +
    U.a₂ * (xi + xj) + U.a₄ - U.a₁ * yi
  have hnval : (n : K) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁ := by
    change x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
      (algebraMap 𝒪[K] K U.a₂) * (x₁ + x₂) +
      algebraMap 𝒪[K] K U.a₄ - (algebraMap 𝒪[K] K U.a₁) * y₁ = _
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K],
      W.integralModel_a₄_eq 𝒪[K]]
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
    rw [← show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr]
    ring
  have hnred0 : IsLocalRing.residue 𝒪[K] n ≠ 0 := by
    rw [hnred]
    exact tangent_numerator_ne_zero_at_smooth_self_inverse
      (W.reduction 𝒪[K]) hs hself
  have hnu : IsUnit n := (IsLocalRing.residue_ne_zero_iff_isUnit n).mp hnred0
  rw [← hnval]
  exact ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hnu

private theorem slope_nonintegral_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K] := by
  let N : K := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
    W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
  let D : K := y₁ - W.toAffine.negY x₂ y₂
  have hself : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])) := by
    simpa only [hxr, hyr] using hopp
  have hNv : valuation K N = 1 :=
    chord_numerator_unit_of_smooth_self_inverse_reduction K W
      hx₁ hx₂ hy₁ hxr hs hself
  have hN0 : N ≠ 0 := by
    intro h
    simp [h] at hNv
  have hD0 : D ≠ 0 := by
    intro h
    exact hnotinv (tangent_pole_is_inverse_point K W hc₁ hc₂ h hN0)
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := (⟨y₁, hy₁⟩ : 𝒪[K]) -
    (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K])
  have hdr : IsLocalRing.residue 𝒪[K] d = 0 := by
    rw [show IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) -
        IsLocalRing.residue 𝒪[K]
          (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
    rw [residue_negY K W hx₂ hy₂ hny, hopp, sub_self]
  have hdnu : ¬ IsUnit d := by
    intro hdu
    exact (IsLocalRing.residue_ne_zero_iff_isUnit d).mpr hdu hdr
  have hDv : valuation K D < 1 := by
    have h := (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hdnu
    simpa [D, d] using h
  rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hD0]
  exact quotient_nonintegral_of_unit_numerator K hNv hDv hD0

private theorem smooth_add_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  exact smooth_add_of_nonintegral_slope K W h₁ h₂ hx₁ hx₂ hnotinv
    (slope_nonintegral_of_smooth_self_inverse_reduction K W
      h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hs hxr hyr hopp hnotinv)

private theorem residue_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.slope
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let yj : 𝒪[K] := ⟨y₂, hy₂⟩
  let li : 𝒪[K] := ⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩
  have hxx : x₁ ≠ x₂ := by
    intro h
    exact hxr (by simpa [h])
  have hcross : li * (xi - xj) = yi - yj := by
    apply Subtype.ext
    change W.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂
    rw [W.toAffine.slope_of_X_ne hxx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)
  have hcrossr := congrArg (IsLocalRing.residue 𝒪[K]) hcross
  have heq : IsLocalRing.residue 𝒪[K] li *
      (IsLocalRing.residue 𝒪[K] xi - IsLocalRing.residue 𝒪[K] xj) =
      IsLocalRing.residue 𝒪[K] yi - IsLocalRing.residue 𝒪[K] yj := by
    simpa only [map_mul, map_sub] using hcrossr
  rw [(W.reduction 𝒪[K]).toAffine.slope_of_X_ne hxr]
  apply (eq_div_iff (sub_ne_zero.mpr hxr)).mpr
  exact heq

private theorem add_coordinates_integral_of_slope_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hy₁ : y₁ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K]) :
    W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K] ∧
      W.toAffine.addY x₁ x₂ y₁ ℓ ∈ 𝒪[K] := by
  let U := W.integralModel 𝒪[K]
  have ha₁ : W.a₁ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₁_eq 𝒪[K]]
    exact U.a₁.property
  have ha₂ : W.a₂ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₂_eq 𝒪[K]]
    exact U.a₂.property
  have ha₃ : W.a₃ ∈ 𝒪[K] := by
    rw [← W.integralModel_a₃_eq 𝒪[K]]
    exact U.a₃.property
  have hsx : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K] := by
    change ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂ ∈ 𝒪[K]
    exact sub_mem (sub_mem (sub_mem
      (add_mem (pow_mem hℓ _) (mul_mem ha₁ hℓ)) ha₂) hx₁) hx₂
  refine ⟨hsx, ?_⟩
  change -(ℓ * (W.toAffine.addX x₁ x₂ ℓ - x₁) + y₁) -
    W.a₁ * W.toAffine.addX x₁ x₂ ℓ - W.a₃ ∈ 𝒪[K]
  exact sub_mem (sub_mem (neg_mem
    (add_mem (mul_mem hℓ (sub_mem hsx hx₁)) hy₁))
    (mul_mem ha₁ hsx)) ha₃

private theorem residue_addX_of_integral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K])
    (hsx : W.toAffine.addX x₁ x₂ ℓ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.addX
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨ℓ, hℓ⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let li : 𝒪[K] := ⟨ℓ, hℓ⟩
  have heq : (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]) =
      U.toAffine.addX xi xj li := by
    apply Subtype.ext
    change W.toAffine.addX x₁ x₂ ℓ =
      ℓ ^ 2 + (algebraMap 𝒪[K] K U.a₁) * ℓ -
        algebraMap 𝒪[K] K U.a₂ - x₁ - x₂
    rw [W.integralModel_a₁_eq 𝒪[K], W.integralModel_a₂_eq 𝒪[K]]
    rfl
  rw [heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.addX xi xj li) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.addX
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] xj)
      (IsLocalRing.residue 𝒪[K] li)
  simp [WeierstrassCurve.Affine.addX]

private theorem residue_addY_of_integral_slope
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    {x₁ x₂ y₁ ℓ : K}
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hy₁ : y₁ ∈ 𝒪[K]) (hℓ : ℓ ∈ 𝒪[K])
    (hsy : W.toAffine.addY x₁ x₂ y₁ ℓ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.addY
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨ℓ, hℓ⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let li : 𝒪[K] := ⟨ℓ, hℓ⟩
  have heq : (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K]) =
      U.toAffine.addY xi xj yi li := by
    apply Subtype.ext
    have ha₁ : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    have ha₃ : (U.a₃ : K) = W.a₃ := W.integralModel_a₃_eq 𝒪[K]
    simp [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX, xi, xj, yi, li, ha₁, ha₂, ha₃]
  rw [heq]
  change IsLocalRing.residue 𝒪[K] (U.toAffine.addY xi xj yi li) =
    (U.map (IsLocalRing.residue 𝒪[K])).toAffine.addY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] xj)
      (IsLocalRing.residue 𝒪[K] yi)
      (IsLocalRing.residue 𝒪[K] li)
  simp [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX]

private theorem smooth_add_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) ≠
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hℓ : ℓ ∈ 𝒪[K] :=
    integral_secant_slope_of_distinct_reduced_x K W hx₁ hy₁ hx₂ hy₂ hxr
  obtain ⟨hsx, hsy⟩ := add_coordinates_integral_of_slope_integral K W
    hx₁ hx₂ hy₁ hℓ
  have hresℓ := residue_slope_of_distinct_reduced_x K W
    hx₁ hy₁ hx₂ hy₂ hxr hℓ
  have hresx := residue_addX_of_integral_slope K W hx₁ hx₂ hℓ hsx
  have hresy := residue_addY_of_integral_slope K W hx₁ hx₂ hy₁ hℓ hsy
  have hbar : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K])) := by
    have hn := (W.reduction 𝒪[K]).toAffine.nonsingular_add
      hs₁ hs₂ (fun h => hxr h.1)
    rw [← hresℓ, ← hresx, ← hresy] at hn
    exact hn
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [pointReduction]
  rw [dif_pos hsx]
  exact hbar

private theorem residue_slope_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    {x₁ y₁ x₂ y₂ : K}
    (hc₁ : W.toAffine.Equation x₁ y₁)
    (hc₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∈ 𝒪[K]) :
    IsLocalRing.residue 𝒪[K]
      (⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.slope
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
  let U := W.integralModel 𝒪[K]
  let xi : 𝒪[K] := ⟨x₁, hx₁⟩
  let xj : 𝒪[K] := ⟨x₂, hx₂⟩
  let yi : 𝒪[K] := ⟨y₁, hy₁⟩
  let yj : 𝒪[K] := ⟨y₂, hy₂⟩
  let li : 𝒪[K] := ⟨W.toAffine.slope x₁ x₂ y₁ y₂, hℓ⟩
  have hny : W.toAffine.negY x₂ y₂ ∈ 𝒪[K] :=
    y_mem_integer_of_x_mem_integer K W
      ((W.toAffine.equation_neg x₂ y₂).mpr hc₂) hx₂
  let d : 𝒪[K] := yi - ⟨W.toAffine.negY x₂ y₂, hny⟩
  let n : 𝒪[K] := xi ^ 2 + xi * xj + xj ^ 2 +
    U.a₂ * (xi + xj) + U.a₄ - U.a₁ * yi
  have hdred : IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] yi -
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] xj)
          (IsLocalRing.residue 𝒪[K] yj) := by
    rw [show IsLocalRing.residue 𝒪[K] d =
      IsLocalRing.residue 𝒪[K] yi -
        IsLocalRing.residue 𝒪[K]
          (⟨W.toAffine.negY x₂ y₂, hny⟩ : 𝒪[K]) from map_sub _ _ _]
    rw [residue_negY K W hx₂ hy₂ hny]
  have hd0 : y₁ - W.toAffine.negY x₂ y₂ ≠ 0 := by
    intro h
    have hd : d = 0 := Subtype.ext h
    have hzero : IsLocalRing.residue 𝒪[K] d = 0 := by rw [hd]; simp
    rw [hdred] at hzero
    exact hnotopp (sub_eq_zero.mp hzero)
  have hcross : li * d = n := by
    apply Subtype.ext
    have ha₁ : (U.a₁ : K) = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
    have ha₂ : (U.a₂ : K) = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
    have ha₄ : (U.a₄ : K) = W.a₄ := W.integralModel_a₄_eq 𝒪[K]
    change W.toAffine.slope x₁ x₂ y₁ y₂ *
      (y₁ - W.toAffine.negY x₂ y₂) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 +
        (U.a₂ : K) * (x₁ + x₂) + U.a₄ - U.a₁ * y₁
    rw [ha₁, ha₂, ha₄]
    rw [slope_eq_div_of_nonopposite K W hc₁ hc₂ hd0]
    exact div_mul_cancel₀ _ hd0
  have hcrossr := congrArg (IsLocalRing.residue 𝒪[K]) hcross
  have hnred : IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    change IsLocalRing.residue 𝒪[K] n =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (U.map (IsLocalRing.residue 𝒪[K])).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (U.map (IsLocalRing.residue 𝒪[K])).a₄ -
      (U.map (IsLocalRing.residue 𝒪[K])).a₁ *
        IsLocalRing.residue 𝒪[K] yi
    simp [n, map_ofNat]
    rw [← show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr]
    ring
  have hneg : (W.reduction 𝒪[K]).toAffine.negY
      (IsLocalRing.residue 𝒪[K] xi)
      (IsLocalRing.residue 𝒪[K] yi) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] xj)
        (IsLocalRing.residue 𝒪[K] yj) := by
    rw [show IsLocalRing.residue 𝒪[K] xi =
      IsLocalRing.residue 𝒪[K] xj from hxr,
      show IsLocalRing.residue 𝒪[K] yi =
        IsLocalRing.residue 𝒪[K] yj from hyr]
  have hselfne : IsLocalRing.residue 𝒪[K] yi ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] xi)
        (IsLocalRing.residue 𝒪[K] yi) := by
    rw [hneg]
    exact hnotopp
  rw [(W.reduction 𝒪[K]).toAffine.slope_of_Y_ne hxr hnotopp]
  apply (eq_div_iff (sub_ne_zero.mpr hselfne)).mpr
  have heq : IsLocalRing.residue 𝒪[K] li *
      (IsLocalRing.residue 𝒪[K] yi -
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] xi)
          (IsLocalRing.residue 𝒪[K] yi)) =
      3 * (IsLocalRing.residue 𝒪[K] xi) ^ 2 +
      2 * (W.reduction 𝒪[K]).a₂ *
        IsLocalRing.residue 𝒪[K] xi +
      (W.reduction 𝒪[K]).a₄ -
      (W.reduction 𝒪[K]).a₁ *
        IsLocalRing.residue 𝒪[K] yi := by
    rw [map_mul, hdred, hnred] at hcrossr
    rw [← hneg] at hcrossr
    exact hcrossr
  exact heq

private theorem smooth_add_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    (hnotopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) ≠
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hℓ : ℓ ∈ 𝒪[K] :=
    integral_slope_of_reduced_nonopposite_y K W h₁.1 h₂.1
      hx₁ hy₁ hx₂ hy₂ hnotopp
  obtain ⟨hsx, hsy⟩ := add_coordinates_integral_of_slope_integral K W
    hx₁ hx₂ hy₁ hℓ
  have hresℓ := residue_slope_of_equal_reduced_point_nonselfinverse K W
    h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hxr hyr hnotopp hℓ
  have hresx := residue_addX_of_integral_slope K W hx₁ hx₂ hℓ hsx
  have hresy := residue_addY_of_integral_slope K W hx₁ hx₂ hy₁ hℓ hsy
  have hbar : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addX x₁ x₂ ℓ, hsx⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K]
        (⟨W.toAffine.addY x₁ x₂ y₁ ℓ, hsy⟩ : 𝒪[K])) := by
    have hn := (W.reduction 𝒪[K]).toAffine.nonsingular_add
      hs₁ hs₂ (fun h => hnotopp h.2)
    rw [← hresℓ, ← hresx, ← hresy] at hn
    exact hn
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simp only [pointReduction]
  rw [dif_pos hsx]
  exact hbar

private theorem smooth_add_of_integral_inputs
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  classical
  by_cases hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])
  · by_cases hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])
    · by_cases hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
      · exact smooth_add_of_smooth_self_inverse_reduction K W
          h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hxr hyr hopp hnotinv
      · exact smooth_add_of_equal_reduced_point_nonselfinverse K W
          h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hyr hopp hnotinv
    · exact smooth_add_of_equal_reduced_x_distinct_y K W
        h₁ h₂ hx₁ hy₁ hx₂ hy₂ hxr hyr hnotinv
  · exact smooth_add_of_distinct_reduced_x K W
      h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hnotinv

private theorem infinityAdditionVector_integral_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    (x₂ y₂ u v : K)
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hu : u ∈ 𝒪[K]) (hv : v ∈ 𝒪[K])
    (hur : IsLocalRing.residue 𝒪[K] (⟨u, hu⟩ : 𝒪[K]) = 0)
    (hvr : IsLocalRing.residue 𝒪[K] (⟨v, hv⟩ : 𝒪[K]) = 0) :
    ∃ f : Fin 3 → 𝒪[K],
      (∀ i, (f i : K) = infinityAdditionVector K W x₂ y₂ u v i) ∧
      (∀ i, IsLocalRing.residue 𝒪[K] (f i) =
        (![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
            IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1] :
          Fin 3 → 𝓀[K]) i) := by
  let U := W.integralModel 𝒪[K]
  let P : Fin 3 → 𝒪[K] := ![⟨u, hu⟩, 1, ⟨v, hv⟩]
  let Q : Fin 3 → 𝒪[K] := ![⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, 1]
  let f : Fin 3 → 𝒪[K] := U.toProjective.addXYZ P Q
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hmap := WeierstrassCurve.Projective.map_addXYZ
      (W' := U) (f := algebraMap 𝒪[K] K) (P := P) (Q := Q)
    have hmodel : U.map (algebraMap 𝒪[K] K) = W :=
      W.baseChange_integralModel_eq 𝒪[K]
    have hi := congrFun hmap i
    simpa [f, P, Q, infinityAdditionVector, hmodel] using hi.symm
  · intro i
    have hmap := WeierstrassCurve.Projective.map_addXYZ
      (W' := U) (f := IsLocalRing.residue 𝒪[K]) (P := P) (Q := Q)
    have hP : (IsLocalRing.residue 𝒪[K] ∘ P) =
        ![(0 : 𝓀[K]), 1, 0] := by
      ext j
      fin_cases j <;> simp [P, hur, hvr]
    have hQ : (IsLocalRing.residue 𝒪[K] ∘ Q) =
        ![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
          IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1] := by
      ext j
      fin_cases j <;> simp [Q]
    have heq : (U.map (IsLocalRing.residue 𝒪[K])).toProjective.Equation
        ![(0 : 𝓀[K]), 1, 0] :=
      (U.map (IsLocalRing.residue 𝒪[K])).toProjective.equation_zero
    have hzero := (U.map (IsLocalRing.residue 𝒪[K])).toProjective.addXYZ_of_Z_eq_zero_left
      (P := ![(0 : 𝓀[K]), 1, 0])
      (Q := ![IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]), 1])
      heq (by simp)
    have hi := congrFun hmap.symm i
    rw [hP, hQ, hzero] at hi
    simpa [Function.comp_apply, f, Pi.smul_apply] using hi

private theorem projective_integral_vector_affine_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic]
    (R : W.toAffine.Point) (f : Fin 3 → 𝒪[K])
    (hfz : IsLocalRing.residue 𝒪[K] (f 2) = 1)
    (hfnz : (fun i => (f i : K)) ≠ (0 : Fin 3 → K))
    (hmk : weierstrassEmbedding K W R =
      Projectivization.mk K (fun i => (f i : K)) hfnz) :
    ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
      R = .some x y h ∧
      ∃ (hx : x ∈ 𝒪[K]) (hy : y ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (f 0) ∧
        IsLocalRing.residue 𝒪[K] (⟨y, hy⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (f 1) := by
  have hfunit : IsUnit (f 2) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (f 2)).mp (by
      rw [hfz]
      exact one_ne_zero)
  have hfv : valuation K (f 2 : K) = 1 :=
    ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hfunit
  have hf2 : (f 2 : K) ≠ 0 := by
    intro h
    simp [h] at hfv
  cases R with
  | zero =>
    change Projectivization.mk K ![(0 : K), 1, 0] _ =
      Projectivization.mk K (fun i => (f i : K)) hfnz at hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hmk
    have hz := congrArg (fun w : Fin 3 → K => w 2) ha
    have hy := congrArg (fun w : Fin 3 → K => w 1) ha
    change a * (f 2 : K) = 0 at hz
    change a * (f 1 : K) = 1 at hy
    have ha0 : a = 0 := (mul_eq_zero.mp hz).resolve_right hf2
    simp [ha0] at hy
  | some x y h =>
    change Projectivization.mk K ![x, y, 1] _ =
      Projectivization.mk K (fun i => (f i : K)) hfnz at hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hmk
    have hax := congrArg (fun w : Fin 3 → K => w 0) ha
    have hay := congrArg (fun w : Fin 3 → K => w 1) ha
    have haz := congrArg (fun w : Fin 3 → K => w 2) ha
    change a * (f 0 : K) = x at hax
    change a * (f 1 : K) = y at hay
    change a * (f 2 : K) = 1 at haz
    have hmx : x * (f 2 : K) = f 0 := by
      calc
        x * (f 2 : K) = (a * (f 0 : K)) * (f 2 : K) := by rw [hax]
        _ = (f 0 : K) * (a * (f 2 : K)) := by ring
        _ = f 0 := by rw [haz]; ring
    have hmy : y * (f 2 : K) = f 1 := by
      calc
        y * (f 2 : K) = (a * (f 1 : K)) * (f 2 : K) := by rw [hay]
        _ = (f 1 : K) * (a * (f 2 : K)) := by ring
        _ = f 1 := by rw [haz]; ring
    have hxi : x ∈ 𝒪[K] := by
      apply ((valuation K).mem_integer_iff x).2
      have heq := congrArg (valuation K) hmx
      rw [map_mul, hfv, mul_one] at heq
      rw [heq]
      exact (f 0).property
    have hyi : y ∈ 𝒪[K] := by
      apply ((valuation K).mem_integer_iff y).2
      have heq := congrArg (valuation K) hmy
      rw [map_mul, hfv, mul_one] at heq
      rw [heq]
      exact (f 1).property
    have hxred : IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (f 0) := by
      have heq : (⟨x, hxi⟩ : 𝒪[K]) * f 2 = f 0 := Subtype.ext hmx
      have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
      simpa [map_mul, hfz] using hr
    have hyred : IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (f 1) := by
      have heq : (⟨y, hyi⟩ : 𝒪[K]) * f 2 = f 1 := Subtype.ext hmy
      have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
      simpa [map_mul, hfz] using hr
    exact ⟨x, y, h, rfl, hxi, hyi, hxred, hyred⟩

private theorem embedding_some_y_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x y : K) (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (weierstrassEmbedding K W (.some x y h)).rep 1 ≠ 0 ∧
      (weierstrassEmbedding K W (.some x y h)).rep 0 /
        (weierstrassEmbedding K W (.some x y h)).rep 1 = x / y ∧
      (weierstrassEmbedding K W (.some x y h)).rep 2 /
        (weierstrassEmbedding K W (.some x y h)).rep 1 = 1 / y := by
  obtain ⟨a, ha⟩ :=
    Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] (by
      intro hz
      have := congrArg (fun v : Fin 3 → K => v 2) hz
      simp at this)
  change (Projectivization.mk K ![x, y, 1] _).rep 1 ≠ 0 ∧
    (Projectivization.mk K ![x, y, 1] _).rep 0 /
      (Projectivization.mk K ![x, y, 1] _).rep 1 = x / y ∧
    (Projectivization.mk K ![x, y, 1] _).rep 2 /
      (Projectivization.mk K ![x, y, 1] _).rep 1 = 1 / y
  rw [← ha]
  simp [Pi.smul_apply, Units.smul_def, mul_div_mul_left, a.ne_zero, hy]
    <;> field_simp [a.ne_zero, hy]

private theorem add_nonintegral_left_integral_right_coordinates
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∉ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K]) :
    ∃ (xs ys : K) (hs : W.toAffine.Nonsingular xs ys),
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          WeierstrassCurve.Affine.Point.some xs ys hs ∧
      ∃ (hxs : xs ∈ 𝒪[K]) (hys : ys ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] (⟨xs, hxs⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
        IsLocalRing.residue 𝒪[K] (⟨ys, hys⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]) := by
  obtain ⟨hy₁, hui, hvi, hur, hvr⟩ :=
    nonintegral_x_normalized_coordinates K W h₁.1 hx₁
  let u := x₁ / y₁
  let v := 1 / y₁
  obtain ⟨f, hfK, hfR⟩ := infinityAdditionVector_integral_reduction K W
    x₂ y₂ u v hx₂ hy₂ hui hvi hur hvr
  have hfz : IsLocalRing.residue 𝒪[K] (f 2) = 1 := by
    simpa using hfR 2
  have hfunit : IsUnit (f 2) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (f 2)).mp (by
      rw [hfz]
      exact one_ne_zero)
  have hf2 : (f 2 : K) ≠ 0 := by
    have hv := ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one).mp hfunit
    intro h
    have hz : valuation K (f 2 : K) = 0 := by rw [h]; simp
    exact one_ne_zero (hv.symm.trans hz)
  have hfnz : (fun i => (f i : K)) ≠ (0 : Fin 3 → K) := by
    intro hz
    exact hf2 (by simpa using congrArg (fun g : Fin 3 → K => g 2) hz)
  have hp := embedding_some_y_coordinates K W x₁ y₁ h₁ hy₁
  have hsep : 1 ≠ y₂ * v := by
    intro h
    have heq : (1 : 𝒪[K]) = (⟨y₂, hy₂⟩ : 𝒪[K]) *
        (⟨v, hvi⟩ : 𝒪[K]) := Subtype.ext h
    have hr := congrArg (IsLocalRing.residue 𝒪[K]) heq
    rw [map_mul, hvr, mul_zero] at hr
    simpa using hr
  have hvec : infinityAdditionVector K W x₂ y₂ u v ≠ 0 := by
    intro hz
    apply hfnz
    funext i
    exact (hfK i).trans (congrFun hz i)
  have hsumvec := infinityAdditionVector_represents_sum K W x₂ y₂ h₂
    (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)
    hp.1
    (by simpa only [hp.2.2] using hsep)
    (by simpa only [hp.2.1, hp.2.2] using hvec)
  have hmk : weierstrassEmbedding K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      Projectivization.mk K (fun i => (f i : K)) hfnz := by
    simp only [hp.2.1, hp.2.2] at hsumvec
    calc
      _ = Projectivization.mk K
          (infinityAdditionVector K W x₂ y₂ u v) hvec := hsumvec
      _ = Projectivization.mk K (fun i => (f i : K)) hfnz := by
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨1, ?_⟩
        ext i
        simp [Pi.smul_apply, hfK i]
  obtain ⟨xs, ys, hs, heq, hxs, hys, hrx, hry⟩ :=
    projective_integral_vector_affine_coordinates K W _ f hfz hfnz hmk
  have hfx : IsLocalRing.residue 𝒪[K] (f 0) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) := by
    simpa using hfR 0
  have hfy : IsLocalRing.residue 𝒪[K] (f 1) =
      IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]) := by
    simpa using hfR 1
  exact ⟨xs, ys, hs, heq, hxs, hys, hrx.trans hfx, hry.trans hfy⟩

private theorem smooth_add_nonintegral_left_integral_right
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∉ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :
    IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) := by
  obtain ⟨xs, ys, hs, heq, hxs, hys, hrx, hry⟩ :=
    add_nonintegral_left_integral_right_coordinates K W h₁ h₂ hx₁ hx₂ hy₂
  have hsred : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨xs, hxs⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨ys, hys⟩ : 𝒪[K])) := by
    rw [hrx, hry]
    exact hs₂
  rw [heq]
  simpa [pointReduction, hxs, IsNonsingularReduced] using hsred

private theorem smooth_reduction_add
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (P Q : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P))
    (hQ : IsNonsingularReduced K W (pointReduction K W Q)) :
    IsNonsingularReduced K W (pointReduction K W (P + Q)) := by
  cases P with
  | zero => simpa using hQ
  | some x y hx =>
    cases Q with
    | zero => simpa using hP
    | some x' y' hy =>
      by_cases hInv : x = x' ∧ y = W.toAffine.negY x' y'
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hInv.1 hInv.2]
        simp [pointReduction, IsNonsingularReduced]
      · by_cases hxi : x ∈ 𝒪[K]
        · by_cases hxj : x' ∈ 𝒪[K]
          · have hyi : y ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hx.1 hxi
            have hyj : y' ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hy.1 hxj
            have hsi : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxi, IsNonsingularReduced] using hP
            have hsj : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxj, IsNonsingularReduced] using hQ
            exact smooth_add_of_integral_inputs K W hx hy
              hxi hyi hxj hyj hsi hsj hInv
          · have hyi : y ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hx.1 hxi
            have hsi : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxi, IsNonsingularReduced] using hP
            have hswap := smooth_add_nonintegral_left_integral_right K W
              hy hx hxj hxi hyi hsi
            simpa only [add_comm] using hswap
        · by_cases hxj : x' ∈ 𝒪[K]
          · have hyj : y' ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W hy.1 hxj
            have hsj : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxj, IsNonsingularReduced] using hQ
            exact smooth_add_nonintegral_left_integral_right K W
              hx hy hxi hxj hyj hsj
          · let yn := W.toAffine.negY x y
            have hn : W.toAffine.Nonsingular x yn :=
              (W.toAffine.nonsingular_neg x y).mpr hx
            let P : W.toAffine.Point := .some x y hx
            let Q : W.toAffine.Point := .some x' y' hy
            let R : W.toAffine.Point := P + Q
            have hneg : -P = .some x yn hn := by
              simp [P, yn, WeierstrassCurve.Affine.Point.neg_some]
            have hrecover : (.some x yn hn : W.toAffine.Point) + R = Q := by
              rw [← hneg]
              simp [R]
            cases hR : R with
            | zero =>
              have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy = 0 := by
                simpa [R, P, Q] using hR
              rw [hsum]
              simp [pointReduction, IsNonsingularReduced]
            | some xr yr hr =>
              by_cases hxr : xr ∈ 𝒪[K]
              · have hyr : yr ∈ 𝒪[K] :=
                  y_mem_integer_of_x_mem_integer K W hr.1 hxr
                obtain ⟨xs, ys, hs, heq, hxs, hys, _, _⟩ :=
                  add_nonintegral_left_integral_right_coordinates K W
                    hn hr hxi hxr hyr
                have hq : (.some x' y' hy : W.toAffine.Point) =
                    .some xs ys hs := by
                  calc
                    _ = (.some x yn hn : W.toAffine.Point) + R := hrecover.symm
                    _ = (.some x yn hn : W.toAffine.Point) + .some xr yr hr := by rw [hR]
                    _ = .some xs ys hs := heq
                have hxx : x' = xs := by
                  simpa using congrArg (fun p : W.toAffine.Point =>
                    match p with
                    | .zero => (0 : K)
                    | .some xx _ _ => xx) hq
                exact False.elim (hxj (hxx ▸ hxs))
              · have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy =
                    .some xr yr hr := by
                  simpa [R, P, Q] using hR
                rw [hsum]
                simp [pointReduction, hxr, IsNonsingularReduced]

private theorem smooth_reduction_of_good
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]
    [(W.reduction 𝒪[K]).IsElliptic]
    (P : W.toAffine.Point) :
    IsNonsingularReduced K W (pointReduction K W P) := by
  cases h : pointReduction K W P with
  | none => simp [h, IsNonsingularReduced]
  | some xy =>
    change (W.reduction 𝒪[K]).toAffine.Nonsingular xy.1.1 xy.1.2
    exact ((W.reduction 𝒪[K]).toAffine.equation_iff_nonsingular).mp xy.2

/-- Exercise 7.6(b): the point set of a minimal Weierstrass model is compact
in its projective subspace topology, and translations are continuous. -/
theorem ex_7_6_b (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    @CompactSpace W.toAffine.Point (pointTopology K W) ∧
      ∀ P : W.toAffine.Point,
        @Continuous _ _ (pointTopology K W) (pointTopology K W)
          (fun Q : W.toAffine.Point => Q + P) := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  refine ⟨weierstrassPoint_compact K W, ?_⟩
  intro P
  cases P with
  | zero =>
    change Continuous (fun Q : W.toAffine.Point => Q + (0 : W.toAffine.Point))
    simpa only [add_zero] using
      (continuous_id : Continuous (id : W.toAffine.Point → _))
  | some x y h =>
    letI : TopologicalSpace (Projectivization K (Fin 3 → K)) :=
      projectiveTopology K 2
    apply continuous_iff_continuousAt.mpr
    intro Q
    cases Q with
    | zero =>
      exact infinity_translation_continuousAt_zero K W x y h
    | some x' y' h' =>
      have hopen : IsOpen
          {Q : W.toAffine.Point |
            (weierstrassEmbedding K W Q).rep 2 ≠ 0} :=
        (projective_z_ne_zero_open K).preimage
          (show Continuous (weierstrassEmbedding K W) from
            continuous_induced_dom)
      exact (translation_continuousOn_affine_points K W x y h).continuousAt
        (hopen.mem_nhds (embedding_some_xy K W x' y' h').1)

/-- Exercise 7.6(c): points with nonsingular reduction form an open subset
for the canonical projective topology. -/
theorem ex_7_6_c (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] :
    @IsOpen W.toAffine.Point (pointTopology K W)
      {P | IsNonsingularReduced K W (pointReduction K W P)} := by
  exact smooth_reduction_open_of_affine_branch K W
    (point_affine_branch_open K W)

/-- Exercise 7.6(d): the quotient by the subgroup of points with nonsingular
reduction is finite. The existence and closure of that concrete subgroup are
part of the conclusion. -/
theorem ex_7_6_d (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] :
    ∃ E₀ : AddSubgroup W.toAffine.Point,
      (∀ P : W.toAffine.Point,
        P ∈ E₀ ↔ IsNonsingularReduced K W (pointReduction K W P)) ∧
      Finite (W.toAffine.Point ⧸ E₀) := by
  by_cases hgood : (W.reduction 𝒪[K]).IsElliptic
  · letI : (W.reduction 𝒪[K]).IsElliptic := hgood
    refine ⟨⊤, ?_, inferInstance⟩
    intro P
    simp [smooth_reduction_of_good K W P]
  ·
    let E₀ : AddSubgroup W.toAffine.Point := {
      carrier := {P | IsNonsingularReduced K W (pointReduction K W P)}
      zero_mem' := by simp [pointReduction, IsNonsingularReduced]
      add_mem' := by
        intro P Q hP hQ
        exact smooth_reduction_add K W P Q hP hQ
      neg_mem' := by
        intro P hP
        exact smooth_reduction_neg K W P hP }
    refine ⟨E₀, ?_, ?_⟩
    · intro P
      rfl
    · exact finite_quotient_of_open_smooth K W E₀
        (show @IsOpen W.toAffine.Point (pointTopology K W) (E₀ : Set _) from
          ex_7_6_c K W)
        (ex_7_6_b K W).2

#print axioms ex_7_6_a
#print axioms ex_7_6_b
#print axioms ex_7_6_c
#print axioms ex_7_6_d
end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P203
end

/- Inlined verified source: .workspace/tmp/NT0220CompleteAdicEquiv.lean -/
section

noncomputable section
open IsDedekindDomain UniformSpace
open scoped WithZero

namespace NT0220CompleteAdicEquiv

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Valued K Γ] [CompleteSpace K] [IsDiscreteValuationRing (Valued.integer K)]

abbrev maximalPrime : HeightOneSpectrum (Valued.integer K) :=
  IsDiscreteValuationRing.maximalIdeal (Valued.integer K)

omit [CompleteSpace K] in
theorem maximalPrime_valuation_equiv :
    ((maximalPrime (K := K)).valuation K).IsEquiv (Valued.v : Valuation K Γ) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact a.property
  · intro hx
    let a : Valued.integer K := ⟨x, hx⟩
    change (maximalPrime (K := K)).valuation K (algebraMap (Valued.integer K) K a) ≤ 1
    exact (maximalPrime (K := K)).valuation_le_one a

/-- A complete valued field with discrete valuation ring is already its
maximal-ideal adic completion. This is a proof-only transport, not a new
benchmark assumption. -/
def ringEquivAdicCompletion : K ≃+* (maximalPrime (K := K)).adicCompletion K := by
  let v := (maximalPrime (K := K)).valuation K
  let e : WithVal v ≃ᵤ K := WithVal.uniformEquiv rfl maximalPrime_valuation_equiv
  haveI : CompleteSpace (WithVal v) := e.completeSpace_iff.mpr inferInstance
  let c : WithVal v →+* Completion (WithVal v) := Completion.coeRingHom
  have hc : Function.Bijective c := by
    refine ⟨Completion.coe_injective _, ?_⟩
    intro z
    have hz : z ∈ closure (Set.range c) := Completion.denseRange_coe z
    have hclosed : IsClosed (Set.range c) :=
      (Completion.isUniformEmbedding_coe (WithVal v)).isClosedEmbedding.isClosed_range
    rw [hclosed.closure_eq] at hz
    exact hz
  exact (WithVal.equiv v).symm.trans (RingEquiv.ofBijective c hc)

theorem ringEquivAdicCompletion_apply (x : K) :
    ringEquivAdicCompletion x = algebraMap K ((maximalPrime (K := K)).adicCompletion K) x := rfl

end NT0220CompleteAdicEquiv
#print axioms NT0220CompleteAdicEquiv.ringEquivAdicCompletion
end

/- Inlined verified source: .workspace/tmp/NT0220PointEquiv.lean -/
section
noncomputable section
namespace NT0220PointEquiv
variable {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L]

/-- An actual field isomorphism induces an additive equivalence on curve points. -/
def mapEquiv (e : F ≃+* L) (W : WeierstrassCurve F) :
    W.toAffine.Point ≃+ (W.map e.toRingHom).toAffine.Point := by
  classical
  letI : Algebra F L := e.toRingHom.toAlgebra
  let f : W.toAffine.Point →+ (W.map e.toRingHom).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId F L)
  apply AddEquiv.ofBijective f
  refine ⟨WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId F L), ?_⟩
  intro P
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
      let a := e.symm x
      let b := e.symm y
      have hbase : W.toAffine.Nonsingular a b := by
        apply (WeierstrassCurve.Affine.map_nonsingular (f := e.toRingHom) a b e.injective).mp
        simpa [a, b] using h
      refine ⟨.some a b hbase, ?_⟩
      change WeierstrassCurve.Affine.Point.some (e a) (e b) _ = _
      simp only [a, b, RingEquiv.apply_symm_apply]
      rfl
end NT0220PointEquiv
#print axioms NT0220PointEquiv.mapEquiv
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteLocalStructures.lean -/
section

noncomputable section
open scoped Valued NormedField NNReal
namespace NT0220FiniteLocalStructures

/-- Structures for a genuine finite extension of Q_l, using its spectral norm. -/
theorem finite_local (l : ℕ) [Fact l.Prime] (F : Type*) [Field F]
    [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F] :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
    letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
    letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
    IsNonarchimedeanLocalField F := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  haveI : LocallyCompactSpace F :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[l] F
  letI : Valued F ℝ≥0 := NormedField.toValued
  letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
  letI : (NormedField.valuation (K := F)).Compatible :=
    Valuation.Compatible.ofValuation _
  haveI : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := F))).mpr inferInstance
  haveI : IsValuativeTopology F := by
    apply IsValuativeTopology.of_zero
    intro s
    simpa only [sub_zero] using
      (Valued.mem_nhds_zero (R := F) (Γ₀ := ℝ≥0) (s := s)).trans
        (by simpa only [sub_zero] using
          (Valuation.exists_setOf_restrict_le_iff
            (NormedField.valuation (K := F)) 0 s))
  exact {}

/-- The actual norm integer ring in a finite p-adic field is complete DVR with finite residue. -/
theorem finite_integer_data (l : ℕ) [Fact l.Prime] (F : Type*) [Field F]
    [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F] :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
    letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
    letI : Valued F ℝ≥0 := NormedField.toValued
    CompleteSpace F ∧ IsDiscreteValuationRing (Valued.integer F) ∧
      Finite (IsLocalRing.ResidueField (Valued.integer F)) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : Valued F ℝ≥0 := NormedField.toValued
  haveI : LocallyCompactSpace F :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[l] F
  haveI : Valuation.RankOne (Valued.v : Valuation F ℝ≥0) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  let nF : NontriviallyNormedField F := Valued.toNontriviallyNormedField F ℝ≥0
  have hP : @ProperSpace F nF.toNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing.toPseudoMetricSpace := by
    letI : NontriviallyNormedField F := nF
    exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mp hP

end NT0220FiniteLocalStructures
#print axioms NT0220FiniteLocalStructures.finite_local

#print axioms NT0220FiniteLocalStructures.finite_integer_data
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteLocalStructure.lean -/
section

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

noncomputable def spectralNormedField : NontriviallyNormedField F :=
  spectralNorm.nontriviallyNormedField ℚ_[l] F

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

noncomputable def localValuation : Valuation F NNReal := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  exact NormedField.valuation

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

noncomputable def localValued : Valued F NNReal := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  exact NormedField.toValued

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

noncomputable def localValuativeRel : ValuativeRel F :=
  ValuativeRel.ofValuation (localValuation l F)

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

theorem locallyCompact : letI : NormedField F := spectralNorm.normedField ℚ_[l] F
    LocallyCompactSpace F := by
  letI : NormedField F := spectralNorm.normedField ℚ_[l] F
  letI : NormedSpace ℚ_[l] F := spectralNorm.normedSpace ℚ_[l] F
  letI : ProperSpace F := FiniteDimensional.proper ℚ_[l] F
  infer_instance

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

end NT0220FiniteLocalStructure

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

theorem spectral_integer_compact_direct :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : IsUltrametricDist F :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
          isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
    letI : Valued F NNReal := NormedField.toValued
    CompactSpace (Valued.integer F) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  letI : Valued F NNReal := NormedField.toValued
  letI : NormedSpace ℚ_[l] F := spectralNorm.normedSpace ℚ_[l] F
  have hproper : ProperSpace F := FiniteDimensional.proper ℚ_[l] F
  have hc : IsCompact (Metric.closedBall (0 : F) 1) := hproper.isCompact_closedBall _ _
  have heq : { x : F | x ∈ Valued.integer F } = Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1
    exact NNReal.coe_le_coe
  have : IsCompact { x : F | x ∈ Valued.integer F } := heq ▸ hc
  exact isCompact_iff_compactSpace.mp (by simpa only [Subtype.isCompact_iff] using this)

end NT0220FiniteLocalStructure

#print axioms NT0220FiniteLocalStructure.spectral_integer_compact_direct

namespace NT0220FiniteLocalStructure

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

theorem spectral_integer_isDVR_and_finite_residue :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : IsUltrametricDist F :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
          isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
    letI : Valued F NNReal := NormedField.toValued
    IsDiscreteValuationRing (Valued.integer F) ∧
      Finite (IsLocalRing.ResidueField (Valued.integer F)) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  letI : Valued F NNReal := NormedField.toValued
  letI : CompactSpace (Valued.integer F) := spectral_integer_compact_direct l F
  letI : (Valued.v : Valuation F NNReal).RankOne := by
    change (NormedField.valuation (K := F)).RankOne
    infer_instance
  obtain ⟨_, hdvr, hfin⟩ :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F) (Γ₀ := NNReal)).mp inferInstance
  exact ⟨hdvr, hfin⟩

end NT0220FiniteLocalStructure
#print axioms NT0220FiniteLocalStructure.spectral_integer_isDVR_and_finite_residue

namespace NT0220FiniteLocalStructure

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

theorem p_unit_spectral_integer (hlp : l ≠ p) :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : IsUltrametricDist F :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
          isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
    letI : Valued F NNReal := NormedField.toValued
    IsUnit (p : Valued.integer F) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  letI : Valued F NNReal := NormedField.toValued
  have hcop : l.Coprime p := (Fact.out : l.Prime).coprime_iff_not_dvd.mpr (by
    intro hd; exact hlp ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd |>.resolve_left (Fact.out : l.Prime).ne_one))
  have hnorm : ‖(p : F)‖ = 1 := by
    change spectralNorm ℚ_[l] F (p : F) = 1
    rw [show (p : F) = algebraMap ℚ_[l] F (p : ℚ_[l]) by simp]
    rw [spectralNorm_extends]
    exact (Padic.norm_natCast_eq_one_iff (p := l)).mpr hcop
  apply (Valuation.integer.integers (v := (Valued.v : Valuation F NNReal))).isUnit_of_one'
  change ‖(p : F)‖₊ = 1
  exact NNReal.coe_injective (by simpa using hnorm)

end NT0220FiniteLocalStructure
#print axioms NT0220FiniteLocalStructure.p_unit_spectral_integer
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteCompletionBridge.lean -/
section

namespace NT0220FiniteCompletionBridge

variable (l : ℕ) [Fact l.Prime]
  (F : Type*) [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]

noncomputable def spectralCompletionEquiv :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : IsUltrametricDist F :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
          isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
    letI : Valued F NNReal := NormedField.toValued
    letI : IsDiscreteValuationRing (Valued.integer F) :=
      (NT0220FiniteLocalStructure.spectral_integer_isDVR_and_finite_residue l F).1
    F ≃+* (NT0220CompleteAdicEquiv.maximalPrime
      (K := F)).adicCompletion F := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (by simpa only [show (norm : F → ℝ) = spectralNorm ℚ_[l] F from rfl] using
        isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := F))
  letI : Valued F NNReal := NormedField.toValued
  letI : IsDiscreteValuationRing (Valued.integer F) :=
    (NT0220FiniteLocalStructure.spectral_integer_isDVR_and_finite_residue l F).1
  letI : NormedSpace ℚ_[l] F := spectralNorm.normedSpace ℚ_[l] F
  letI : CompleteSpace F := spectralNorm.completeSpace ℚ_[l] F
  exact NT0220CompleteAdicEquiv.ringEquivAdicCompletion

end NT0220FiniteCompletionBridge
#print axioms NT0220FiniteCompletionBridge.spectralCompletionEquiv
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteAdicResidue.lean -/
section

namespace NT0220FiniteAdicResidue

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [IsLocalRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R)

theorem finiteQuotient [Finite (IsLocalRing.ResidueField R)]
    (hv : v.asIdeal = IsLocalRing.maximalIdeal R) :
    Finite (R ⧸ v.asIdeal) := by
  simpa [hv, IsLocalRing.ResidueField] using
    (inferInstance : Finite (IsLocalRing.ResidueField R))

end NT0220FiniteAdicResidue

namespace NT0220FiniteAdicResidue

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [IsLocalRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Finite (IsLocalRing.ResidueField R)] [IsDiscreteValuationRing R]

noncomputable def v : IsDedekindDomain.HeightOneSpectrum R :=
  IsDiscreteValuationRing.maximalIdeal R

instance :
    Finite (R ⧸ (v (R := R)).asIdeal) := by
  exact finiteQuotient (v (R := R)) rfl

end NT0220FiniteAdicResidue

namespace NT0220FiniteAdicResidue

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [IsLocalRing R]
  [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

instance : Finite (IsLocalRing.ResidueField ((v (R := R)).adicCompletionIntegers K)) := by
  exact Finite.of_equiv (R ⧸ (v (R := R)).asIdeal)
    ((v (R := R)).residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv

end NT0220FiniteAdicResidue
#print axioms NT0220FiniteAdicResidue.finiteQuotient

namespace NT0220FiniteAdicResidue

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [IsLocalRing R]
  [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

#check (inferInstance : Finite (IsLocalRing.ResidueField ((v (R := R)).adicCompletionIntegers K)))

end NT0220FiniteAdicResidue
end

/- Inlined verified source: .workspace/tmp/NT0220CompletionIntegerBridge.lean -/
section

namespace NT0220CompletionIntegerBridge

open IsDedekindDomain.HeightOneSpectrum

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]

open scoped WithZero

theorem integer_iff_completion_integer (x : F) :
    x ∈ Valued.integer F ↔
      (NT0220CompleteAdicEquiv.ringEquivAdicCompletion x) ∈
        (NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletionIntegers F := by
  change (Valued.v : Valuation F Γ) x ≤ 1 ↔
    (Valued.v : Valuation ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) ℤᵐ⁰)
      (NT0220CompleteAdicEquiv.ringEquivAdicCompletion x) ≤ 1
  rw [NT0220CompleteAdicEquiv.ringEquivAdicCompletion_apply x]
  change (Valued.v : Valuation F Γ) x ≤ 1 ↔
    (Valued.v : Valuation ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) ℤᵐ⁰)
      (x : (NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) ≤ 1
  rw [(NT0220CompleteAdicEquiv.maximalPrime (K := F)).valuedAdicCompletion_eq_valuation' x]
  simpa using (NT0220CompleteAdicEquiv.maximalPrime_valuation_equiv (K := F)).symm x 1

end NT0220CompletionIntegerBridge
#print axioms NT0220CompletionIntegerBridge.integer_iff_completion_integer
end

/- Inlined verified source: .workspace/tmp/NT0220CompletionIntegralModel.lean -/
section

namespace NT0220CompletionIntegralModel
set_option synthInstance.maxHeartbeats 800000

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

open IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]

abbrev v : IsDedekindDomain.HeightOneSpectrum (Valued.integer F) :=
  NT0220CompleteAdicEquiv.maximalPrime (K := F)

noncomputable def integerMap :
    Valued.integer F →+* (v (F := F)).adicCompletionIntegers F := by
  let e := NT0220CompleteAdicEquiv.ringEquivAdicCompletion (K := F)
  let f : Valued.integer F →+* (v (F := F)).adicCompletion F :=
    e.toRingHom.comp (Valued.integer F).subtype
  exact f.codRestrict _ (fun r =>
    (NT0220CompletionIntegerBridge.integer_iff_completion_integer (F := F) (r : F)).mp r.property)

@[simp] theorem integerMap_apply (r : Valued.integer F) :
    ((integerMap (F := F) r : (v (F := F)).adicCompletionIntegers F) :
      (v (F := F)).adicCompletion F) =
      NT0220CompleteAdicEquiv.ringEquivAdicCompletion (r : F) := rfl

variable (W : WeierstrassCurve F) [WeierstrassCurve.IsIntegral (Valued.integer F) W]

noncomputable def integralCompletionModel :
    WeierstrassCurve ((v (F := F)).adicCompletionIntegers F) :=
  (W.integralModel (Valued.integer F)).map (integerMap (F := F))

theorem integralCompletionModel_map :
    (integralCompletionModel W).map
      (algebraMap ((v (F := F)).adicCompletionIntegers F) ((v (F := F)).adicCompletion F)) =
    W.map (NT0220CompleteAdicEquiv.ringEquivAdicCompletion (K := F)).toRingHom := by
  ext
  all_goals simp [integralCompletionModel, WeierstrassCurve.map_map,
    ← W.integralModel_a₁_eq (Valued.integer F),
    ← W.integralModel_a₂_eq (Valued.integer F),
    ← W.integralModel_a₃_eq (Valued.integer F),
    ← W.integralModel_a₄_eq (Valued.integer F),
    ← W.integralModel_a₆_eq (Valued.integer F), integerMap_apply]
  all_goals rfl

end NT0220CompletionIntegralModel
#print axioms NT0220CompletionIntegralModel.integerMap
#print axioms NT0220CompletionIntegralModel.integralCompletionModel_map

namespace NT0220CompletionIntegralModel
set_option synthInstance.maxHeartbeats 800000

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]

theorem nat_isUnit_completion_integer (p : ℕ)
    (hp : IsUnit (p : Valued.integer F)) :
    IsUnit (p : (v (F := F)).adicCompletionIntegers F) := by
  simpa using hp.map (integerMap (F := F))

end NT0220CompletionIntegralModel
#print axioms NT0220CompletionIntegralModel.nat_isUnit_completion_integer
end

/- Inlined verified source: .workspace/tmp/NT0220ValuativeIntegerBridge.lean -/
section

namespace NT0220ValuativeIntegerBridge

open ValuativeRel

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ]

private noncomputable local instance : ValuativeRel F :=
  ValuativeRel.ofValuation (Valued.v : Valuation F Γ)

private instance : (Valued.v : Valuation F Γ).Compatible :=
  Valuation.Compatible.ofValuation _

theorem mem_integer_iff (x : F) :
    x ∈ 𝒪[F] ↔ x ∈ Valued.integer F := by
  change (valuation F) x ≤ 1 ↔ (Valued.v : Valuation F Γ) x ≤ 1
  rw [← map_one (valuation F), ← map_one (Valued.v : Valuation F Γ)]
  exact (Valuation.Compatible.vle_iff_le (v := valuation F) x 1).symm.trans
    (Valuation.Compatible.vle_iff_le (v := (Valued.v : Valuation F Γ)) x 1)

end NT0220ValuativeIntegerBridge
#print axioms NT0220ValuativeIntegerBridge.mem_integer_iff

namespace NT0220ValuativeIntegerBridge

open ValuativeRel

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [ValuativeRel F] [(Valued.v : Valuation F Γ).Compatible]

theorem mem_integer_iff_compatible (x : F) :
    x ∈ 𝒪[F] ↔ x ∈ Valued.integer F := by
  change (valuation F) x ≤ 1 ↔ (Valued.v : Valuation F Γ) x ≤ 1
  rw [← map_one (valuation F), ← map_one (Valued.v : Valuation F Γ)]
  exact (Valuation.Compatible.vle_iff_le (v := valuation F) x 1).symm.trans
    (Valuation.Compatible.vle_iff_le (v := (Valued.v : Valuation F Γ)) x 1)

end NT0220ValuativeIntegerBridge
#print axioms NT0220ValuativeIntegerBridge.mem_integer_iff_compatible
end

/- Inlined verified source: .workspace/tmp/NT0220ReductionKernel.lean -/
section

namespace NT0220ReductionKernel

open LeanNTBench.EllipticCurve
open ValuativeRel

variable (F : Type*) [Field F] [ValuativeRel F]
  [IsDiscreteValuationRing 𝒪[F]]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsMinimal 𝒪[F]]

theorem pointReduction_zero_iff (P : W.toAffine.Point) :
    pointReduction F W P = 0 ↔
      match P with
      | .zero => True
      | .some x _ _ => x ∉ 𝒪[F] := by
  cases P with
  | zero => simp [pointReduction]
  | some x y h =>
    dsimp [pointReduction]
    split_ifs with hx
    · simp [hx]
    · simp [hx]

end NT0220ReductionKernel
#print axioms NT0220ReductionKernel.pointReduction_zero_iff
end

/- Inlined verified source: .workspace/tmp/NT0220FiltrationKernel.lean -/
section

open IsDedekindDomain.HeightOneSpectrum
open WithZero
open scoped WithZero

namespace NT0220FiltrationKernel

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {v : IsDedekindDomain.HeightOneSpectrum R}
  {W : WeierstrassCurve.Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  [W.IsElliptic] [DecidableEq (v.adicCompletion K)]

theorem some_mem_filtration_iff_nonintegral
    (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
    {x y : v.adicCompletion K} (hxy : W.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some x y hxy : W.Point) ∈
      WeierstrassCurve.Affine.filtration hW 0 ↔
      x ∉ v.adicCompletionIntegers K := by
  rw [WeierstrassCurve.Affine.some_mem_filtration]
  change exp (2 : ℤ) ≤ Valued.v x ↔ x ∉ v.adicCompletionIntegers K
  constructor
  · intro hx hi
    have hle : Valued.v x ≤ 1 := hi
    have hlt : (1 : ℤᵐ⁰) < exp (2 : ℤ) := by
      rw [← exp_zero, exp_lt_exp]
      omega
    exact (not_lt_of_ge hx) (lt_of_le_of_lt hle hlt)
  · intro hi
    by_contra hx
    have hle := (WeierstrassCurve.Affine.integral_of_not_mem hW hxy.1 hx).1
    exact hi hle

end NT0220FiltrationKernel

#print axioms NT0220FiltrationKernel.some_mem_filtration_iff_nonintegral
end

/- Inlined verified source: .workspace/tmp/NT0220FormalPDivisible.lean -/
section

open IsLocalRing MvPowerSeries ChabautyColeman
open scoped MvPowerSeries.WithPiTopology

/- Adapted from the independently verified NT0220UnitLinearInverse scratch proof. -/
namespace NT0220UnitLinearInverse

variable {O : Type*} [CommRing O]

private theorem unit_index_zero_or_one (d : Unit →₀ ℕ) (hd : d.degree ≤ 1) :
    d = 0 ∨ d = Finsupp.single () 1 := by
  have heq : d = Finsupp.single () (d ()) := by
    apply Finsupp.ext
    intro i
    cases i
    simp
  have hdeg : d.degree = d () := by rw [heq]; simp
  rcases Nat.eq_zero_or_pos (d ()) with h | h
  · left
    simpa [h] using heq
  · right
    have h1 : d () = 1 := by omega
    simpa [h1] using heq

theorem exists_unit_linear_formal_right_inverse
    (f : MvPowerSeries Unit O) (hf0 : constantCoeff f = 0)
    (u : Oˣ) (hf1 : coeff (Finsupp.single () 1) f = (u : O)) :
    ∃ g : MvPowerSeries Unit O,
      constantCoeff g = 0 ∧
      subst (fun _ : Unit => g) (C (↑u⁻¹ : O) * f) = X () := by
  let a : Unit → MvPowerSeries Unit O := fun _ => C (↑u⁻¹ : O) * f
  have ha : ∀ i, ∀ d : Unit →₀ ℕ, d.degree ≤ 1 → coeff d (a i - X i) = 0 := by
    intro i d hd
    cases i
    rcases unit_index_zero_or_one d hd with rfl | rfl
    · simp [a, coeff_zero_eq_constantCoeff, hf0]
    · simp [a, hf1, coeff_C_mul]
  refine ⟨invSubst a (), constantCoeff_invSubst ha (), ?_⟩
  simpa only [a] using subst_invSubst ha ()

variable [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLocalRing O]
  [Fact (IsAdic (maximalIdeal O))]

theorem unit_linear_eval_surjective
    (f : MvPowerSeries Unit O) (hf0 : constantCoeff f = 0)
    (u : Oˣ) (hf1 : coeff (Finsupp.single () 1) f = (u : O))
    (t : O) (ht : t ∈ maximalIdeal O) :
    ∃ s : O, s ∈ maximalIdeal O ∧
      ChabautyColeman.MvPSeries.eval (fun _ : Unit => s) f = t := by
  obtain ⟨g, hg0, hfg⟩ := exists_unit_linear_formal_right_inverse f hf0 u hf1
  let z : Unit → O := fun _ => (↑u⁻¹ : O) * t
  have hzmem : ∀ i, z i ∈ maximalIdeal O :=
    fun _ => Ideal.mul_mem_left _ _ ht
  have hz : HasEval z := ChabautyColeman.MvPSeries.hasEval_of_mem hzmem
  let s : O := ChabautyColeman.MvPSeries.eval z g
  have hsmem : s ∈ maximalIdeal O :=
    ChabautyColeman.MvPSeries.eval_mem_maximalIdeal hz hzmem g (by rw [hg0]; exact Ideal.zero_mem _)
  refine ⟨s, hsmem, ?_⟩
  have hgs : HasSubst (fun _ : Unit => g) :=
    hasSubst_of_constantCoeff_zero (fun _ => hg0)
  have heval := congrArg (ChabautyColeman.MvPSeries.eval z) hfg
  rw [ChabautyColeman.MvPSeries.eval_subst hz hgs] at heval
  have hs : HasEval (fun _ : Unit => s) :=
    ChabautyColeman.MvPSeries.hasEval_of_mem (fun _ => hsmem)
  rw [ChabautyColeman.MvPSeries.eval_X] at heval
  change ChabautyColeman.MvPSeries.eval (fun _ : Unit => s)
    (C (↑u⁻¹ : O) * f) = z () at heval
  rw [ChabautyColeman.MvPSeries.eval_mul hs,
    ChabautyColeman.MvPSeries.eval_C] at heval
  have hcancel := congrArg (fun x : O => (u : O) * x) heval
  simpa only [z, ← mul_assoc, Units.mul_inv, one_mul] using hcancel

end NT0220UnitLinearInverse

namespace NT0220FormalPDivisible

variable {O : Type*} [CommRing O] [IsLocalRing O]
  [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O]
  [Fact (IsAdic (maximalIdeal O))]

theorem formal_points_nsmul_surjective
    (W : WeierstrassCurve O) (n : ℕ) (hn : IsUnit (n : O))
    (hcoeff : coeff (Finsupp.single () 1) (W.formalGroupLaw.mulSeries n) = (n : O))
    (z : W.formalGroupLaw.Points) :
    ∃ w : W.formalGroupLaw.Points, n • w = z := by
  obtain ⟨u, hu⟩ := hn
  obtain ⟨s, hs, heval⟩ :=
    NT0220UnitLinearInverse.unit_linear_eval_surjective
      (W.formalGroupLaw.mulSeries n)
      (ChabautyColeman.FormalGroupLaw.constantCoeff_mulSeries W.formalGroupLaw n)
      u (by simpa [hu] using hcoeff)
      (z ()) (z ()).2
  let w : W.formalGroupLaw.Points := fun _ => ⟨s, hs⟩
  refine ⟨w, ?_⟩
  apply funext
  intro i
  cases i
  apply Subtype.ext
  exact (WeierstrassCurve.nsmul_apply_coe_eq_eval W w n).trans heval

end NT0220FormalPDivisible

namespace NT0220FormalPDivisible

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {v : IsDedekindDomain.HeightOneSpectrum R}
  {W : WeierstrassCurve.Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  [W.IsElliptic] [DecidableEq (v.adicCompletion K)]

private instance : T2Space (v.adicCompletionIntegers K) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x : v.adicCompletion K => x ∈ v.adicCompletionIntegers K)).t2Space

theorem filtration_nsmul_surjective
    (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
    (n : ℕ) (hn : IsUnit (n : v.adicCompletionIntegers K))
    (P : W.Point) (hP : P ∈ WeierstrassCurve.Affine.filtration hW 0) :
    ∃ Q : W.Point, Q ∈ WeierstrassCurve.Affine.filtration hW 0 ∧ n • Q = P := by
  obtain ⟨θ, _⟩ := WeierstrassCurve.Affine.exists_points_equiv_filtration (hW := hW)
  let z : W₀.formalGroupLaw.Points := θ.symm ⟨P, hP⟩
  obtain ⟨w, hw⟩ := formal_points_nsmul_surjective W₀ n hn
    (ChabautyColeman.coeff_single_mulSeries W₀.formalGroupLaw n) z
  refine ⟨(θ w).1, (θ w).2, ?_⟩
  have h := congrArg θ hw
  simp only [map_nsmul, z, θ.apply_symm_apply] at h
  exact congrArg Subtype.val h

theorem filtration_prime_power_surjective
    {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p)
    (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
    (hlmem : (l : v.adicCompletionIntegers K) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
    (n : ℕ) (P : W.Point)
    (hP : P ∈ WeierstrassCurve.Affine.filtration hW 0) :
    ∃ Q : W.Point, Q ∈ WeierstrassCurve.Affine.filtration hW 0 ∧ p ^ n • Q = P := by
  set_option synthInstance.maxHeartbeats 1000000 in
  apply filtration_nsmul_surjective hW (p ^ n)
  · simpa only [Nat.cast_pow] using (isUnit_natCast_of_not_dvd hl hlmem
      (by
        intro hdiv
        rcases (Nat.dvd_prime hp).mp hdiv with h1 | hEq
        · exact hl.ne_one h1
        · exact hlp hEq)).pow n
  · exact hP

end NT0220FormalPDivisible
#print axioms NT0220FormalPDivisible.formal_points_nsmul_surjective
#print axioms NT0220FormalPDivisible.filtration_nsmul_surjective
#print axioms NT0220FormalPDivisible.filtration_prime_power_surjective
end

/- Inlined verified source: .workspace/tmp/NT0220TopologyFiniteIndex.lean -/
section

namespace NT0220TopologyFiniteIndex

open LeanNTBench.EllipticCurve
open ValuativeRel
open IsDedekindDomain.HeightOneSpectrum

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]] [DecidableEq K]

theorem open_subgroup_finiteIndex
    (B : AddSubgroup W.toAffine.Point)
    (hB : @IsOpen W.toAffine.Point (pointTopology K W) (B : Set _)) :
    B.FiniteIndex := by
  letI : TopologicalSpace W.toAffine.Point := pointTopology K W
  letI : CompactSpace W.toAffine.Point :=
    (GTM106Arith_Ch7_P203.GTM106.NumberTheoryBenchmark.Ch7.ex_7_6_b K W).1
  have htrans :=
    (GTM106Arith_Ch7_P203.GTM106.NumberTheoryBenchmark.Ch7.ex_7_6_b K W).2
  letI : SeparatelyContinuousAdd W.toAffine.Point := by
    constructor
    · intro P
      simpa [add_comm] using htrans P
    · intro P
      exact htrans P
  haveI : Finite (W.toAffine.Point ⧸ B) :=
    AddSubgroup.quotient_finite_of_isOpen B hB
  exact AddSubgroup.finiteIndex_iff_finite_quotient.mpr inferInstance

end NT0220TopologyFiniteIndex
end

/- Inlined verified source: .workspace/tmp/NT0220TensorBridge.lean -/
section

namespace NT0220TensorBridge

open scoped Classical TensorProduct

noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- Every element of the scalar quotient is killed by a power of p.
Adapted from `solutions/Greenberg_Ex_2_4.lean`. -/
private theorem q_primary {p : ℕ} [Fact p.Prime] (q : QpZp p) :
    ∃ n : ℕ, p ^ n • q = 0 := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p
      (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change (p ^ n : ℕ) • x ∈ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup
    change (p ^ n : ℕ) • x ∈ (algebraMap ℤ_[p] ℚ_[p]).range
    exact ⟨⟨_, show ‖(p ^ n : ℕ) • x‖ ≤ 1 by
      rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
      have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
        rw [inv_eq_one_div] at hn
        exact (lt_div_iff₀ (by positivity)).mp hn
      nlinarith [norm_nonneg x,
        zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]⟩,
      by simp only [PadicInt.algebraMap_apply]⟩

private theorem q_divisible {p : ℕ} [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) (q : QpZp p) :
    ∃ y : QpZp p, n • y = q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    refine ⟨QuotientAddGroup.mk (x / n), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-- A finite-index p-divisible subgroup kills the tensor with Qp/Zp. -/
theorem tensor_zero_of_p_divisible_finiteIndex
    {p : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    (B : AddSubgroup A) [B.FiniteIndex]
    (hB : ∀ (n : ℕ) (b : A), b ∈ B → ∃ c : A, c ∈ B ∧ p ^ n • c = b) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      letI : Finite (A ⧸ B) := AddSubgroup.finiteIndex_iff_finite_quotient.mp inferInstance
      obtain ⟨m, hm, hma⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp
        (isOfFinAddOrder_of_finite (QuotientAddGroup.mk a : A ⧸ B))
      have hmaB : m • a ∈ B :=
        (QuotientAddGroup.eq_zero_iff (N := B) _).mp
          (by simpa only [map_nsmul] using hma)
      obtain ⟨y, hy⟩ := q_divisible m hm q
      obtain ⟨n, hn⟩ := q_primary y
      obtain ⟨c, _, hc⟩ := hB n (m • a) hmaB
      rw [← hy, ← TensorProduct.smul_tmul, ← hc, TensorProduct.smul_tmul]
      simp [hn]
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

end NT0220TensorBridge

#print axioms NT0220TensorBridge.tensor_zero_of_p_divisible_finiteIndex
end

/- Inlined verified source: .workspace/tmp/NT0220KernelTransport.lean -/
section

namespace NT0220KernelTransport

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

open IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.EllipticCurve
open ValuativeRel
open scoped WithZero

variable {F Γ : Type*} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]
  [ValuativeRel F] [(Valued.v : Valuation F Γ).Compatible]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [DecidableEq F]

abbrev v : IsDedekindDomain.HeightOneSpectrum (Valued.integer F) :=
  NT0220CompleteAdicEquiv.maximalPrime (K := F)

variable [DecidableEq ((v (F := F)).adicCompletion F)]

variable (W : WeierstrassCurve F) [W.IsElliptic]
  [WeierstrassCurve.IsMinimal 𝒪[F] W]
  [WeierstrassCurve.IsIntegral (Valued.integer F) W]

noncomputable def e : F ≃+* (v (F := F)).adicCompletion F :=
  NT0220CompleteAdicEquiv.ringEquivAdicCompletion

noncomputable def W₀ : WeierstrassCurve ((v (F := F)).adicCompletionIntegers F) :=
  NT0220CompletionIntegralModel.integralCompletionModel W

theorem hW : (W₀ W).map (algebraMap _ ((v (F := F)).adicCompletion F)) =
    W.map (e (F := F)).toRingHom :=
  NT0220CompletionIntegralModel.integralCompletionModel_map W

noncomputable def f : W.toAffine.Point ≃+
    (W.map (e (F := F)).toRingHom).toAffine.Point :=
  NT0220PointEquiv.mapEquiv (e (F := F)) W

theorem kernel_iff_reduction_zero (P : W.toAffine.Point) :
    (f W P) ∈ WeierstrassCurve.Affine.filtration (hW W) 0 ↔
      pointReduction F W P = 0 := by
  classical
  cases P with
  | zero =>
      simp only [map_zero, pointReduction]
      exact iff_of_true ((WeierstrassCurve.Affine.filtration (hW W) 0).zero_mem) trivial
  | some x y hxy =>
      have hxy' : (W.map (e (F := F)).toRingHom).toAffine.Nonsingular
          (e (F := F) x) (e (F := F) y) :=
        (WeierstrassCurve.Affine.map_nonsingular x y
          (e (F := F)).injective).mpr hxy
      have hf : f W (.some x y hxy) = .some (e (F := F) x) (e (F := F) y) hxy' := by
        rfl
      rw [hf]
      have hmem := NT0220FiltrationKernel.some_mem_filtration_iff_nonintegral
        (hW W) hxy'
      rw [hmem, NT0220ReductionKernel.pointReduction_zero_iff F W]
      simpa only [e] using
        ((NT0220CompletionIntegerBridge.integer_iff_completion_integer x).not.symm.trans
          (NT0220ValuativeIntegerBridge.mem_integer_iff_compatible x).not.symm)

end NT0220KernelTransport
#print axioms NT0220KernelTransport.kernel_iff_reduction_zero
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteIndexTransport.lean -/
section

namespace NT0220FiniteIndexTransport

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

open IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.EllipticCurve
open ValuativeRel
open scoped WithZero

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

variable {F Γ : Type*} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]
  [ValuativeRel F] [(Valued.v : Valuation F Γ).Compatible]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [DecidableEq F]

abbrev v : IsDedekindDomain.HeightOneSpectrum (Valued.integer F) :=
  NT0220CompleteAdicEquiv.maximalPrime (K := F)

variable [DecidableEq ((v (F := F)).adicCompletion F)]
  (W : WeierstrassCurve F) [W.IsElliptic]
  [WeierstrassCurve.IsMinimal 𝒪[F] W]
  [WeierstrassCurve.IsIntegral (Valued.integer F) W]

noncomputable def B : AddSubgroup W.toAffine.Point :=
  (WeierstrassCurve.Affine.filtration (NT0220KernelTransport.hW W) 0).comap
    (NT0220KernelTransport.f W).toAddMonoidHom

theorem B_finiteIndex : (B W).FiniteIndex := by
  have hEq : (B W : Set W.toAffine.Point) =
      {P | pointReduction F W P = 0} := by
    ext P
    exact NT0220KernelTransport.kernel_iff_reduction_zero W P
  have hopen : @IsOpen W.toAffine.Point (pointTopology F W) (B W : Set _) := by
    rw [hEq]
    exact GTM106Arith_Ch7_P203.GTM106.NumberTheoryBenchmark.Ch7.reduction_kernel_open F W
  exact NT0220TopologyFiniteIndex.open_subgroup_finiteIndex F W (B W) hopen

end NT0220FiniteIndexTransport
#print axioms NT0220FiniteIndexTransport.B_finiteIndex

namespace NT0220FiniteIndexTransport

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

open IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.EllipticCurve
open ValuativeRel
open scoped WithZero

variable {F Γ : Type*} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]
  [ValuativeRel F] [(Valued.v : Valuation F Γ).Compatible]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [DecidableEq F] [DecidableEq ((v (F := F)).adicCompletion F)]
  (W : WeierstrassCurve F) [W.IsElliptic]
  [WeierstrassCurve.IsMinimal 𝒪[F] W]
  [WeierstrassCurve.IsIntegral (Valued.integer F) W]

variable (p : ℕ)

theorem B_p_power_surjective
    (hp : IsUnit (p : (v (F := F)).adicCompletionIntegers F))
    (n : ℕ) (P : W.toAffine.Point) (hP : P ∈ B W) :
    ∃ Q : W.toAffine.Point, Q ∈ B W ∧ p ^ n • Q = P := by
  let f := NT0220KernelTransport.f W
  have hfp : f P ∈ WeierstrassCurve.Affine.filtration
      (NT0220KernelTransport.hW W) 0 := hP
  obtain ⟨R, hR, hmul⟩ :=
    NT0220FormalPDivisible.filtration_nsmul_surjective
      (NT0220KernelTransport.hW W) (p ^ n)
      (by simpa only [Nat.cast_pow] using hp.pow n) (f P) hfp
  refine ⟨f.symm R, ?_, ?_⟩
  · change (NT0220KernelTransport.f W) (f.symm R) ∈ WeierstrassCurve.Affine.filtration (NT0220KernelTransport.hW W) 0
    simpa only [f, AddEquiv.apply_symm_apply] using hR
  · apply f.injective
    simpa only [map_nsmul, f.apply_symm_apply] using hmul

end NT0220FiniteIndexTransport
#print axioms NT0220FiniteIndexTransport.B_p_power_surjective

namespace NT0220FiniteIndexTransport

open IsDedekindDomain.HeightOneSpectrum
open LeanNTBench.EllipticCurve
open ValuativeRel
open scoped WithZero TensorProduct

variable {F Γ : Type*} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
  [Valued F Γ] [CompleteSpace F] [IsDiscreteValuationRing (Valued.integer F)]
  [ValuativeRel F] [(Valued.v : Valuation F Γ).Compatible]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [DecidableEq F] [DecidableEq ((v (F := F)).adicCompletion F)]
  (W : WeierstrassCurve F) [W.IsElliptic]
  [WeierstrassCurve.IsMinimal 𝒪[F] W]
  [WeierstrassCurve.IsIntegral (Valued.integer F) W]

theorem minimal_tensor_zero {p : ℕ} [Fact p.Prime]
    (hp : IsUnit (p : (v (F := F)).adicCompletionIntegers F)) :
    Subsingleton (W.toAffine.Point ⊗[ℤ] NT0220TensorBridge.QpZp p) := by
  letI : (B W).FiniteIndex := B_finiteIndex W
  exact NT0220TensorBridge.tensor_zero_of_p_divisible_finiteIndex
    W.toAffine.Point (B W) (fun n P hP => B_p_power_surjective W p hp n P hP)

end NT0220FiniteIndexTransport
#print axioms NT0220FiniteIndexTransport.minimal_tensor_zero
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteLocalTensor.lean -/
section

namespace NT0220FiniteLocalTensor

open ValuativeRel
open scoped WithZero TensorProduct NormedField

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

private theorem isIntegral_of_subring_eq {F : Type*} [Field F]
    (R S : Subring F) (h : R = S) (W : WeierstrassCurve F)
    [WeierstrassCurve.IsIntegral R W] :
    WeierstrassCurve.IsIntegral S W := by
  subst S
  infer_instance

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  (hlp : l ≠ p) (F : Type*) [Field F] [Algebra ℚ_[l] F]
  [FiniteDimensional ℚ_[l] F] [DecidableEq F]

include hlp in
theorem minimal_tensor_zero
    (W : WeierstrassCurve F) [W.IsElliptic] :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
    letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
    letI : Valued F NNReal := NormedField.toValued
    letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
    letI : IsNonarchimedeanLocalField F := NT0220FiniteLocalStructures.finite_local l F
    letI : IsDiscreteValuationRing (Valued.integer F) :=
      (NT0220FiniteLocalStructures.finite_integer_data l F).2.1
    letI : CompleteSpace F :=
      (NT0220FiniteLocalStructures.finite_integer_data l F).1
    letI : DecidableEq
      ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) :=
      Classical.decEq _
    Subsingleton ((W.minimal 𝒪[F]).toAffine.Point ⊗[ℤ] NT0220TensorBridge.QpZp p) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : Valued F NNReal := NormedField.toValued
  letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
  letI : (Valued.v : Valuation F NNReal).Compatible :=
    Valuation.Compatible.ofValuation _
  letI : IsNonarchimedeanLocalField F := NT0220FiniteLocalStructures.finite_local l F
  letI : IsDiscreteValuationRing (Valued.integer F) :=
    (NT0220FiniteLocalStructures.finite_integer_data l F).2.1
  letI : CompleteSpace F :=
    (NT0220FiniteLocalStructures.finite_integer_data l F).1
  letI : CharZero F :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ_[l] F)
  letI : DecidableEq
      ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) :=
    Classical.decEq _
  have hring : (𝒪[F] : Subring F) = Valued.integer F := by
    ext x
    exact NT0220ValuativeIntegerBridge.mem_integer_iff_compatible x
  letI : WeierstrassCurve.IsIntegral (Valued.integer F) (W.minimal 𝒪[F]) := by
    exact isIntegral_of_subring_eq 𝒪[F] (Valued.integer F) hring (W.minimal 𝒪[F])
  letI : (W.minimal 𝒪[F]).IsElliptic := by
    unfold WeierstrassCurve.minimal
    infer_instance
  have hp : IsUnit (p : Valued.integer F) :=
    NT0220FiniteLocalStructure.p_unit_spectral_integer F hlp
  have hpcomp : IsUnit
      (p : (NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletionIntegers F) :=
    NT0220CompletionIntegralModel.nat_isUnit_completion_integer p hp
  exact NT0220FiniteIndexTransport.minimal_tensor_zero (W.minimal 𝒪[F]) hpcomp

end NT0220FiniteLocalTensor

namespace NT0220FiniteLocalTensor

open scoped TensorProduct
open ValuativeRel

private theorem tensor_subsingleton_of_addEquiv
    {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (e : A ≃+ B) [Subsingleton (A ⊗[ℤ] D)] :
    Subsingleton (B ⊗[ℤ] D) := by
  have htmul (b : B) (d : D) : b ⊗ₜ[ℤ] d = 0 := by
    have hz : (e.symm b) ⊗ₜ[ℤ] d = (0 : A ⊗[ℤ] D) := Subsingleton.elim _ _
    have ht := congrArg
      (TensorProduct.map e.toAddMonoidHom.toIntLinearMap (LinearMap.id : D →ₗ[ℤ] D)) hz
    simpa [TensorProduct.map_tmul] using ht
  have hz (t : B ⊗[ℤ] D) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul b d => exact htmul b d
    | add x y hx hy => simp [hx, hy]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  (hlp : l ≠ p) (F : Type*) [Field F] [Algebra ℚ_[l] F]
  [FiniteDimensional ℚ_[l] F] [DecidableEq F]

include hlp in
theorem finite_tensor_zero
    (W : WeierstrassCurve F) [W.IsElliptic] :
    letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
    letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
    letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
    letI : Valued F NNReal := NormedField.toValued
    letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
    letI : IsNonarchimedeanLocalField F := NT0220FiniteLocalStructures.finite_local l F
    letI : IsDiscreteValuationRing (Valued.integer F) :=
      (NT0220FiniteLocalStructures.finite_integer_data l F).2.1
    letI : CompleteSpace F :=
      (NT0220FiniteLocalStructures.finite_integer_data l F).1
    letI : DecidableEq
      ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) :=
      Classical.decEq _
    Subsingleton (W.toAffine.Point ⊗[ℤ] NT0220TensorBridge.QpZp p) := by
  letI : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra _ _
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : Valued F NNReal := NormedField.toValued
  letI : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
  letI : IsNonarchimedeanLocalField F := NT0220FiniteLocalStructures.finite_local l F
  letI : IsDiscreteValuationRing (Valued.integer F) :=
    (NT0220FiniteLocalStructures.finite_integer_data l F).2.1
  letI : CompleteSpace F :=
    (NT0220FiniteLocalStructures.finite_integer_data l F).1
  letI : CharZero F :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ_[l] F)
  letI : DecidableEq
      ((NT0220CompleteAdicEquiv.maximalPrime (K := F)).adicCompletion F) := Classical.decEq _
  let C := (W.exists_isMinimal 𝒪[F]).choose
  letI : (C • W).IsElliptic := by infer_instance
  letI : Subsingleton ((C • W).toAffine.Point ⊗[ℤ]
      NT0220TensorBridge.QpZp p) := by
    change Subsingleton ((W.minimal 𝒪[F]).toAffine.Point ⊗[ℤ]
      NT0220TensorBridge.QpZp p)
    exact minimal_tensor_zero hlp F W
  exact tensor_subsingleton_of_addEquiv
    (WeierstrassCurve.Affine.Point.equivVariableChange W C)

end NT0220FiniteLocalTensor
end

/- Inlined verified source: .workspace/tmp/NT0220FiniteModelDescent.lean -/
section

namespace NT0220FiniteModelDescent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Any Weierstrass equation whose five coefficients lie in an intermediate
field is the base change of the corresponding equation over that field. -/
theorem exists_model (W : WeierstrassCurve L) (F : IntermediateField K L)
    (h₁ : W.a₁ ∈ F) (h₂ : W.a₂ ∈ F) (h₃ : W.a₃ ∈ F)
    (h₄ : W.a₄ ∈ F) (h₆ : W.a₆ ∈ F) :
    ∃ W₀ : WeierstrassCurve F,
      W₀.map F.subtype = W := by
  refine ⟨⟨⟨W.a₁,h₁⟩,⟨W.a₂,h₂⟩,⟨W.a₃,h₃⟩,⟨W.a₄,h₄⟩,⟨W.a₆,h₆⟩⟩, ?_⟩
  rfl

/-- Ellipticity descends along the actual injective inclusion. -/
theorem isElliptic_of_map (F : IntermediateField K L)
    (W₀ : WeierstrassCurve F) [W₀.map F.subtype |>.IsElliptic] :
    W₀.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' : (W₀.map F.subtype).Δ = 0 := by rw [WeierstrassCurve.map_Δ, hz, map_zero]
  exact (isUnit_iff_ne_zero.mp (W₀.map F.subtype).isUnit_Δ) hz'

/-- The point with given coordinates also descends when its coordinates do. -/
theorem nonsingular_descends (F : IntermediateField K L)
    (W₀ : WeierstrassCurve F) (x y : F)
    (hxy : (W₀.map F.subtype).toAffine.Nonsingular (x : L) (y : L)) :
    W₀.toAffine.Nonsingular x y := by
  exact (WeierstrassCurve.Affine.map_nonsingular x y F.subtype.injective).mp hxy

/-- Every elliptic equation over an algebraic extension descends to some
finite intermediate field. The field contains exactly the chosen coefficients. -/
theorem finite_model [Algebra.IsAlgebraic K L]
    (W : WeierstrassCurve L) [W.IsElliptic] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ W₀ : WeierstrassCurve F, W₀.IsElliptic ∧ W₀.map F.subtype = W := by
  classical
  let S : Finset L := {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆}
  let F := IntermediateField.adjoin K (S : Set L)
  have hfin : FiniteDimensional K F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    exact Algebra.IsIntegral.isIntegral x
  have hmem (x : L) (hx : x ∈ S) : x ∈ F :=
    IntermediateField.subset_adjoin K (S : Set L) hx
  obtain ⟨W₀, hW⟩ := exists_model W F
    (hmem _ (by simp [S])) (hmem _ (by simp [S]))
    (hmem _ (by simp [S])) (hmem _ (by simp [S])) (hmem _ (by simp [S]))
  haveI : (W₀.map F.subtype).IsElliptic := hW.symm ▸ inferInstance
  exact ⟨F, hfin, W₀, isElliptic_of_map F W₀, hW⟩

/-- A point and its Weierstrass equation descend simultaneously to a finite
intermediate field. The point is recorded by its actual affine coordinates. -/
theorem finite_model_with_point [Algebra.IsAlgebraic K L]
    (W : WeierstrassCurve L) [W.IsElliptic]
    (x y : L) (hxy : W.toAffine.Nonsingular x y) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ (W₀ : WeierstrassCurve F) (x₀ y₀ : F),
        W₀.IsElliptic ∧ W₀.map F.subtype = W ∧
        (x₀ : L) = x ∧ (y₀ : L) = y ∧ W₀.toAffine.Nonsingular x₀ y₀ := by
  classical
  let S : Finset L := {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, x, y}
  let F := IntermediateField.adjoin K (S : Set L)
  have hfin : FiniteDimensional K F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    exact Algebra.IsIntegral.isIntegral z
  have hmem (z : L) (hz : z ∈ S) : z ∈ F :=
    IntermediateField.subset_adjoin K (S : Set L) hz
  obtain ⟨W₀, hW⟩ := exists_model W F
    (hmem _ (by simp [S])) (hmem _ (by simp [S]))
    (hmem _ (by simp [S])) (hmem _ (by simp [S])) (hmem _ (by simp [S]))
  let x₀ : F := ⟨x, hmem x (by simp [S])⟩
  let y₀ : F := ⟨y, hmem y (by simp [S])⟩
  haveI : (W₀.map F.subtype).IsElliptic := hW.symm ▸ inferInstance
  refine ⟨F, hfin, W₀, x₀, y₀, isElliptic_of_map F W₀, hW, rfl, rfl, ?_⟩
  apply nonsingular_descends F W₀ x₀ y₀
  simpa only [hW] using hxy

end NT0220FiniteModelDescent
#print axioms NT0220FiniteModelDescent.exists_model
#print axioms NT0220FiniteModelDescent.isElliptic_of_map
#print axioms NT0220FiniteModelDescent.nonsingular_descends

#print axioms NT0220FiniteModelDescent.finite_model

#print axioms NT0220FiniteModelDescent.finite_model_with_point
end

/- Inlined verified source: .workspace/tmp/NT0220PointTransport.lean -/
section

namespace NT0220PointTransport

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq F] [DecidableEq L]

noncomputable def baseChangePoints (W : WeierstrassCurve F) :
    W.toAffine.Point →+ (W.map (algebraMap F L)).toAffine.Point := by
  classical
  exact WeierstrassCurve.Affine.Point.map (W' := W)
    (R := F) (S := F) (Algebra.ofId F L)

@[simp] theorem baseChangePoints_some (W : WeierstrassCurve F)
    (x y : F) (hxy : W.toAffine.Nonsingular x y) :
    baseChangePoints (L := L) W (.some x y hxy) =
      .some (algebraMap F L x) (algebraMap F L y)
        ((WeierstrassCurve.Affine.map_nonsingular x y
          (algebraMap F L).injective).mpr hxy) := by
  classical
  rfl

/-- Transport along equality of actual Weierstrass equations is additive. -/
noncomputable def equationPointsEquiv (W V : WeierstrassCurve L) (h : W = V) :
    W.toAffine.Point ≃+ V.toAffine.Point := by
  subst V
  exact AddEquiv.refl _

noncomputable def descentPointsMap (W₀ : WeierstrassCurve F)
    (W : WeierstrassCurve L) (hW : W₀.map (algebraMap F L) = W) :
    W₀.toAffine.Point →+ W.toAffine.Point :=
  (equationPointsEquiv _ _ hW).toAddMonoidHom.comp (baseChangePoints W₀)

@[simp] theorem descentPointsMap_some (W₀ : WeierstrassCurve F)
    (W : WeierstrassCurve L) (hW : W₀.map (algebraMap F L) = W)
    (x y : F) (hxy : W₀.toAffine.Nonsingular x y) :
    descentPointsMap W₀ W hW (.some x y hxy) =
      .some (algebraMap F L x) (algebraMap F L y)
        (hW ▸ (WeierstrassCurve.Affine.map_nonsingular x y
          (algebraMap F L).injective).mpr hxy) := by
  subst W
  rfl

end NT0220PointTransport
#print axioms NT0220PointTransport.baseChangePoints

#print axioms NT0220PointTransport.descentPointsMap
end

/- Inlined verified source: .workspace/tmp/NT0220AlgebraicTensorClosure.lean -/
section

open scoped TensorProduct

namespace NT0220AlgebraicTensorClosure

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [DecidableEq L]

/-- Tensor vanishing for every finite subextension suffices for an arbitrary
algebraic extension: each pure tensor descends with its curve and point. -/
theorem tensor_subsingleton_of_finite_models
    (D : Type*) [AddCommGroup D]
    (hfinite : ∀ (F : IntermediateField K L) [FiniteDimensional K F]
      [DecidableEq F] (W₀ : WeierstrassCurve F) [W₀.IsElliptic],
      Subsingleton (W₀.toAffine.Point ⊗[ℤ] D))
    (W : WeierstrassCurve L) [W.IsElliptic] :
    Subsingleton (W.toAffine.Point ⊗[ℤ] D) := by
  classical
  have htmul (P : W.toAffine.Point) (q : D) : P ⊗ₜ[ℤ] q = 0 := by
    cases P with
    | zero => exact TensorProduct.zero_tmul _ _
    | some x y hxy =>
      obtain ⟨F, hF, W₀, x₀, y₀, hell, hW, hx, hy, hxy₀⟩ :=
        NT0220FiniteModelDescent.finite_model_with_point (K := K) W x y hxy
      letI : FiniteDimensional K F := hF
      letI : W₀.IsElliptic := hell
      letI : Subsingleton (W₀.toAffine.Point ⊗[ℤ] D) := hfinite F W₀
      let f := NT0220PointTransport.descentPointsMap W₀ W hW
      have hp : f (.some x₀ y₀ hxy₀) = .some x y hxy := by
        rw [NT0220PointTransport.descentPointsMap_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx, hy⟩
      have hz : (WeierstrassCurve.Affine.Point.some x₀ y₀ hxy₀) ⊗ₜ[ℤ] q =
          (0 : W₀.toAffine.Point ⊗[ℤ] D) := Subsingleton.elim _ _
      have ht := congrArg
        (TensorProduct.map f.toIntLinearMap (LinearMap.id : D →ₗ[ℤ] D)) hz
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply,
        AddMonoidHom.coe_toIntLinearMap, hp, map_zero] using ht
  have hz (t : W.toAffine.Point ⊗[ℤ] D) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => exact htmul a b
    | add a b ha hb => simp [ha, hb]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end NT0220AlgebraicTensorClosure
#print axioms NT0220AlgebraicTensorClosure.tensor_subsingleton_of_finite_models
end

/- Inlined verified source: .workspace/tmp/NT0220AlgebraicLocalTensor.lean -/
section

namespace NT0220AlgebraicLocalTensor

open scoped TensorProduct

theorem algebraic_tensor_zero {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (hlp : l ≠ p) (Kv : Type*) [Field Kv] [Algebra ℚ_[l] Kv]
    [Algebra.IsAlgebraic ℚ_[l] Kv] [DecidableEq Kv]
    (W : WeierstrassCurve.Affine Kv) [W.IsElliptic] :
    Subsingleton (W.Point ⊗[ℤ] NT0220TensorBridge.QpZp p) := by
  apply NT0220AlgebraicTensorClosure.tensor_subsingleton_of_finite_models
    (K := ℚ_[l]) (L := Kv) (NT0220TensorBridge.QpZp p)
  intro F hfin hdec W₀ hell
  exact NT0220FiniteLocalTensor.finite_tensor_zero hlp F W₀

end NT0220AlgebraicLocalTensor

#print axioms NT0220AlgebraicLocalTensor.algebraic_tensor_zero
end

/- Inlined verified source: .workspace/tmp/NT0220FullImported.lean -/
section
/- @problem
id:          NT-0220
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Thm.2.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Thm_2_4.lean
status:      in-review
targets:     thm_2_4_i, thm_2_4_ii, thm_2_4_im_kappa
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/230
upstream:
reviewed_by:
defects:
-/

/- The following geometric multiplication proof is reused, with attribution, from
   solutions/SilvermanTate_P236_thm_6_19.lean (NT0213Closure). -/
namespace NT0213Closure
/-!
Inlined proof support from `.workspace/tmp/NT0213_MultiplicationFiber.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213MultiplicationFiber

open Polynomial

variable {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F)

/-- The division-polynomial equation prescribing the x-coordinate of an
`n`-multiple has a root over an algebraically closed field. -/
theorem exists_division_fiber_root (n : ℤ) (hn : n ≠ 0) (x : F) :
    ∃ z : F, (W.Φ n - C x * W.ΨSq n).IsRoot z := by
  let N := n.natAbs ^ 2
  have hN : 0 < N := by
    dsimp [N]
    exact pow_pos (Int.natAbs_pos.mpr hn) _
  have hdegΨ : (W.ΨSq n).natDegree < N := by
    calc
      (W.ΨSq n).natDegree ≤ N - 1 := W.natDegree_ΨSq_le n
      _ < N := Nat.sub_lt hN (by decide)
  have hcoeffΨ : (W.ΨSq n).coeff N = 0 :=
    coeff_eq_zero_of_natDegree_lt hdegΨ
  have hcoeff : (W.Φ n - C x * W.ΨSq n).coeff N = 1 := by
    rw [coeff_sub, coeff_C_mul, hcoeffΨ, mul_zero, sub_zero]
    exact W.coeff_Φ n
  have hnonzero : W.Φ n - C x * W.ΨSq n ≠ 0 := by
    intro hzero
    have := congrArg (fun P : Polynomial F => P.coeff N) hzero
    simp [hcoeff] at this
  have hdegree : (W.Φ n - C x * W.ΨSq n).natDegree = N := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · have hleft : (W.Φ n).natDegree ≤ N := by
        simpa [N] using W.natDegree_Φ_le n
      have hright : (C x * W.ΨSq n).natDegree ≤ N :=
        (natDegree_C_mul_le x (W.ΨSq n)).trans hdegΨ.le
      simpa only [max_self] using
        (natDegree_sub_le_of_le hleft hright :
          (W.Φ n - C x * W.ΨSq n).natDegree ≤ max N N)
    · rw [hcoeff]
      exact one_ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (W.Φ n - C x * W.ΨSq n) (by
    rw [degree_eq_natDegree hnonzero, hdegree]
    exact_mod_cast hN.ne')
  exact ⟨z, hz⟩

/-- Coprimality removes the exceptional roots where the division-polynomial
denominator vanishes. The coprimality itself requires the elliptic-curve
multiplication theory and is kept as an explicit hypothesis here. -/
theorem exists_division_fiber_root_nonzero (n : ℤ) (hn : n ≠ 0)
    (hcop : IsCoprime (W.Φ n) (W.ΨSq n)) (x : F) :
    ∃ z : F, (W.Φ n - C x * W.ΨSq n).IsRoot z ∧
      (W.ΨSq n).eval z ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_division_fiber_root W n hn x
  refine ⟨z, hz, ?_⟩
  rcases aeval_ne_zero_of_isCoprime hcop z with hφ | hψ
  · intro hzero
    have hroot : (W.Φ n).eval z = 0 := by
      have hz' : (W.Φ n - C x * W.ΨSq n).eval z = 0 := hz
      simpa [eval_sub, eval_mul, eval_C, hzero] using hz'
    exact hφ (by simpa only [aeval_def] using hroot)
  · simpa only [aeval_def] using hψ

#print axioms exists_division_fiber_root
#print axioms exists_division_fiber_root_nonzero

end NT0213MultiplicationFiber
end

/-!
Inlined proof support from `.workspace/tmp/NT0213DivisionPoint.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213DivisionPoint

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

noncomputable local instance : DecidableEq F := Classical.decEq F

/-- The polynomial formula for the x-coordinate of a doubled affine point. -/
theorem doubling_x_coordinate {x y : F}
    (hxy : W.toAffine.Equation x y)
    (hy : y ≠ W.toAffine.negY x y) :
    (W.Φ 2).eval x =
      (W.ΨSq 2).eval x *
        W.toAffine.addX x x (W.toAffine.slope x x y y) := by
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  rw [W.Φ_two, W.ΨSq_two, W.toAffine.slope_of_Y_ne rfl hy]
  simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Affine.addX, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  field_simp [hd]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    WeierstrassCurve.Affine.negY] at ⊢
  linear_combination
    (4 * (x ^ 4 - (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 -
      2 * (W.a₃ ^ 2 + 4 * W.a₆) * x -
      (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
        W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) +
      (4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 +
        2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
        (W.a₃ ^ 2 + 4 * W.a₆)) * ((W.a₁ ^ 2 + 4 * W.a₂) + 8 * x)) * heq

/-- The point addition operation uses precisely the x-coordinate in the
division-polynomial doubling identity. -/
theorem doubling_point {x y : F} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) :
    2 • (Point.some x y h) =
      Point.some
        (W.toAffine.addX x x (W.toAffine.slope x x y y))
        (W.toAffine.addY x x y (W.toAffine.slope x x y y))
        (W.toAffine.nonsingular_add h h (fun hxy => hy hxy.right)) := by
  rw [two_nsmul]
  exact Point.add_self_of_Y_ne hy

/-- The polynomial quotient of the EDS numerator by `ψ₂`. -/
noncomputable def omegaQuotient (n : ℤ) : F[X][Y] :=
  (C (W.preΨ (n + 2)) * C (W.preΨ (n - 1)) ^ 2 -
    C (W.preΨ (n - 2)) * C (W.preΨ (n + 1)) ^ 2) *
      if Even n then 1 else W.ψ₂

/-- The numerator in the general y-coordinate formula factors through `ψ₂`.
The even division polynomials carry one factor of `ψ₂`. -/
theorem omega_numerator_eq (n : ℤ) :
    W.Ψ (n + 2) * W.Ψ (n - 1) ^ 2 -
      W.Ψ (n - 2) * W.Ψ (n + 1) ^ 2 = W.ψ₂ * omegaQuotient W n := by
  by_cases hn : Even n
  · have hp : Even (n + 2) := by simpa using hn.add (by decide : Even (2 : ℤ))
    have hm : Even (n - 2) := by simpa using hn.sub (by decide : Even (2 : ℤ))
    have hmo : ¬Even (n - 1) := by
      simpa [Int.even_sub, hn] using (show ¬Even (1 : ℤ) by decide)
    have hpo : ¬Even (n + 1) := by
      simpa [Int.even_add, hn] using (show ¬Even (1 : ℤ) by decide)
    simp only [omegaQuotient, if_pos hn, mul_one, WeierstrassCurve.Ψ,
      if_pos hp, if_pos hm, if_neg hmo,
      if_neg hpo, mul_one]
    ring
  · have hp : ¬Even (n + 2) := by simpa [Int.even_add, hn] using hn
    have hm : ¬Even (n - 2) := by simpa [Int.even_sub, hn] using hn
    have hmo : Even (n - 1) := by
      simpa [Int.even_sub] using (Int.not_even_iff_odd.mp hn)
    have hpo : Even (n + 1) := by
      simpa [Int.even_add] using (Int.not_even_iff_odd.mp hn)
    simp only [omegaQuotient, if_neg hn, WeierstrassCurve.Ψ,
      if_neg hp, if_neg hm, if_pos hmo,
      if_pos hpo, mul_one]
    ring

theorem omega_numerator_divisible (n : ℤ) :
    W.ψ₂ ∣ W.Ψ (n + 2) * W.Ψ (n - 1) ^ 2 -
      W.Ψ (n - 2) * W.Ψ (n + 1) ^ 2 := by
  exact ⟨omegaQuotient W n, omega_numerator_eq W n⟩

/-- The y numerator for a general Weierstrass equation. The `a₁` and `a₃`
terms account for the change from `2y` to `2y + a₁x + a₃`. -/
noncomputable def omegaPolynomial (n : ℤ) : F[X][Y] :=
  C (C ((2 : F)⁻¹)) * (omegaQuotient W n -
    C (C W.a₁ * W.Φ n) * W.Ψ n - C (C W.a₃) * W.Ψ n ^ 3)

noncomputable def divisionX (n : ℤ) (x : F) : F :=
  (W.Φ n).eval x / (W.ΨSq n).eval x

noncomputable def divisionY (n : ℤ) (x y : F) : F :=
  ((omegaPolynomial W n).eval (C y)).eval x /
    ((W.Ψ n).eval (C y)).eval x ^ 3

@[simp] theorem omegaQuotient_one : omegaQuotient W 1 = W.ψ₂ := by
  simp [omegaQuotient]

@[simp] theorem omegaQuotient_two : omegaQuotient W 2 = C W.preΨ₄ := by
  simp [omegaQuotient]

@[simp] theorem divisionX_one (x : F) : divisionX W 1 x = x := by
  simp [divisionX]

@[simp] theorem divisionY_one [NeZero (2 : F)] (x y : F) :
    divisionY W 1 x y = y := by
  simp [divisionY, omegaPolynomial, WeierstrassCurve.ψ₂]
  field_simp
  rw [show (W.toAffine.polynomialY.eval (C y)).eval x =
    W.toAffine.polynomialY.evalEval x y by rfl,
    W.toAffine.evalEval_polynomialY]
  ring

set_option maxRecDepth 8192 in
/-- The second y-coordinate agrees with affine doubling. -/
theorem doubling_y_coordinate [NeZero (2 : F)] {x y : F}
    (hxy : W.toAffine.Equation x y)
    (hy : y ≠ W.toAffine.negY x y) :
    divisionY W 2 x y =
      W.toAffine.addY x x y (W.toAffine.slope x x y y) := by
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  have hpsi : ((W.ψ₂.eval (C y)).eval x) =
      y - W.toAffine.negY x y := by
    simp [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY,
      WeierstrassCurve.Affine.negY]
    ring
  rw [W.toAffine.slope_of_Y_ne rfl hy]
  simp only [divisionY, omegaPolynomial, omegaQuotient_two, WeierstrassCurve.Ψ_two,
    WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  rw [hpsi]
  simp only [WeierstrassCurve.Affine.negY]
  have hd' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    convert hd using 1 <;> simp only [WeierstrassCurve.Affine.negY] <;> ring
  let d : F := 2 * y + W.a₁ * x + W.a₃
  let t : F := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hpoly :
      (W.preΨ₄.eval x) + 2 * t ^ 3 + 4 * W.a₁ * t ^ 2 * d +
        2 * (W.a₁ ^ 2 - W.a₂ - 3 * x) * t * d ^ 2 +
        (d - W.a₁ * (2 * W.a₂ + 5 * x)) * d ^ 3 -
        W.a₁ * (W.Φ 2).eval x * d = 0 := by
    simp only [WeierstrassCurve.preΨ₄, WeierstrassCurve.Φ_two,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    dsimp [d, t]
    linear_combination
      (-2 * W.a₁ ^ 4 * x - 2 * W.a₁ ^ 3 * W.a₃ -
        12 * W.a₁ ^ 2 * W.a₂ * x - 2 * W.a₁ ^ 2 * W.a₄ -
        18 * W.a₁ ^ 2 * x ^ 2 - 8 * W.a₁ * W.a₂ * W.a₃ -
        4 * W.a₁ * W.a₃ * x - 16 * W.a₂ ^ 2 * x -
        8 * W.a₂ * W.a₄ - 56 * W.a₂ * x ^ 2 +
        8 * W.a₃ ^ 2 - 8 * W.a₄ * x + 16 * W.a₆ -
        56 * x ^ 3 + 16 * y ^ 2 -
        2 * y * (W.a₁ ^ 3 + 4 * W.a₁ * W.a₂ - 8 * W.a₃)) * heq
  have hden : y - (-y - W.toAffine.a₁ * x - W.toAffine.a₃) = d := by
    dsimp [d]
    ring
  rw [hden]
  have hd0 : d ≠ 0 := hd'
  field_simp [hd0]
  linear_combination hpoly

/-- On a curve point, the squared second division polynomial is the square
of the tangent denominator. -/
theorem psiSq_two_eval {x y : F} (hxy : W.toAffine.Equation x y) :
    (W.ΨSq 2).eval x = (y - W.toAffine.negY x y) ^ 2 := by
  have heq := (W.toAffine.equation_iff' x y).mp hxy
  rw [W.ΨSq_two]
  simp only [WeierstrassCurve.Ψ₂Sq, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_ofNat, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * heq

/-- The x quotient of the second division polynomial is affine doubling. -/
theorem divisionX_two {x y : F} (hxy : W.toAffine.Equation x y)
    (hy : y ≠ W.toAffine.negY x y) :
    divisionX W 2 x =
      W.toAffine.addX x x (W.toAffine.slope x x y y) := by
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hsq := psiSq_two_eval W hxy
  have hx := doubling_x_coordinate W hxy hy
  rw [divisionX, hx, hsq]
  field_simp [hd]

/-- The second division-polynomial quotients give the doubled point. -/
theorem divisionCoordinates_two [NeZero (2 : F)] {x y : F}
    (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) :
    ∃ h₂ : W.toAffine.Nonsingular (divisionX W 2 x) (divisionY W 2 x y),
      2 • (Point.some x y h) =
        Point.some (divisionX W 2 x) (divisionY W 2 x y) h₂ := by
  have hx := divisionX_two W h.left hy
  have hy' := doubling_y_coordinate W h.left hy
  refine ⟨?_, ?_⟩
  · rw [hx, hy']
    exact W.toAffine.nonsingular_add h h (fun hxy => hy hxy.right)
  · simpa only [hx, hy'] using doubling_point W h hy

end NT0213DivisionPoint
end

/-!
Inlined proof support from `.workspace/tmp/NEWNT0213WardSpecialization.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section
/-
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/

/-!
# Port of the net-relation proof that `normEDS` is an elliptic sequence

This file ports the "net-relation" machinery of the elliptic-divisibility-sequence
development from **mathlib4 PR #13155**
(`Mathlib/NumberTheory/EllipticDivisibilitySequence.lean` at that PR's head),
authored by **Junyan Xu (`alreadydone`)** and **David Angdinata**. The mathematical
content, the proof strategy, and every certificate below are THEIR work; this file
only transcribes their `namespace EllSequence` block onto this repository's pinned
Mathlib v4.31.0 (adapting for 2024 → v4.31 API drift) and is *not* original work of
this repository.

Mathlib v4.31.0 already provides `IsEllSequence`, `normEDS`, `preNormEDS`,
`normEDS_odd`, `normEDS_even`, `normEDS_neg`, `map_normEDS`, etc., but leaves open the
TODO that `normEDS` satisfies `IsEllSequence`. The ported block is wrapped in a fresh
`namespace EDSPort` so that its local `IsEllSequence` / `Rel₃` definitions do not clash
with Mathlib's top-level `IsEllSequence` (to which they are definitionally equal).

The block is self-contained over a free sequence `W : ℤ → R` and culminates in
`EDSPort.of_oddRec_evenRec`. The final theorem `normEDS_isEllSequence` instantiates it
over the integral domain `MvPolynomial (Fin 3) ℤ` and transports to an arbitrary
`CommRing` via the evaluation homomorphism and `map_normEDS`, mirroring the transport
idiom used elsewhere in this repository.
-/

universe u v w

variable {R : Type u} [CommRing R] (W : ℤ → R)

open scoped nonZeroDivisors

namespace EDSPort

/-- The expression `W((m+n)/2) * W((m-n)/2)` is the basic building block of elliptic relations,
where integers `m` and `n` should have the same parity. -/
private def addMulSub (m n : ℤ) : R := W ((m + n).tdiv 2) * W ((m - n).tdiv 2)
/- Implementation note: we use `Int.tdiv _ 2` instead of `_ / 2` so that `(-m).tdiv 2 = -(m.tdiv 2)`
and lemmas like `addMulSub_neg_left` hold unconditionally, even though in the case we care about
(`m` and `n` both even or both odd) both are equal. -/

/-- The four-index elliptic relation, defined in terms of `addMulSub`,
featuring the three partitions of four indices into two pairs.
Intended to apply to four integers of the same parity. -/
private def rel₄ (a b c d : ℤ) : R :=
  addMulSub W a b * addMulSub W c d
    - addMulSub W a c * addMulSub W b d
    + addMulSub W a d * addMulSub W b c

/-- The defining property of elliptic nets in [Stange2011],
equivalent to a suitable valid (same-parity indices) `rel₄` relation,
but here only the first three indices enjoy symmetry under permutation,
while in `rel₄` all four indices can be freely permuted.

The order of the last two terms are changed and two signs are swapped compared to Stange's
paper to make the equivalence with elliptic relations unconditional (indepedent of W
being an odd function). This should also avoid peculiarities in characteristic 3. -/
def net (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r
    - W (p + r + s) * W (p - r) * W (q + s) * W q
    + W (q + r + s) * W (q - r) * W (p + s) * W p

variable {W} in
private lemma net_eq_rel₄ {p q r s : ℤ} :
    net W p q r s = rel₄ W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [net, rel₄, addMulSub, add_add_add_comm _ s, add_sub_add_comm, sub_self, add_zero,
    add_assoc, ← two_mul, add_sub_cancel_right, ← left_distrib, ← mul_sub_left_distrib,
    Int.mul_tdiv_cancel_left _ two_ne_zero]
  ring

/-- The three-index elliptic relation, obtained by
specializing to `d = 0` in the four-index relation. -/
def Rel₃ (m n r : ℤ) : Prop :=
  W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

/-- The proposition that a sequence indexed by integers is an elliptic sequence. -/
def IsEllSequence : Prop :=
  ∀ m n r : ℤ, Rel₃ W m n r

/-- The numerator of an invariant of an elliptic sequence, such that for each `s`,
`invarNum s n / invarDenom s n` is a constant independent of `n`. -/
def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

/-- The denominator of an invariant of an elliptic sequence. -/
def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

theorem invarNum_mul_invarDenom_of_net (net_eq_zero : ∀ p q r s, net W p q r s = 0) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  linear_combination (norm := (simp_rw [invarNum, invarDenom, net]; ring_nf))
    net_eq_zero m n s 0 * W m * W n * W (2 * s) ^ 2
      - (net_eq_zero m n s s * W (m - s) * W (n - s)
        + net_eq_zero (m - s) (n - s) s s * W (m + s) * W (n + s)
        - net_eq_zero (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

lemma net_add_sub_iff (m n : ℤ) :
    net W (m + n) m (m - n) n = 0 ↔
      W (2 * (m + n)) * W (m - n) * W m * W n =
        (W (2 * m + n) * W (2 * n) * W m - W (m + 2 * n) * W (2 * m) * W n) * W (m + n) := by
  rw [net]
  conv_rhs => rw [← sub_eq_zero]
  ring_nf


private lemma addMulSub_even (m n : ℤ) : addMulSub W (2 * m) (2 * n) = W (m + n) * W (m - n) := by
  simp_rw [addMulSub, ← left_distrib, ← mul_sub_left_distrib, Int.mul_tdiv_cancel_left _ two_ne_zero]

private lemma addMulSub_odd (m n : ℤ) :
    addMulSub W (2 * m + 1) (2 * n + 1) = W (m + n + 1) * W (m - n) := by
  have h k := Int.mul_tdiv_cancel_left k two_ne_zero
  rw [addMulSub, ← h (m + n + 1), ← h (m - n)]; congr <;> ring

private lemma addMulSub_self (zero : W 0 = 0) (m : ℤ) : addMulSub W m m = 0 := by
  rw [addMulSub, sub_self, Int.zero_tdiv, zero, mul_zero]

private lemma addMulSub_neg_left (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W (-m) n = addMulSub W m n := by
  simp_rw [addMulSub, ← neg_add', neg_add_eq_sub, ← neg_sub m, Int.neg_tdiv, neg]; ring

private lemma addMulSub_neg_right (m n : ℤ) : addMulSub W m (-n) = addMulSub W m n := by
  rw [addMulSub, addMulSub, mul_comm]; abel_nf

private lemma addMulSub_abs_left (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W |m| n = addMulSub W m n := by
  obtain h | h := abs_choice m <;> simp only [h, addMulSub_neg_left W neg]

private lemma addMulSub_abs_right (m n : ℤ) : addMulSub W m |n| = addMulSub W m n := by
  obtain h | h := abs_choice n <;> simp only [h, addMulSub_neg_right]

private lemma addMulSub_swap (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W m n = - addMulSub W n m := by
  rw [addMulSub, addMulSub, ← neg_sub, Int.neg_tdiv, neg]; ring_nf

private lemma rel₃_iff_rel₄_eq_zero (m n r : ℤ) :
    Rel₃ W m n r ↔ rel₄ W (2 * m) (2 * n) (2 * r) 0 = 0 := by
  rw [rel₄, ← mul_zero 2, Rel₃]
  simp_rw [addMulSub_even, add_zero, sub_zero]
  convert sub_eq_zero.symm using 2; ring

section transf

variable (a b c d : ℤ)

/-- The proposition that the four indices are all nonnegative and strictly decreasing. -/
def StrictAnti₄ : Prop := 0 ≤ d ∧ d < c ∧ c < b ∧ b < a

/-- The proposition that the four indices are of the same parity. -/
def HaveSameParity₄ : Prop :=
  a.negOnePow = b.negOnePow ∧ b.negOnePow = c.negOnePow ∧ c.negOnePow = d.negOnePow

/-- The average of four indices. -/
def avg₄ : ℤ := (a + b + c + d) / 2

namespace HaveSameParity₄
open Int Equiv

variable {W a b c d} (same : HaveSameParity₄ a b c d)

include same in
private lemma rel₄_eq_net : rel₄ W a b c d = net W ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d := by
  have h := @Int.two_mul_ediv_two_of_even
  rw [net_eq_rel₄, h, h, h]; · simp_rw [sub_add_cancel]
  all_goals simp only [← negOnePow_eq_iff, same.1, same.2.1, same.2.2]

include same in
lemma even_sum : Even (a + b + c + d) := by
  simp_rw [← negOnePow_eq_one_iff, negOnePow_add,
    same.1, same.2.1, same.2.2, units_mul_self, one_mul, units_mul_self]

include same in
lemma avg₄_add_avg₄ : avg₄ a b c d + avg₄ a b c d = a + b + c + d := by
  rw [← two_mul]; exact Int.mul_ediv_cancel' same.even_sum.two_dvd

include same in
lemma same₀₃ : a.negOnePow = d.negOnePow := by rw [same.1, same.2.1, same.2.2]

include same in
protected lemma abs : HaveSameParity₄ |a| |b| |c| |d| := by
  simpa only [HaveSameParity₄, negOnePow_abs] using same

lemma perm (σ : Perm (Fin 4)) :
    ∀ t : Fin 4 → ℤ, HaveSameParity₄ (t 0) (t 1) (t 2) (t 3) →
      HaveSameParity₄ (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) := by
  have h := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rintro t ⟨h₀₁, h₁₂, h₂₃⟩; fin_cases i
    exacts [⟨h₀₁.symm, h₀₁ ▸ h₁₂, h₂₃⟩, ⟨h₀₁ ▸ h₁₂, h₁₂.symm, h₁₂ ▸ h₂₃⟩,
      ⟨h₀₁, h₁₂ ▸ h₂₃, h₂₃.symm⟩]
  | one => exact fun _ ↦ id
  | mul σ τ _ _ ihσ ihτ =>
    intro t same; simp_rw [Perm.mul_apply]; exact ihτ (t ∘ σ) (ihσ _ same)

include same in
lemma six_le_of_strictAnti₄ (anti : StrictAnti₄ a b c d) : 6 ≤ a := by
  simp_rw [HaveSameParity₄, negOnePow_eq_iff] at same
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  rw [← add_two_le_iff_lt_of_even_sub] at hdc hcb hba
  · linarith
  exacts [same.1, same.2.1, same.2.2]

variable (W) in
/-- A hybrid product formed by one factor from an `addMulSub` and one from another `addMulSub`. -/
private def addMulSub₄ (a b c d : ℤ) : R := W ((a + b).tdiv 2) * W ((c - d).tdiv 2)

private lemma addMulSub₄_mul_addMulSub₄ :
    addMulSub₄ W a b c d * addMulSub₄ W c d a b = addMulSub W a b * addMulSub W c d := by
  simp_rw [addMulSub₄, addMulSub]; ring

/-! Preservation of `rel₄`, `HaveSameParity₄`, and `strictAnti₄` under the transformation
  `(a,b,c,d) ↦ (avg₄ a b c d - d, avg₄ a b c d - c, avg₄ a b c d - b, |avg₄ a b c d - a|)`. -/

include same in
private lemma addMulSub_transf :
    addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - c) = addMulSub₄ W a b c d ∧
      addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - b) = addMulSub₄ W a c b d ∧
      addMulSub W (avg₄ a b c d - d) |avg₄ a b c d - a| = addMulSub₄ W b c a d ∧
      addMulSub W (avg₄ a b c d - c) (avg₄ a b c d - b) = addMulSub₄ W a d b c ∧
      addMulSub W (avg₄ a b c d - c) |avg₄ a b c d - a| = addMulSub₄ W b d a c ∧
      addMulSub W (avg₄ a b c d - b) |avg₄ a b c d - a| = addMulSub₄ W c d a b := by
  simp_rw [addMulSub_abs_right, addMulSub, addMulSub₄, sub_add_sub_comm, same.avg₄_add_avg₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

include same in
private theorem rel₄_transf :
    rel₄ W (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| =
      rel₄ W a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := same.addMulSub_transf (W := W)
  simp_rw [rel₄, h₁, h₂, h₃, h₄, h₅, h₆, addMulSub₄_mul_addMulSub₄, mul_comm]

include same in
theorem transf : HaveSameParity₄
    (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  simp_rw [HaveSameParity₄, negOnePow_abs, negOnePow_sub, same.1, same.2.1, same.2.2, true_and]

include same in
theorem strictAnti₄_transf (anti : StrictAnti₄ a b c d) :
    StrictAnti₄ (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← sub_pos]
  · rw [sub_neg_eq_add, sub_add_sub_comm, same.avg₄_add_avg₄]; linarith only [hd, hdc]
  all_goals linarith only [hdc, hcb, hba]

end HaveSameParity₄

end transf

/-- The four-index elliptic relation multiplied by a two-index "coefficient". -/
def rel₆ (k l a b c d : ℤ) : R := addMulSub W k l * rel₄ W a b c d

/-! In the following three key lemmas we use `m`, `n`, `r`, `s` to denote "free" indices and
`c`, `d` to denote "fixed" indices. -/

/-- A `rel₄` with a fixed index and three free indices can be expressed in terms of
three `rel₄`s with two fixed indices and two free indices that share one fixed index
(the larger one) and two free indices with the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private lemma rel₆_eq₃ (c d m n r : ℤ) :
    rel₆ W c d m n r c = rel₆ W m c n r c d - rel₆ W n c m r c d + rel₆ W r c m n c d := by
  simp_rw [rel₆, rel₄]; ring

/-- A `rel₄` with a fixed index and three free indices can be expressed in terms of
three `rel₄`s with two fixed indices and two free indices that share one fixed index
(the smaller one) and two free indices with the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private lemma rel₆_eq₃' (c d m n r : ℤ) :
    rel₆ W c d m n r d = rel₆ W m d n r c d - rel₆ W n d m r c d + rel₆ W r d m n c d := by
  simp_rw [rel₆, rel₄]; ring

/-- A `rel₄` with four free indices can be expressed in terms of ten `rel₄`s
with one or two indices chosen from two possibilities (fixed indices) and
the other indices chosen from the indices of the first `rel₄`.
The coefficient before the first `rel₄` is `addMulSub` applied to the two fixed indices. -/
private theorem rel₆_eq₁₀ (c d m n r s : ℤ) :
    rel₆ W c d m n r s =
      rel₆ W n d m r s c - rel₆ W r d m n s c + rel₆ W s d m n r c
      + rel₆ W n c m r s d - rel₆ W r c m n s d + rel₆ W s c m n r d
      + rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d
      - 2 * rel₆ W m d n r s c := by
  simp_rw [rel₆, rel₄]; ring

/-- It is also possible to directly express an arbitrary `rel₄`
in terms of `rel₄`s with the last two indices fixed. -/
private theorem addMulSub_sq_mul_rel₄_eq₉ (c d m n r s : ℤ) :
    (addMulSub W c d) ^ 2 * rel₄ W m n r s =
      addMulSub W m c * (rel₆ W n d r s c d - rel₆ W r d n s c d + rel₆ W s d n r c d)
                    -- = rel₆ W c d n r s d ↑ by rel₆_eq₃'   = rel₆ W c d n r s c ↓ by rel₆_eq₃
      - addMulSub W m d * (rel₆ W n c r s c d - rel₆ W r c n s c d + rel₆ W s c n r c d)
      + addMulSub W c d * (rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d) := by
                         -- the third row in RHS of rel₆_eq₁₀
  simp_rw [rel₆, rel₄]; ring

/-- The recurrence defining odd terms of an elliptic sequence,
a particular case of the elliptic relation according to `rel₃_iff_oddRec`. -/
def OddRec (m : ℤ) : Prop :=
  W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

/-- The recurrence defining even terms of an elliptic sequence, a particular case
of the elliptic relation according to `rel₃_iff_evenRec` and `rel₄_iff_evenRec`. -/
def EvenRec (m : ℤ) : Prop :=
  W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)

private lemma rel₃_iff_oddRec (m : ℤ) : Rel₃ W (m + 1) m 1 ↔ OddRec W m := by
  rw [Rel₃, OddRec]; ring_nf

private lemma rel₃_iff_evenRec (m : ℤ) : Rel₃ W (m + 1) (m - 1) 1 ↔ EvenRec W m := by
  rw [Rel₃, EvenRec]; ring_nf

private lemma rel₄_iff_evenRec (m : ℤ) : rel₄ W (2 * m + 1) (2 * m - 1) 3 1 = 0 ↔ EvenRec W m := by
  rw [iff_comm, EvenRec, ← sub_eq_zero, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
  show _ ↔ rel₄ W (2 * m + 1) (2 * (m - 1) + 1) (2 * 1 + 1) (2 * 0 + 1) = 0
  simp_rw [rel₄, addMulSub_odd]; ring_nf

/-- The minimal possible fourth index in the four-index elliptic relation given the first index. -/
def dMin (a : ℤ) : ℤ := if Even a then 0 else 1
/-- The minimal possible third index in the four-index elliptic relation given the first index. -/
def cMin (a : ℤ) : ℤ := dMin a + 2

lemma dMin_nonneg (a : ℤ) : 0 ≤ dMin a := by rw [dMin]; split_ifs <;> decide

lemma dMin_lt_cMin (a : ℤ) : dMin a < cMin a := lt_add_of_pos_right _ zero_lt_two

lemma negOnePow_cMin_eq_dMin (a : ℤ) : (cMin a).negOnePow = (dMin a).negOnePow := by
  rw [cMin, Int.negOnePow_add]; exact mul_one _

lemma negOnePow_dMin (a : ℤ) : (dMin a).negOnePow = a.negOnePow := by
  rw [dMin]
  split_ifs with h
  · rw [Int.negOnePow_even _ h, Int.negOnePow_even (0 : ℤ) ⟨0, by ring⟩]
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h), Int.negOnePow_odd (1 : ℤ) ⟨0, by ring⟩]

lemma negOnePow_cMin (a : ℤ) : (cMin a).negOnePow = a.negOnePow := by
  rw [negOnePow_cMin_eq_dMin, negOnePow_dMin]

variable {W}
private lemma addMulSub_mem_nonZeroDivisors (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (a : ℤ) :
    addMulSub W (cMin a) (dMin a) ∈ R⁰ := by
  rw [cMin, dMin]; split_ifs; exacts [mul_mem one one, mul_mem two one]

lemma dMin_le {a b : ℤ} (same : a.negOnePow = b.negOnePow) (h : 0 ≤ b) : dMin a ≤ b := by
  rw [dMin]; split_ifs with odd
  exacts [h, h.lt_of_ne (by rintro rfl; exact odd (a.negOnePow_eq_one_iff.mp same))]

open Int

section Rel₄OfValid

variable (W) in
/-- The four-index elliptic relation restricted to the case where the four indices are
nonnegative, have the same parity and are strictly decreasing. -/
private def Rel₄OfValid (a b c d : ℤ) : Prop :=
  HaveSameParity₄ a b c d → StrictAnti₄ a b c d → rel₄ W a b c d = 0

variable {a c₀ d₀ : ℤ} (par : c₀.negOnePow = d₀.negOnePow) (le : 0 ≤ d₀) (lt : d₀ < c₀)
  (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b c₀ d₀) (mem : addMulSub W c₀ d₀ ∈ R⁰)

include par le lt rel mem in
/-- If `rel₄` holds for all quadruples of the form `(a', b, c₀, d₀)` for arbitrary `b` and
`a' < a`, then it holds for `(a, b, c, c₀)` and `(a, b, c, d₀)` for arbitrary `b` and `c`
(subject to some technical conditions). -/
private lemma rel₄_fix₁_of_fix₂ (b c : ℤ) :
    Rel₄OfValid W a b c c₀ ∧ (c₀ < c → Rel₄OfValid W a b c d₀) := by
  refine ⟨fun same anti ↦ mem.2 _ ?_, fun _hc same anti ↦ mem.2 _ ?_⟩ <;> rw [mul_comm, ← rel₆]
  on_goal 1 => rw [rel₆_eq₃]; have _hc := trivial
  on_goal 2 => rw [rel₆_eq₃']
  all_goals simp_rw [rel₆]; rw [rel le_rfl, rel le_rfl, rel anti.2.2.2.le]
  iterate 2
    simp_rw [mul_zero, add_zero, sub_zero]
    iterate 3
      simp only [HaveSameParity₄, par, same.1, same.2.1, same.2.2, true_and]
      refine ⟨le, lt, ?_, ?_⟩ <;> linarith only [_hc, anti.2.1, anti.2.2.1, anti.2.2.2]

include par le lt rel mem in
/-- If `rel₄` holds for all quadruples of the form `(a', b, c₀, d₀)` for arbitrary `b` and
`a' < a`, then it holds for `(a, b, c, d)` for arbitrary `b`, `c` and `d`
(subject to some technical conditions). -/
private lemma rel₄_of_fix₂ (b c d : ℤ) (hc : c₀ < d) (par' : d.negOnePow = d₀.negOnePow) :
    Rel₄OfValid W a b c d := fun same ⟨_, hdc, hcb, hba⟩ ↦ mem.2 _ <| by
  rw [mul_comm, ← rel₆, rel₆_eq₁₀]; simp_rw [rel₆]
  have fix₁ b c := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).1
  have fix₂ {b c} := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).2
  rw [fix₁, fix₁, fix₁, fix₂ hc, fix₂ hc, fix₂ (hc.trans hdc), rel le_rfl, rel le_rfl,
    rel le_rfl, (rel₄_fix₁_of_fix₂ par le lt (fun h ↦ rel <| h.trans hba.le) mem _ _).1]
  · simp_rw [mul_zero, add_zero, sub_zero]
  iterate 10
    simp only [HaveSameParity₄, par, par', same.1, same.2.1, same.2.2, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hc, le, lt, hdc, hcb, hba]

/-- Specialize previous lemmas to the case `c₀ = cMin a` and `d₀ = dMin a`,
and combine them to remove technical conditions about the relative order of the indices. -/
private theorem rel₄_of_min₂ (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b (cMin a) (dMin a)) (b c d : ℤ) :
    Rel₄OfValid W a b c d := fun same anti ↦ by
  obtain hc|hc := lt_or_ge (cMin a) d
  · refine rel₄_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
      (addMulSub_mem_nonZeroDivisors one two a) _ _ _ hc ?_ same anti
    rw [negOnePow_dMin, same.1, same.2.1, same.2.2]
  have fix := rel₄_fix₁_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
    (addMulSub_mem_nonZeroDivisors one two a) b c
  obtain rfl|hc := hc.eq_or_lt
  · exact fix.1 same anti
  obtain rfl : dMin a = d := (dMin_le same.same₀₃ anti.1).antisymm <| by
    rwa [← add_two_le_iff_lt_of_even_sub, cMin, add_le_add_iff_right] at hc
    rw [← negOnePow_eq_iff, negOnePow_cMin, same.same₀₃]
  obtain rfl|hc : cMin a = c ∨ _ := ((add_two_le_iff_lt_of_even_sub <| by
    rw [← negOnePow_eq_iff, negOnePow_dMin, same.1, same.2.1]).mpr anti.2.1).eq_or_lt
  exacts [rel le_rfl same anti, fix.2 hc same anti]

-- The main inductive argument.
private theorem rel₄_of_anti_oddRec_evenRec (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m) :
    ∀ ⦃a b c d : ℤ⦄, Rel₄OfValid W a b c d :=
  -- apply induction on `a`
  Int.strongRec (m := 6) -- if `a < 6` the conclusion holds vacuously
    (fun a ha b c d same anti ↦ absurd (same.six_le_of_strictAnti₄ anti) (by omega))
    -- otherwise, it suffices to deal with the "minimal" case `c = cMin a` and `d = dMin a`
    fun a h6 ih ↦ rel₄_of_min₂ one two fun {a' b} haa same anti ↦ by
  obtain ha'|ha' := haa.lt_or_eq
  · -- if `a' < a`, apply the inductive hypothesis
    exact ih _ ha' same anti
  obtain hba|rfl := lt_or_eq_of_le <| show b + 2 ≤ a' from
    (add_two_le_iff_lt_of_even_sub <| (negOnePow_eq_iff _ _).1 same.1).mpr anti.2.2.2
  · -- if `b + 2 < a'`, apply `transf` and then the inductive hypothesis is applicable
    rw [← same.rel₄_transf]
    refine ih _ ?_ same.transf (same.strictAnti₄_transf anti)
    rw [avg₄, sub_lt_iff_lt_add, Int.ediv_lt_iff_lt_mul zero_lt_two, ← ha', cMin]
    linarith only [hba]
  obtain ⟨m, rfl|rfl⟩ := b.even_or_odd'
  -- the `b + 2 = a'` case is handled by oddRec or evenRec depending on the parity of `b`
  · have ea : Even a := by rw [← ha']; exact (even_two_mul _).add even_two
    have hm2 : m ≥ 2 := by linarith only [h6, ha']
    simp_rw [cMin, dMin, if_pos ea]
    convert (rel₃_iff_rel₄_eq_zero W (m + 1) m 1).mp
      ((rel₃_iff_oddRec W m).mpr <| oddRec _ hm2) using 2 <;> ring
  · have nea : ¬ Even a := by
      rw [← ha', Int.not_even_iff_odd]; convert odd_two_mul_add_one (m + 1) using 1; ring
    have hm3 : m + 1 ≥ 3 := by linarith only [h6, ha']
    simp_rw [cMin, dMin, if_neg nea]
    convert (rel₄_iff_evenRec W (m + 1)).mpr (evenRec _ hm3) using 2 <;> ring

end Rel₄OfValid

section Perm

variable (neg : ∀ k, W (-k) = -W k)

include neg in
private lemma rel₄_abs {m n r s : ℤ} : rel₄ W |m| |n| |r| |s| = rel₄ W m n r s := by
  simp_rw [rel₄, addMulSub_abs_left W neg, addMulSub_abs_right]

include neg in
private lemma rel₄_swap₀₁ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W n m r s := by
  simp_rw [rel₄, addMulSub_swap W neg n m]; ring

include neg in
private lemma rel₄_swap₁₂ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m r n s := by
  simp_rw [rel₄, addMulSub_swap W neg r n]; ring

include neg in
private lemma rel₄_swap₂₃ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m n s r := by
  simp_rw [rel₄, addMulSub_swap W neg s r]; ring

open Equiv

variable (W) in
/-- The four-index elliptic relation with a tuple as input. -/
private def rel₄Fin4 (t : Fin 4 → ℤ) : R := rel₄ W (t 0) (t 1) (t 2) (t 3)

include neg in
/-- `rel₄` is invariant (up to sign) under permutation of the four indices. -/
private theorem rel₄Fin4_perm (σ : Perm (Fin 4)) :
    ∀ t, rel₄Fin4 W (t ∘ σ) = Perm.sign σ • rel₄Fin4 W t := by
  have h := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro t; fin_cases i <;>
      rw [Perm.sign_swap Fin.castSucc_lt_succ.ne, Units.neg_smul, one_smul]
    exacts [rel₄_swap₀₁ neg, rel₄_swap₁₂ neg, rel₄_swap₂₃ neg]
  | one => simp
  | mul σ τ _ _ ihσ ihτ =>
    intro t
    rw [Perm.coe_mul, ← Function.comp_assoc, ihτ, ihσ, map_mul, mul_comm, mul_smul]

include neg in
private lemma rel₄Fin4_perm' (σ : Perm (Fin 4)) (t) :
    Perm.sign σ • rel₄Fin4 W (t ∘ σ) = rel₄Fin4 W t := by
  rw [rel₄Fin4_perm neg, ← mul_smul, Int.units_mul_self, one_smul]

variable (zero : W 0 = 0)

/-! `rel₄` is trivial when two indices are equal. -/

include zero in
private lemma rel₄_same₀₁ (m r s : ℤ) : rel₄ W m m r s = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

include zero in
private lemma rel₄_same₁₂ (m n s : ℤ) : rel₄ W m n n s = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

include zero in
private lemma rel₄_same₂₃ (m n r : ℤ) : rel₄ W m n r r = 0 := by
  simp_rw [rel₄, addMulSub_self W zero]; ring

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m)

include neg zero one two oddRec evenRec in
/-- The four-index `rel₄` relations follow from
the single-index `oddRec` and `evenRec` recursive relations. -/
private theorem rel₄_of_oddRec_evenRec {a b c d : ℤ} (same : HaveSameParity₄ a b c d) :
    rel₄ W a b c d = 0 := by
  let t := ![|a|, |b|, |c|, |d|]
  have nonneg i : 0 ≤ t i := by fin_cases i <;> exact abs_nonneg _
  let σ := Fin.revPerm.trans (Tuple.sort t)
  have anti : Antitone (t ∘ σ) := by
    simp_rw [σ, coe_trans, ← Function.comp_assoc]
    exact (Tuple.monotone_sort t).comp_antitone fun _ _ ↦ Fin.rev_le_rev.mpr
  clear_value σ -- otherwise, unifying `t (σ i)` with `(t ∘ σ) i` is extremely slow
  rw [← rel₄_abs neg]; change rel₄Fin4 W t = 0
  rw [← rel₄Fin4_perm' neg σ, rel₄Fin4]; simp_rw [Function.comp]
  by_cases h₃₂ : t (σ 3) = t (σ 2); · rw [h₃₂, rel₄_same₂₃ zero, smul_zero]
  by_cases h₂₁ : t (σ 2) = t (σ 1); · rw [h₂₁, rel₄_same₁₂ zero, smul_zero]
  by_cases h₁₀ : t (σ 1) = t (σ 0); · rw [h₁₀, rel₄_same₀₁ zero, smul_zero]
  rw [rel₄_of_anti_oddRec_evenRec one two oddRec evenRec (same.abs.perm _ _), smul_zero]
  exact ⟨nonneg _, (anti <| by decide).lt_of_ne h₃₂,
    (anti <| by decide).lt_of_ne h₂₁, (anti <| by decide).lt_of_ne h₁₀⟩

include neg zero one two oddRec evenRec in
/-- An ℕ-indexed sequence defined recursively by the even-odd recurrence, after extension to
all integers by symmetry (to make an odd function), is an elliptic sequence, provided its
first two terms are not zero divisors. -/
theorem of_oddRec_evenRec : IsEllSequence W := fun m n r ↦ by
  rw [rel₃_iff_rel₄_eq_zero, rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [negOnePow_two_mul, negOnePow_zero]

include neg zero one two oddRec evenRec in
/-- The four-term net relation supplied by the same recurrence proof. -/
theorem net_of_oddRec_evenRec (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  apply rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul,
    true_and]

end Perm

end EDSPort

/-- **`normEDS` is an elliptic sequence** (Mathlib's `IsEllSequence`), the open Mathlib
TODO, obtained by instantiating the ported net-relation proof of Junyan Xu and David
Angdinata over the integral domain `MvPolynomial (Fin 3) ℤ` and transporting to an
arbitrary `CommRing` via the evaluation homomorphism. -/
theorem normEDS_isEllSequence {R : Type*} [CommRing R] (b c d : R) :
    IsEllSequence (normEDS b c d) := by
  have hne : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hell0 : IsEllSequence
      (normEDS (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) :=
    EDSPort.of_oddRec_evenRec
      (W := normEDS (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
      (fun k => normEDS_neg _ _ _ k)
      (normEDS_zero _ _ _)
      (by rw [normEDS_one]; exact one_mem _)
      (by rw [normEDS_two]; exact mem_nonZeroDivisors_of_ne_zero hne)
      (fun m _ => by
        unfold EDSPort.OddRec
        rw [normEDS_one, normEDS_odd]; ring)
      (fun m _ => by
        unfold EDSPort.EvenRec
        rw [normEDS_one, normEDS_two]
        linear_combination
          normEDS_even (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
            (MvPolynomial.X 1) (MvPolynomial.X 2) m)
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c, d]
  intro m n r
  have h := congrArg f (hell0 m n r)
  simp only [map_mul, map_sub, map_pow, map_normEDS] at h
  have hB : f (MvPolynomial.X 0) = b := by simp [f]
  have hC : f (MvPolynomial.X 1) = c := by simp [f]
  have hD : f (MvPolynomial.X 2) = d := by simp [f]
  rw [hB, hC, hD] at h
  exact h

/-- The four-term elliptic-net relation for `normEDS`. -/
theorem normEDS_net {R : Type*} [CommRing R] (b c d : R) (p q r s : ℤ) :
    EDSPort.net (normEDS b c d) p q r s = 0 := by
  let B : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let C : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let D : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hne : B ≠ 0 := MvPolynomial.X_ne_zero 0
  have h0 : EDSPort.net (normEDS B C D) p q r s = 0 :=
    EDSPort.net_of_oddRec_evenRec
      (W := normEDS B C D)
      (fun k => normEDS_neg _ _ _ k)
      (normEDS_zero _ _ _)
      (by rw [normEDS_one]; exact one_mem _)
      (by rw [normEDS_two]; exact mem_nonZeroDivisors_of_ne_zero hne)
      (fun m _ => by unfold EDSPort.OddRec; rw [normEDS_one, normEDS_odd]; ring)
      (fun m _ => by
        unfold EDSPort.EvenRec
        rw [normEDS_one, normEDS_two]
        linear_combination normEDS_even B C D m)
      p q r s
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c, d]
  have h := congrArg f h0
  simp only [EDSPort.net, map_sub, map_add, map_mul, map_normEDS, map_zero] at h
  have hB : f B = b := by simp [f, B]
  have hC : f C = c := by simp [f, C]
  have hD : f D = d := by simp [f, D]
  rw [hB, hC, hD] at h
  exact h

private theorem normEDS_two_three_two (n : ℤ) :
    normEDS (2 : ℤ) 3 2 n = n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using normEDSRec with
    | zero => simp
    | one => simp
    | two => simp
    | three => simp
    | four => simp
    | even m h₁ h₂ h₃ h₄ h₅ =>
      have he := normEDS_even (2 : ℤ) 3 2 ((m : ℤ) + 3)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by simpa [add_comm] using h₄
      have h₅' : normEDS (2 : ℤ) 3 2 (5 + (m : ℤ)) = 5 + (m : ℤ) := by simpa [add_comm] using h₅
      rw [h₁', h₂', h₃', h₄', h₅'] at he
      have ht : ((6 + m * 2 : ℕ) : ℤ) = 6 + (m : ℤ) * 2 := by omega
      rw [ht]
      have hpoly :
          (2 + (m : ℤ)) ^ 2 * (3 + m) * (5 + m) -
            (3 + m) * (1 + m) * (4 + m) ^ 2 =
          2 * (6 + m * 2) := by ring
      rw [hpoly] at he
      exact (mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0)) (by simpa [mul_comm] using he)
    | odd m h₁ h₂ h₃ h₄ =>
      have he := normEDS_odd (2 : ℤ) 3 2 ((m : ℤ) + 2)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by simpa [add_comm] using h₄
      rw [h₁', h₂', h₃', h₄'] at he
      have ht : ((5 + m * 2 : ℕ) : ℤ) = 5 + (m : ℤ) * 2 := by omega
      rw [ht]
      linear_combination he
  | neg ih n =>
    simp only [normEDS_neg]
    congr 1
    simpa using ih n

private theorem universal_normEDS_ne_zero (n : ℤ) (hn : n ≠ 0) :
    normEDS (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
      (MvPolynomial.X 1) (MvPolynomial.X 2) n ≠ 0 := by
  intro hz
  let f : MvPolynomial (Fin 3) ℤ →+* ℤ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![2, 3, 2]
  have he := congrArg f hz
  simp only [map_normEDS, map_zero] at he
  have h0 : f (MvPolynomial.X 0) = 2 := by simp [f]
  have h1 : f (MvPolynomial.X 1) = 3 := by simp [f]
  have h2 : f (MvPolynomial.X 2) = 2 := by simp [f]
  rw [h0, h1, h2, normEDS_two_three_two] at he
  exact hn he

abbrev UniversalCoeff := MvPolynomial (Fin 5) ℤ

noncomputable def universalCurve : WeierstrassCurve UniversalCoeff :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.X 3, MvPolynomial.X 4⟩

private noncomputable def cuspCoeffEval : UniversalCoeff →+* ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![0, 0, 0, 0, 0]

private noncomputable def cuspPolyEval :
    Polynomial (Polynomial UniversalCoeff) →+* ℤ :=
  (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom cuspCoeffEval 1) 1)

private theorem cusp_psi_two : cuspPolyEval universalCurve.ψ₂ = 2 := by
  simp [cuspPolyEval, cuspCoeffEval, universalCurve, WeierstrassCurve.ψ₂,
    WeierstrassCurve.Affine.polynomialY]

private theorem cusp_psi_three :
    cuspPolyEval (Polynomial.C universalCurve.Ψ₃) = 3 := by
  simp [cuspPolyEval, cuspCoeffEval, universalCurve, WeierstrassCurve.Ψ₃,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

private theorem cusp_prePsi_four :
    cuspPolyEval (Polynomial.C universalCurve.preΨ₄) = 2 := by
  simp [cuspPolyEval, cuspCoeffEval, universalCurve, WeierstrassCurve.preΨ₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

private theorem universal_psi_ne_zero (n : ℤ) (hn : n ≠ 0) :
    universalCurve.ψ n ≠ 0 := by
  intro hz
  have he := congrArg cuspPolyEval hz
  rw [map_zero] at he
  change cuspPolyEval
    (normEDS universalCurve.ψ₂ (Polynomial.C universalCurve.Ψ₃)
      (Polynomial.C universalCurve.preΨ₄) n) = 0 at he
  rw [map_normEDS universalCurve.ψ₂ (Polynomial.C universalCurve.Ψ₃)
    (Polynomial.C universalCurve.preΨ₄) cuspPolyEval n,
    cusp_psi_two, cusp_psi_three,
    cusp_prePsi_four, normEDS_two_three_two] at he
  exact hn he

private theorem normEDS_adjacent_sum_of_regular {R : Type*} [CommRing R]
    (b c d H : R) (hb : b ∈ R⁰) (hc : c ∈ R⁰)
    (hrel : d + b ^ 4 = H * c) (n : ℤ) :
    let W := normEDS b c d
    W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) +
      W n ^ 3 * b ^ 2 = H * (W (n + 1) * W n * W (n - 1)) := by
  dsimp only
  have h := EDSPort.invarNum_mul_invarDenom_of_net
    (W := normEDS b c d) (normEDS_net b c d) 1 n 2
  simp only [EDSPort.invarNum, EDSPort.invarDenom, normEDS_one,
    normEDS_two, one_pow, mul_one] at h
  norm_num only at h
  simp only [normEDS_zero, normEDS_one, normEDS_three, normEDS_four,
    one_pow, mul_one, mul_zero, add_zero] at h
  apply (mul_cancel_right_mem_nonZeroDivisors (mul_mem hb hc)).mp
  linear_combination h +
    (normEDS b c d (n + 1) * normEDS b c d n * normEDS b c d (n - 1)) *
      b * hrel

private theorem normEDS_adjacent_sum {R : Type*} [CommRing R]
    (b c d H : R) (hrel : d + b ^ 4 = H * c) (n : ℤ) :
    let W := normEDS b c d
    W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) +
      W n ^ 3 * b ^ 2 = H * (W (n + 1) * W n * W (n - 1)) := by
  let B : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let C : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let H₀ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  let D := H₀ * C - B ^ 4
  have hrel₀ : D + B ^ 4 = H₀ * C := by simp [D]
  have h := normEDS_adjacent_sum_of_regular B C D H₀
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0))
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 1)) hrel₀ n
  let f : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c, H]
  have he := congrArg f h
  simp only [map_add, map_mul, map_pow, map_normEDS] at he
  have hB : f B = b := by simp [f, B]
  have hC : f C = c := by simp [f, C]
  have hH : f H₀ = H := by simp [f, H₀]
  have hD : f D = d := by
    simp [D, hB, hC, hH]
    exact sub_eq_iff_eq_add.mpr hrel.symm
  rw [hB, hC, hH, hD] at he
  exact he

namespace NT0213WardIdentity

open Polynomial

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- Division polynomials satisfy Ward's three-index elliptic-sequence relation.

The proof is the specialization of `normEDS_isEllSequence`, since Mathlib defines
`W.ψ` as the normalized EDS with initial parameters `ψ₂`, `Ψ₃`, and `preΨ₄`. -/
theorem psi_isEllSequence (m n r : ℤ) :
    W.ψ (m + n) * W.ψ (m - n) * W.ψ r ^ 2 =
      W.ψ (m + r) * W.ψ (m - r) * W.ψ n ^ 2 -
        W.ψ (n + r) * W.ψ (n - r) * W.ψ m ^ 2 :=
  normEDS_isEllSequence W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) m n r

/-- The adjacent-index Ward relation.  This is the `r = 1`, second index `2`
specialization of the full elliptic-sequence relation. -/
theorem psi_adjacent_ward (n : ℤ) :
    W.ψ (n + 2) * W.ψ (n - 2) =
      W.ψ (n + 1) * W.ψ (n - 1) * W.ψ 2 ^ 2 - W.ψ 3 * W.ψ n ^ 2 := by
  simpa only [show (2 + 1 : ℤ) = 3 by norm_num,
    show (2 - 1 : ℤ) = 1 by norm_num,
    W.ψ_one, one_pow, mul_one] using psi_isEllSequence W n 2 1

/-- The numerator made from five adjacent terms is the even recurrence in factored
form.  This version avoids division by either `ψ n` or `ψ 2`. -/
theorem psi_double_adjacent (n : ℤ) :
    W.ψ (2 * n) * W.ψ 2 =
      W.ψ n *
        (W.ψ (n - 1) ^ 2 * W.ψ (n + 2) -
          W.ψ (n - 2) * W.ψ (n + 1) ^ 2) := by
  rw [W.ψ_two]
  have h := W.ψ_even n
  linear_combination h

end NT0213WardIdentity

#print axioms normEDS_isEllSequence
#print axioms NT0213WardIdentity.psi_adjacent_ward

namespace NT0213WardCurve

open Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

noncomputable local instance : DecidableEq F := Classical.decEq F

noncomputable def v (n : ℤ) (x y : F) : F :=
  ((W.ψ n).eval (C y)).eval x

private theorem net_eval (x y : F) (p q r s : ℤ) :
    EDSPort.net (fun k => v W k x y) p q r s = 0 := by
  have h := normEDS_net W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) p q r s
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simpa only [EDSPort.net, v, WeierstrassCurve.ψ, eval_sub, eval_add, eval_mul,
    eval_zero] using he

private theorem psiSq_eval_eq_v_sq {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = v W n x y ^ 2 := by
  have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n) ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (W.ΨSq n)) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have he := congrArg (AdjoinRoot.evalEval hxy) hm
  simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  exact he.symm

private theorem phi_eval_eq_ward_numerator {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.Φ n).eval x =
      x * v W n x y ^ 2 - v W (n + 1) x y * v W (n - 1) x y := by
  have he := congrArg (AdjoinRoot.evalEval hxy)
    (WeierstrassCurve.Affine.CoordinateRing.mk_φ W.toAffine n)
  simp only [AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  have he' : (W.Φ n).eval x = (W.φ n).evalEval x y := he.symm
  rw [he']
  simp only [WeierstrassCurve.φ, Polynomial.evalEval, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X]
  rfl

private theorem prePsi4_identity :
    W.preΨ₄ + W.Ψ₂Sq ^ 2 =
      (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ := by
  rw [WeierstrassCurve.preΨ₄, WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.Ψ₃]
  have hb := congrArg C W.b_relation
  simp only [map_ofNat, map_mul, map_sub, map_pow] at hb ⊢
  linear_combination X ^ 2 * hb

private theorem psi2_sq_eval {x y : F} (hxy : W.toAffine.Equation x y) :
    v W 2 x y ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  have heq : (W.toAffine.polynomial.eval (C y)).eval x = 0 := by
    change W.toAffine.polynomial.evalEval x y = 0
    exact hxy
  have h := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) W.ψ₂_sq
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_ofNat, heq, mul_zero,
    add_zero] at h
  change ((W.ψ₂.eval (C y)).eval x) ^ 2 = (W.Ψ₂Sq).eval x at h
  change v W 2 x y ^ 2 = _
  rw [show v W 2 x y = (W.ψ₂.eval (C y)).eval x by simp [v]]
  rw [h, WeierstrassCurve.Ψ₂Sq]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]


private theorem invariant_anchor {x y : F} (hxy : W.toAffine.Equation x y) :
    v W 4 x y + v W 2 x y ^ 5 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * v W 3 x y * v W 2 x y := by
  have hs := psi2_sq_eval W hxy
  have hp := congrArg (Polynomial.eval x) (prePsi4_identity W)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hp
  have hv2 : (W.ψ₂.eval (C y)).eval x = v W 2 x y := by simp [v]
  have hs' : v W 2 x y ^ 2 = (W.Ψ₂Sq).eval x := by
    rw [WeierstrassCurve.Ψ₂Sq]
    simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X] using hs
  simp only [v, W.ψ_two, W.ψ_three, W.ψ_four, eval_mul, eval_C]
  rw [hv2]
  linear_combination v W 2 x y * hp +
    v W 2 x y * (v W 2 x y ^ 2 + (W.Ψ₂Sq).eval x) * hs'

private theorem adjacent_sum {x y : F} (hxy : W.toAffine.Equation x y) (n : ℤ) :
    v W (n + 2) x y * v W (n - 1) x y ^ 2 +
        v W (n + 1) x y ^ 2 * v W (n - 2) x y + v W n x y ^ 3 * v W 2 x y ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) *
        (v W (n + 1) x y * v W n x y * v W (n - 1) x y) := by
  let f : F[X][Y] →+* F :=
    (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (C y))
  have hb : f W.ψ₂ = v W 2 x y := by
    simp [f, v, W.ψ_two]
  have hc : f (C W.Ψ₃) = v W 3 x y := by
    simp [f, v, W.ψ_three]
  have hd : f (C W.preΨ₄) = W.preΨ₄.eval x := by simp [f]
  have hmap (k : ℤ) :
      normEDS (v W 2 x y) (v W 3 x y) (W.preΨ₄.eval x) k = v W k x y := by
    have hm := map_normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) f k
    rw [hb, hc, hd] at hm
    exact hm.symm
  have hrel : W.preΨ₄.eval x + v W 2 x y ^ 4 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * v W 3 x y := by
    have hp := congrArg (Polynomial.eval x) (prePsi4_identity W)
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hp
    have hs := psi2_sq_eval W hxy
    have hs' : v W 2 x y ^ 2 = (W.Ψ₂Sq).eval x := by
      rw [WeierstrassCurve.Ψ₂Sq]
      simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] using hs
    rw [show v W 2 x y ^ 4 = (v W 2 x y ^ 2) ^ 2 by ring, hs']
    simp only [v, W.ψ_three, eval_C]
    exact hp
  have hn := normEDS_adjacent_sum (v W 2 x y) (v W 3 x y)
    (W.preΨ₄.eval x) (6 * x ^ 2 + W.b₂ * x + W.b₄) hrel n
  simp only [hmap] at hn
  exact hn

private theorem adjacent_product (x y : F) (n : ℤ) :
    v W (n + 2) x y * v W (n - 2) x y =
      v W 2 x y ^ 2 * v W (n + 1) x y * v W (n - 1) x y -
        v W 3 x y * v W n x y ^ 2 := by
  have h := NT0213WardIdentity.psi_adjacent_ward W n
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simp only [eval_sub, eval_mul, eval_pow] at he
  change
    v W (n + 2) x y * v W (n - 2) x y =
      v W (n + 1) x y * v W (n - 1) x y * v W 2 x y ^ 2 -
        v W 3 x y * v W n x y ^ 2 at he
  linear_combination he

private theorem psi3_quadratic {x y : F} (hxy : W.toAffine.Equation x y) :
    (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 + 4 * v W 3 x y =
      v W 2 x y ^ 2 * (12 * x + W.b₂) := by
  rw [psi2_sq_eval W hxy]
  simp only [v, W.ψ_three, eval_C, WeierstrassCurve.Ψ₃,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  linear_combination W.b_relation

private theorem ward_curve_algebra (A B C D E x p q b₂ b₄ b₆ : F)
    (hs : E * B ^ 2 + D ^ 2 * A + C ^ 3 * p =
      (6 * x ^ 2 + b₂ * x + b₄) * (D * C * B))
    (hp : E * A = p * D * B - q * C ^ 2)
    (hq : (6 * x ^ 2 + b₂ * x + b₄) ^ 2 + 4 * q = p * (12 * x + b₂))
    (hr : p = 4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆) :
    (B ^ 2 * E - A * D ^ 2) ^ 2 =
      p * (4 * (x * C ^ 2 - B * D) ^ 3 +
        b₂ * (x * C ^ 2 - B * D) ^ 2 * C ^ 2 +
        2 * b₄ * (x * C ^ 2 - B * D) * C ^ 4 + b₆ * C ^ 6) := by
  linear_combination
    (E * B ^ 2 + D ^ 2 * A +
      (6 * x ^ 2 + b₂ * x + b₄) * D * C * B - p * C ^ 3) * hs -
    4 * B ^ 2 * D ^ 2 * hp +
    C ^ 2 * (B * D) ^ 2 * hq +
    p * C ^ 6 * hr

/-- The five adjacent division-polynomial values give a point on the homogenized
Weierstrass cubic.  This is the Ward curve relation needed for the general
multiplication formula. -/
theorem ward_curve {x y : F} (hxy : W.toAffine.Equation x y) (n : ℤ) :
    let A := v W (n - 2) x y
    let B := v W (n - 1) x y
    let C := v W n x y
    let D := v W (n + 1) x y
    let E := v W (n + 2) x y
    let T := B ^ 2 * E - A * D ^ 2
    let U := x * C ^ 2 - B * D
    T ^ 2 = v W 2 x y ^ 2 *
      (4 * U ^ 3 + W.b₂ * U ^ 2 * C ^ 2 +
        2 * W.b₄ * U * C ^ 4 + W.b₆ * C ^ 6) := by
  dsimp only
  apply ward_curve_algebra
    (hs := adjacent_sum W hxy n)
    (hp := adjacent_product W x y n)
    (hq := psi3_quadratic W hxy)
    (hr := psi2_sq_eval W hxy)

private theorem homogenized_to_affine (U C T t b₂ b₄ b₆ : F)
    (hC : C ≠ 0) (ht : t ≠ 0)
    (h : T ^ 2 = t ^ 2 *
      (4 * U ^ 3 + b₂ * U ^ 2 * C ^ 2 +
        2 * b₄ * U * C ^ 4 + b₆ * C ^ 6)) :
    (T / (t * C ^ 3)) ^ 2 =
      4 * (U / C ^ 2) ^ 3 + b₂ * (U / C ^ 2) ^ 2 +
        2 * b₄ * (U / C ^ 2) + b₆ := by
  field_simp [hC, ht]
  linear_combination h

private theorem equation_of_completed_square [NeZero (2 : F)]
    (u z : F)
    (h : z ^ 2 = 4 * u ^ 3 + W.b₂ * u ^ 2 + 2 * W.b₄ * u + W.b₆) :
    W.toAffine.Equation u ((z - W.a₁ * u - W.a₃) / 2) := by
  apply (W.toAffine.equation_iff _ _).2
  field_simp [NeZero.ne (2 : F)]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] at h
  linear_combination h

/-- Away from the zeros of `ψ n` and `ψ₂`, the Ward coordinates lie on the
Weierstrass curve. -/
theorem ward_affine_equation [NeZero (2 : F)] {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ)
    (hn : v W n x y ≠ 0) (h₂ : v W 2 x y ≠ 0) :
    let C := v W n x y
    let T := v W (n - 1) x y ^ 2 * v W (n + 2) x y -
      v W (n - 2) x y * v W (n + 1) x y ^ 2
    let U := x * C ^ 2 - v W (n - 1) x y * v W (n + 1) x y
    W.toAffine.Equation (U / C ^ 2)
      ((T / (v W 2 x y * C ^ 3) - W.a₁ * (U / C ^ 2) - W.a₃) / 2) := by
  dsimp only
  apply equation_of_completed_square W
  apply homogenized_to_affine _ _ _ _ _ _ _ hn h₂
  exact ward_curve W hxy n

/-- The Ward coordinate formula starts at the original affine point. -/
theorem ward_one_coordinates [NeZero (2 : F)] (x y : F)
    (h₂ : v W 2 x y ≠ 0) :
    let C := v W 1 x y
    let T := v W 0 x y ^ 2 * v W 3 x y -
      v W (-1) x y * v W 2 x y ^ 2
    let U := x * C ^ 2 - v W 0 x y * v W 2 x y
    U / C ^ 2 = x ∧
      (T / (v W 2 x y * C ^ 3) - W.a₁ * (U / C ^ 2) - W.a₃) / 2 = y := by
  have h0 : v W 0 x y = 0 := by simp [v]
  have h1 : v W 1 x y = 1 := by simp [v]
  have hm1 : v W (-1) x y = -1 := by
    simp [v, W.ψ_neg]
  have hψ₂ : v W 2 x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
      WeierstrassCurve.Affine.polynomialY]
    ring
  dsimp only
  simp only [h0, h1, hm1, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, one_pow, mul_one, sub_zero, neg_mul]
  constructor
  · simp
  · field_simp [h₂, NeZero.ne (2 : F)]
    rw [hψ₂]
    ring

/-- Difference of the rational x coordinates attached to two Ward indices. -/
theorem ward_x_sub (x y : F)
    (m n : ℤ) (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0) :
    (x - v W (m + 1) x y * v W (m - 1) x y / v W m x y ^ 2) -
      (x - v W (n + 1) x y * v W (n - 1) x y / v W n x y ^ 2) =
      v W (n + m) x y * v W (n - m) x y /
        (v W n x y * v W m x y) ^ 2 := by
  have h := NT0213WardIdentity.psi_isEllSequence W n m 1
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simp only [eval_mul, eval_sub, eval_pow] at he
  change v W (n + m) x y * v W (n - m) x y * v W 1 x y ^ 2 =
    v W (n + 1) x y * v W (n - 1) x y * v W m x y ^ 2 -
      v W (m + 1) x y * v W (m - 1) x y * v W n x y ^ 2 at he
  have h1 : v W 1 x y = 1 := by simp [v]
  rw [h1, one_pow, mul_one] at he
  field_simp [hm, hn]
  linear_combination -he

noncomputable def wardX (n : ℤ) (x y : F) : F :=
  x - v W (n + 1) x y * v W (n - 1) x y / v W n x y ^ 2

theorem wardX_eq_divisionX {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) (hn : v W n x y ≠ 0) :
    wardX W n x y = (W.Φ n).eval x / (W.ΨSq n).eval x := by
  rw [psiSq_eval_eq_v_sq W hxy n, phi_eval_eq_ward_numerator W hxy n]
  dsimp [wardX]
  field_simp [hn]

private noncomputable def wardZ (n : ℤ) (x y : F) : F :=
  v W (2 * n) x y / v W n x y ^ 4

private theorem ward_completed_square_eq_Z (n : ℤ) (x y : F)
    (hn : v W n x y ≠ 0) (h₂ : v W 2 x y ≠ 0) :
    (v W (n - 1) x y ^ 2 * v W (n + 2) x y -
        v W (n - 2) x y * v W (n + 1) x y ^ 2) /
      (v W 2 x y * v W n x y ^ 3) = wardZ W n x y := by
  have h := NT0213WardIdentity.psi_double_adjacent W n
  have he := congrArg (fun z : F[X][Y] => (z.eval (C y)).eval x) h
  simp only [eval_mul, eval_sub, eval_pow] at he
  change v W (2 * n) x y * v W 2 x y =
    v W n x y * (v W (n - 1) x y ^ 2 * v W (n + 2) x y -
      v W (n - 2) x y * v W (n + 1) x y ^ 2) at he
  rw [wardZ]
  field_simp [hn, h₂]
  linear_combination -he

private theorem wardZ_one (x y : F) (_h₂ : v W 2 x y ≠ 0) :
    wardZ W 1 x y = v W 2 x y := by
  simp [wardZ, v]

theorem wardX_one (x y : F) : wardX W 1 x y = x := by
  simp [wardX, v]

theorem wardX_sub (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0) :
    wardX W m x y - wardX W n x y =
      v W (n + m) x y * v W (n - m) x y /
        (v W n x y * v W m x y) ^ 2 := by
  exact ward_x_sub W x y m n hm hn

theorem wardX_ne (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardX W m x y ≠ wardX W n x y := by
  intro he
  have hdiff := wardX_sub W m n x y hm hn
  rw [he, sub_self] at hdiff
  exact (div_ne_zero (mul_ne_zero hadd hsub)
    (pow_ne_zero 2 (mul_ne_zero hn hm))) hdiff.symm

theorem wardX_sub_add (m n : ℤ) (x y : F)
    (hsub : v W (n - m) x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0) :
    wardX W (n - m) x y - wardX W (n + m) x y =
      v W (2 * n) x y * v W (2 * m) x y /
        (v W (n + m) x y * v W (n - m) x y) ^ 2 := by
  have h := wardX_sub W (n - m) (n + m) x y hsub hadd
  convert h using 1 <;> ring

theorem wardX_add (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardX W (n + m) x y = wardX W (n - m) x y -
      wardZ W n x y * wardZ W m x y /
        (wardX W m x y - wardX W n x y) ^ 2 := by
  have hdiff := wardX_sub W m n x y hm hn
  have hsum := wardX_sub_add W m n x y hsub hadd
  rw [hdiff]
  have hfrac :
      wardZ W n x y * wardZ W m x y /
          (v W (n + m) x y * v W (n - m) x y /
            (v W n x y * v W m x y) ^ 2) ^ 2 =
        v W (2 * n) x y * v W (2 * m) x y /
          (v W (n + m) x y * v W (n - m) x y) ^ 2 := by
    dsimp [wardZ]
    field_simp [hm, hn, hadd, hsub]
  rw [hfrac]
  linear_combination -hsum

private theorem wardZ_add_aux {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) -
        n₂ / n ^ 4 * (am * n / (a * m) ^ 2)) /
      (a * s / (n * m) ^ 2) =
        (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by
  field_simp [hm, hn, ha, hs]
  <;> ring

private theorem wardZ_add (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0) :
    wardZ W (n + m) x y =
      (wardZ W m x y * (wardX W n x y - wardX W (n + m) x y) -
        wardZ W n x y * (wardX W m x y - wardX W (n + m) x y)) /
          (wardX W m x y - wardX W n x y) := by
  have hnet := (EDSPort.net_add_sub_iff (fun k => v W k x y) n m).mp
    (net_eval W x y (n + m) n (n - m) m)
  have hdiff := wardX_sub W m n x y hm hn
  have hdiffm := wardX_sub W m (n + m) x y hm hadd
  have hdiffn := wardX_sub W n (n + m) x y hn hadd
  have hdiffm' : wardX W m x y - wardX W (n + m) x y =
      v W (n + 2 * m) x y * v W n x y /
        (v W (n + m) x y * v W m x y) ^ 2 := by
    convert hdiffm using 1 <;> ring
  have hdiffn' : wardX W n x y - wardX W (n + m) x y =
      v W (2 * n + m) x y * v W m x y /
        (v W (n + m) x y * v W n x y) ^ 2 := by
    convert hdiffn using 1 <;> ring
  rw [hdiff, hdiffm', hdiffn']
  dsimp [wardZ]
  rw [wardZ_add_aux hm hn hadd hsub]
  rw [eq_div_iff (pow_ne_zero 4 hadd)]
  field_simp [hm, hn, hsub]
  linear_combination hnet

noncomputable def wardY (n : ℤ) (x y : F) : F :=
  (wardZ W n x y - W.a₁ * wardX W n x y - W.a₃) / 2

theorem wardY_sub_negY [NeZero (2 : F)] (n : ℤ) (x y : F) :
    wardY W n x y - W.toAffine.negY (wardX W n x y) (wardY W n x y) =
      wardZ W n x y := by
  dsimp [wardY, WeierstrassCurve.Affine.negY]
  field_simp [NeZero.ne (2 : F)]
  ring

theorem ward_nonsingular [NeZero (2 : F)] [W.IsElliptic] {x y : F}
    (h : W.toAffine.Nonsingular x y) (n : ℤ)
    (hn : v W n x y ≠ 0) (h₂ : v W 2 x y ≠ 0) :
    W.toAffine.Nonsingular (wardX W n x y) (wardY W n x y) := by
  have hxy := ward_affine_equation W h.left n hn h₂
  have hz := ward_completed_square_eq_Z W n x y hn h₂
  have heq : W.toAffine.Equation (wardX W n x y) (wardY W n x y) := by
    dsimp only at hxy
    convert hxy using 1
    · dsimp [wardX]
      field_simp [hn]
    · rw [hz]
      dsimp [wardY]
      congr 2
      dsimp [wardX]
      field_simp [hn]
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq

private theorem phi_two_identity :
    W.Φ 2 = X * W.Ψ₂Sq - W.Ψ₃ := by
  rw [W.Φ_two, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Ψ₃]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem wardX_two_eq_divisionX {x y : F}
    (hxy : W.toAffine.Equation x y) (h₂ : v W 2 x y ≠ 0) :
    wardX W 2 x y = NT0213DivisionPoint.divisionX W 2 x := by
  have hs := psi2_sq_eval W hxy
  have hv₂ : v W 2 x y = (W.ψ₂.eval (C y)).eval x := by simp [v]
  have hv₃ : v W 3 x y = W.Ψ₃.eval x := by simp [v, W.ψ_three]
  have h21 : (2 + 1 : ℤ) = 3 := by norm_num
  have h2m1 : (2 - 1 : ℤ) = 1 := by norm_num
  rw [wardX, NT0213DivisionPoint.divisionX, W.ΨSq_two,
    h21, h2m1, hv₃, hv₂]
  rw [phi_two_identity W]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [← hv₂]
  have hs' : v W 2 x y ^ 2 = (W.Ψ₂Sq).eval x := by
    simpa only [WeierstrassCurve.Ψ₂Sq, eval_add, eval_mul, eval_pow,
      eval_C, eval_X] using hs
  rw [← hs']
  field_simp [h₂]
  simp [v]

theorem wardY_two_eq_divisionY [NeZero (2 : F)] {x y : F}
    (hxy : W.toAffine.Equation x y) (h₂ : v W 2 x y ≠ 0) :
    wardY W 2 x y = NT0213DivisionPoint.divisionY W 2 x y := by
  have hx := wardX_two_eq_divisionX W hxy h₂
  have hv₂ : v W 2 x y = (W.ψ₂.eval (C y)).eval x := by simp [v]
  have hv₄ : v W 4 x y = W.preΨ₄.eval x * v W 2 x y := by
    simp [v, W.ψ_four, hv₂]
  have h22 : (2 * 2 : ℤ) = 4 := by norm_num
  rw [wardY, wardZ, h22, hv₄, hx, NT0213DivisionPoint.divisionY,
    NT0213DivisionPoint.omegaPolynomial,
    NT0213DivisionPoint.omegaQuotient_two]
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  rw [W.Ψ_two, ← hv₂]
  dsimp [NT0213DivisionPoint.divisionX]
  have hs := psi2_sq_eval W hxy
  have hs' : v W 2 x y ^ 2 = (W.ΨSq 2).eval x := by
    rw [W.ΨSq_two]
    simpa only [WeierstrassCurve.Ψ₂Sq, eval_add, eval_mul, eval_pow,
      eval_C, eval_X] using hs
  rw [← hs']
  field_simp [h₂, NeZero.ne (2 : F)]

private theorem ward_add_coordinates [NeZero (2 : F)] (m n : ℤ) (x y : F)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0)
    (hsubX :
      W.toAffine.addX (wardX W n x y) (wardX W m x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y)
          (wardY W n x y)
          (W.toAffine.negY (wardX W m x y) (wardY W m x y))) =
        wardX W (n - m) x y) :
    let L := W.toAffine.slope (wardX W n x y) (wardX W m x y)
      (wardY W n x y) (wardY W m x y)
    W.toAffine.addX (wardX W n x y) (wardX W m x y) L =
      wardX W (n + m) x y ∧
    W.toAffine.addY (wardX W n x y) (wardX W m x y)
      (wardY W n x y) L = wardY W (n + m) x y := by
  dsimp only
  have hx := wardX_ne W m n x y hm hn hadd hsub
  have hx' : wardX W n x y ≠ wardX W m x y := Ne.symm hx
  have hX :
      W.toAffine.addX (wardX W n x y) (wardX W m x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y)
          (wardY W n x y) (wardY W m x y)) =
        wardX W (n + m) x y := by
    rw [W.toAffine.addX_eq_addX_negY_sub _ _ hx', hsubX,
      wardY_sub_negY W n x y, wardY_sub_negY W m x y]
    exact (wardX_add W m n x y hm hn hadd hsub).symm
  refine ⟨hX, ?_⟩
  have hY := W.toAffine.addY_sub_negY_addY
    (wardY W n x y) (wardY W m x y) hx'
  dsimp only at hY
  rw [hX, wardY_sub_negY W n x y, wardY_sub_negY W m x y,
    ← wardZ_add W m n x y hm hn hadd hsub] at hY
  have hY' :
      2 * W.toAffine.addY (wardX W n x y) (wardX W m x y)
        (wardY W n x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y)
          (wardY W n x y) (wardY W m x y)) +
          W.a₁ * wardX W (n + m) x y + W.a₃ = wardZ W (n + m) x y := by
    rw [WeierstrassCurve.Affine.negY] at hY
    linear_combination hY
  conv_rhs => rw [wardY]
  apply (eq_div_iff (NeZero.ne (2 : F))).2
  linear_combination hY'

open WeierstrassCurve.Affine in
private theorem ward_add_point [NeZero (2 : F)] [W.IsElliptic]
    {x y : F} (h : W.toAffine.Nonsingular x y) (m n : ℤ)
    (hm : v W m x y ≠ 0) (hn : v W n x y ≠ 0)
    (hadd : v W (n + m) x y ≠ 0)
    (hsub : v W (n - m) x y ≠ 0)
    (h₂ : v W 2 x y ≠ 0)
    (hM : m • (Point.some x y h) =
      Point.some (wardX W m x y) (wardY W m x y)
        (ward_nonsingular W h m hm h₂))
    (hN : n • (Point.some x y h) =
      Point.some (wardX W n x y) (wardY W n x y)
        (ward_nonsingular W h n hn h₂))
    (hS : (n - m) • (Point.some x y h) =
      Point.some (wardX W (n - m) x y) (wardY W (n - m) x y)
        (ward_nonsingular W h (n - m) hsub h₂)) :
    (n + m) • (Point.some x y h) =
      Point.some (wardX W (n + m) x y) (wardY W (n + m) x y)
        (ward_nonsingular W h (n + m) hadd h₂) := by
  have hx := wardX_ne W m n x y hm hn hadd hsub
  have hx' : wardX W n x y ≠ wardX W m x y := Ne.symm hx
  have hminus :
      W.toAffine.addX (wardX W n x y) (wardX W m x y)
        (W.toAffine.slope (wardX W n x y) (wardX W m x y)
          (wardY W n x y)
          (W.toAffine.negY (wardX W m x y) (wardY W m x y))) =
      wardX W (n - m) x y := by
    have hg : n • (Point.some x y h) + -(m • (Point.some x y h)) =
        (n - m) • (Point.some x y h) := by
      rw [sub_zsmul]
    rw [hN, hM, hS, Point.neg_some, Point.add_of_X_ne hx', Point.some.injEq] at hg
    exact hg.1
  obtain ⟨hX, hY⟩ := ward_add_coordinates W m n x y hm hn hadd hsub hminus
  rw [add_zsmul, hN, hM, Point.add_of_X_ne hx', Point.some.injEq]
  exact ⟨hX, hY⟩

set_option maxHeartbeats 800000 in
open WeierstrassCurve.Affine in
theorem ward_nsmul_of_no_torsion [NeZero (2 : F)] [W.IsElliptic]
    {x y : F} (h : W.toAffine.Nonsingular x y)
    (hψ : ∀ k : ℕ, k ≠ 0 → v W (k : ℤ) x y ≠ 0)
    (h₂ : v W 2 x y ≠ 0)
    (hbase₂ : (2 : ℕ) • (Point.some x y h) =
      Point.some (wardX W 2 x y) (wardY W 2 x y)
        (ward_nonsingular W h 2 h₂ h₂)) :
    ∀ (k : ℕ), k ≠ 0 →
      ∃ hk : v W (k : ℤ) x y ≠ 0,
        (k : ℤ) • (Point.some x y h) =
          Point.some (wardX W (k : ℤ) x y) (wardY W (k : ℤ) x y)
            (ward_nonsingular W h (k : ℤ) hk h₂) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro hk; exact (hk rfl).elim
  | one =>
    intro _
    have hx := wardX_one W x y
    have hz := wardZ_one W x y h₂
    have hψ₂ : v W 2 x y = 2 * y + W.a₁ * x + W.a₃ := by
      simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
        WeierstrassCurve.Affine.polynomialY]
      ring
    have hy : wardY W 1 x y = y := by
      dsimp [wardY]
      rw [hz, hx, hψ₂]
      field_simp [NeZero.ne (2 : F)]
      ring
    refine ⟨hψ 1 (by decide), ?_⟩
    simp only [Int.natCast_one, one_zsmul, Point.some.injEq]
    exact ⟨hx.symm, hy.symm⟩
  | more k ih₀ ih₁ =>
    intro _
    by_cases hk : k = 0
    · subst k
      refine ⟨h₂, ?_⟩
      simpa using hbase₂
    obtain ⟨hk₀, h1⟩ := ih₀ hk
    obtain ⟨hk₁, h2⟩ := ih₁ (by omega : k + 1 ≠ 0)
    have hm : v W 1 x y ≠ 0 := by simp [v]
    have hn : v W ((k : ℤ) + 1) x y ≠ 0 := by
      convert hk₁ using 1 <;> push_cast <;> ring
    have ha : v W (((k : ℤ) + 1) + 1) x y ≠ 0 := by
      convert hψ (k + 2) (by omega) using 1 <;> push_cast <;> ring
    have hs : v W (((k : ℤ) + 1) - 1) x y ≠ 0 := by
      simpa only [add_sub_cancel_right] using hk₀
    have h1' : (1 : ℤ) • (Point.some x y h) =
      Point.some (wardX W 1 x y) (wardY W 1 x y)
        (ward_nonsingular W h 1 hm h₂) := by
      have h1x := wardX_one W x y
      have hz := wardZ_one W x y h₂
      have hψ₂ : v W 2 x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
          WeierstrassCurve.Affine.polynomialY]
        ring
      have h1y : wardY W 1 x y = y := by
        dsimp [wardY]
        rw [hz, h1x, hψ₂]
        field_simp [NeZero.ne (2 : F)]
        ring
      simp only [one_zsmul, Point.some.injEq]
      exact ⟨h1x.symm, h1y.symm⟩
    have h2' : ((k : ℤ) + 1) • (Point.some x y h) =
      Point.some (wardX W ((k : ℤ) + 1) x y)
        (wardY W ((k : ℤ) + 1) x y)
        (ward_nonsingular W h ((k : ℤ) + 1) hn h₂) := by
      simpa only [Int.natCast_add, Int.natCast_one] using h2
    have h0' : (((k : ℤ) + 1) - 1) • (Point.some x y h) =
      Point.some (wardX W (((k : ℤ) + 1) - 1) x y)
        (wardY W (((k : ℤ) + 1) - 1) x y)
        (ward_nonsingular W h (((k : ℤ) + 1) - 1) hs h₂) := by
      simpa only [add_sub_cancel_right] using h1
    have h3 := ward_add_point W h 1 ((k : ℤ) + 1) hm hn ha hs h₂
      h1' h2' h0'
    refine ⟨hψ (k + 2) (by omega), ?_⟩
    simpa only [Int.natCast_add, Int.natCast_one, add_assoc] using h3


set_option maxHeartbeats 800000 in
open WeierstrassCurve.Affine in
/-- Bounded form of the Ward multiplication formula. Only division polynomial
values through the requested bound are needed. -/
theorem ward_nsmul_of_nonzero_upto [NeZero (2 : F)] [W.IsElliptic]
    {x y : F} (h : W.toAffine.Nonsingular x y) (N : ℕ)
    (hψ : ∀ k : ℕ, k ≠ 0 → k ≤ N → v W (k : ℤ) x y ≠ 0)
    (h₂ : v W 2 x y ≠ 0)
    (hbase₂ : (2 : ℕ) • (Point.some x y h) =
      Point.some (wardX W 2 x y) (wardY W 2 x y)
        (ward_nonsingular W h 2 h₂ h₂)) :
    ∀ (k : ℕ), k ≠ 0 → k ≤ N →
      ∃ hk : v W (k : ℤ) x y ≠ 0,
        (k : ℤ) • (Point.some x y h) =
          Point.some (wardX W (k : ℤ) x y) (wardY W (k : ℤ) x y)
            (ward_nonsingular W h (k : ℤ) hk h₂) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro hk; exact (hk rfl).elim
  | one =>
    intro _ hkN
    have hx := wardX_one W x y
    have hz := wardZ_one W x y h₂
    have hψ₂ : v W 2 x y = 2 * y + W.a₁ * x + W.a₃ := by
      simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
        WeierstrassCurve.Affine.polynomialY]
      ring
    have hy : wardY W 1 x y = y := by
      dsimp [wardY]
      rw [hz, hx, hψ₂]
      field_simp [NeZero.ne (2 : F)]
      ring
    refine ⟨hψ 1 (by decide) hkN, ?_⟩
    simp only [Int.natCast_one, one_zsmul, Point.some.injEq]
    exact ⟨hx.symm, hy.symm⟩
  | more k ih₀ ih₁ =>
    intro _ hkN
    by_cases hk : k = 0
    · subst k
      refine ⟨h₂, ?_⟩
      simpa using hbase₂
    have hk_le : k ≤ N := by omega
    have hk1_le : k + 1 ≤ N := by omega
    obtain ⟨hk₀, h1⟩ := ih₀ hk hk_le
    obtain ⟨hk₁, h2⟩ := ih₁ (by omega : k + 1 ≠ 0) hk1_le
    have hm : v W 1 x y ≠ 0 := by simp [v]
    have hn : v W ((k : ℤ) + 1) x y ≠ 0 := by
      convert hk₁ using 1 <;> push_cast <;> ring
    have ha : v W (((k : ℤ) + 1) + 1) x y ≠ 0 := by
      convert hψ (k + 2) (by omega) hkN using 1 <;> push_cast <;> ring
    have hs : v W (((k : ℤ) + 1) - 1) x y ≠ 0 := by
      simpa only [add_sub_cancel_right] using hk₀
    have h1' : (1 : ℤ) • (Point.some x y h) =
      Point.some (wardX W 1 x y) (wardY W 1 x y)
        (ward_nonsingular W h 1 hm h₂) := by
      have h1x := wardX_one W x y
      have hz := wardZ_one W x y h₂
      have hψ₂ : v W 2 x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
          WeierstrassCurve.Affine.polynomialY]
        ring
      have h1y : wardY W 1 x y = y := by
        dsimp [wardY]
        rw [hz, h1x, hψ₂]
        field_simp [NeZero.ne (2 : F)]
        ring
      simp only [one_zsmul, Point.some.injEq]
      exact ⟨h1x.symm, h1y.symm⟩
    have h2' : ((k : ℤ) + 1) • (Point.some x y h) =
      Point.some (wardX W ((k : ℤ) + 1) x y)
        (wardY W ((k : ℤ) + 1) x y)
        (ward_nonsingular W h ((k : ℤ) + 1) hn h₂) := by
      simpa only [Int.natCast_add, Int.natCast_one] using h2
    have h0' : (((k : ℤ) + 1) - 1) • (Point.some x y h) =
      Point.some (wardX W (((k : ℤ) + 1) - 1) x y)
        (wardY W (((k : ℤ) + 1) - 1) x y)
        (ward_nonsingular W h (((k : ℤ) + 1) - 1) hs h₂) := by
      simpa only [add_sub_cancel_right] using h1
    have h3 := ward_add_point W h 1 ((k : ℤ) + 1) hm hn ha hs h₂
      h1' h2' h0'
    refine ⟨hψ (k + 2) (by omega) hkN, ?_⟩
    simpa only [Int.natCast_add, Int.natCast_one, add_assoc] using h3

abbrev UniversalRing := universalCurve.toAffine.CoordinateRing
abbrev UniversalField := FractionRing UniversalRing

private noncomputable local instance universalDecidableEq : DecidableEq UniversalField :=
  Classical.decEq UniversalField

noncomputable def universalCoeffToField : UniversalCoeff →+* UniversalField :=
  (algebraMap UniversalRing UniversalField).comp
    (algebraMap UniversalCoeff UniversalRing)

noncomputable def universalFieldCurve : WeierstrassCurve UniversalField :=
  universalCurve.map universalCoeffToField

private theorem universal_delta_ne_zero : universalCurve.Δ ≠ 0 := by
  intro hz
  have he := congrArg
    (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![0, 0, 0, 0, 1]) hz
  simp [universalCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at he

theorem universalCoeffToField_injective :
    Function.Injective universalCoeffToField := by
    intro a b hab
    have hab' : (algebraMap UniversalCoeff UniversalRing) a =
        (algebraMap UniversalCoeff UniversalRing) b :=
      (IsFractionRing.injective UniversalRing UniversalField) hab
    have hinj' : Function.Injective
        (algebraMap UniversalCoeff UniversalRing) := by
      intro c d hcd
      have hz : (C c - C d) • (1 : UniversalRing) +
          (0 : UniversalCoeff[X]) •
            WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine Y = 0 := by
        simpa [WeierstrassCurve.Affine.CoordinateRing.smul,
          sub_eq_zero] using hcd
      have hp := (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero
        (W' := universalCurve.toAffine) hz).1
      exact sub_eq_zero.mp (Polynomial.C_injective (by simpa only [map_sub, map_zero] using hp))
    exact hinj' hab'

theorem universalFieldCurve_delta_ne_zero : universalFieldCurve.Δ ≠ 0 := by
  rw [universalFieldCurve, WeierstrassCurve.map_Δ]
  exact (map_ne_zero_iff universalCoeffToField
    universalCoeffToField_injective).mpr
    universal_delta_ne_zero

private noncomputable local instance : NeZero (2 : UniversalField) := by
  refine ⟨?_⟩
  rw [← map_ofNat universalCoeffToField]
  exact (map_ne_zero_iff universalCoeffToField
    universalCoeffToField_injective).mpr (by norm_num)

private noncomputable local instance : universalFieldCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr universalFieldCurve_delta_ne_zero⟩

noncomputable def universalX : UniversalField :=
  algebraMap UniversalRing UniversalField
    (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine (C X))

noncomputable def universalY : UniversalField :=
  algebraMap UniversalRing UniversalField
    (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine Y)

theorem universalXY_equation :
    universalFieldCurve.toAffine.Equation universalX universalY := by
  have hh :
      (Polynomial.evalEvalRingHom universalX universalY).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom universalCoeffToField)) =
      (algebraMap UniversalRing UniversalField).comp
        (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine) := by
    ext <;> simp [universalX, universalY, universalCoeffToField,
      AdjoinRoot.mk_C]
    change (algebraMap UniversalCoeff UniversalRing) _ =
      (AdjoinRoot.of universalCurve.toAffine.polynomial) (C _)
    rfl
  rw [WeierstrassCurve.Affine.Equation, universalFieldCurve,
    WeierstrassCurve.Affine.map_polynomial]
  change ((Polynomial.evalEvalRingHom universalX universalY).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom universalCoeffToField)))
      universalCurve.toAffine.polynomial = 0
  rw [hh, RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]

private theorem universal_mk_psi_ne_zero (n : ℤ) (hn : n ≠ 0) :
    WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine
      (universalCurve.ψ n) ≠ 0 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
    WeierstrassCurve.Affine.monic_polynomial
  · rw [WeierstrassCurve.Ψ]
    split_ifs with he
    · exact mul_ne_zero (Polynomial.C_ne_zero.mpr
        (universalCurve.preΨ_ne_zero (by
          exact_mod_cast hn))) (by
            intro hz
            have hc := congrArg (fun p : UniversalCoeff[X][Y] => p.coeff 1) hz
            simp [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY,
              universalCurve] at hc)
    · exact mul_ne_zero (Polynomial.C_ne_zero.mpr
        (universalCurve.preΨ_ne_zero (by
          exact_mod_cast hn))) one_ne_zero
  · rw [WeierstrassCurve.Affine.natDegree_polynomial]
    rw [WeierstrassCurve.Ψ]
    split_ifs with he
    · exact (Polynomial.natDegree_mul_le.trans_lt (by
        rw [Polynomial.natDegree_C]
        have hb : (WeierstrassCurve.ψ₂ universalCurve.toAffine).natDegree ≤ 1 := by
          rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY]
          apply le_trans (Polynomial.natDegree_add_le _ _)
          have ht := Polynomial.natDegree_C_mul_le (C (2 : UniversalCoeff)) Y
          simp only [Polynomial.natDegree_X, Polynomial.natDegree_C] at ht ⊢
          omega
        omega))
    · simpa using (show (Polynomial.C (universalCurve.preΨ n) * 1).natDegree < 2 by
        rw [mul_one, Polynomial.natDegree_C]
        omega)

theorem universal_v_ne_zero (n : ℤ) (hn : n ≠ 0) :
    v universalFieldCurve n universalX universalY ≠ 0 := by
  have hm := universal_mk_psi_ne_zero n hn
  have hf := (map_ne_zero_iff (algebraMap UniversalRing UniversalField)
    (IsFractionRing.injective UniversalRing UniversalField)).mpr hm
  dsimp [v, universalFieldCurve, universalX, universalY]
  rw [WeierstrassCurve.map_ψ]
  have hh :
      (Polynomial.evalEvalRingHom
        (algebraMap UniversalRing UniversalField
          (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine (C X)))
        (algebraMap UniversalRing UniversalField
          (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine Y))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom universalCoeffToField)) =
      (algebraMap UniversalRing UniversalField).comp
        (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine) := by
    ext <;> simp [universalCoeffToField, AdjoinRoot.mk_C]
    rfl
  change (Polynomial.evalEvalRingHom universalX universalY)
    ((universalCurve.ψ n).map
      (Polynomial.mapRingHom universalCoeffToField)) ≠ 0
  have he := congrArg (fun g : UniversalCoeff[X][Y] →+* UniversalField =>
    g (universalCurve.ψ n)) hh
  change (Polynomial.evalEvalRingHom universalX universalY)
      ((Polynomial.mapRingHom (Polynomial.mapRingHom universalCoeffToField))
        (universalCurve.ψ n)) =
    (algebraMap UniversalRing UniversalField)
      (WeierstrassCurve.Affine.CoordinateRing.mk universalCurve.toAffine
        (universalCurve.ψ n)) at he
  exact he.symm ▸ hf

noncomputable def universalNonsingular :
    universalFieldCurve.toAffine.Nonsingular universalX universalY :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp universalXY_equation

theorem universalVTwo :
    v universalFieldCurve 2 universalX universalY ≠ 0 :=
  universal_v_ne_zero 2 (by norm_num)

theorem ward_two_nsmul_generic [NeZero (2 : F)] [W.IsElliptic]
    {x y : F} (h : W.toAffine.Nonsingular x y)
    (h₂ : v W 2 x y ≠ 0) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some
        (wardX W 2 x y) (wardY W 2 x y)
        (ward_nonsingular W h 2 h₂ h₂) := by
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    apply h₂
    have hv : v W 2 x y = y - W.toAffine.negY x y := by
      simp [v, W.ψ_two, WeierstrassCurve.ψ₂,
        WeierstrassCurve.Affine.polynomialY,
        WeierstrassCurve.Affine.negY]
      ring
    rw [hv, ← he, sub_self]
  obtain ⟨hd, he⟩ := NT0213DivisionPoint.divisionCoordinates_two W h hy
  have hx := wardX_two_eq_divisionX W h.left h₂
  have hy' := wardY_two_eq_divisionY W h.left h₂
  calc
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some
          (NT0213DivisionPoint.divisionX W 2 x)
          (NT0213DivisionPoint.divisionY W 2 x y) hd := he
    _ = _ := by
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx.symm, hy'.symm⟩

set_option maxHeartbeats 3000000 in
theorem universal_nsmul (k : ℕ) (hk : k ≠ 0) :
    ∃ hv : v universalFieldCurve (k : ℤ) universalX universalY ≠ 0,
      (k : ℤ) • (WeierstrassCurve.Affine.Point.some universalX universalY
        universalNonsingular) =
      WeierstrassCurve.Affine.Point.some
        (wardX universalFieldCurve (k : ℤ) universalX universalY)
        (wardY universalFieldCurve (k : ℤ) universalX universalY)
        (ward_nonsingular universalFieldCurve
          universalNonsingular
          (k : ℤ) hv universalVTwo) := by
  have hu := ward_nsmul_of_no_torsion universalFieldCurve universalNonsingular
    (fun j hj => universal_v_ne_zero (j : ℤ) (by exact_mod_cast hj))
    universalVTwo
    (ward_two_nsmul_generic universalFieldCurve universalNonsingular universalVTwo) k hk
  simpa only using hu



end NT0213WardCurve

#print axioms NT0213WardCurve.ward_curve
#print axioms NT0213WardCurve.ward_affine_equation
#print axioms NT0213WardCurve.ward_one_coordinates
end

/-!
Inlined proof support from `.workspace/tmp/NT0213ActualGeometricSurjectivity.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213NormEDS

variable {R : Type*}

/-- **Translation identity at a zero.** If `W ρ = 0` for `W = normEDS b c d`, then
`W (n + ρ) * W (n - ρ) = -(W (ρ + 1) * W (ρ - 1)) * W n ^ 2` for every `n` — the
`r = 1` slice of `IsEllSequence` at the zero position. This is Ward's key tool for
the rank of apparition. -/
theorem normEDS_shift_mul_shift_of_eq_zero [CommRing R] (b c d : R) {ρ : ℤ}
    (hρ : normEDS b c d ρ = 0) (n : ℤ) :
    normEDS b c d (n + ρ) * normEDS b c d (n - ρ)
      = -(normEDS b c d (ρ + 1) * normEDS b c d (ρ - 1)) * normEDS b c d n ^ 2 := by
  have h := normEDS_isEllSequence b c d n ρ 1
  rw [normEDS_one, hρ] at h
  linear_combination h

/-- **The descent step.** If `W ρ = 0` with both neighbours `W (ρ ± 1)` nonzero
(over a domain), then every zero descends by `ρ`: `W k = 0 → W (k - ρ) = 0`.
No case split — the square in the translation identity absorbs the ambiguity. -/
theorem normEDS_sub_eq_zero_of_eq_zero [CommRing R] [IsDomain R] (b c d : R) {ρ : ℤ}
    (hρ : normEDS b c d ρ = 0) (hA : normEDS b c d (ρ + 1) ≠ 0)
    (hB : normEDS b c d (ρ - 1) ≠ 0) {k : ℤ} (hk : normEDS b c d k = 0) :
    normEDS b c d (k - ρ) = 0 := by
  have h := normEDS_shift_mul_shift_of_eq_zero b c d hρ (k - ρ)
  rw [show k - ρ + ρ = k by ring, hk, zero_mul] at h
  have h2 : normEDS b c d (ρ + 1) * (normEDS b c d (ρ - 1) *
      (normEDS b c d (k - ρ) * normEDS b c d (k - ρ))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h2 with h' | h2
  · exact absurd h' hA
  rcases mul_eq_zero.mp h2 with h' | h2
  · exact absurd h' hB
  exact mul_self_eq_zero.mp h2

/-- ℕ-indexed core: consecutive zeros at `(N, N+1)` are impossible. -/
private theorem no_consec_aux [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (N : ℕ)
    (h0 : normEDS b c d (N : ℤ) = 0) (h1 : normEDS b c d ((N : ℤ) + 1) = 0) : False := by
  -- `W 1 = 1 ≠ 0` kills `N = 0`.
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, normEDS_one] at h1
    exact one_ne_zero h1
  -- The minimal positive zero `ρ`.
  obtain ⟨ρ, ⟨hρpos, hρ0Z⟩, hmin⟩ : ∃ ρ : ℕ, (0 < ρ ∧ normEDS b c d (ρ : ℤ) = 0) ∧
      ∀ k : ℕ, 0 < k → normEDS b c d (k : ℤ) = 0 → ρ ≤ k := by
    have hne : {k : ℕ | 0 < k ∧ normEDS b c d (k : ℤ) = 0}.Nonempty := ⟨N, hNpos, h0⟩
    exact ⟨sInf _, Nat.sInf_mem hne, fun k hk hkz => Nat.sInf_le ⟨hk, hkz⟩⟩
  -- Minimality, phrased over ℤ.
  have hminZ : ∀ j : ℤ, 0 < j → j < (ρ : ℤ) → normEDS b c d j ≠ 0 := by
    intro j hj hjρ hzero
    have hk : ρ ≤ j.toNat := hmin j.toNat (by omega) (by rwa [Int.toNat_of_nonneg hj.le])
    omega
  -- `ρ ≥ 2`, since `W 1 = 1`.
  have hρ2 : 2 ≤ ρ := by
    rcases Nat.lt_or_ge ρ 2 with h | h
    · exfalso
      have hρ1 : ρ = 1 := by omega
      rw [hρ1, show ((1 : ℕ) : ℤ) = 1 by norm_num, normEDS_one] at hρ0Z
      exact one_ne_zero hρ0Z
    · exact h
  by_cases hcase : normEDS b c d ((ρ : ℤ) + 1) = 0
  · -- Case B: `ρ` and `ρ + 1` are both zeros.
    rcases Nat.lt_or_ge ρ 4 with hρ4 | hρ4
    · rcases Nat.lt_or_ge ρ 3 with hρ3 | hρ3
      · -- `ρ = 2`: `b = 0` and `c = 0`.
        have hρeq : ρ = 2 := by omega
        subst hρeq
        rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, normEDS_two] at hρ0Z
        rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, normEDS_three] at hcase
        exact h23 ⟨hρ0Z, hcase⟩
      · -- `ρ = 3`: `c = 0` and (since `b = W 2 ≠ 0` by minimality) `d = 0`.
        have hρeq : ρ = 3 := by omega
        subst hρeq
        have hbne : b ≠ 0 := by
          have h2 := hminZ 2 (by norm_num) (by omega)
          rwa [normEDS_two] at h2
        rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, normEDS_three] at hρ0Z
        rw [show ((3 : ℕ) : ℤ) + 1 = 4 by norm_num, normEDS_four] at hcase
        rcases mul_eq_zero.mp hcase with hd | hb'
        · exact h34 ⟨hρ0Z, hd⟩
        · exact hbne hb'
    · -- `ρ ≥ 4` is self-contradictory.
      have h3ne : normEDS b c d 3 ≠ 0 := hminZ 3 (by norm_num) (by omega)
      -- (∗) at `n = ρ - 3`, with `W (ρ+1) = 0`: `W (2ρ-3) * W (-3) = 0`.
      have hs := normEDS_shift_mul_shift_of_eq_zero b c d hρ0Z ((ρ : ℤ) - 3)
      rw [show (ρ : ℤ) - 3 + ρ = 2 * ρ - 3 by ring, show (ρ : ℤ) - 3 - ρ = -3 by ring,
        hcase] at hs
      have hz : normEDS b c d (2 * (ρ : ℤ) - 3) * normEDS b c d (-3) = 0 := by
        linear_combination hs
      rw [normEDS_neg] at hz
      have h2ρ3 : normEDS b c d (2 * (ρ : ℤ) - 3) = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd (neg_eq_zero.mp h) h3ne
      -- The odd doubling formula at `m = ρ - 2` then hits inside `(0, ρ)`.
      have hodd := normEDS_odd b c d ((ρ : ℤ) - 2)
      rw [show 2 * ((ρ : ℤ) - 2) + 1 = 2 * ρ - 3 by ring, show (ρ : ℤ) - 2 + 2 = ρ by ring,
        show (ρ : ℤ) - 2 - 1 = ρ - 3 by ring, show (ρ : ℤ) - 2 + 1 = ρ - 1 by ring,
        h2ρ3, hρ0Z] at hodd
      have hprod : normEDS b c d ((ρ : ℤ) - 3) * (normEDS b c d ((ρ : ℤ) - 1) *
          (normEDS b c d ((ρ : ℤ) - 1) * normEDS b c d ((ρ : ℤ) - 1))) = 0 := by
        linear_combination hodd
      rcases mul_eq_zero.mp hprod with h | hp
      · exact absurd h (hminZ ((ρ : ℤ) - 3) (by omega) (by omega))
      rcases mul_eq_zero.mp hp with h | hp
      · exact absurd h (hminZ ((ρ : ℤ) - 1) (by omega) (by omega))
      exact absurd (mul_self_eq_zero.mp hp) (hminZ ((ρ : ℤ) - 1) (by omega) (by omega))
  · -- Case A: descend by `ρ` — every zero index is divisible by `ρ`.
    have hρm1 : normEDS b c d ((ρ : ℤ) - 1) ≠ 0 := hminZ ((ρ : ℤ) - 1) (by omega) (by omega)
    have hdesc : ∀ M k : ℕ, k ≤ M → normEDS b c d (k : ℤ) = 0 → ρ ∣ k := by
      intro M
      induction M with
      | zero =>
        intro k hk _
        have hk0 : k = 0 := by omega
        subst hk0
        exact dvd_zero ρ
      | succ M IH =>
        intro k hk hkz
        rcases Nat.lt_or_ge k ρ with hlt | hge
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact dvd_zero ρ
          · exact absurd hkz (hminZ (k : ℤ) (by omega) (by omega))
        · rcases Nat.lt_or_ge k (M + 1) with hkM | hkM
          · exact IH k (by omega) hkz
          · have hstep : normEDS b c d ((k : ℤ) - ρ) = 0 :=
              normEDS_sub_eq_zero_of_eq_zero b c d hρ0Z hcase hρm1 hkz
            have hdvd' : ρ ∣ k - ρ := by
              refine IH (k - ρ) (by omega) ?_
              rw [show (((k - ρ : ℕ)) : ℤ) = (k : ℤ) - ρ by omega]
              exact hstep
            have h' : ρ ∣ k - ρ + ρ := dvd_add hdvd' dvd_rfl
            rwa [Nat.sub_add_cancel hge] at h'
    have hdvd0 : ρ ∣ N := hdesc N N le_rfl h0
    have hdvd1 : ρ ∣ N + 1 := by
      refine hdesc (N + 1) (N + 1) le_rfl ?_
      push_cast
      exact h1
    have hone : ρ ∣ 1 := by
      have h' := Nat.dvd_sub hdvd1 hdvd0
      rwa [show N + 1 - N = 1 by omega] at h'
    have : ρ = 1 := Nat.dvd_one.mp hone
    omega

/-- **`normEDS` has no two consecutive zeros** (Ward's apparition rigidity). Over an
integral domain, if `¬(b = 0 ∧ c = 0)` and `¬(c = 0 ∧ d = 0)` — both necessary — then
`normEDS b c d` never vanishes at both `n` and `n + 1`. This is the scalar heart of
N5: composed with the evaluation bridge, a common root of `ΨSq n` / `Φ n` would force
exactly such a pair. -/
theorem normEDS_not_consecutive_zeros [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (n : ℤ) :
    ¬(normEDS b c d n = 0 ∧ normEDS b c d (n + 1) = 0) := by
  rintro ⟨h0, h1⟩
  by_cases hn : 0 ≤ n
  · refine no_consec_aux b c d h23 h34 n.toNat ?_ ?_
    · rwa [Int.toNat_of_nonneg hn]
    · rw [Int.toNat_of_nonneg hn]
      exact h1
  · -- reflect via `W (-k) = -W k`
    have h0' : normEDS b c d (-n - 1) = 0 := by
      rw [show -n - 1 = -(n + 1) by ring, normEDS_neg, h1, neg_zero]
    have h1' : normEDS b c d (-n) = 0 := by
      rw [normEDS_neg, h0, neg_zero]
    refine no_consec_aux b c d h23 h34 (-n - 1).toNat ?_ ?_
    · rwa [Int.toNat_of_nonneg (by omega)]
    · rw [show (((-n - 1).toNat : ℤ)) + 1 = -n by omega]
      exact h1'

/-- Variant with the pair `(n - 1, n)` — the shape the evaluation-bridge descent
produces (`w n = 0` and `w (n - 1) = 0 ∨ w (n + 1) = 0`). -/
theorem normEDS_not_consecutive_zeros' [CommRing R] [IsDomain R] (b c d : R)
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0)) (n : ℤ) :
    ¬(normEDS b c d n = 0 ∧ normEDS b c d (n - 1) = 0) := by
  rintro ⟨h0, h1⟩
  refine normEDS_not_consecutive_zeros b c d h23 h34 (n - 1) ⟨h1, ?_⟩
  rwa [show n - 1 + 1 = n by ring]

end NT0213NormEDS


namespace NT0213ActualGeometricSurjectivity

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable local instance : DecidableEq F := Classical.decEq F

private theorem eval_prePsi_eq_preNormEDS {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.preΨ n).eval x =
      preNormEDS (beta ^ 4) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n := by
  have hb : (W.Ψ₂Sq.eval x) ^ 2 = beta ^ 4 := by rw [← hbeta]; ring
  have h := map_preNormEDS (b := W.Ψ₂Sq ^ 2) (c := W.Ψ₃)
    (d := W.preΨ₄) (Polynomial.evalRingHom x) n
  simp only [coe_evalRingHom, eval_pow] at h
  rw [hb] at h
  simpa only [WeierstrassCurve.preΨ] using h

private theorem eval_psiSq_eq_normEDS_sq {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.ΨSq n).eval x =
      normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n ^ 2 := by
  rcases Int.even_or_odd n with hn | hn
  · simp only [WeierstrassCurve.ΨSq, normEDS, if_pos hn, eval_mul, eval_pow,
      mul_one, eval_prePsi_eq_preNormEDS W hbeta n]
    rw [← hbeta]; ring
  · have hne : ¬ Even n := by simpa [Int.not_even_iff_odd] using hn
    simp only [WeierstrassCurve.ΨSq, normEDS, if_neg hne, eval_mul, eval_pow,
      mul_one, eval_prePsi_eq_preNormEDS W hbeta n]

private theorem eval_phi_eq_normEDS {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) (n : ℤ) :
    (W.Φ n).eval x =
      x * normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n ^ 2 -
        normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) *
          normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) := by
  have hpsi := eval_psiSq_eq_normEDS_sq W hbeta n
  have hp1 := eval_prePsi_eq_preNormEDS W hbeta (n + 1)
  have hm1 := eval_prePsi_eq_preNormEDS W hbeta (n - 1)
  rcases Int.even_or_odd n with hn | hn
  · have h1 : ¬ Even (n + 1) := by simp [Int.even_add_one, hn]
    have h2 : ¬ Even (n - 1) := by simp [Int.even_sub_one, hn]
    simp only [WeierstrassCurve.Φ, if_pos hn, eval_sub, eval_mul, eval_X,
      one_mul, hpsi, normEDS, if_neg h1, if_neg h2, mul_one, hp1, hm1]
  · have hne : ¬ Even n := by simpa [Int.not_even_iff_odd] using hn
    have h1 : Even (n + 1) := Int.even_add_one.mpr hne
    have h2 : Even (n - 1) := Int.even_sub_one.mpr hne
    simp only [WeierstrassCurve.Φ, if_neg hne, eval_sub, eval_mul, eval_X,
      hpsi, normEDS, if_pos h1, if_pos h2, hp1, hm1]
    rw [← hbeta]; ring

private theorem consecutive_zeros_of_common_root {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) {n : ℤ}
    (hpsi : (W.ΨSq n).eval x = 0) (hphi : (W.Φ n).eval x = 0) :
    normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n = 0 ∧
      (normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) = 0 ∨
       normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) = 0) := by
  have hwn : normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) n = 0 := by
    have h := eval_psiSq_eq_normEDS_sq W hbeta n
    rw [hpsi] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm
  refine ⟨hwn, ?_⟩
  have h := eval_phi_eq_normEDS W hbeta n
  rw [hphi, hwn] at h
  have hp : normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n + 1) *
      normEDS beta (W.Ψ₃.eval x) (W.preΨ₄.eval x) (n - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem twoTorsion_separable : (W.ΨSq 2).Separable := by
  have hu : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hd := W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic hu
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  have hn := (Cubic.discr_ne_zero_iff_roots_nodup (φ := RingHom.id F)
    ha (by simpa using IsAlgClosed.splits W.twoTorsionPolynomial.toPoly)).mp hd
  have hz : W.twoTorsionPolynomial.toPoly ≠ 0 :=
    W.twoTorsionPolynomial.ne_zero_of_a_ne_zero ha
  have hs : W.twoTorsionPolynomial.toPoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits hz
      (IsAlgClosed.splits W.twoTorsionPolynomial.toPoly)).mp (by simpa using hn)
  simpa [WeierstrassCurve.ΨSq_two, WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly] using hs

private theorem two_identity :
    (16 : F[X]) * W.Φ 2 = (W.ΨSq 2).derivative ^ 2 -
      (32 * X + C (4 * W.b₂)) * W.ΨSq 2 := by
  simp only [WeierstrassCurve.Φ_two, WeierstrassCurve.ΨSq_two,
    WeierstrassCurve.Ψ₂Sq, derivative_add, derivative_mul,
    derivative_pow, derivative_C, derivative_X]
  simp only [map_ofNat, C_mul, C_eq_natCast]
  have hrel : (4 : F[X]) * C W.b₈ = C W.b₂ * C W.b₆ - C W.b₄ ^ 2 := by
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using
      congrArg (C : F →+* F[X]) W.b_relation
  linear_combination -4 * hrel

private theorem no_beta_psi3_zero {x beta : F}
    (hbeta : beta ^ 2 = W.Ψ₂Sq.eval x) :
    ¬ (beta = 0 ∧ W.Ψ₃.eval x = 0) := by
  rintro ⟨rfl, h3⟩
  have h2 : (W.ΨSq 2).eval x = 0 := by
    simpa [WeierstrassCurve.ΨSq_two] using hbeta.symm
  have hphi : (W.Φ 2).eval x = 0 := by
    rw [show W.Φ 2 = X * W.Ψ₂Sq - W.Ψ₃ by
      rw [W.Φ_two, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Ψ₃]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring]
    rw [eval_sub, eval_mul, eval_X, h3, sub_zero]
    have h2' : W.Ψ₂Sq.eval x = 0 := by
      simpa [WeierstrassCurve.ΨSq_two] using h2
    rw [h2', mul_zero]
  have hi := congrArg (Polynomial.eval x) (two_identity W)
  simp only [eval_mul, eval_sub, eval_pow, h2, hphi, mul_zero, sub_zero,
    eval_ofNat] at hi
  have hd : (W.ΨSq 2).derivative.eval x = 0 := sq_eq_zero_iff.mp hi.symm
  exact (twoTorsion_separable W).aeval_derivative_ne_zero
    (by simpa [aeval_def] using h2) (by simpa [aeval_def] using hd)

private theorem prePsi4_relation :
    W.preΨ₄ + W.Ψ₂Sq ^ 2 =
      (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ := by
  rw [WeierstrassCurve.preΨ₄, WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.Ψ₃]
  have hb := congrArg C W.b_relation
  simp only [map_ofNat, map_mul, map_sub, map_pow] at hb ⊢
  linear_combination X ^ 2 * hb

private theorem no_psi3_prePsi4_zero (x : F) :
    ¬ (W.Ψ₃.eval x = 0 ∧ W.preΨ₄.eval x = 0) := by
  rintro ⟨h3, h4⟩
  have hr := congrArg (Polynomial.eval x) (prePsi4_relation W)
  simp only [eval_add, eval_pow, eval_mul, h3, h4, zero_add, mul_zero] at hr
  have h2 : W.Ψ₂Sq.eval x = 0 := sq_eq_zero_iff.mp hr
  exact no_beta_psi3_zero W (beta := 0) (by simp [h2]) ⟨rfl, h3⟩

theorem coprime_phi_psiSq (n : ℤ) : IsCoprime (W.Φ n) (W.ΨSq n) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F
    (W.Φ n) (W.ΨSq n)).2
  intro x
  by_contra h
  push Not at h
  obtain ⟨hphi, hpsi⟩ := h
  have hphi' : (W.Φ n).eval x = 0 := by simpa [aeval_def] using hphi
  have hpsi' : (W.ΨSq n).eval x = 0 := by simpa [aeval_def] using hpsi
  obtain ⟨beta, hbeta⟩ := IsAlgClosed.exists_pow_nat_eq
    (W.Ψ₂Sq.eval x) (by norm_num : 0 < (2 : ℕ))
  obtain ⟨hwn, hc⟩ := consecutive_zeros_of_common_root W hbeta hpsi' hphi'
  have h23 := no_beta_psi3_zero W hbeta
  have h34 := no_psi3_prePsi4_zero W x
  rcases hc with hm | hp
  · exact NT0213NormEDS.normEDS_not_consecutive_zeros' beta
      (W.Ψ₃.eval x) (W.preΨ₄.eval x) h23 h34 n ⟨hwn, hm⟩
  · exact NT0213NormEDS.normEDS_not_consecutive_zeros beta
      (W.Ψ₃.eval x) (W.preΨ₄.eval x) h23 h34 n ⟨hwn, hp⟩

private theorem psiSq_eval_eq_psi_evalEval_sq {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = (W.ψ n).evalEval x y ^ 2 := by
  have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n) ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (W.ΨSq n)) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have he := congrArg (AdjoinRoot.evalEval hxy) hm
  simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  exact he.symm

private theorem exists_curve_y (x : F) : ∃ y : F, W.toAffine.Equation x y := by
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hc : q.coeff 2 = 1 := by
      dsimp [q]
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X]
      simp only [coeff_C, coeff_X_pow]
      norm_num
    intro hd
    have hz := (Polynomial.degree_le_iff_coeff_zero q 0).mp (le_of_eq hd) 2 (by norm_num)
    rw [hc] at hz
    exact one_ne_zero hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  have hy' := hy.eq_zero
  dsimp [q] at hy'
  rw [WeierstrassCurve.Affine.equation_iff']
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_mul, add_assoc] using hy'

#print axioms coprime_phi_psiSq

end NT0213ActualGeometricSurjectivity
end

/-!
Inlined proof support from `.workspace/tmp/NT0213EDSZeroMultiples.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace NT0213EDSZeroMultiples

open MvPolynomial

private theorem normEDS_two_three_two (n : ℤ) :
    normEDS (2 : ℤ) 3 2 n = n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using normEDSRec with
    | zero => simp
    | one => simp
    | two => simp
    | three => simp
    | four => simp
    | even m h₁ h₂ h₃ h₄ h₅ =>
      have he := normEDS_even (2 : ℤ) 3 2 ((m : ℤ) + 3)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by
        simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by
        simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by
        simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by
        simpa [add_comm] using h₄
      have h₅' : normEDS (2 : ℤ) 3 2 (5 + (m : ℤ)) = 5 + (m : ℤ) := by
        simpa [add_comm] using h₅
      rw [h₁', h₂', h₃', h₄', h₅'] at he
      have ht : ((6 + m * 2 : ℕ) : ℤ) = 6 + (m : ℤ) * 2 := by omega
      rw [ht]
      have hpoly :
          (2 + (m : ℤ)) ^ 2 * (3 + m) * (5 + m) -
            (3 + m) * (1 + m) * (4 + m) ^ 2 =
          2 * (6 + m * 2) := by ring
      rw [hpoly] at he
      exact (mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0)) (by simpa [mul_comm] using he)
    | odd m h₁ h₂ h₃ h₄ =>
      have he := normEDS_odd (2 : ℤ) 3 2 ((m : ℤ) + 2)
      norm_num only [Int.reduceOfNat] at he ⊢
      ring_nf at he ⊢
      have h₁' : normEDS (2 : ℤ) 3 2 (1 + (m : ℤ)) = 1 + (m : ℤ) := by
        simpa [add_comm] using h₁
      have h₂' : normEDS (2 : ℤ) 3 2 (2 + (m : ℤ)) = 2 + (m : ℤ) := by
        simpa [add_comm] using h₂
      have h₃' : normEDS (2 : ℤ) 3 2 (3 + (m : ℤ)) = 3 + (m : ℤ) := by
        simpa [add_comm] using h₃
      have h₄' : normEDS (2 : ℤ) 3 2 (4 + (m : ℤ)) = 4 + (m : ℤ) := by
        simpa [add_comm] using h₄
      rw [h₁', h₂', h₃', h₄'] at he
      have ht : ((5 + m * 2 : ℕ) : ℤ) = 5 + (m : ℤ) * 2 := by omega
      rw [ht]
      linear_combination he
  | neg ih n =>
    simp only [normEDS_neg]
    congr 1
    simpa using ih n

private noncomputable abbrev U := MvPolynomial (Fin 3) ℤ
private noncomputable abbrev uW : ℤ → U := normEDS (X 0) (X 1) (X 2)

private theorem uW_ne_zero {n : ℤ} (hn : n ≠ 0) : uW n ≠ 0 := by
  intro hz
  let f : U →+* ℤ := eval₂Hom (Int.castRingHom ℤ) ![2, 3, 2]
  have he := congrArg f hz
  simp only [uW, map_normEDS, map_zero] at he
  have h0 : f (X 0) = 2 := by simp [f]
  have h1 : f (X 1) = 3 := by simp [f]
  have h2 : f (X 2) = 2 := by simp [f]
  rw [h0, h1, h2, normEDS_two_three_two] at he
  exact hn he

private theorem universal_mul_compl_nat (k : ℤ) (n : ℕ) :
    uW k * complEDS (X 0 : U) (X 1) (X 2) k (n : ℤ) = uW ((n : ℤ) * k) := by
  by_cases hk : k = 0
  · subst k
    simp [uW]
  induction n using complEDSRec with
  | zero => simp [uW]
  | one => simp [uW]
  | even m ih =>
      rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by omega,
        complEDS_even]
      calc
        uW k * (complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ) *
            complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k)) =
            (uW k * complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ)) *
              complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k) := by ring
        _ = uW (((m + 1 : ℕ) : ℤ) * k) *
              complEDS₂ (X 0) (X 1) (X 2) (((m + 1 : ℕ) : ℤ) * k) := by rw [ih]
        _ = uW (2 * (((m + 1 : ℕ) : ℤ) * k)) :=
          normEDS_mul_complEDS₂ (X 0 : U) (X 1) (X 2) _
        _ = uW ((2 * ((m + 1 : ℕ) : ℤ)) * k) := by congr 1 <;> ring
  | odd m ih₁ ih₂ =>
      rw [show ((2 * (m + 1) + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + 1 by omega,
        complEDS_odd]
      have hs₁ : uW k ^ 2 *
          complEDS (X 0) (X 1) (X 2) k ((m + 1 : ℕ) : ℤ) ^ 2 =
          uW (((m + 1 : ℕ) : ℤ) * k) ^ 2 := by
        rw [← mul_pow, ih₁]
      have hs₂ : uW k ^ 2 *
          complEDS (X 0) (X 1) (X 2) k ((m + 2 : ℕ) : ℤ) ^ 2 =
          uW (((m + 2 : ℕ) : ℤ) * k) ^ 2 := by
        rw [← mul_pow, ih₂]
      have hward := normEDS_isEllSequence (X 0 : U) (X 1) (X 2)
        (((m + 2 : ℕ) : ℤ) * k) (((m + 1 : ℕ) : ℤ) * k) 1
      have hsum : (((m + 2 : ℕ) : ℤ) * k) + (((m + 1 : ℕ) : ℤ) * k) =
          (2 * ((m + 1 : ℕ) : ℤ) + 1) * k := by push_cast; ring
      have hdiff : (((m + 2 : ℕ) : ℤ) * k) - (((m + 1 : ℕ) : ℤ) * k) = k := by
        push_cast
        ring
      have hward' :
          uW ((2 * ((m + 1 : ℕ) : ℤ) + 1) * k) * uW k =
            uW (((m + 2 : ℕ) : ℤ) * k + 1) *
                uW (((m + 2 : ℕ) : ℤ) * k - 1) *
                uW (((m + 1 : ℕ) : ℤ) * k) ^ 2 -
              uW (((m + 1 : ℕ) : ℤ) * k + 1) *
                uW (((m + 1 : ℕ) : ℤ) * k - 1) *
                uW (((m + 2 : ℕ) : ℤ) * k) ^ 2 := by
        simp only [uW, normEDS_one, one_pow, mul_one] at hward ⊢
        simpa only [uW, normEDS_one, one_pow, mul_one, hsum, hdiff] using hward
      have hh :
          uW ((2 * ((m + 1 : ℕ) : ℤ) + 1) * k) * uW k =
            uW k ^ 2 * complEDS (X 0) (X 1) (X 2) k
              (2 * ((m + 1 : ℕ) : ℤ) + 1) := by
        rw [complEDS_odd]
        rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega]
        rw [hward', ← hs₁, ← hs₂]
        ring
      apply (mul_left_cancel₀ (uW_ne_zero hk))
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega]
      have := hh.symm
      rw [complEDS_odd] at this
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega] at this
      convert this using 1 <;> ring



/-- Every zero of a normalized EDS propagates to all of its natural multiples. -/
theorem normEDS_zero_nat_mul {R : Type*} [CommRing R] (b c d : R)
    {r : ℤ} (hr : normEDS b c d r = 0) (q : ℕ) :
    normEDS b c d ((q : ℤ) * r) = 0 := by
  let f : U →+* R := eval₂Hom (Int.castRingHom R) ![b, c, d]
  have h := congrArg f (universal_mul_compl_nat r q)
  simp only [map_mul, map_normEDS, map_complEDS] at h
  have h0 : f (X 0) = b := by simp [f]
  have h1 : f (X 1) = c := by simp [f]
  have h2 : f (X 2) = d := by simp [f]
  rw [h0, h1, h2, hr, zero_mul] at h
  exact h.symm

#print axioms normEDS_zero_nat_mul

end NT0213EDSZeroMultiples
end

/-!
Inlined proof support from `.workspace/tmp/NT0213EDSApparitionActual.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213EDSApparitionActual

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Rank of apparition divisibility for a normalized elliptic divisibility sequence. -/
theorem first_zero_dvd (b c d : R) {ρ n : ℕ}
    (h23 : ¬(b = 0 ∧ c = 0)) (h34 : ¬(c = 0 ∧ d = 0))
    (hρpos : 0 < ρ) (hρ : normEDS b c d (ρ : ℤ) = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < ρ → normEDS b c d (k : ℤ) ≠ 0)
    (hn : normEDS b c d (n : ℤ) = 0) : ρ ∣ n := by
  have hρp1 : normEDS b c d ((ρ : ℤ) + 1) ≠ 0 := by
    intro hz
    exact NT0213NormEDS.normEDS_not_consecutive_zeros b c d h23 h34 (ρ : ℤ)
      ⟨hρ, hz⟩
  have hρm1 : normEDS b c d ((ρ : ℤ) - 1) ≠ 0 := by
    intro hz
    exact NT0213NormEDS.normEDS_not_consecutive_zeros' b c d h23 h34 (ρ : ℤ)
      ⟨hρ, hz⟩
  have hdesc : ∀ M k : ℕ, k ≤ M → normEDS b c d (k : ℤ) = 0 → ρ ∣ k := by
    intro M
    induction M with
    | zero =>
        intro k hk _
        have hk0 : k = 0 := by omega
        subst hk0
        exact dvd_zero ρ
    | succ M ih =>
        intro k hk hkz
        rcases Nat.lt_or_ge k ρ with hlt | hge
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact dvd_zero ρ
          · exact absurd hkz (hmin k hkpos hlt)
        · rcases Nat.lt_or_ge k (M + 1) with hkM | hkM
          · exact ih k (by omega) hkz
          · have hstep : normEDS b c d ((k : ℤ) - ρ) = 0 :=
              NT0213NormEDS.normEDS_sub_eq_zero_of_eq_zero
                b c d hρ hρp1 hρm1 hkz
            have hdvd : ρ ∣ k - ρ := by
              refine ih (k - ρ) (by omega) ?_
              rw [show (((k - ρ : ℕ)) : ℤ) = (k : ℤ) - ρ by omega]
              exact hstep
            have hadd : ρ ∣ k - ρ + ρ := dvd_add hdvd dvd_rfl
            rwa [Nat.sub_add_cancel hge] at hadd
  exact hdesc n n le_rfl hn

#print axioms first_zero_dvd

end NT0213EDSApparitionActual
end

/-!
Inlined proof support from `.workspace/tmp/NT0213FirstPsiZeroTorsion.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace NT0213FirstPsiZeroTorsion

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable local instance : DecidableEq F := Classical.decEq F

/-- If `r` is the first positive index where the division value vanishes,
then `rP` is the point at infinity. -/
theorem nsmul_eq_zero_of_first_v_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {r : ℕ} (hr2 : 2 ≤ r)
    (hzero : NT0213WardCurve.v W (r : ℤ) x y = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < r →
      NT0213WardCurve.v W (k : ℤ) x y ≠ 0) :
    r • Point.some x y h = 0 := by
  by_cases hr : r = 2
  · subst r
    have hv : NT0213WardCurve.v W 2 x y = y - W.toAffine.negY x y := by
      simp [NT0213WardCurve.v, W.ψ_two, WeierstrassCurve.ψ₂,
        WeierstrassCurve.Affine.polynomialY,
        WeierstrassCurve.Affine.negY]
      ring
    have hy : y = W.toAffine.negY x y := by
      have hz : NT0213WardCurve.v W 2 x y = 0 := by simpa using hzero
      rw [hv] at hz
      exact sub_eq_zero.mp hz
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq hy
  have hr2' : 2 < r := by omega
  have h₂ : NT0213WardCurve.v W 2 x y ≠ 0 := hmin 2 (by omega) hr2'
  have hbase := NT0213WardCurve.ward_two_nsmul_generic W h h₂
  have hprev : ∃ hp : NT0213WardCurve.v W ((r - 1 : ℕ) : ℤ) x y ≠ 0,
      ((r - 1 : ℕ) : ℤ) • Point.some x y h =
        Point.some
          (NT0213WardCurve.wardX W ((r - 1 : ℕ) : ℤ) x y)
          (NT0213WardCurve.wardY W ((r - 1 : ℕ) : ℤ) x y)
          (NT0213WardCurve.ward_nonsingular W h ((r - 1 : ℕ) : ℤ) hp h₂) := by
    apply NT0213WardCurve.ward_nsmul_of_nonzero_upto W h (r - 1)
      (fun k hk hkr => hmin k (Nat.pos_of_ne_zero hk) (by omega)) h₂ hbase
      (r - 1) (by omega) le_rfl
  obtain ⟨hp, hmul⟩ := hprev
  have h1 : NT0213WardCurve.v W 1 x y ≠ 0 := by simp [NT0213WardCurve.v]
  have hx : NT0213WardCurve.wardX W ((r - 1 : ℕ) : ℤ) x y = x := by
    have hd := NT0213WardCurve.wardX_sub W 1 ((r - 1 : ℕ) : ℤ) x y h1 hp
    have hcast : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by omega
    rw [hcast, hzero, zero_mul, zero_div, NT0213WardCurve.wardX_one] at hd
    exact (sub_eq_zero.mp hd).symm
  let R : W.toAffine.Point := Point.some
    (NT0213WardCurve.wardX W ((r - 1 : ℕ) : ℤ) x y)
    (NT0213WardCurve.wardY W ((r - 1 : ℕ) : ℤ) x y)
    (NT0213WardCurve.ward_nonsingular W h ((r - 1 : ℕ) : ℤ) hp h₂)
  have hxrep : R.xRep = (Point.some x y h).xRep := by
    dsimp [R]
    exact Matrix.vecCons_inj.mpr ⟨hx, rfl⟩
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with heq | hneg
  · have hsub : (r - 2) • Point.some x y h = 0 := by
      have heq' : (r - 1) • Point.some x y h = Point.some x y h := by
        have hm : (r - 1) • Point.some x y h = R := by
          dsimp [R]
          simpa [natCast_zsmul] using hmul
        exact hm.trans heq
      have hind : r - 2 + 1 = r - 1 := by omega
      have hs : (r - 2) • Point.some x y h + Point.some x y h =
          Point.some x y h := by
        rw [← succ_nsmul, hind]
        exact heq'
      have hs' : (r - 2) • Point.some x y h + Point.some x y h =
          0 + Point.some x y h := by simpa using hs
      exact add_right_cancel hs'
    have hzpos : 0 < r - 2 := by omega
    have hlt : r - 2 < r := by omega
    have hf := NT0213WardCurve.ward_nsmul_of_nonzero_upto W h (r - 2)
      (fun k hk hkr => hmin k (Nat.pos_of_ne_zero hk) (by omega)) h₂ hbase
      (r - 2) (by omega) le_rfl
    obtain ⟨_, hf⟩ := hf
    rw [show (((r - 2 : ℕ) : ℤ) • Point.some x y h) =
        (r - 2) • Point.some x y h by simp [natCast_zsmul], hsub] at hf
    exact (Point.some_ne_zero _ hf.symm).elim
  · have hprevneg : (r - 1) • Point.some x y h = -Point.some x y h := by
      rw [← hneg]
      dsimp [R]
      simpa [natCast_zsmul] using hmul
    calc
      r • Point.some x y h = (r - 1) • Point.some x y h + Point.some x y h := by
        rw [← succ_nsmul]
        congr 1
        omega
      _ = 0 := by rw [hprevneg, neg_add_cancel]

#print axioms nsmul_eq_zero_of_first_v_zero

end NT0213FirstPsiZeroTorsion

end

/-!
Inlined proof support from `.workspace/tmp/NT0213EndpointWard.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace NT0213EndpointWard

open Polynomial
open scoped Polynomial.Bivariate
open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable local instance : DecidableEq F := Classical.decEq F

private lemma v_eq_normEDS {x y : F} (k : ℤ) :
    NT0213WardCurve.v W k x y =
      normEDS (NT0213WardCurve.v W 2 x y)
        (NT0213WardCurve.v W 3 x y) (W.preΨ₄.eval x) k := by
  let f : F[X][Y] →+* F :=
    (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (C y))
  have hb : f W.ψ₂ = NT0213WardCurve.v W 2 x y := by
    simp [f, NT0213WardCurve.v, W.ψ_two]
  have hc : f (C W.Ψ₃) = NT0213WardCurve.v W 3 x y := by
    simp [f, NT0213WardCurve.v, W.ψ_three]
  have hd : f (C W.preΨ₄) = W.preΨ₄.eval x := by simp [f]
  have hm := map_normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) f k
  rw [hb, hc, hd] at hm
  exact hm

private lemma v_zero_nat_mul {x y : F} {r : ℕ}
    (hr : NT0213WardCurve.v W (r : ℤ) x y = 0) (q : ℕ) :
    NT0213WardCurve.v W ((q * r : ℕ) : ℤ) x y = 0 := by
  rw [v_eq_normEDS W] at hr ⊢
  convert NT0213EDSZeroMultiples.normEDS_zero_nat_mul
    (NT0213WardCurve.v W 2 x y) (NT0213WardCurve.v W 3 x y)
      (W.preΨ₄.eval x) hr q using 1 <;> push_cast <;> ring

/-- Endpoint-only Ward formula: a nonzero final division value suffices, even if
some earlier division value vanishes. This is the exact form needed by the
multiplication-fiber argument. -/
theorem nsmul_xRep_eq_of_wardX_eq {x y u v : F}
    (h : W.toAffine.Nonsingular x y) (ht : W.toAffine.Nonsingular u v)
    {n : ℕ} (hn : n ≠ 0)
    (hvn : NT0213WardCurve.v W (n : ℤ) x y ≠ 0)
    (hx : NT0213WardCurve.wardX W (n : ℤ) x y = u) :
    (n • Point.some x y h).xRep = (Point.some u v ht).xRep := by
  let Z : Set ℕ := {k | 0 < k ∧ NT0213WardCurve.v W (k : ℤ) x y = 0}
  by_cases hZ : Z.Nonempty
  · let r := sInf Z
    have hrmem : r ∈ Z := Nat.sInf_mem hZ
    have hrpos : 0 < r := hrmem.1
    have hrzero : NT0213WardCurve.v W (r : ℤ) x y = 0 := hrmem.2
    have hrmin : ∀ k : ℕ, 0 < k → k < r →
        NT0213WardCurve.v W (k : ℤ) x y ≠ 0 := by
      intro k hk hkr hkz
      have hmem : k ∈ Z := ⟨hk, hkz⟩
      exact (Nat.not_lt_of_ge (Nat.sInf_le hmem)) hkr
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst r
      have : NT0213WardCurve.v W (1 : ℤ) x y = 1 := by
        simp [NT0213WardCurve.v]
      have hrzero' : NT0213WardCurve.v W (1 : ℤ) x y = 0 := by
        simpa [hr1] using hrzero
      rw [this] at hrzero'
      exact one_ne_zero hrzero'
    have hrP : r • Point.some x y h = 0 :=
      NT0213FirstPsiZeroTorsion.nsmul_eq_zero_of_first_v_zero W h hr2 hrzero hrmin
    let q := n / r
    let s := n % r
    have hnqr : n = q * r + s := by
      calc
        n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
        _ = q * r + s := by simp [q, s, Nat.mul_comm]
    have hslt : s < r := Nat.mod_lt n hrpos
    have hsne : s ≠ 0 := by
      intro hs0
      have hnzero : NT0213WardCurve.v W (n : ℤ) x y = 0 := by
        have hm := v_zero_nat_mul W hrzero q
        convert hm using 1
        rw [hnqr, hs0, add_zero]
      exact hvn hnzero
    have hspos : 0 < s := Nat.pos_of_ne_zero hsne
    have hvs : NT0213WardCurve.v W (s : ℤ) x y ≠ 0 := hrmin s hspos hslt
    have hdiffzero : NT0213WardCurve.v W ((n : ℤ) - (s : ℤ)) x y = 0 := by
      have hm := v_zero_nat_mul W hrzero q
      convert hm using 1
      rw [hnqr]
      push_cast
      ring
    have hwardeq : NT0213WardCurve.wardX W (s : ℤ) x y =
        NT0213WardCurve.wardX W (n : ℤ) x y := by
      have hd := NT0213WardCurve.wardX_sub W (s : ℤ) (n : ℤ) x y hvs hvn
      rw [hdiffzero, mul_zero, zero_div] at hd
      exact sub_eq_zero.mp hd
    have hnP : n • Point.some x y h = s • Point.some x y h := by
      rw [hnqr, add_nsmul, mul_nsmul]
      rw [show r • q • Point.some x y h = q • (r • Point.some x y h) by
        rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]]
      rw [hrP, nsmul_zero, zero_add]
    by_cases hrTwo : r = 2
    · have hsone : s = 1 := by omega
      rw [hsone] at hnP hwardeq
      rw [hnP, one_nsmul, Point.xRep_some, Point.xRep_some]
      ext i
      fin_cases i
      · rw [← hx, ← hwardeq]
        simp [NT0213WardCurve.wardX_one]
      · simp
    · have hrgt : 2 < r := by omega
      have hv2 : NT0213WardCurve.v W 2 x y ≠ 0 := hrmin 2 (by omega) hrgt
      have hbase := NT0213WardCurve.ward_two_nsmul_generic W h hv2
      obtain ⟨hvs', hsformula⟩ :=
        NT0213WardCurve.ward_nsmul_of_nonzero_upto W h s
          (fun k hk hks => hrmin k (Nat.pos_of_ne_zero hk) (lt_of_le_of_lt hks hslt))
          hv2 hbase s hsne le_rfl
      rw [hnP]
      have hsformula' : s • Point.some x y h =
          Point.some (NT0213WardCurve.wardX W (s : ℤ) x y)
            (NT0213WardCurve.wardY W (s : ℤ) x y)
            (NT0213WardCurve.ward_nonsingular W h (s : ℤ) hvs' hv2) := by
        simpa [natCast_zsmul] using hsformula
      rw [hsformula', Point.xRep_some, Point.xRep_some]
      ext i
      fin_cases i
      · rw [hwardeq, hx]
      · simp
  · have hall : ∀ k : ℕ, k ≠ 0 → k ≤ n →
        NT0213WardCurve.v W (k : ℤ) x y ≠ 0 := by
      intro k hk _ hkz
      exact hZ ⟨k, Nat.pos_of_ne_zero hk, hkz⟩
    by_cases hn1 : n = 1
    · subst n
      rw [one_nsmul, Point.xRep_some, Point.xRep_some]
      ext i
      fin_cases i
      · simpa [NT0213WardCurve.wardX_one] using hx
      · simp
    have hn2 : 2 ≤ n := by omega
    have hv2 := hall 2 (by norm_num) hn2
    have hbase := NT0213WardCurve.ward_two_nsmul_generic W h hv2
    obtain ⟨hvn', hnformula⟩ :=
      NT0213WardCurve.ward_nsmul_of_nonzero_upto W h n hall hv2 hbase n hn le_rfl
    have hnformula' : n • Point.some x y h =
        Point.some (NT0213WardCurve.wardX W (n : ℤ) x y)
          (NT0213WardCurve.wardY W (n : ℤ) x y)
          (NT0213WardCurve.ward_nonsingular W h (n : ℤ) hvn' hv2) := by
      simpa [natCast_zsmul] using hnformula
    rw [hnformula', Point.xRep_some, Point.xRep_some]
    ext i
    fin_cases i
    · exact hx
    · simp

#print axioms nsmul_xRep_eq_of_wardX_eq

end NT0213EndpointWard
end

/-!
Inlined proof support from `.workspace/tmp/NT0213ActualMultiplicationWard.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213ActualMultiplicationWard

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable local instance : DecidableEq F := Classical.decEq F

private lemma psiSq_eval_eq_psi_evalEval_sq {x y : F}
    (hxy : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = (W.ψ n).evalEval x y ^ 2 := by
  have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n) ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (W.ΨSq n)) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have he := congrArg (AdjoinRoot.evalEval hxy) hm
  simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
  exact he.symm

private lemma exists_curve_y (x : F) :
    ∃ y : F, W.toAffine.Equation x y := by
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hcoeff : q.coeff 2 = 1 := by
      dsimp [q]
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X]
      simp only [coeff_C, coeff_X_pow]
      norm_num
    intro hd
    have hle : q.coeff 2 = 0 :=
      (Polynomial.degree_le_iff_coeff_zero q 0).mp (le_of_eq hd) 2 (by norm_num)
    rw [hcoeff] at hle
    exact one_ne_zero hle
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  have hy' := hy.eq_zero
  dsimp [q] at hy'
  rw [WeierstrassCurve.Affine.equation_iff']
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_mul, add_assoc] using hy'

theorem nsmul_surjective (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun P : W.toAffine.Point => n • P) := by
  intro P
  cases P with
  | zero =>
      refine ⟨0, ?_⟩
      change n • (0 : W.toAffine.Point) = 0
      exact nsmul_zero n
  | some x y hP =>
      have hcop := NT0213ActualGeometricSurjectivity.coprime_phi_psiSq W (n : ℤ)
      obtain ⟨z, hzroot, hzpsi⟩ :=
        NT0213MultiplicationFiber.exists_division_fiber_root_nonzero W
          (n : ℤ) (by exact_mod_cast hn) hcop x
      obtain ⟨w, hzw⟩ := exists_curve_y W z
      have hQ : W.toAffine.Nonsingular z w :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp hzw
      have hpsi : (W.ψ (n : ℤ)).evalEval z w ≠ 0 := by
        intro he
        apply hzpsi
        rw [psiSq_eval_eq_psi_evalEval_sq W hzw]
        simp [he]
      let Q : W.toAffine.Point := .some z w hQ
      have hxroot : (W.Φ (n : ℤ)).eval z = x * (W.ΨSq (n : ℤ)).eval z := by
        have hzroot' : (W.Φ (n : ℤ) - C x * W.ΨSq (n : ℤ)).eval z = 0 := hzroot
        simp only [eval_sub, eval_mul, eval_C] at hzroot'
        exact sub_eq_zero.mp hzroot'
      have hxcoord : (W.Φ (n : ℤ)).eval z /
          (W.ψ (n : ℤ)).evalEval z w ^ 2 = x := by
        rw [hxroot, psiSq_eval_eq_psi_evalEval_sq W hzw]
        field_simp
      have hnpsi : NT0213WardCurve.v W (n : ℤ) z w ≠ 0 := by
        simpa [NT0213WardCurve.v, Polynomial.evalEval] using hpsi
      have hxward := NT0213WardCurve.wardX_eq_divisionX W hzw (n : ℤ) hnpsi
      have hxward' : NT0213WardCurve.wardX W (n : ℤ) z w = x := by
        rw [hxward]
        have hden : (W.ΨSq (n : ℤ)).eval z =
            (W.ψ (n : ℤ)).evalEval z w ^ 2 :=
          psiSq_eval_eq_psi_evalEval_sq W hzw (n : ℤ)
        rw [hden]
        exact hxcoord
      have hmulx : (n • Q).xRep = (Point.some x y hP).xRep :=
        NT0213EndpointWard.nsmul_xRep_eq_of_wardX_eq W hQ hP hn hnpsi hxward'
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hmulx with h | h
      · exact ⟨Q, h⟩
      · refine ⟨-Q, ?_⟩
        change n • (-Q) = Point.some x y hP
        rw [neg_nsmul, h, neg_neg]

end NT0213ActualMultiplicationWard
end

end NT0213Closure
/- Real fixed-point descent and trace argument, developed for NT-0220. -/
open WeierstrassCurve WeierstrassCurve.Affine

set_option autoImplicit false

private instance : IsScalarTower ℝ ℝ ℂ :=
  IsScalarTower.of_algebraMap_eq' (by ext x; simp)

private noncomputable def realIntoComplexPoint (W : WeierstrassCurve ℝ) :
    W.toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  Point.baseChange (W' := W) ℝ ℂ

private noncomputable def conjugateComplexPoint (W : WeierstrassCurve ℝ) :
    (W.baseChange ℂ).toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  Point.map (R := ℝ) (S := ℝ) (F := ℂ) (K := ℂ)
    (W' := W) Complex.conjAe.toAlgHom

private theorem realIntoComplexPoint_injective (W : WeierstrassCurve ℝ) :
    Function.Injective (realIntoComplexPoint W) := by
  exact Point.map_injective (W' := W) (Algebra.ofId ℝ ℂ)

private theorem conjugateComplexPoint_fixed_descends (W : WeierstrassCurve ℝ)
    (P : (W.baseChange ℂ).toAffine.Point)
    (hP : conjugateComplexPoint W P = P) :
    ∃ Q : W.toAffine.Point, realIntoComplexPoint W Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    simp only [conjugateComplexPoint, Point.map_some] at hP
    change Point.some (Complex.conjAe x) (Complex.conjAe y) _ =
      Point.some x y h at hP
    have hx : Complex.conjAe x = x := (Point.some.inj hP).left
    have hy : Complex.conjAe y = y := (Point.some.inj hP).right
    obtain ⟨a, rfl⟩ := Complex.conj_eq_iff_real.mp hx
    obtain ⟨b, rfl⟩ := Complex.conj_eq_iff_real.mp hy
    have hab : W.toAffine.Nonsingular a b := by
      exact (W.toAffine.map_nonsingular (f := algebraMap ℝ ℂ)
        (x := a) (y := b) (algebraMap ℝ ℂ).injective).mp h
    exact ⟨Point.some a b hab, rfl⟩

private theorem conjugateComplexPoint_real (W : WeierstrassCurve ℝ)
    (P : W.toAffine.Point) :
    conjugateComplexPoint W (realIntoComplexPoint W P) =
      realIntoComplexPoint W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some (Complex.conjAe (x : ℂ)) (Complex.conjAe (y : ℂ)) _ =
      Point.some (x : ℂ) (y : ℂ) _
    simp [Complex.conjAe]

private theorem conjugateComplexPoint_involutive (W : WeierstrassCurve ℝ)
    (P : (W.baseChange ℂ).toAffine.Point) :
    conjugateComplexPoint W (conjugateComplexPoint W P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some (Complex.conjAe (Complex.conjAe x))
      (Complex.conjAe (Complex.conjAe y)) _ = Point.some x y h
    simp [Complex.conjAe]

private theorem real_twice_divisible (W : WeierstrassCurve ℝ)
    (hcomplex : ∀ n : ℕ, 0 < n →
      Function.Surjective (fun Q : (W.baseChange ℂ).toAffine.Point => n • Q))
    (n : ℕ) (hn : 0 < n) (P : W.toAffine.Point) :
    ∃ B : W.toAffine.Point, n • B = 2 • P := by
  obtain ⟨Q, hQ⟩ := hcomplex n hn (realIntoComplexPoint W P)
  change n • Q = realIntoComplexPoint W P at hQ
  have hfixed : conjugateComplexPoint W
      (Q + conjugateComplexPoint W Q) =
      Q + conjugateComplexPoint W Q := by
    rw [map_add, conjugateComplexPoint_involutive]
    exact add_comm _ _
  obtain ⟨B, hB⟩ :=
    conjugateComplexPoint_fixed_descends W
      (Q + conjugateComplexPoint W Q) hfixed
  refine ⟨B, realIntoComplexPoint_injective W ?_⟩
  calc
    realIntoComplexPoint W (n • B) = n • realIntoComplexPoint W B := map_nsmul _ _ _
    _ = n • (Q + conjugateComplexPoint W Q) := by rw [hB]
    _ = n • Q + conjugateComplexPoint W (n • Q) := by
      rw [nsmul_add, map_nsmul]
    _ = realIntoComplexPoint W P + realIntoComplexPoint W P := by
      rw [hQ, conjugateComplexPoint_real]
    _ = realIntoComplexPoint W (2 • P) := by rw [map_nsmul]; rfl
/- Field-equivalence transport for real points, developed for NT-0220. -/
open WeierstrassCurve WeierstrassCurve.Affine
set_option autoImplicit false
attribute [local instance] Classical.decEq

private theorem real_equiv_point_map_surjective
    (K : Type) [Field K] (e : K ≃+* ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ f : W.toAffine.Point →+ (W.map e.toRingHom).toAffine.Point,
      Function.Bijective f := by
  letI : Algebra K ℝ := e.toRingHom.toAlgebra
  letI : IsScalarTower K K ℝ :=
    IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  let f : W.toAffine.Point →+ (W.map e.toRingHom).toAffine.Point :=
    Point.baseChange (W' := W) K ℝ
  refine ⟨f, ?_, ?_⟩
  · exact Point.map_injective (W' := W) (Algebra.ofId K ℝ)
  · intro P
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      let a := e.symm x
      let b := e.symm y
      have hab : W.toAffine.Nonsingular a b := by
        apply (W.toAffine.map_nonsingular
          (f := e.toRingHom) (x := a) (y := b) e.injective).mp
        simpa [a, b] using h
      exact ⟨Point.some a b hab, by
        change Point.some (e a) (e b) _ = Point.some x y h
        simp [a, b]⟩

private theorem real_equiv_twice_divisible
    (K : Type) [Field K] (e : K ≃+* ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hreal : ∀ (n : ℕ), 0 < n → ∀ P : (W.map e.toRingHom).toAffine.Point,
      ∃ B, n • B = 2 • P)
    (n : ℕ) (hn : 0 < n) (P : W.toAffine.Point) :
    ∃ B, n • B = 2 • P := by
  obtain ⟨f, hfinj, hfsurj⟩ := real_equiv_point_map_surjective K e W
  obtain ⟨D, hD⟩ := hreal n hn (f P)
  obtain ⟨B, hB⟩ := hfsurj D
  refine ⟨B, hfinj ?_⟩
  rw [map_nsmul, map_nsmul, hB]
  exact hD
namespace Greenberg_Thm_2_4


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- Every prescribed first coordinate occurs on an elliptic curve over an
algebraically closed field. This is the elementary monic-quadratic input for
constructing division points. -/
private theorem elliptic_exists_point_with_x
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (x : K) :
    ∃ y : K, W.toAffine.Nonsingular x y := by
  let c : K := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  let b : K := W.a₁ * x + W.a₃
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 + 4 * c)
    (show 0 < (2 : ℕ) by decide)
  let y : K := (d - b) / 2
  have heq : y ^ 2 + b * y = c := by
    dsimp [y]
    have htwo : (2 : K) ≠ 0 := by norm_num
    calc
      ((d - b) / 2) ^ 2 + b * ((d - b) / 2) =
          (d ^ 2 - b ^ 2) / 4 := by field_simp; ring
      _ = c := by rw [hd]; ring
  refine ⟨y, (W.toAffine.equation_iff_nonsingular).mp ?_⟩
  rw [W.toAffine.equation_iff]
  dsimp [b, c] at heq
  convert heq using 1 <;> ring

/-- The division-polynomial numerator equation has a root over an algebraically
closed field. Its leading term has degree `n²`, while the denominator has
degree at most `n² - 1`. -/
private theorem elliptic_division_x_equation_has_root
    (K : Type) [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) (n : ℕ) (hn : 0 < n) (x : K) :
    ∃ u : K, (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)).eval u = 0 := by
  let d := n ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hlead : (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)).coeff d = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hbound : (W.ΨSq (n : ℤ)).natDegree < d := by
      have h := W.natDegree_ΨSq_le (n : ℤ)
      have hlt : n ^ 2 - 1 < n ^ 2 := Nat.sub_one_lt (pow_ne_zero 2 hn.ne')
      simpa [d] using lt_of_le_of_lt h hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hbound, mul_zero, sub_zero]
    simpa [d] using W.coeff_Φ (n : ℤ)
  have hdegree : (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)).degree ≠ 0 := by
    intro hz
    have hcoeff : (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)).coeff d = 0 := by
      rw [Polynomial.eq_C_of_degree_eq_zero hz, Polynomial.coeff_C]
      simp [d, hn.ne']
    exact one_ne_zero (hlead.symm.trans hcoeff)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root
    (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)) hdegree
  exact ⟨u, hu⟩

/-- A root of the division fiber equation avoids the denominator whenever the
two division polynomials are coprime. Adapted from the corresponding argument
in `solutions/SilvermanTate_P236_thm_6_19.lean`. -/
private theorem elliptic_division_x_root_nonzero_denominator
    (K : Type) [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) (n : ℕ) (hn : 0 < n)
    (hcop : IsCoprime (W.Φ (n : ℤ)) (W.ΨSq (n : ℤ))) (x : K) :
    ∃ u : K, (W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)).eval u = 0 ∧
      (W.ΨSq (n : ℤ)).eval u ≠ 0 := by
  obtain ⟨u, hu⟩ := elliptic_division_x_equation_has_root K W n hn x
  refine ⟨u, hu, ?_⟩
  rcases Polynomial.aeval_ne_zero_of_isCoprime hcop u with hφ | hψ
  · intro hzero
    have hroot : (W.Φ (n : ℤ)).eval u = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        hzero, mul_zero, sub_zero] at hu
      exact hu
    exact hφ (by simpa only [Polynomial.aeval_def] using hroot)
  · simpa only [Polynomial.aeval_def] using hψ

/-- The division-fiber root lies in a finite field extension of the
coefficient field. This is the algebraic descent input after constructing the
root in an algebraic closure. -/
private theorem elliptic_division_x_root_finite_extension
    (K F : Type) [Field K] [Field F] [Algebra K F] [IsAlgClosed F]
    (W : WeierstrassCurve K) (n : ℕ) (hn : 0 < n) (x : K) :
    ∃ u : F, IsAlgebraic K u ∧
      ((W.baseChange F).Φ (n : ℤ)).eval u =
        (algebraMap K F x) * ((W.baseChange F).ΨSq (n : ℤ)).eval u := by
  let W' := W.baseChange F
  obtain ⟨u, hu⟩ := elliptic_division_x_equation_has_root F W' n hn (algebraMap K F x)
  refine ⟨u, ?_, ?_⟩
  let f : Polynomial K := W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ)
  have hf : f ≠ 0 := by
    intro hf
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff (n ^ 2)) hf
    have hbound : (W.ΨSq (n : ℤ)).natDegree < n ^ 2 := by
      exact lt_of_le_of_lt (W.natDegree_ΨSq_le (n : ℤ))
        (Nat.sub_one_lt (pow_ne_zero 2 hn.ne'))
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hbound, mul_zero, sub_zero,
      Polynomial.coeff_zero] at hcoeff
    have hlead : (W.Φ (n : ℤ)).coeff (n ^ 2) = 1 := by
      simpa using W.coeff_Φ (n : ℤ)
    exact one_ne_zero (hlead.symm.trans hcoeff)
  refine ⟨f, hf, ?_⟩
  change f.eval₂ (algebraMap K F) u = 0
  rw [← Polynomial.eval_map]
  have hmap : f.map (algebraMap K F) =
      W'.Φ (n : ℤ) - Polynomial.C ((algebraMap K F) x) * W'.ΨSq (n : ℤ) := by
    rw [show f = W.Φ (n : ℤ) - Polynomial.C x * W.ΨSq (n : ℤ) from rfl,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
    rw [← WeierstrassCurve.map_Φ W (algebraMap K F) (n : ℤ),
      ← WeierstrassCurve.map_ΨSq W (algebraMap K F) (n : ℤ)]
  rw [hmap]
  exact hu
  · change (W'.Φ (n : ℤ)).eval u =
      (algebraMap K F x) * (W'.ΨSq (n : ℤ)).eval u
    apply sub_eq_zero.mp
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      WeierstrassCurve.ΨSq, apply_ite] using hu

/-- Adapted from the private `q_primary` proof in
`solutions/Greenberg_Ex_2_4.lean`; rewritten for this file's quotient definition. -/
private theorem q_primary {p : ℕ} [Fact p.Prime] (q : QpZp p) :
    ∃ n : ℕ, p ^ n • q = 0 := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p
      (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change (p ^ n : ℕ) • x ∈ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup
    change (p ^ n : ℕ) • x ∈ (algebraMap ℤ_[p] ℚ_[p]).range
    exact ⟨⟨_, show ‖(p ^ n : ℕ) • x‖ ≤ 1 by
      rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
      have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
        rw [inv_eq_one_div] at hn
        exact (lt_div_iff₀ (by positivity)).mp hn
      nlinarith [norm_nonneg x,
        zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]⟩,
      by simp only [PadicInt.algebraMap_apply]⟩

private theorem tensor_zero_of_p_divisible {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A]
    (hdiv : ∀ (n : ℕ) (a : A), ∃ b : A, p ^ n • b = a) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      obtain ⟨n, hq⟩ := q_primary q
      obtain ⟨b, hb⟩ := hdiv n a
      rw [← hb, TensorProduct.smul_tmul]
      simp [hq]
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

private theorem complex_elliptic_tensor_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    Subsingleton (W.toAffine.Point ⊗[ℤ] QpZp p) := by
  apply tensor_zero_of_p_divisible (A := W.toAffine.Point)
  intro n P
  have hn : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  exact NT0213Closure.NT0213ActualMultiplicationWard.nsmul_surjective
    W (p ^ n) hn P

private theorem algClosed_of_ringEquiv_complex
    (K : Type) [Field K] (e : K ≃+* ℂ) : IsAlgClosed K := by
  refine ⟨fun q => ?_⟩
  have hs := IsAlgClosed.splits_domain (f := e.symm.toRingHom)
    (q.map e.toRingHom)
  convert hs using 1
  ext i
  simp [Polynomial.coeff_map, RingHom.comp_apply]

private theorem tensor_zero_of_complex_equiv {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (e : K ≃+* ℂ)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    Subsingleton (W.Point ⊗[ℤ] QpZp p) := by
  letI : IsAlgClosed K := algClosed_of_ringEquiv_complex K e
  letI : CharZero K := charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  apply tensor_zero_of_p_divisible (A := W.Point)
  intro n P
  have hn : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  exact NT0213Closure.NT0213ActualMultiplicationWard.nsmul_surjective
    W (p ^ n) hn P

/-- Divisibility of the scalar quotient, adapted from
`solutions/Greenberg_Ex_2_4.lean`. -/
private theorem q_divisible {p : ℕ} [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) (q : QpZp p) :
    ∃ y : QpZp p, n • y = q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    refine ⟨QuotientAddGroup.mk (x / n), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

private theorem tensor_zero_of_twice_divisible {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A]
    (hdiv : ∀ (n : ℕ) (hn : 0 < n) (a : A),
      ∃ b : A, n • b = 2 • a) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      obtain ⟨q', hq'⟩ := q_divisible 2 (by decide) q
      obtain ⟨k, hk⟩ := q_primary q'
      have hn : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos _
      obtain ⟨b, hb⟩ := hdiv (p ^ k) hn a
      rw [← hq', ← TensorProduct.smul_tmul, ← hb,
        TensorProduct.smul_tmul]
      simp [hk]
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

private theorem real_elliptic_tensor_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    Subsingleton (W.toAffine.Point ⊗[ℤ] QpZp p) := by
  apply tensor_zero_of_twice_divisible (A := W.toAffine.Point)
  intro n hn P
  apply real_twice_divisible W
  · intro m hm
    exact NT0213Closure.NT0213ActualMultiplicationWard.nsmul_surjective
      (W.baseChange ℂ) m hm.ne'
  · exact hn

private theorem real_equiv_elliptic_tensor_zero {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] (e : K ≃+* ℝ)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    Subsingleton (W.Point ⊗[ℤ] QpZp p) := by
  apply tensor_zero_of_twice_divisible (A := W.Point)
  intro n hn P
  apply real_equiv_twice_divisible K e W
  · intro m hm R
    apply real_twice_divisible (W.map e.toRingHom)
    · intro j hj
      exact NT0213Closure.NT0213ActualMultiplicationWard.nsmul_surjective
        ((W.map e.toRingHom).baseChange ℂ) j hj.ne'
    · exact hm
  · exact hn

/-- If every element of an abelian group has finite order, its tensor with
`ℚ_p/ℤ_p` vanishes. This also covers the component group in the real case. -/
private theorem tensor_zero_of_torsion {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A]
    (htors : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      obtain ⟨n, hn, ha⟩ := htors a
      obtain ⟨y, hy⟩ := q_divisible n hn q
      rw [← hy, ← TensorProduct.smul_tmul]
      simp [ha]
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

/-- Tensor vanishing from divisibility modulo torsion. This is the form needed
when a local point group has a finite component quotient. -/
private theorem tensor_zero_of_p_divisible_mod_torsion {p : ℕ} [Fact p.Prime]
    (A : Type) [AddCommGroup A]
    (hdiv : ∀ (n : ℕ) (a : A),
      ∃ b c : A, (∃ m : ℕ, 0 < m ∧ m • c = 0) ∧ a = p ^ n • b + c) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      obtain ⟨n, hq⟩ := q_primary q
      obtain ⟨b, c, ⟨m, hm, hc⟩, ha⟩ := hdiv n a
      obtain ⟨y, hy⟩ := q_divisible m hm q
      rw [ha, TensorProduct.add_tmul]
      have hb : (p ^ n • b) ⊗ₜ[ℤ] q = 0 := by
        rw [TensorProduct.smul_tmul]
        simp [hq]
      have hc' : c ⊗ₜ[ℤ] q = 0 := by
        rw [← hy, ← TensorProduct.smul_tmul]
        simp [hc]
      simp [hb, hc']
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

/-- Tensor vanishing when an additive subgroup is p-divisible and its quotient
is torsion. The subgroup can be the open formal group of local points or the
identity component of real points. -/
private theorem tensor_zero_of_p_divisible_subgroup_torsion_quotient
    {p : ℕ} [Fact p.Prime] (A : Type) [AddCommGroup A]
    (B : AddSubgroup A)
    (hB : ∀ (n : ℕ) (b : A), b ∈ B → ∃ c : A, c ∈ B ∧ p ^ n • c = b)
    (hquot : ∀ a : A, ∃ m : ℕ, 0 < m ∧ m • a ∈ B) :
    Subsingleton (A ⊗[ℤ] QpZp p) := by
  constructor
  intro u v
  have hz (t : A ⊗[ℤ] QpZp p) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      obtain ⟨m, hm, hma⟩ := hquot a
      obtain ⟨y, hy⟩ := q_divisible m hm q
      obtain ⟨n, hn⟩ := q_primary y
      obtain ⟨c, _, hc⟩ := hB n (m • a) hma
      rw [← hy, ← TensorProduct.smul_tmul, ← hc, TensorProduct.smul_tmul]
      simp [hn]
    | add x y hx hy => simp [hx, hy]
  exact (hz u).trans (hz v).symm

section Greenberg_2_4

/-- **Theorem 2.4 (i).** If `E` is an elliptic curve over an algebraic extension
`K_v` of `ℚ_l` with `l` a prime, `l ≠ p`, then `E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`.

We model `E(K_v) ⊗ (ℚ_p/ℤ_p)` as a `p`-primary abelian group equipped with the
hypothesis that it is the `ℤ_p`-tensor of the Mordell–Weil group of a curve over
an `l`-adic field (`l ≠ p`); the conclusion is that it is the trivial group. -/
theorem thm_2_4_i {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hlp : l ≠ p)
    (Kv : Type) [Field Kv] [Algebra ℚ_[l] Kv] [Algebra.IsAlgebraic ℚ_[l] Kv]
    (W : WeierstrassCurve.Affine Kv)
    [W.IsElliptic]
    (EKvQZp : Type) [AddCommGroup EKvQZp]
    -- `EKvQZp = E(K_v) ⊗_ℤ (ℚ_p/ℤ_p)`:
    (hiso : Nonempty (EKvQZp ≃+ (W.Point ⊗[ℤ] QpZp p))) :
    Subsingleton EKvQZp := by
  letI : DecidableEq Kv := Classical.decEq Kv
  letI : Subsingleton (W.Point ⊗[ℤ] QpZp p) :=
    NT0220AlgebraicLocalTensor.algebraic_tensor_zero hlp Kv W
  exact (Classical.choice hiso).toEquiv.subsingleton

/-- **Theorem 2.4 (ii).** If `E` is an elliptic curve over `K_v = ℝ` or
`K_v = ℂ`, then `E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`. -/
theorem thm_2_4_ii {p : ℕ} [Fact p.Prime]
    (Kv : Type) [Field Kv] (hKv : Nonempty (Kv ≃+* ℝ) ∨ Nonempty (Kv ≃+* ℂ))
    (W : WeierstrassCurve.Affine Kv) [W.IsElliptic]
    (EKvQZp : Type) [AddCommGroup EKvQZp]
    (hiso : Nonempty (EKvQZp ≃+ (W.Point ⊗[ℤ] QpZp p))) :
    Subsingleton EKvQZp := by
  rcases hKv with hreal | hcomplex
  · obtain ⟨e⟩ := hreal
    letI := real_equiv_elliptic_tensor_zero (p := p) Kv e W
    exact (Classical.choice hiso).toEquiv.subsingleton
  · obtain ⟨e⟩ := hcomplex
    letI := tensor_zero_of_complex_equiv (p := p) Kv e W
    exact (Classical.choice hiso).toEquiv.subsingleton

/-- **Theorem 2.4 (consequence).** Whenever `v ∤ p`, `im(κ_v) = 0`: since
`E(K_v) ⊗ (ℚ_p/ℤ_p) = 0`, the local condition at such `v` is that the
restriction `[φ]|_{G_{K_v}}` is trivial in `H¹(K_v, E[p^∞])`. -/
theorem thm_2_4_im_kappa {p : ℕ} [Fact p.Prime] {EKvQZp H1E : Type}
    [AddCommGroup EKvQZp] [AddCommGroup H1E] (kappaLoc : EKvQZp →+ H1E)
    (hvanish : Subsingleton EKvQZp) :
    kappaLoc.range = (⊥ : AddSubgroup H1E) := by
  ext x
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg kappaLoc (Subsingleton.elim y 0) |>.trans (map_zero kappaLoc)
  · intro hx
    exact ⟨0, by simp [hx]⟩

end Greenberg_2_4

#print axioms q_primary
#print axioms elliptic_exists_point_with_x
#print axioms elliptic_division_x_equation_has_root
#print axioms elliptic_division_x_root_nonzero_denominator
#print axioms elliptic_division_x_root_finite_extension
#print axioms complex_elliptic_tensor_zero
#print axioms tensor_zero_of_p_divisible_subgroup_torsion_quotient
#print axioms thm_2_4_i
#print axioms thm_2_4_ii
#print axioms thm_2_4_im_kappa

end Greenberg.IwasawaBenchmark

end Greenberg_Thm_2_4
end
