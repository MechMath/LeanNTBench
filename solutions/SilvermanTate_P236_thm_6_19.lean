/- @problem
id:          NT-0428
book:        SilvermanTate
source:      Silverman and Tate, Rational Points on Elliptic Curves, Theorem 6.19
status:      proved
targets:     statement
interface:   concrete
-/
import Mathlib

/-! The following elliptic-sequence and Ward material is adapted from the
attributed proof support in `solutions/Greenberg_Ex_2_5.lean`.
The original attribution and license notices are retained in the excerpt. -/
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


namespace NT0428ActualCMEndomorphismAction

open WeierstrassCurve WeierstrassCurve.Affine

attribute [local instance] Classical.decEq

def Cq : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

noncomputable def C : WeierstrassCurve ℂ := Cq.baseChange ℂ

theorem C_eq_literal :
    C = ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 } : WeierstrassCurve ℂ) := by
  ext <;> norm_num [C, Cq, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma I_sq : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq

private lemma C_equation_iff (x y : ℂ) :
    C.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  simp only [WeierstrassCurve.Affine.equation_iff', C_eq_literal]
  constructor <;> intro h <;> linear_combination h

private lemma C_nonsingular_iff (x y : ℂ) :
    C.toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + x ∧ (3 * x ^ 2 + 1 ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', C_equation_iff]
  simp only [C_eq_literal, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
    mul_one, ne_eq]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with hx | hy
    · left; intro he; apply hx; linear_combination -he
    · right; intro he; apply hy; linear_combination he
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with hx | hy
    · left; intro he; apply hx; linear_combination -he
    · right; intro he; apply hy; linear_combination he

/-- Coordinate action of the Gaussian integer `i` on the actual curve. -/
theorem cm_nonsingular {x y : ℂ} (h : C.toAffine.Nonsingular x y) :
    C.toAffine.Nonsingular (-x) (Complex.I * y) := by
  rw [C_nonsingular_iff] at h ⊢
  constructor
  · rw [mul_pow, I_sq]
    calc
      (-1 : ℂ) * y ^ 2 = -(x ^ 3 + x) := by rw [h.1]; ring
      _ = (-x) ^ 3 + -x := by ring
  · rcases h.2 with hx | hy
    · left
      convert hx using 1 <;> ring
    · right
      intro hz
      apply hy
      have hi : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      exact (mul_eq_zero.mp (by linear_combination hz)).resolve_left hi

/-- The actual point map `(x,y) ↦ (-x, i y)`, including the identity. -/
noncomputable def cmPoint : C.toAffine.Point → C.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (Complex.I * y) (cm_nonsingular h)

@[simp] theorem cmPoint_zero : cmPoint 0 = 0 := rfl

@[simp] theorem cmPoint_some {x y : ℂ} (h : C.toAffine.Nonsingular x y) :
    cmPoint (.some x y h) = .some (-x) (Complex.I * y) (cm_nonsingular h) := rfl

private lemma cm_negY (x y : ℂ) :
    C.toAffine.negY (-x) (Complex.I * y) =
      Complex.I * C.toAffine.negY x y := by
  simp [C_eq_literal, WeierstrassCurve.Affine.negY]

private lemma cm_slope (x₁ x₂ y₁ y₂ : ℂ)
    (h₁ : C.toAffine.Nonsingular x₁ y₁)
    (h₂ : C.toAffine.Nonsingular x₂ y₂) :
    C.toAffine.slope (-x₁) (-x₂) (Complex.I * y₁) (Complex.I * y₂) =
      -Complex.I * C.toAffine.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst x₂
    by_cases hy : y₁ = C.toAffine.negY x₁ y₂
    · have hy' : Complex.I * y₁ =
        C.toAffine.negY (-x₁) (Complex.I * y₂) := by rw [cm_negY, hy]
      simp [WeierstrassCurve.Affine.slope_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_eq rfl hy']
    · have hy' : Complex.I * y₁ ≠
        C.toAffine.negY (-x₁) (Complex.I * y₂) := by
        rw [cm_negY]
        intro he
        apply hy
        exact mul_left_cancel₀ Complex.I_ne_zero he
      have heq : y₁ = y₂ :=
        WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
      subst y₂
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
      simp only [C_eq_literal, zero_mul, zero_add, add_zero, sub_zero, mul_zero, zero_sub,
        WeierstrassCurve.Affine.negY]
      have hyzero : y₁ ≠ 0 := by
        intro hz
        apply hy
        simp [C_eq_literal, WeierstrassCurve.Affine.negY, hz]
      have hden : y₁ - -y₁ ≠ 0 := by
        intro hh
        apply hyzero
        linear_combination hh / 2
      have hden' : Complex.I * y₁ - -(Complex.I * y₁) ≠ 0 := by
        intro hh
        apply hden
        have hi : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        exact mul_left_cancel₀ hi (by linear_combination hh)
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
  · have hx' : -x₁ ≠ -x₂ := neg_injective.ne hx
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
      WeierstrassCurve.Affine.slope_of_X_ne hx']
    have hden : -x₁ - -x₂ = -(x₁ - x₂) := by ring
    rw [hden, div_neg]
    ring

private lemma cm_addX (x₁ x₂ ℓ : ℂ) :
    C.toAffine.addX (-x₁) (-x₂) (-Complex.I * ℓ) =
      -C.toAffine.addX x₁ x₂ ℓ := by
  simp only [C_eq_literal, WeierstrassCurve.Affine.addX, zero_mul, add_zero]
  rw [mul_pow]
  rw [show (-Complex.I) ^ 2 = -1 by simp [Complex.I_sq]]
  ring

private lemma cm_addY (x₁ x₂ y₁ ℓ : ℂ) :
    C.toAffine.addY (-x₁) (-x₂) (Complex.I * y₁) (-Complex.I * ℓ) =
      Complex.I * C.toAffine.addY x₁ x₂ y₁ ℓ := by
  simp only [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY]
  rw [cm_addX]
  simp only [WeierstrassCurve.Affine.negY, C_eq_literal, zero_mul, add_zero, sub_zero]
  ring

/-- The coordinate action respects the actual elliptic curve addition law. -/
theorem cmPoint_add (P Q : C.toAffine.Point) :
    cmPoint (P + Q) = cmPoint P + cmPoint Q := by
  cases P with
  | zero =>
    change cmPoint Q = 0 + cmPoint Q
    simp
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change cmPoint (.some x₁ y₁ h₁) = cmPoint (.some x₁ y₁ h₁) + 0
      simp
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = C.toAffine.negY x₂ y₂
      · have hxy' : -x₁ = -x₂ ∧ Complex.I * y₁ =
            C.toAffine.negY (-x₂) (Complex.I * y₂) := by
          constructor
          · exact congrArg Neg.neg hxy.1
          · rw [cm_negY, hxy.2]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [cmPoint_zero, cmPoint_some]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
      · have hxy' : ¬(-x₁ = -x₂ ∧ Complex.I * y₁ =
            C.toAffine.negY (-x₂) (Complex.I * y₂)) := by
          intro hh
          apply hxy
          constructor
          · exact neg_injective hh.1
          · rw [cm_negY] at hh
            exact mul_left_cancel₀ Complex.I_ne_zero hh.2
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        simp only [cmPoint_some]
        rw [WeierstrassCurve.Affine.Point.add_some hxy']
        congr 1
        · rw [cm_slope x₁ x₂ y₁ y₂ h₁ h₂, cm_addX]
        · rw [cm_slope x₁ x₂ y₁ y₂ h₁ h₂, cm_addY]

/-- The Gaussian coordinate map as an endomorphism of the actual point group. -/
noncomputable def cmEnd : C.toAffine.Point →+ C.toAffine.Point where
  toFun := cmPoint
  map_zero' := cmPoint_zero
  map_add' := cmPoint_add

theorem cmEnd_sq (P : C.toAffine.Point) : cmEnd (cmEnd P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change cmPoint (cmPoint (.some x y h)) = -(.some x y h)
    rw [cmPoint_some, cmPoint_some, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    · simp
    · simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      simp [C_eq_literal, WeierstrassCurve.Affine.negY]

theorem cmEnd_nsmul (n : ℕ) (P : C.toAffine.Point) :
    cmEnd (n • P) = n • cmEnd P := map_nsmul cmEnd n P

theorem cmEnd_torsion (n : ℕ) (P : C.toAffine.Point) (hP : n • P = 0) :
    n • cmEnd P = 0 := by
  rw [← cmEnd_nsmul, hP, map_zero]

/-- Scalar multiplication by `a + bi` using the actual curve endomorphism. -/
noncomputable def gaussianSmul (z : GaussianInt) (P : C.toAffine.Point) : C.toAffine.Point :=
  z.re • P + z.im • cmEnd P

private lemma cmEnd_zsmul (a : ℤ) (P : C.toAffine.Point) :
    cmEnd (a • P) = a • cmEnd P := map_zsmul cmEnd a P

/-- The actual point group as a module over Gaussian integers. -/
noncomputable def gaussianModule : Module GaussianInt C.toAffine.Point where
  smul := gaussianSmul
  one_smul P := by
    change gaussianSmul 1 P = P
    simp [gaussianSmul, Zsqrtd.re_one, Zsqrtd.im_one]
  mul_smul a b P := by
    change gaussianSmul (a * b) P = gaussianSmul a (gaussianSmul b P)
    unfold gaussianSmul
    rw [show (a * b).re = a.re * b.re - a.im * b.im by
      simp [Zsqrtd.re_mul]
      ring]
    simp only [Zsqrtd.im_mul,
      add_zsmul, sub_zsmul, mul_zsmul, smul_add, map_add, cmEnd_zsmul]
    rw [cmEnd_sq]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    abel
  smul_zero a := by
    change gaussianSmul a 0 = 0
    simp only [gaussianSmul, map_zero, zsmul_zero, add_zero]
  smul_add a P Q := by
    change gaussianSmul a (P + Q) = gaussianSmul a P + gaussianSmul a Q
    simp only [gaussianSmul, zsmul_add, map_add]
    abel
  add_smul a b P := by
    change gaussianSmul (a + b) P = gaussianSmul a P + gaussianSmul b P
    simp [gaussianSmul, Zsqrtd.re_add, Zsqrtd.im_add, add_zsmul]
    abel
  zero_smul P := by
    change gaussianSmul 0 P = 0
    simp [gaussianSmul, Zsqrtd.re_zero, Zsqrtd.im_zero]

/-- The actual n-torsion points, closed under the Gaussian integer action. -/
noncomputable def gaussianTorsion (n : ℕ) :
    @Submodule GaussianInt C.toAffine.Point _ _ gaussianModule := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  refine
    { carrier := {P | n • P = 0}
      zero_mem' := by simp
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro P Q hP hQ
    simpa [Set.mem_setOf_eq] using
      show n • (P + Q) = 0 by rw [nsmul_add, hP, hQ, add_zero]
  · intro z P hP
    change n • gaussianSmul z P = 0
    simp only [gaussianSmul, nsmul_add]
    rw [smul_comm n z.re P, smul_comm n z.im (cmEnd P)]
    rw [hP, cmEnd_torsion n P hP]
    simp

theorem gaussian_smul_i (P : C.toAffine.Point) :
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    (Zsqrtd.sqrtd : GaussianInt) • P = cmEnd P := by
  change gaussianSmul (Zsqrtd.sqrtd : GaussianInt) P = cmEnd P
  simp [gaussianSmul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]

private lemma galois_nonsingular (σ : ℂ ≃+* ℂ) {x y : ℂ}
    (h : C.toAffine.Nonsingular x y) :
    C.toAffine.Nonsingular (σ x) (σ y) := by
  rw [C_nonsingular_iff] at h ⊢
  constructor
  · have he := congrArg σ h.1
    simpa only [map_pow, map_add, map_one] using he
  · rcases h.2 with hx | hy
    · left
      intro he
      apply hx
      apply σ.injective
      simpa [map_ofNat] using he
    · right
      intro he
      apply hy
      apply σ.injective
      simpa using he

/-- Coordinate action of a field automorphism on the actual curve. -/
noncomputable def galoisPoint (σ : ℂ ≃+* ℂ) : C.toAffine.Point → C.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (σ x) (σ y) (galois_nonsingular σ h)

private noncomputable def galoisAddHom (σ : ℂ ≃+* ℂ) :
    C.toAffine.Point →+ C.toAffine.Point := by
  change Cq⟮ℂ⟯ →+ Cq⟮ℂ⟯
  let σq : ℂ ≃ₐ[ℚ] ℂ :=
    { σ with commutes' := by intro q; simp }
  exact WeierstrassCurve.Affine.Point.map
    (S := ℚ) (W' := Cq) σq.toAlgHom

theorem galoisPoint_add (σ : ℂ ≃+* ℂ) (P Q : C.toAffine.Point) :
    galoisPoint σ (P + Q) = galoisPoint σ P + galoisPoint σ Q := by
  have h (R : C.toAffine.Point) : galoisAddHom σ R = galoisPoint σ R := by
    cases R with
    | zero => exact map_zero (galoisAddHom σ)
    | some x y hx =>
      change (galoisAddHom σ) (.some x y hx) =
        .some (σ x) (σ y) (galois_nonsingular σ hx)
      rfl
  rw [← h, ← h, ← h, map_add]

theorem galoisPoint_symm (σ : ℂ ≃+* ℂ) (P : C.toAffine.Point) :
    galoisPoint σ.symm (galoisPoint σ P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some (σ.symm (σ x)) (σ.symm (σ y)) _ = Point.some x y h
    simp

noncomputable def galoisAddEquiv (σ : ℂ ≃+* ℂ) :
    C.toAffine.Point ≃+ C.toAffine.Point where
  toFun := galoisPoint σ
  invFun := galoisPoint σ.symm
  left_inv := galoisPoint_symm σ
  right_inv := galoisPoint_symm σ.symm
  map_add' := galoisPoint_add σ

/-- Automorphisms fixing i commute with the CM endomorphism. -/
theorem galois_cm_comm (σ : ℂ ≃+* ℂ) (hI : σ Complex.I = Complex.I)
    (P : C.toAffine.Point) :
    galoisPoint σ (cmEnd P) = cmEnd (galoisPoint σ P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change galoisPoint σ (cmPoint (.some x y h)) =
      cmPoint (galoisPoint σ (.some x y h))
    rw [cmPoint_some]
    change (Point.some (σ (-x)) (σ (Complex.I * y)) _) =
      Point.some (-(σ x)) (Complex.I * σ y) _
    congr 1
    · simp
    · simp [hI]

theorem galois_gaussian_comm (σ : ℂ ≃+* ℂ) (hI : σ Complex.I = Complex.I)
    (z : GaussianInt) (P : C.toAffine.Point)
    (hadd : ∀ X Y : C.toAffine.Point,
      galoisPoint σ (X + Y) = galoisPoint σ X + galoisPoint σ Y) :
    galoisPoint σ (gaussianSmul z P) =
      gaussianSmul z (galoisPoint σ P) := by
  simp only [gaussianSmul, hadd, galois_cm_comm σ hI]
  have hzsmul (a : ℤ) (Q : C.toAffine.Point) :
      galoisPoint σ (a • Q) = a • galoisPoint σ Q := by
    exact map_zsmul
      ({ toFun := galoisPoint σ
         map_zero' := rfl
         map_add' := hadd } : C.toAffine.Point →+ C.toAffine.Point) a Q
  rw [hzsmul, hzsmul, galois_cm_comm σ hI]

theorem galois_gaussian_comm' (σ : ℂ ≃+* ℂ)
    (hI : σ Complex.I = Complex.I)
    (z : GaussianInt) (P : C.toAffine.Point) :
    galoisPoint σ (gaussianSmul z P) =
      gaussianSmul z (galoisPoint σ P) :=
  galois_gaussian_comm σ hI z P (galoisPoint_add σ)

theorem galois_comm_on_torsion_of_cyclic (n : ℕ) (g : C.toAffine.Point)
    (hg : n • g = 0)
    (hcyclic : ∀ P : C.toAffine.Point, n • P = 0 →
      ∃ z : GaussianInt, gaussianSmul z g = P)
    (σ τ : ℂ ≃+* ℂ)
    (hσI : σ Complex.I = Complex.I) (hτI : τ Complex.I = Complex.I)
    (P : C.toAffine.Point) (hP : n • P = 0) :
    galoisPoint σ (galoisPoint τ P) =
      galoisPoint τ (galoisPoint σ P) := by
  have hmap (ρ : ℂ ≃+* ℂ) (k : ℕ) (Q : C.toAffine.Point) :
      galoisPoint ρ (k • Q) = k • galoisPoint ρ Q := by
    exact map_nsmul (galoisAddEquiv ρ).toAddMonoidHom k Q
  have hσtor : n • galoisPoint σ g = 0 := by
    rw [← hmap σ n g, hg]
    rfl
  have hτtor : n • galoisPoint τ g = 0 := by
    rw [← hmap τ n g, hg]
    rfl
  obtain ⟨a, ha⟩ := hcyclic _ hσtor
  obtain ⟨b, hb⟩ := hcyclic _ hτtor
  have hbase : galoisPoint σ (galoisPoint τ g) =
      galoisPoint τ (galoisPoint σ g) := by
    rw [← hb, ← ha, galois_gaussian_comm' σ hσI,
      galois_gaussian_comm' τ hτI]
    rw [← ha, ← hb]
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    change b • (a • g) = a • (b • g)
    exact smul_comm b a g
  obtain ⟨z, rfl⟩ := hcyclic P hP
  rw [galois_gaussian_comm' τ hτI,
    galois_gaussian_comm' σ hσI,
    galois_gaussian_comm' σ hσI,
    galois_gaussian_comm' τ hτI,
    hbase]

/-- The three affine points of order dividing two have zero `y` coordinate. -/
theorem two_torsion_some_iff_y_zero {x y : ℂ}
    (h : C.toAffine.Nonsingular x y) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ y = 0 := by
  change (WeierstrassCurve.Affine.Point.some x y h) +
      (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ y = 0
  rw [add_eq_zero_iff_eq_neg]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  simp [C_eq_literal, WeierstrassCurve.Affine.negY]
  constructor
  · intro hh
    have : (2 : ℂ) * y = 0 := by linear_combination hh
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · intro hh
    simp [hh]

/-- The affine two-torsion coordinates on this CM curve. -/
theorem two_torsion_some_iff_x (x y : ℂ)
    (h : C.toAffine.Nonsingular x y) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔
      y = 0 ∧ (x = 0 ∨ x = Complex.I ∨ x = -Complex.I) := by
  rw [two_torsion_some_iff_y_zero h]
  constructor
  · intro hy
    have heq := (C_equation_iff x y).mp h.1
    rw [hy] at heq
    have hprod : x * (x - Complex.I) * (x + Complex.I) = 0 := by
      have hid : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      calc
        x * (x - Complex.I) * (x + Complex.I) = x ^ 3 + x := by
          linear_combination -x * hid
        _ = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hprod with hh | hh
    · rcases mul_eq_zero.mp hh with hzero | hi
      · exact ⟨hy, Or.inl hzero⟩
      · exact ⟨hy, Or.inr (Or.inl (sub_eq_zero.mp hi))⟩
    · exact ⟨hy, Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp hh))⟩
  · exact And.left

private theorem C_nonsingular_zero_zero : C.toAffine.Nonsingular 0 0 := by
  rw [C_nonsingular_iff]
  simp

/-- The unique nonzero fixed point of the Gaussian action of `i`. -/
noncomputable def cmFixedPoint : C.toAffine.Point :=
  .some 0 0 C_nonsingular_zero_zero

theorem cmFixedPoint_ne_zero : cmFixedPoint ≠ 0 := by
  intro h
  cases h

theorem cmEnd_fixed_iff (P : C.toAffine.Point) :
    cmEnd P = P ↔ P = 0 ∨ P = cmFixedPoint := by
  cases P with
  | zero =>
    change (cmEnd 0 = 0 ↔ (0 : C.toAffine.Point) = 0 ∨ 0 = cmFixedPoint)
    simp
  | some x y h =>
    constructor
    · intro he
      change WeierstrassCurve.Affine.Point.some (-x) (Complex.I * y)
        (cm_nonsingular h) = .some x y h at he
      simp only [Point.some.injEq] at he
      have hx : -x = x := he.1
      have hy : Complex.I * y = y := he.2
      have hx0 : x = 0 := by linear_combination -hx / 2
      have hi : Complex.I - 1 ≠ (0 : ℂ) := by
        intro hh
        have : Complex.I = (1 : ℂ) := sub_eq_zero.mp hh
        have : (1 : ℂ) = -1 := by simpa [this] using Complex.I_sq
        norm_num at this
      have hy0 : y = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hi
        linear_combination hy
      exact Or.inr (by cases h; subst x; subst y; rfl)
    · intro he
      rcases he with he | he
      · cases he
      · cases he
        change cmPoint (.some 0 0 C_nonsingular_zero_zero) =
          .some 0 0 C_nonsingular_zero_zero
        simp

/-- The degree-two Gaussian endomorphism has precisely two kernel points. -/
theorem cm_sub_id_kernel_eq :
    {P : C.toAffine.Point | P - cmEnd P = 0} = {0, cmFixedPoint} := by
  ext P
  change (P - cmEnd P = 0 ↔ P = 0 ∨ P = cmFixedPoint)
  rw [sub_eq_zero, eq_comm (a := P) (b := cmEnd P), cmEnd_fixed_iff]

theorem cm_sub_id_kernel_card :
    Set.ncard {P : C.toAffine.Point | P - cmEnd P = 0} = 2 := by
  rw [cm_sub_id_kernel_eq]
  exact Set.ncard_pair cmFixedPoint_ne_zero.symm

/-- The coordinate calculation behind the quadratic lift for `1-i`. -/
theorem cm_sub_addX (x y : ℂ) (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + x) :
    C.toAffine.addX x (-x)
      (C.toAffine.slope x (-x) y (-Complex.I * y)) =
      Complex.I * (x ^ 2 + 1) / (2 * x) := by
  have hxx : x ≠ -x := by
    intro hh
    apply hx
    linear_combination hh / 2
  rw [WeierstrassCurve.Affine.slope_of_X_ne hxx]
  simp only [C_eq_literal, WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
  have hden : x - -x = 2 * x := by ring
  rw [hden]
  have hI : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    rw [add_pow_two, Complex.I_sq]
    ring
  have hnum : y - -Complex.I * y = (1 + Complex.I) * y := by ring
  rw [hnum, div_pow, mul_pow, hI, heq]
  field_simp
  ring

/-- Every target `x` coordinate has a nonzero source for the CM map `1-i`. -/
theorem cm_sub_x_lift (u : ℂ) :
    ∃ x : ℂ, x ≠ 0 ∧ Complex.I * (x ^ 2 + 1) = 2 * u * x := by
  obtain ⟨z, hz⟩ :=
    IsAlgClosed.exists_pow_nat_eq (-(u ^ 2 + 1)) (by norm_num : 0 < 2)
  refine ⟨z - Complex.I * u, ?_, ?_⟩
  · intro hx
    have hz' : z = Complex.I * u := sub_eq_zero.mp hx
    rw [hz', mul_pow, Complex.I_sq] at hz
    have : (1 : ℂ) = 0 := by linear_combination hz
    norm_num at this
  · rw [sub_sq]
    calc
      Complex.I * (z ^ 2 - 2 * z * (Complex.I * u) + (Complex.I * u) ^ 2 + 1)
          = 2 * u * (z - Complex.I * u) := by
              rw [hz, mul_pow, Complex.I_sq]
              ring_nf
              rw [Complex.I_sq]
              ring

private theorem C_nonsingular_of_equation {x y : ℂ}
    (heq : y ^ 2 = x ^ 3 + x) : C.toAffine.Nonsingular x y := by
  rw [C_nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra hh
  push_neg at hh
  have hy0 : y = 0 := by linear_combination hh.2 / 2
  have hcurve : x ^ 3 + x = 0 := by simpa [hy0] using heq.symm
  have hx0 : x = 0 := by linear_combination (3 * hcurve - x * hh.1) / 2
  rw [hx0] at hh
  norm_num at hh

theorem C_has_y (x : ℂ) : ∃ y : ℂ, C.toAffine.Nonsingular x y := by
  obtain ⟨y, hy⟩ :=
    IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x) (by norm_num : 0 < 2)
  exact ⟨y, C_nonsingular_of_equation hy⟩

theorem cm_sub_some_x (x y : ℂ) (h : C.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    ∃ v : ℂ, ∃ hv : C.toAffine.Nonsingular
      (Complex.I * (x ^ 2 + 1) / (2 * x)) v,
      (Point.some x y h : C.toAffine.Point) - cmEnd (.some x y h) =
        .some (Complex.I * (x ^ 2 + 1) / (2 * x)) v hv := by
  have hxx : x ≠ -x := by
    intro hh
    apply hx
    linear_combination hh / 2
  have hxy : ¬(x = -x ∧ y = C.toAffine.negY (-x)
      (C.toAffine.negY (-x) (Complex.I * y))) :=
    fun hh => hxx hh.1
  have hcm : cmEnd (.some x y h) =
      .some (-x) (Complex.I * y) (cm_nonsingular h) := rfl
  rw [hcm, sub_eq_add_neg, Point.neg_some]
  rw [Point.add_some hxy]
  have hX : C.toAffine.addX x (-x)
      (C.toAffine.slope x (-x) y (C.toAffine.negY (-x) (Complex.I * y))) =
      Complex.I * (x ^ 2 + 1) / (2 * x) := by
    rw [show C.toAffine.negY (-x) (Complex.I * y) = -(Complex.I * y) by
      simp [C_eq_literal, WeierstrassCurve.Affine.negY]]
    simpa only [neg_mul] using cm_sub_addX x y hx ((C_equation_iff x y).mp h.1)
  let v := C.toAffine.addY x (-x) y
      (C.toAffine.slope x (-x) y (C.toAffine.negY (-x) (Complex.I * y)))
  have hv : C.toAffine.Nonsingular
      (C.toAffine.addX x (-x)
        (C.toAffine.slope x (-x) y (C.toAffine.negY (-x) (Complex.I * y)))) v :=
    nonsingular_add h ((nonsingular_neg (-x) (Complex.I * y)).mpr (cm_nonsingular h)) hxy
  refine ⟨v, hX ▸ hv, ?_⟩
  simp only [Point.some.injEq]
  exact ⟨hX, rfl⟩

/-- The actual degree-two CM endomorphism is surjective on complex points. -/
theorem cm_sub_surjective :
    Function.Surjective (fun P : C.toAffine.Point => P - cmEnd P) := by
  intro Q
  cases Q with
  | zero =>
    exact ⟨0, by change (0 : C.toAffine.Point) - cmEnd 0 = 0; simp⟩
  | some u v hQ =>
    obtain ⟨x, hx, hxu⟩ := cm_sub_x_lift u
    obtain ⟨y, h⟩ := C_has_y x
    obtain ⟨w, hw, he⟩ := cm_sub_some_x x y h hx
    have hcoord : Complex.I * (x ^ 2 + 1) / (2 * x) = u := by
      apply (div_eq_iff (mul_ne_zero (by norm_num) hx)).mpr
      linear_combination hxu
    have hor : (Point.some (Complex.I * (x ^ 2 + 1) / (2 * x)) w hw :
        C.toAffine.Point) = .some u v hQ ∨
        (Point.some (Complex.I * (x ^ 2 + 1) / (2 * x)) w hw :
        C.toAffine.Point) = -(.some u v hQ) :=
      Point.X_eq_iff.mp hcoord
    rcases hor with hh | hh
    · exact ⟨.some x y h, he.trans hh⟩
    · refine ⟨-(.some x y h), ?_⟩
      have hneg (P : C.toAffine.Point) :
          (-P) - cmEnd (-P) = -(P - cmEnd P) := by
        rw [map_neg]
        abel
      change (-Point.some x y h) - cmEnd (-Point.some x y h) = .some u v hQ
      rw [hneg, he, hh, neg_neg]

noncomputable def cmSubEnd : C.toAffine.Point →+ C.toAffine.Point where
  toFun P := P - cmEnd P
  map_zero' := by simp
  map_add' P Q := by
    simp only [map_add]
    abel

theorem cmSubEnd_surjective : Function.Surjective cmSubEnd :=
  cm_sub_surjective

theorem cmSubEnd_ker_card : Nat.card cmSubEnd.ker = 2 := by
  have hker : (cmSubEnd.ker : Set C.toAffine.Point) =
      {P | P - cmEnd P = 0} := by
    ext P
    rfl
  change Set.ncard (cmSubEnd.ker : Set C.toAffine.Point) = 2
  rw [hker]
  exact cm_sub_id_kernel_card

noncomputable def cmSubPower : ℕ → C.toAffine.Point →+ C.toAffine.Point
  | 0 => AddMonoidHom.id _
  | n + 1 => (cmSubPower n).comp cmSubEnd

theorem cmSubPower_zero (P : C.toAffine.Point) : cmSubPower 0 P = P := rfl

theorem cmSubPower_succ (n : ℕ) (P : C.toAffine.Point) :
    cmSubPower (n + 1) P = cmSubPower n (cmSubEnd P) := rfl

private noncomputable def cmSubStep (n : ℕ) :
    (cmSubPower (n + 1)).ker →+ (cmSubPower n).ker where
  toFun P := ⟨cmSubEnd P, by
    have hP := P.property
    change cmSubPower n (cmSubEnd P) = 0 at hP
    exact hP⟩
  map_zero' := by ext; simp
  map_add' P Q := by ext; simp

private theorem cmSubStep_surjective (n : ℕ) :
    Function.Surjective (cmSubStep n) := by
  intro Q
  obtain ⟨P, hP⟩ := cmSubEnd_surjective Q
  refine ⟨⟨P, ?_⟩, ?_⟩
  · change cmSubPower n (cmSubEnd P) = 0
    rw [hP]
    exact Q.property
  · ext
    exact hP

private noncomputable def cmSubStepKerEquiv (n : ℕ) :
    cmSubEnd.ker ≃ (cmSubStep n).ker where
  toFun P := ⟨⟨P.1, by
    change cmSubPower n (cmSubEnd P.1) = 0
    have hP : cmSubEnd P.1 = 0 := P.2
    rw [hP]
    simp⟩, by
      apply Subtype.ext
      exact P.2⟩
  invFun P := ⟨P.1.1, by
    have hP : cmSubStep n P.1 = 0 := P.2
    exact congrArg Subtype.val hP⟩
  left_inv P := by ext; rfl
  right_inv P := by ext; rfl

private theorem cmSubStep_ker_card (n : ℕ) :
    Nat.card (cmSubStep n).ker = 2 := by
  exact (Nat.card_congr (cmSubStepKerEquiv n).symm).trans cmSubEnd_ker_card

private theorem cmSubPower_ker_card_succ (n : ℕ) :
    Nat.card (cmSubPower (n + 1)).ker =
      2 * Nat.card (cmSubPower n).ker := by
  have h := (cmSubStep n).ker.card_mul_index
  rw [AddSubgroup.index_ker, cmSubStep_ker_card,
    (cmSubStep n).range_eq_top_of_surjective (cmSubStep_surjective n)] at h
  simpa using h.symm

theorem cmSubPower_ker_card (n : ℕ) :
    Nat.card (cmSubPower n).ker = 2 ^ n := by
  induction n with
  | zero => simp [cmSubPower]
  | succ n ih =>
    rw [cmSubPower_ker_card_succ, ih, pow_succ]
    omega

private def ramifiedPrime : GaussianInt := 1 - Zsqrtd.sqrtd

private theorem cmSubEnd_eq_smul (P : C.toAffine.Point) :
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    cmSubEnd P = ramifiedPrime • P := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  change P - cmEnd P = (1 - Zsqrtd.sqrtd : GaussianInt) • P
  rw [sub_smul, one_smul, gaussian_smul_i]

private theorem cmSubEnd_smul (z : GaussianInt) (P : C.toAffine.Point) :
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    cmSubEnd (z • P) = z • cmSubEnd P := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  rw [cmSubEnd_eq_smul, cmSubEnd_eq_smul, ← mul_smul, ← mul_smul,
    mul_comm z ramifiedPrime]

private theorem cmFixedPoint_in_ker : cmSubEnd cmFixedPoint = 0 := by
  change cmFixedPoint - cmEnd cmFixedPoint = 0
  have hmem : cmFixedPoint ∈ ({0, cmFixedPoint} : Set C.toAffine.Point) := by simp
  rw [← cm_sub_id_kernel_eq] at hmem
  exact hmem

private noncomputable def cmRamifiedGenerator : ℕ → C.toAffine.Point
  | 0 => cmFixedPoint
  | n + 1 => Classical.choose (cmSubEnd_surjective (cmRamifiedGenerator n))

private theorem cmRamifiedGenerator_lift (n : ℕ) :
    cmSubEnd (cmRamifiedGenerator (n + 1)) = cmRamifiedGenerator n :=
  Classical.choose_spec (cmSubEnd_surjective (cmRamifiedGenerator n))

private theorem cmRamifiedGenerator_ker (n : ℕ) :
    cmSubPower (n + 1) (cmRamifiedGenerator n) = 0 := by
  induction n with
  | zero => exact cmFixedPoint_in_ker
  | succ n ih =>
    rw [cmSubPower_succ, cmRamifiedGenerator_lift]
    exact ih

private theorem cmRamifiedGenerator_top (n : ℕ) :
    cmSubPower n (cmRamifiedGenerator n) = cmFixedPoint := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cmSubPower_succ, cmRamifiedGenerator_lift]
    exact ih

private theorem cmSubPower_eq_smul (n : ℕ) (P : C.toAffine.Point) :
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    cmSubPower n P = ramifiedPrime ^ n • P := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  induction n generalizing P with
  | zero => simp [cmSubPower]
  | succ n ih =>
    rw [cmSubPower_succ, ih, cmSubEnd_eq_smul, ← mul_smul]
    rw [pow_succ]

theorem cmRamified_cyclic (n : ℕ) (P : C.toAffine.Point)
    (hP : cmSubPower (n + 1) P = 0) :
    ∃ z : GaussianInt, gaussianSmul z (cmRamifiedGenerator n) = P := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  induction n generalizing P with
  | zero =>
    have hmem : P ∈ ({0, cmFixedPoint} : Set C.toAffine.Point) := by
      rw [← cm_sub_id_kernel_eq]
      exact hP
    rcases Set.mem_insert_iff.mp hmem with hzero | hfixed
    · refine ⟨0, ?_⟩
      change (0 : GaussianInt) • cmRamifiedGenerator 0 = P
      change gaussianSmul 0 (cmRamifiedGenerator 0) = P
      simp [gaussianSmul, hzero]
    · refine ⟨1, ?_⟩
      change (1 : GaussianInt) • cmRamifiedGenerator 0 = P
      simpa [cmRamifiedGenerator] using hfixed.symm
  | succ n ih =>
    have hfp : cmSubPower (n + 1) (cmSubEnd P) = 0 := by
      exact hP
    obtain ⟨z, hz⟩ := ih (cmSubEnd P) hfp
    have hz' : z • cmRamifiedGenerator n = cmSubEnd P := hz
    have hdelta : P - z • cmRamifiedGenerator (n + 1) = 0 ∨
        P - z • cmRamifiedGenerator (n + 1) = cmFixedPoint := by
      have hker : cmSubEnd (P - z • cmRamifiedGenerator (n + 1)) = 0 := by
        rw [map_sub, cmSubEnd_smul, cmRamifiedGenerator_lift, hz']
        simp
      have hmem : P - z • cmRamifiedGenerator (n + 1) ∈
          ({0, cmFixedPoint} : Set C.toAffine.Point) := by
        rw [← cm_sub_id_kernel_eq]
        exact hker
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    rcases hdelta with hzero | hfixed
    · refine ⟨z, ?_⟩
      change z • cmRamifiedGenerator (n + 1) = P
      exact (sub_eq_zero.mp hzero).symm
    · refine ⟨z + ramifiedPrime ^ (n + 1), ?_⟩
      change (z + ramifiedPrime ^ (n + 1)) • cmRamifiedGenerator (n + 1) = P
      rw [add_smul, ← cmSubPower_eq_smul,
        cmRamifiedGenerator_top]
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp hfixed).symm

private theorem ramifiedPrime_sq :
    ramifiedPrime ^ 2 = -2 * (Zsqrtd.sqrtd : GaussianInt) := by
  unfold ramifiedPrime
  calc
    (1 - Zsqrtd.sqrtd : GaussianInt) ^ 2 =
        1 - 2 * Zsqrtd.sqrtd + Zsqrtd.sqrtd * Zsqrtd.sqrtd := by ring
    _ = -2 * Zsqrtd.sqrtd := by rw [Zsqrtd.dmuld]; ring

private theorem ramifiedPrime_pow_even (n : ℕ) :
    ramifiedPrime ^ (2 * n) =
      (-Zsqrtd.sqrtd : GaussianInt) ^ n * (2 : GaussianInt) ^ n := by
  rw [pow_mul, ramifiedPrime_sq]
  rw [show (-2 : GaussianInt) * Zsqrtd.sqrtd =
      (-Zsqrtd.sqrtd) * 2 by ring, mul_pow]

private theorem gaussianI_smul_sq (P : C.toAffine.Point) :
    letI : Module GaussianInt C.toAffine.Point := gaussianModule
    (Zsqrtd.sqrtd : GaussianInt) • ((Zsqrtd.sqrtd : GaussianInt) • P) = -P := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  rw [gaussian_smul_i, gaussian_smul_i, cmEnd_sq]

private theorem gaussianI_smul_injective :
    Function.Injective (fun P : C.toAffine.Point =>
      gaussianSmul Zsqrtd.sqrtd P) := by
  intro P Q h
  have hh := congrArg (gaussianSmul Zsqrtd.sqrtd) h
  change cmEnd (cmEnd P) = cmEnd (cmEnd Q) at hh
  rw [cmEnd_sq, cmEnd_sq] at hh
  exact neg_injective hh

private theorem gaussianNegI_isUnit :
    IsUnit (-Zsqrtd.sqrtd : GaussianInt) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Zsqrtd.sqrtd, ?_⟩
  rw [neg_mul, Zsqrtd.dmuld]
  norm_num

theorem cmSubPower_even_ker_iff (n : ℕ) (P : C.toAffine.Point) :
    cmSubPower (2 * n) P = 0 ↔ (2 ^ n) • P = 0 := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  rw [cmSubPower_eq_smul, ramifiedPrime_pow_even, mul_smul]
  rw [(gaussianNegI_isUnit.pow n).smul_eq_zero]
  have hcast : (2 : GaussianInt) ^ n = ((2 ^ n : ℕ) : GaussianInt) := by norm_cast
  rw [hcast, Nat.cast_smul_eq_nsmul]

theorem twoPower_torsion_card (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := C.toAffine.Point) (2 ^ n)).ker =
      2 ^ (2 * n) := by
  have hker : (nsmulAddMonoidHom (α := C.toAffine.Point) (2 ^ n)).ker =
      (cmSubPower (2 * n)).ker := by
    ext P
    exact (cmSubPower_even_ker_iff n P).symm
  rw [hker, cmSubPower_ker_card]

theorem twoPower_torsion_finite (n : ℕ) :
    Finite (nsmulAddMonoidHom (α := C.toAffine.Point) (2 ^ n)).ker := by
  apply Nat.finite_of_card_ne_zero
  rw [twoPower_torsion_card]
  exact pow_ne_zero _ (by norm_num)

theorem twoPower_torsion_cyclic (n : ℕ) (P : C.toAffine.Point)
    (hP : (2 ^ (n + 1)) • P = 0) :
    ∃ z : GaussianInt, gaussianSmul z (cmRamifiedGenerator (2 * n + 1)) = P := by
  apply cmRamified_cyclic (2 * n + 1) P
  have h := (cmSubPower_even_ker_iff (n + 1) P).mpr hP
  convert h using 1 <;> omega

theorem twoPower_torsion_generator (n : ℕ) :
    ∃ w : C.toAffine.Point,
      (2 ^ (n + 1)) • w = 0 ∧
      ∀ P : C.toAffine.Point, (2 ^ (n + 1)) • P = 0 →
        ∃ z : GaussianInt, gaussianSmul z w = P := by
  refine ⟨cmRamifiedGenerator (2 * n + 1), ?_, ?_⟩
  · apply (cmSubPower_even_ker_iff (n + 1) _).mp
    convert cmRamifiedGenerator_ker (2 * n + 1) using 1 <;> omega
  · exact twoPower_torsion_cyclic n

def complexConjugation : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv

private theorem complexConjugation_I :
    complexConjugation Complex.I = -Complex.I := by
  simp [complexConjugation, Complex.conjAe_coe, Complex.conj_I]

theorem conjugation_cm_anti (P : C.toAffine.Point) :
    galoisPoint complexConjugation (cmEnd P) =
      -cmEnd (galoisPoint complexConjugation P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change galoisPoint complexConjugation (cmPoint (.some x y h)) =
      -cmPoint (galoisPoint complexConjugation (.some x y h))
    rw [cmPoint_some]
    change (Point.some (complexConjugation (-x))
      (complexConjugation (Complex.I * y)) _) =
      -(Point.some (-complexConjugation x)
        (Complex.I * complexConjugation y) _)
    rw [Point.neg_some]
    congr 1
    simp [complexConjugation_I, C_eq_literal, WeierstrassCurve.Affine.negY]

/-- A first odd-prime point-to-polynomial bridge, directly from the group law. -/
theorem three_torsion_x_root {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    (h3 : (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0) :
    3 * x ^ 4 + 6 * x ^ 2 - 1 = 0 := by
  let P : C.toAffine.Point := .some x y h
  have h3' : (2 : ℕ) • P + P = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, one_nsmul] at h3
    exact h3
  have hy : y ≠ 0 := by
    intro hy0
    have h2 : (2 : ℕ) • P = 0 :=
      (two_torsion_some_iff_y_zero h).mpr hy0
    have hP : P = 0 := by
      simpa [h2] using h3'
    have hnonzero : P ≠ 0 := Point.some_ne_zero h
    exact hnonzero hP
  have hyneg : y ≠ C.toAffine.negY x y := by
    intro hh
    apply hy
    have : 2 * y = 0 := by
      have hy2 : y = -y := by simpa [C_eq_literal, WeierstrassCurve.Affine.negY] using hh
      linear_combination hy2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hxy : ¬(x = x ∧ y = C.toAffine.negY x y) := fun hh => hyneg hh.2
  have h2neg : P + P = -P := by
    apply add_eq_zero_iff_eq_neg.mp
    simpa [P, two_nsmul] using h3'
  have hX : C.toAffine.addX x x (C.toAffine.slope x x y y) = x := by
    change (Point.some x y h : C.toAffine.Point) + .some x y h =
      -(.some x y h) at h2neg
    rw [Point.add_some hxy, Point.neg_some] at h2neg
    simp only [Point.some.injEq] at h2neg
    exact h2neg.1
  have hden : y - C.toAffine.negY x y ≠ 0 := by
    intro hh
    apply hyneg
    exact sub_eq_zero.mp hh
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg] at hX
  simp only [C_eq_literal, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY, zero_mul, mul_zero, add_zero, sub_zero] at hX
  have heq := (C_equation_iff x y).mp h.1
  field_simp at hX
  rw [heq] at hX
  linear_combination -hX

theorem three_torsion_of_x_root {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    (hr : 3 * x ^ 4 + 6 * x ^ 2 - 1 = 0) :
    (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0 := by
  let P : C.toAffine.Point := .some x y h
  have heq := (C_equation_iff x y).mp h.1
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at heq
    have hx : x * (x ^ 2 + 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hx with hx0 | hx0
    · rw [hx0] at hr
      norm_num at hr
    · have hx2 : x ^ 2 = -1 := by linear_combination hx0
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2] at hr
      norm_num at hr
  have hyneg : y ≠ C.toAffine.negY x y := by
    intro hh
    apply hy
    have hy2 : y = -y := by simpa [C_eq_literal, WeierstrassCurve.Affine.negY] using hh
    have : 2 * y = 0 := by linear_combination hy2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hxy : ¬(x = x ∧ y = C.toAffine.negY x y) := fun hh => hyneg hh.2
  have hX : C.toAffine.addX x x (C.toAffine.slope x x y y) = x := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg]
    simp only [C_eq_literal, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY, zero_mul, mul_zero, add_zero, sub_zero]
    field_simp
    rw [heq]
    linear_combination -hr
  have h2neg : P + P = -P := by
    change (Point.some x y h : C.toAffine.Point) + .some x y h =
      -(.some x y h)
    rw [Point.add_some hxy, Point.neg_some]
    simp only [Point.some.injEq]
    constructor
    · exact hX
    · dsimp only [WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY]
      rw [hX]
      simp [C_eq_literal, WeierstrassCurve.Affine.negY]
  rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, one_nsmul]
  exact (add_eq_zero_iff_eq_neg).mpr (by simpa [P, two_nsmul] using h2neg)

private noncomputable def threeDivisionPoly : Polynomial ℂ :=
  3 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 - 1

private theorem threeDivisionPoly_natDegree :
    threeDivisionPoly.natDegree = 4 := by
  unfold threeDivisionPoly
  compute_degree <;> norm_num

theorem exists_nonzero_three_torsion :
    ∃ P : C.toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 := by
  have hd : 0 < threeDivisionPoly.natDegree := by
    rw [threeDivisionPoly_natDegree]
    norm_num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root threeDivisionPoly
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hd))
  obtain ⟨y, h⟩ := C_has_y x
  refine ⟨.some x y h, Point.some_ne_zero h, ?_⟩
  apply three_torsion_of_x_root h
  simpa [threeDivisionPoly] using hx

theorem three_torsion_cm_sub_ne_zero (P : C.toAffine.Point)
    (hP : P ≠ 0) (h3 : (3 : ℕ) • P = 0) : P - cmEnd P ≠ 0 := by
  intro hh
  have hfixed : P = cmFixedPoint := by
    have hmem : P ∈ ({Q : C.toAffine.Point | Q - cmEnd Q = 0} : Set _) := hh
    rw [cm_sub_id_kernel_eq] at hmem
    rcases hmem with hzero | hfixed
    · exact (hP hzero).elim
    · exact hfixed
  have h2 : (2 : ℕ) • P = 0 := by
    rw [hfixed]
    exact (two_torsion_some_iff_y_zero C_nonsingular_zero_zero).mpr rfl
  have hzero : P = 0 := by
    have h3' : (2 : ℕ) • P + P = 0 := by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, one_nsmul] at h3
      exact h3
    simpa [h2] using h3'
  exact hP hzero

theorem three_torsion_x_count :
    Set.ncard {x : ℂ | ∃ (y : ℂ) (h : C.toAffine.Nonsingular x y),
      (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0} ≤ 4 := by
  have hsubset : {x : ℂ | ∃ (y : ℂ) (h : C.toAffine.Nonsingular x y),
      (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0} ⊆
      threeDivisionPoly.rootSet ℂ := by
    intro x hx
    obtain ⟨y, h, h3⟩ := hx
    have hr := three_torsion_x_root h h3
    have hne : threeDivisionPoly ≠ 0 := by
      intro hz
      have hdeg := threeDivisionPoly_natDegree
      rw [hz] at hdeg
      norm_num at hdeg
    rw [Polynomial.mem_rootSet_of_ne hne]
    simpa [threeDivisionPoly] using hr
  calc
    _ ≤ Set.ncard (threeDivisionPoly.rootSet ℂ) := Set.ncard_le_ncard hsubset
    _ ≤ threeDivisionPoly.natDegree := Polynomial.ncard_rootSet_le _ _
    _ = 4 := threeDivisionPoly_natDegree

private def threeTorsionNonzero : Set C.toAffine.Point :=
  {P | (3 : ℕ) • P = 0 ∧ P ≠ 0}

private theorem threeTorsionNonzero_xRep_image_finite :
    (Point.xRep '' threeTorsionNonzero).Finite := by
  let roots : Set ℂ := {x | ∃ (y : ℂ) (h : C.toAffine.Nonsingular x y),
    (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0}
  have hroots : roots.Finite := by
    apply Set.Finite.subset (Polynomial.rootSet_finite threeDivisionPoly ℂ)
    intro x hx
    obtain ⟨y, h, h3⟩ := hx
    have hne : threeDivisionPoly ≠ 0 := by
      intro hz
      have hd := threeDivisionPoly_natDegree
      rw [hz] at hd
      norm_num at hd
    rw [Polynomial.mem_rootSet_of_ne hne]
    simpa [threeDivisionPoly] using three_torsion_x_root h h3
  apply (hroots.image fun x : ℂ => (![x, 1] : Fin 2 → ℂ)).subset
  rintro z ⟨P, ⟨h3, hne⟩, rfl⟩
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    exact ⟨x, ⟨y, h, h3⟩, rfl⟩

private theorem threeTorsionNonzero_finite : threeTorsionNonzero.Finite := by
  apply Set.Finite.of_finite_fibers Point.xRep threeTorsionNonzero_xRep_image_finite
  rintro z ⟨P, hP, rfl⟩
  have hsub : threeTorsionNonzero ∩ Point.xRep ⁻¹' {P.xRep} ⊆ {P, -P} := by
    intro Q hQ
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hQ.2 with hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
  exact (Set.toFinite _).subset hsub

theorem threeTorsionNonzero_card_le_eight :
    threeTorsionNonzero.ncard ≤ 8 := by
  let s := threeTorsionNonzero_finite.toFinset
  have himage : (s.image Point.xRep).card ≤ 4 := by
    have hroots : (Point.xRep '' threeTorsionNonzero).ncard ≤ 4 := by
      let roots : Set ℂ := {x | ∃ (y : ℂ) (h : C.toAffine.Nonsingular x y),
        (3 : ℕ) • (Point.some x y h : C.toAffine.Point) = 0}
      have hsub : Point.xRep '' threeTorsionNonzero ⊆
          (fun x : ℂ => (![x, 1] : Fin 2 → ℂ)) '' roots := by
        rintro z ⟨P, ⟨h3, hne⟩, rfl⟩
        cases P with
        | zero => exact (hne rfl).elim
        | some x y h => exact ⟨x, ⟨y, h, h3⟩, rfl⟩
      have hrootfin : roots.Finite := by
        apply (Polynomial.rootSet_finite threeDivisionPoly ℂ).subset
        intro x hx
        obtain ⟨y, h, h3⟩ := hx
        have hne : threeDivisionPoly ≠ 0 := by
          intro hz
          have hd := threeDivisionPoly_natDegree
          rw [hz] at hd
          norm_num at hd
        rw [Polynomial.mem_rootSet_of_ne hne]
        simpa [threeDivisionPoly] using three_torsion_x_root h h3
      calc
        _ ≤ ((fun x : ℂ => (![x, 1] : Fin 2 → ℂ)) '' roots).ncard :=
          Set.ncard_le_ncard hsub (hrootfin.image _)
        _ ≤ roots.ncard := Set.ncard_image_le hrootfin
        _ ≤ 4 := three_torsion_x_count
    rw [Set.ncard_eq_toFinset_card _ threeTorsionNonzero_xRep_image_finite,
      Set.Finite.toFinset_image Point.xRep threeTorsionNonzero_finite
        threeTorsionNonzero_xRep_image_finite] at hroots
    exact hroots
  have hfiber : ∀ b ∈ s.image Point.xRep,
      ({Q ∈ s | Point.xRep Q = b}).card ≤ 2 := by
    intro b hb
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hb
    have hsub : {Q ∈ s | Point.xRep Q = Point.xRep P} ⊆ {P, -P} := by
      intro Q hQ
      simpa using (Point.eq_or_eq_neg_of_xRep_eq_xRep (Finset.mem_filter.mp hQ).2)
    exact (Finset.card_le_card hsub).trans (by
      calc
        ({P, -P} : Finset C.toAffine.Point).card ≤ 1 + ({-P} : Finset C.toAffine.Point).card :=
          Finset.card_insert_le ..
        _ = 2 := by simp)
  have hcard := Finset.card_le_mul_card_image s 2 hfiber
  rw [Set.ncard_eq_toFinset_card _ threeTorsionNonzero_finite]
  exact hcard.trans (by omega)

theorem three_torsion_card_le_nine :
    Nat.card (nsmulAddMonoidHom (α := C.toAffine.Point) 3).ker ≤ 9 := by
  let torsion : Set C.toAffine.Point := {P | (3 : ℕ) • P = 0}
  have hsplit : torsion = insert 0 threeTorsionNonzero := by
    ext P
    simp only [torsion, threeTorsionNonzero, Set.mem_setOf_eq, Set.mem_insert_iff]
    constructor
    · intro hP
      by_cases hzero : P = 0
      · exact Or.inl hzero
      · exact Or.inr ⟨hP, hzero⟩
    · rintro (rfl | ⟨hP, _⟩)
      · simp
      · exact hP
  have hfin : torsion.Finite := hsplit ▸ threeTorsionNonzero_finite.insert 0
  change Set.ncard torsion ≤ 9
  rw [hsplit]
  have h := Set.ncard_insert_le 0 threeTorsionNonzero
  exact h.trans (Nat.add_le_add_right threeTorsionNonzero_card_le_eight 1)

end NT0428ActualCMEndomorphismAction

#print axioms NT0428ActualCMEndomorphismAction.cmEnd
#print axioms NT0428ActualCMEndomorphismAction.cmEnd_sq
#print axioms NT0428ActualCMEndomorphismAction.cmEnd_torsion
#print axioms NT0428ActualCMEndomorphismAction.gaussianModule
#print axioms NT0428ActualCMEndomorphismAction.gaussianTorsion
#print axioms NT0428ActualCMEndomorphismAction.gaussian_smul_i
#print axioms NT0428ActualCMEndomorphismAction.galois_cm_comm
#print axioms NT0428ActualCMEndomorphismAction.cmEnd_fixed_iff
#print axioms NT0428ActualCMEndomorphismAction.cm_sub_id_kernel_card
#print axioms NT0428ActualCMEndomorphismAction.cm_sub_surjective
#print axioms NT0428ActualCMEndomorphismAction.cmSubPower_ker_card
#print axioms NT0428ActualCMEndomorphismAction.cmRamified_cyclic
#print axioms NT0428ActualCMEndomorphismAction.twoPower_torsion_card
#print axioms NT0428ActualCMEndomorphismAction.twoPower_torsion_cyclic
#print axioms NT0428ActualCMEndomorphismAction.conjugation_cm_anti
#print axioms NT0428ActualCMEndomorphismAction.three_torsion_x_root
#print axioms NT0428ActualCMEndomorphismAction.three_torsion_of_x_root
#print axioms NT0428ActualCMEndomorphismAction.exists_nonzero_three_torsion
#print axioms NT0428ActualCMEndomorphismAction.three_torsion_cm_sub_ne_zero
#print axioms NT0428ActualCMEndomorphismAction.three_torsion_x_count
#print axioms NT0428ActualCMEndomorphismAction.threeTorsionNonzero_card_le_eight
#print axioms NT0428ActualCMEndomorphismAction.three_torsion_card_le_nine


namespace NT0428OddBoundPrototype

open Polynomial
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

def C : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

private instance : C.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [C, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma C_nonsingular_iff (x y : ℂ) :
    C.toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + x ∧ (3 * x ^ 2 + 1 ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [C, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
    mul_one, ne_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · linear_combination h.1
    · rcases h.2 with hx | hy
      · left; intro he; apply hx; linear_combination -he
      · right; intro he; apply hy; linear_combination he
  · intro h
    refine ⟨?_, ?_⟩
    · linear_combination h.1
    · rcases h.2 with hx | hy
      · left; intro he; apply hx; linear_combination -he
      · right; intro he; apply hy; linear_combination he

private theorem C_nonsingular_of_equation {x y : ℂ}
    (heq : y ^ 2 = x ^ 3 + x) : C.toAffine.Nonsingular x y := by
  rw [C_nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra hh
  push_neg at hh
  have hy : y = 0 := by linear_combination hh.2 / 2
  have hcurve : x ^ 3 + x = 0 := by simpa [hy] using heq.symm
  have hx0 : x = 0 := by linear_combination (3 * hcurve - x * hh.1) / 2
  rw [hx0] at hh
  norm_num at hh

theorem C_has_y (x : ℂ) : ∃ y : ℂ, C.toAffine.Nonsingular x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x)
    (by norm_num : 0 < 2)
  exact ⟨y, C_nonsingular_of_equation hy⟩

theorem exact_psi_zero {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    {m : ℕ} (hm : m ≠ 0)
    (htor : m • (Point.some x y h : C.toAffine.Point) = 0) :
    NT0213Closure.NT0213WardCurve.v C (m : ℤ) x y = 0 := by
  by_contra hψ
  obtain ⟨v, hv⟩ := C_has_y (NT0213Closure.NT0213WardCurve.wardX C (m : ℤ) x y)
  have hx := NT0213Closure.NT0213EndpointWard.nsmul_xRep_eq_of_wardX_eq
    C h hv hm hψ rfl
  rw [htor] at hx
  have hh := congrArg (fun f : Fin 2 → ℂ => f 1) hx
  simp [Point.xRep] at hh

theorem odd_torsion_prePsi_root {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    {m : ℕ} (hm : m ≠ 0) (hodd : Odd m)
    (htor : m • (Point.some x y h : C.toAffine.Point) = 0) :
    (C.preΨ (m : ℤ)).IsRoot x := by
  have hψ := exact_psi_zero h hm htor
  have heq : (C.ψ (m : ℤ)).evalEval x y = 0 := by
    simpa [NT0213Closure.NT0213WardCurve.v, Polynomial.evalEval] using hψ
  have hmk := WeierstrassCurve.Affine.CoordinateRing.mk_ψ C.toAffine (m : ℤ)
  have heval := congrArg (AdjoinRoot.evalEval h.1) hmk
  simp only [AdjoinRoot.evalEval_mk] at heval
  rw [heq] at heval
  have hneven : ¬Even (m : ℤ) := by
    have hodd' : Odd (m : ℤ) := by exact_mod_cast hodd
    exact Int.not_even_iff_odd.mpr hodd'
  simpa [Polynomial.IsRoot, WeierstrassCurve.Ψ, hneven,
    Polynomial.evalEval_C] using heval.symm

private def nonzeroTorsion (m : ℕ) : Set C.toAffine.Point :=
  {P | m • P = 0 ∧ P ≠ 0}

private theorem nonzeroTorsion_xRep_image_finite {m : ℕ}
    (hm : m ≠ 0) (hodd : Odd m) :
    (Point.xRep '' nonzeroTorsion m).Finite := by
  have hpoly : C.preΨ (m : ℤ) ≠ 0 := by
    apply C.preΨ_ne_zero
    exact_mod_cast hm
  let roots : Set ℂ := (C.preΨ (m : ℤ)).rootSet ℂ
  have hroots : roots.Finite := Polynomial.rootSet_finite _ _
  apply (hroots.image fun x : ℂ => (![x, 1] : Fin 2 → ℂ)).subset
  rintro z ⟨P, ⟨htor, hne⟩, rfl⟩
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    refine ⟨x, ?_, rfl⟩
    rw [Polynomial.mem_rootSet_of_ne hpoly]
    exact odd_torsion_prePsi_root h hm hodd htor

private theorem nonzeroTorsion_finite {m : ℕ} (hm : m ≠ 0) (hodd : Odd m) :
    (nonzeroTorsion m).Finite := by
  apply Set.Finite.of_finite_fibers Point.xRep
    (nonzeroTorsion_xRep_image_finite hm hodd)
  rintro z ⟨P, hP, rfl⟩
  have hsub : nonzeroTorsion m ∩ Point.xRep ⁻¹' {P.xRep} ⊆ {P, -P} := by
    intro Q hQ
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hQ.2 with hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
  exact (Set.toFinite _).subset hsub

theorem odd_torsion_finite {m : ℕ} (hm : m ≠ 0) (hodd : Odd m) :
    Finite (nsmulAddMonoidHom (α := C.toAffine.Point) m).ker := by
  have hfin : ({P : C.toAffine.Point | m • P = 0} : Set _).Finite := by
    have hsplit : {P : C.toAffine.Point | m • P = 0} =
        insert 0 (nonzeroTorsion m) := by
      ext P
      simp only [nonzeroTorsion, Set.mem_setOf_eq, Set.mem_insert_iff]
      constructor
      · intro hP
        by_cases hzero : P = 0
        · exact Or.inl hzero
        · exact Or.inr ⟨hP, hzero⟩
      · rintro (rfl | ⟨hP, _⟩)
        · simp
        · exact hP
    rw [hsplit]
    exact (nonzeroTorsion_finite hm hodd).insert 0
  exact hfin.to_subtype

theorem odd_nonzero_torsion_card_le {m : ℕ} (hm : m ≠ 0) (hodd : Odd m) :
    (nonzeroTorsion m).ncard ≤ 2 * (C.preΨ (m : ℤ)).natDegree := by
  let s := (nonzeroTorsion_finite hm hodd).toFinset
  have hpoly : C.preΨ (m : ℤ) ≠ 0 := by
    apply C.preΨ_ne_zero
    exact_mod_cast hm
  have himage : (s.image Point.xRep).card ≤ (C.preΨ (m : ℤ)).natDegree := by
    let roots : Set ℂ := (C.preΨ (m : ℤ)).rootSet ℂ
    have hroots : roots.Finite := Polynomial.rootSet_finite _ _
    have hsub : Point.xRep '' nonzeroTorsion m ⊆
        (fun x : ℂ => (![x, 1] : Fin 2 → ℂ)) '' roots := by
      rintro z ⟨P, ⟨htor, hne⟩, rfl⟩
      cases P with
      | zero => exact (hne rfl).elim
      | some x y h =>
        refine ⟨x, ?_, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne hpoly]
        exact odd_torsion_prePsi_root h hm hodd htor
    have hbound : (Point.xRep '' nonzeroTorsion m).ncard ≤
        (C.preΨ (m : ℤ)).natDegree := by
      calc
        _ ≤ ((fun x : ℂ => (![x, 1] : Fin 2 → ℂ)) '' roots).ncard :=
          Set.ncard_le_ncard hsub (hroots.image _)
        _ ≤ roots.ncard := Set.ncard_image_le hroots
        _ ≤ (C.preΨ (m : ℤ)).natDegree := Polynomial.ncard_rootSet_le _ _
    rw [Set.ncard_eq_toFinset_card _ (nonzeroTorsion_xRep_image_finite hm hodd),
      Set.Finite.toFinset_image Point.xRep (nonzeroTorsion_finite hm hodd)
        (nonzeroTorsion_xRep_image_finite hm hodd)] at hbound
    exact hbound
  have hfiber : ∀ b ∈ s.image Point.xRep,
      ({Q ∈ s | Point.xRep Q = b}).card ≤ 2 := by
    intro b hb
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hb
    have hsub : {Q ∈ s | Point.xRep Q = Point.xRep P} ⊆ {P, -P} := by
      intro Q hQ
      simpa using (Point.eq_or_eq_neg_of_xRep_eq_xRep (Finset.mem_filter.mp hQ).2)
    exact (Finset.card_le_card hsub).trans (by
      calc
        ({P, -P} : Finset C.toAffine.Point).card ≤ 1 + ({-P} : Finset C.toAffine.Point).card :=
          Finset.card_insert_le ..
        _ = 2 := by simp)
  have hcard := Finset.card_le_mul_card_image s 2 hfiber
  rw [Set.ncard_eq_toFinset_card _ (nonzeroTorsion_finite hm hodd)]
  exact hcard.trans (Nat.mul_le_mul_left 2 himage)

theorem odd_torsion_card_le_sq {m : ℕ} (hm : m ≠ 0) (hodd : Odd m) :
    Nat.card (nsmulAddMonoidHom (α := C.toAffine.Point) m).ker ≤ m ^ 2 := by
  let torsion : Set C.toAffine.Point := {P | m • P = 0}
  have hsplit : torsion = insert 0 (nonzeroTorsion m) := by
    ext P
    simp only [torsion, nonzeroTorsion, Set.mem_setOf_eq, Set.mem_insert_iff]
    constructor
    · intro hP
      by_cases hzero : P = 0
      · exact Or.inl hzero
      · exact Or.inr ⟨hP, hzero⟩
    · rintro (rfl | ⟨hP, _⟩)
      · simp
      · exact hP
  have hfin : torsion.Finite := hsplit ▸ (nonzeroTorsion_finite hm hodd).insert 0
  change Set.ncard torsion ≤ m ^ 2
  rw [hsplit]
  have hinsert := Set.ncard_insert_le 0 (nonzeroTorsion m)
  have hbound := odd_nonzero_torsion_card_le hm hodd
  have hdeg : (C.preΨ (m : ℤ)).natDegree = (m ^ 2 - 1) / 2 := by
    rw [C.natDegree_preΨ (by exact_mod_cast hm)]
    have hneven : ¬Even (m : ℤ) := by
      have hodd' : Odd (m : ℤ) := by exact_mod_cast hodd
      exact Int.not_even_iff_odd.mpr hodd'
    simp [hneven]
  rw [hdeg] at hbound
  have hodd_nat : Odd (m ^ 2) := hodd.pow
  have hsquarepos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm) _
  have hodddiv : 2 * ((m ^ 2 - 1) / 2) = m ^ 2 - 1 := by
    obtain ⟨k, hk⟩ := hodd_nat
    rw [hk]
    omega
  have hcalc : (nonzeroTorsion m).ncard + 1 ≤ m ^ 2 := by
    omega
  exact hinsert.trans hcalc

theorem actual_nsmul_surjective (m : ℕ) (hm : m ≠ 0) :
    Function.Surjective (fun P : C.toAffine.Point => m • P) :=
  NT0213Closure.NT0213ActualMultiplicationWard.nsmul_surjective C m hm

#print axioms exact_psi_zero
#print axioms odd_torsion_prePsi_root
#print axioms odd_nonzero_torsion_card_le
#print axioms odd_torsion_card_le_sq
#print axioms actual_nsmul_surjective

end NT0428OddBoundPrototype


namespace NT0428AnticommutingCyclic

variable (F V : Type*) [Field F] [Finite F] [NeZero (2 : F)]
  [AddCommGroup V] [Module F V] [Finite V]
variable (J : V →ₗ[F] V) (c : V ≃ₗ[F] V)

theorem cyclic_of_anticommuting
    (hJ : ∀ v : V, J (J v) = -v)
    (hc : ∀ v : V, J (c v) = -c (J v))
    (hcard : Nat.card V ≤ Nat.card F ^ 2) :
    ∃ w : V, ∀ v : V, ∃ a b : F, a • w + b • J w = v := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype V := Fintype.ofFinite V
  have hdim : Module.finrank F V ≤ 2 := by
    have hp : Fintype.card F ^ Module.finrank F V ≤ Fintype.card F ^ 2 := by
      rw [← Module.card_eq_pow_finrank]
      simpa only [Nat.card_eq_fintype_card] using hcard
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hp
  have hspan (w : V) (hw : LinearIndependent F ![J w, w]) :
      ∀ v : V, ∃ a b : F, a • w + b • J w = v := by
    have hd2 : 2 ≤ Module.finrank F V := by
      simpa using hw.fintype_card_le_finrank
    have heq : Fintype.card (Fin 2) = Module.finrank F V := by
      simp
      omega
    have htop := hw.span_eq_top_of_card_eq_finrank heq
    intro v
    have hv : v ∈ Submodule.span F (Set.range (![J w, w] : Fin 2 → V)) := by
      rw [htop]
      trivial
    have hrange : Set.range (![J w, w] : Fin 2 → V) = {J w, w} := by
      simpa using Matrix.range_cons_cons_empty (J w) w (fun i : Fin 0 => Fin.elim0 i)
    rw [hrange] at hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, hab⟩ := hv
    exact ⟨b, a, by simpa [add_comm] using hab⟩
  by_cases htriv : Subsingleton V
  · letI := htriv
    refine ⟨0, fun v => ⟨0, 0, ?_⟩⟩
    subsingleton
  letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp htriv
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := exists_ne (0 : V)
  have hJv : J v ≠ 0 := by
    intro hh
    have hz := hJ v
    rw [hh, map_zero] at hz
    exact hv (neg_eq_zero.mp hz.symm)
  by_cases hlin : LinearIndependent F ![J v, v]
  · exact ⟨v, hspan v hlin⟩
  have hex : ∃ r : F, r • v = J v := by
    rw [linearIndependent_fin2] at hlin
    push Not at hlin
    exact hlin (by simpa using hv)
  obtain ⟨r, hr⟩ := hex
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hr
    exact hJv hr.symm
  let u : V := c v
  have hu : u ≠ 0 := by
    intro hz
    exact hv (c.injective (hz.trans (map_zero c).symm))
  have hJu : J u = (-r) • u := by
    dsimp [u]
    rw [hc, ← hr, map_smul]
    simp
  have hvc : LinearIndependent F ![u, v] := by
    rw [linearIndependent_fin2]
    refine ⟨hv, ?_⟩
    intro a ha
    change a • v = u at ha
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at ha
      exact hu ha.symm
    have hj : (a * r) • v = (-r * a) • v := calc
      (a * r) • v = J (a • v) := by rw [mul_smul, hr, map_smul]
      _ = J u := congrArg J ha
      _ = (-r) • u := hJu
      _ = (-r * a) • v := by rw [← ha, mul_smul]
    have hcoef : a * r = -r * a := by
      exact (smul_left_injective F hv) hj
    have htwo : (2 : F) * (a * r) = 0 := by
      linear_combination hcoef
    exact (mul_ne_zero (NeZero.ne _) (mul_ne_zero ha0 hr0)) htwo
  let w : V := v + u
  have hJw : J w = r • v + (-r) • u := by
    simp [w, map_add, ← hr, hJu]
  have hw : LinearIndependent F ![J w, w] := by
    have hvc' : LinearIndependent F ![v, u] :=
      LinearIndependent.pair_symm_iff.mpr hvc
    have hdet : r * (1 : F) ≠ (-r) * (1 : F) := by
      intro hh
      have htwo : (2 : F) * r = 0 := by linear_combination hh
      exact (mul_ne_zero (NeZero.ne _) hr0) htwo
    have hli := (LinearIndependent.pair_add_smul_add_smul_iff
      (a := r) (b := -r) (c := (1 : F)) (d := 1) (x := v) (y := u)).mpr
      ⟨hvc', hdet⟩
    convert hli using 1
    ext i
    fin_cases i
    · simp [hJw]
    · simp [w]
  exact ⟨w, hspan w hw⟩

end NT0428AnticommutingCyclic

#print axioms NT0428AnticommutingCyclic.cyclic_of_anticommuting


namespace NT0428PowerLift

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem power_generator (p : ℕ) (w₁ : M)
    (h₁ : p • w₁ = 0)
    (hgen : ∀ v : M, p • v = 0 → ∃ z : R, z • w₁ = v)
    (hsurj : Function.Surjective (fun v : M => p • v)) :
    ∀ k : ℕ, ∃ w : M,
      p ^ (k + 1) • w = 0 ∧ p ^ k • w = w₁ ∧
      ∀ v : M, p ^ (k + 1) • v = 0 → ∃ z : R, z • w = v := by
  intro k
  induction k with
  | zero =>
    refine ⟨w₁, by simpa using h₁, by simp, ?_⟩
    simpa using hgen
  | succ k ih =>
    obtain ⟨w, htor, hbase, hspan⟩ := ih
    obtain ⟨w', hw'⟩ := hsurj w
    change p • w' = w at hw'
    have hpow : p ^ (k + 1) • w' = w₁ := by
      rw [pow_succ', mul_nsmul, hw', hbase]
    have htor' : p ^ (k + 1 + 1) • w' = 0 := by
      rw [pow_succ', mul_nsmul, hw', htor]
    refine ⟨w', htor', by simpa only [Nat.succ_eq_add_one] using hpow, ?_⟩
    intro v hv
    have hvp : p ^ (k + 1) • (p • v) = 0 := by
      rw [← mul_nsmul, ← pow_succ']
      simpa only [add_assoc] using hv
    obtain ⟨z, hz⟩ := hspan (p • v) hvp
    have hkernel : p • (v - z • w') = 0 := by
      rw [nsmul_sub, smul_comm p z w', hw', hz]
      exact sub_self _
    obtain ⟨z', hz'⟩ := hgen (v - z • w') hkernel
    refine ⟨z + (p ^ (k + 1) : R) * z', ?_⟩
    rw [add_smul, mul_smul, smul_comm, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      hpow, hz']
    abel

#print axioms power_generator

end NT0428PowerLift


namespace NT0428PrimeCyclic

open NT0428ActualCMEndomorphismAction

variable (p : ℕ) [Fact p.Prime]

private noncomputable abbrev T := (nsmulAddMonoidHom (α := C.toAffine.Point) p).ker

private noncomputable def finiteT (hp2 : p ≠ 2) : Finite (T p) := by
  have hC : C = NT0428OddBoundPrototype.C := by
    simpa only [NT0428OddBoundPrototype.C] using C_eq_literal
  have hfin := NT0428OddBoundPrototype.odd_torsion_finite
    (m := p) (Fact.out : p.Prime).ne_zero
      ((Fact.out : p.Prime).odd_of_ne_two hp2)
  change Finite (nsmulAddMonoidHom (α := C.toAffine.Point) p).ker
  rw [hC]
  exact hfin

private noncomputable instance : Module (ZMod p) (T p) :=
  AddCommGroup.zmodModule (n := p) (by
    intro x
    apply Subtype.ext
    simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using x.2)

noncomputable def J : T p →ₗ[ZMod p] T p :=
  (show T p →+ T p from
    { toFun := fun x => ⟨cmEnd x.1, cmEnd_torsion p x.1 x.2⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }).toZModLinearMap p

noncomputable def conjAddEquiv : T p ≃+ T p :=
    { toFun := fun x => ⟨galoisPoint complexConjugation x.1, by
          change p • galoisPoint complexConjugation x.1 = 0
          have hh := map_nsmul (galoisAddEquiv complexConjugation).toAddMonoidHom p x.1
          change galoisPoint complexConjugation (p • x.1) =
            p • galoisPoint complexConjugation x.1 at hh
          rw [show p • x.1 = 0 from x.2] at hh
          simpa using hh.symm⟩
      invFun := fun x => ⟨galoisPoint complexConjugation.symm x.1, by
          change p • galoisPoint complexConjugation.symm x.1 = 0
          have hh := map_nsmul (galoisAddEquiv complexConjugation.symm).toAddMonoidHom p x.1
          change galoisPoint complexConjugation.symm (p • x.1) =
            p • galoisPoint complexConjugation.symm x.1 at hh
          rw [show p • x.1 = 0 from x.2] at hh
          simpa using hh.symm⟩
      left_inv := by intro x; apply Subtype.ext; exact galoisPoint_symm _ _
      right_inv := by intro x; apply Subtype.ext; exact galoisPoint_symm _ _
      map_add' := by intro x y; apply Subtype.ext; exact galoisPoint_add _ _ _ }

noncomputable def conjEquiv : T p ≃ₗ[ZMod p] T p where
  toFun := conjAddEquiv p
  invFun := (conjAddEquiv p).symm
  left_inv := (conjAddEquiv p).left_inv
  right_inv := (conjAddEquiv p).right_inv
  map_add' := (conjAddEquiv p).map_add
  map_smul' := ZMod.map_smul (conjAddEquiv p).toAddMonoidHom

theorem J_sq (v : T p) : J p (J p v) = -v := by
  apply Subtype.ext
  exact cmEnd_sq v.1

theorem J_conj_anti (v : T p) :
    J p (conjEquiv p v) = -(conjEquiv p (J p v)) := by
  apply Subtype.ext
  change cmEnd (galoisPoint complexConjugation v.1) =
    -galoisPoint complexConjugation (cmEnd v.1)
  have hh := congrArg Neg.neg (conjugation_cm_anti v.1)
  simpa only [neg_neg] using hh.symm

theorem prime_torsion_gaussian_cyclic (hp2 : p ≠ 2) :
    ∃ w : T p, ∀ v : T p, ∃ a b : ZMod p,
      a • w + b • J p w = v := by
  letI : Finite (T p) := finiteT p hp2
  letI : NeZero (2 : ZMod p) := ⟨by
    intro hh
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    exact hp2 ((Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) Nat.prime_two).mp hd)⟩
  have hC : C = NT0428OddBoundPrototype.C := by
    simpa only [NT0428OddBoundPrototype.C] using C_eq_literal
  have hcard : Nat.card (T p) ≤ Nat.card (ZMod p) ^ 2 := by
    have hb := NT0428OddBoundPrototype.odd_torsion_card_le_sq
      (m := p) (Fact.out : p.Prime).ne_zero
        ((Fact.out : p.Prime).odd_of_ne_two hp2)
    change Nat.card (nsmulAddMonoidHom (α := C.toAffine.Point) p).ker ≤
      Nat.card (ZMod p) ^ 2
    rw [hC]
    simpa using hb
  exact NT0428AnticommutingCyclic.cyclic_of_anticommuting
    (ZMod p) (T p) (J p) (conjEquiv p)
    (J_sq p) (J_conj_anti p) hcard

theorem prime_torsion_gaussian_generator (hp2 : p ≠ 2) :
    ∃ w : C.toAffine.Point, p • w = 0 ∧
      ∀ v : C.toAffine.Point, p • v = 0 →
        ∃ z : GaussianInt, gaussianSmul z w = v := by
  obtain ⟨w, hw⟩ := prime_torsion_gaussian_cyclic p hp2
  refine ⟨w.1, w.2, ?_⟩
  intro v hv
  obtain ⟨a, b, hab⟩ := hw ⟨v, hv⟩
  let z : GaussianInt := ⟨(a.val : ℤ), (b.val : ℤ)⟩
  refine ⟨z, ?_⟩
  have hsmul (c : ZMod p) (u : T p) :
      ((c • u : T p) : C.toAffine.Point) = c.val • (u : C.toAffine.Point) := by
    calc
      ((c • u : T p) : C.toAffine.Point) =
          (((c.val : ZMod p) • u : T p) : C.toAffine.Point) := by
            rw [ZMod.natCast_zmod_val]
      _ = ((c.val • u : T p) : C.toAffine.Point) := by
            rw [Nat.cast_smul_eq_nsmul]
      _ = c.val • (u : C.toAffine.Point) := AddSubgroup.coe_nsmul _ _ _
  have hh := congrArg Subtype.val hab
  change ((a • w : T p) : C.toAffine.Point) +
    ((b • J p w : T p) : C.toAffine.Point) = v at hh
  rw [hsmul, hsmul] at hh
  change (a.val : ℤ) • w.1 + (b.val : ℤ) • cmEnd w.1 = v
  simpa only [natCast_zsmul] using hh

theorem odd_prime_power_gaussian_generator (hp2 : p ≠ 2) (k : ℕ) :
    ∃ w : C.toAffine.Point,
      p ^ (k + 1) • w = 0 ∧
      ∀ v : C.toAffine.Point, p ^ (k + 1) • v = 0 →
        ∃ z : GaussianInt, gaussianSmul z w = v := by
  obtain ⟨w₁, h₁, hgen⟩ := prime_torsion_gaussian_generator p hp2
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  have hsurj : Function.Surjective (fun v : C.toAffine.Point => p • v) := by
    have hC : C = NT0428OddBoundPrototype.C := by
      simpa only [NT0428OddBoundPrototype.C] using C_eq_literal
    have hh := NT0428OddBoundPrototype.actual_nsmul_surjective p
      (Fact.out : p.Prime).ne_zero
    rw [← hC] at hh
    exact hh
  obtain ⟨w, hw, _, hgenk⟩ :=
    NT0428PowerLift.power_generator p w₁ h₁ (by
      intro v hv
      obtain ⟨z, hz⟩ := hgen v hv
      exact ⟨z, hz⟩) hsurj k
  exact ⟨w, hw, hgenk⟩

#print axioms prime_torsion_gaussian_cyclic

end NT0428PrimeCyclic


namespace NT0428CRT

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem coprime_generator (a b : R) (hc : IsCoprime a b)
    (wa wb : M) (ha : a • wa = 0) (hb : b • wb = 0)
    (hga : ∀ x : M, a • x = 0 → ∃ z : R, z • wa = x)
    (hgb : ∀ x : M, b • x = 0 → ∃ z : R, z • wb = x) :
    (a * b) • (wa + wb) = 0 ∧
      ∀ x : M, (a * b) • x = 0 → ∃ z : R, z • (wa + wb) = x := by
  obtain ⟨u, v, huv⟩ := hc
  have hua : (u * a) • wa = 0 := by rw [mul_smul, ha, smul_zero]
  have hvb : (v * b) • wb = 0 := by rw [mul_smul, hb, smul_zero]
  have hva : (v * b) • wa = wa := by
    have hh := congrArg (fun r : R => r • wa) huv
    simpa only [add_smul, one_smul, hua, zero_add] using hh
  have hub : (u * a) • wb = wb := by
    have hh := congrArg (fun r : R => r • wb) huv
    simpa only [add_smul, one_smul, hvb, add_zero] using hh
  constructor
  · have haa : (a * b) • wa = 0 := by
      rw [mul_smul, smul_comm a b wa, ha, smul_zero]
    have hbb : (a * b) • wb = 0 := by
      rw [mul_smul, hb, smul_zero]
    rw [smul_add, haa, hbb, add_zero]
  · intro x hx
    let xa := (v * b) • x
    let xb := (u * a) • x
    have hxa : a • xa = 0 := by
      calc
        a • xa = (v * (a * b)) • x := by
          simp only [xa, ← mul_smul]
          congr 1
          ring
        _ = 0 := by rw [mul_smul, hx, smul_zero]
    have hxb : b • xb = 0 := by
      calc
        b • xb = (u * (a * b)) • x := by
          simp only [xb, ← mul_smul]
          congr 1
          ring
        _ = 0 := by rw [mul_smul, hx, smul_zero]
    obtain ⟨za, hza⟩ := hga xa hxa
    obtain ⟨zb, hzb⟩ := hgb xb hxb
    have hxsum : xa + xb = x := by
      change (v * b) • x + (u * a) • x = x
      rw [← add_smul, add_comm, huv, one_smul]
    have hzawa : (za * (v * b)) • wa = za • wa := by
      rw [mul_smul, hva]
    have hzawb : (za * (v * b)) • wb = 0 := by
      rw [mul_smul, hvb, smul_zero]
    have hzbwa : (zb * (u * a)) • wa = 0 := by
      rw [mul_smul, hua, smul_zero]
    have hzbwb : (zb * (u * a)) • wb = zb • wb := by
      rw [mul_smul, hub]
    refine ⟨za * (v * b) + zb * (u * a), ?_⟩
    rw [smul_add, add_smul, add_smul, hzawa, hzawb, hzbwa, hzbwb]
    simpa [hza, hzb] using hxsum

#print axioms coprime_generator

end NT0428CRT


namespace NT0428AllTorsionCyclic

open NT0428ActualCMEndomorphismAction

private def CyclicData (n : ℕ) : Prop :=
  ∃ w : C.toAffine.Point, n • w = 0 ∧
    ∀ v : C.toAffine.Point, n • v = 0 →
      ∃ z : GaussianInt, gaussianSmul z w = v

theorem all_nonzero_torsion_gaussian_generator (n : ℕ) (hn : n ≠ 0) :
    ∃ w : C.toAffine.Point, n • w = 0 ∧
      ∀ v : C.toAffine.Point, n • v = 0 →
        ∃ z : GaussianInt, gaussianSmul z w = v := by
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  have hall : ∀ m : ℕ, m = 0 ∨ CyclicData m := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk
      right
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      letI : Fact p.Prime := ⟨hp⟩
      by_cases hp2 : p = 2
      · subst p
        exact twoPower_torsion_generator j
      · exact NT0428PrimeCyclic.odd_prime_power_gaussian_generator p hp2 j
    · exact Or.inl rfl
    · right
      refine ⟨0, by simp, ?_⟩
      intro v hv
      have hv0 : v = 0 := by simpa using hv
      exact ⟨0, by simp [gaussianSmul, hv0]⟩
    · intro a b ha hb hab hga hgb
      right
      have hga' : CyclicData a := hga.resolve_left (by omega)
      have hgb' : CyclicData b := hgb.resolve_left (by omega)
      obtain ⟨wa, hwa, hga'⟩ := hga'
      obtain ⟨wb, hwb, hgb'⟩ := hgb'
      have hcR : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
        simpa only [map_natCast] using
          IsCoprime.map (Nat.Coprime.isCoprime hab)
            (Int.castRingHom GaussianInt)
      have hgaR : ∀ x : C.toAffine.Point, (a : GaussianInt) • x = 0 →
          ∃ z : GaussianInt, z • wa = x := by
        intro x hx
        exact hga' x (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
      have hgbR : ∀ x : C.toAffine.Point, (b : GaussianInt) • x = 0 →
          ∃ z : GaussianInt, z • wb = x := by
        intro x hx
        exact hgb' x (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
      obtain ⟨htor, hspan⟩ := NT0428CRT.coprime_generator
        (a : GaussianInt) (b : GaussianInt) hcR wa wb
        (by simpa only [Nat.cast_smul_eq_nsmul] using hwa)
        (by simpa only [Nat.cast_smul_eq_nsmul] using hwb)
        hgaR hgbR
      refine ⟨wa + wb, ?_, ?_⟩
      · simpa only [← Nat.cast_mul, Nat.cast_smul_eq_nsmul] using htor
      · intro x hx
        exact hspan x (by simpa only [← Nat.cast_mul, Nat.cast_smul_eq_nsmul] using hx)
  exact (hall n).resolve_left hn

theorem galois_actions_commute_on_all_torsion
    (n : ℕ) (hn : n ≠ 0)
    (σ τ : ℂ ≃+* ℂ)
    (hσI : σ Complex.I = Complex.I)
    (hτI : τ Complex.I = Complex.I)
    (P : C.toAffine.Point) (hP : n • P = 0) :
    galoisPoint σ (galoisPoint τ P) =
      galoisPoint τ (galoisPoint σ P) := by
  obtain ⟨g, hg, hcyc⟩ := all_nonzero_torsion_gaussian_generator n hn
  exact galois_comm_on_torsion_of_cyclic n g hg hcyc σ τ hσI hτI P hP

theorem all_nonzero_torsion_finite (n : ℕ) (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := C.toAffine.Point) n).ker := by
  have hall : ∀ m : ℕ, m = 0 ∨
      Finite (nsmulAddMonoidHom (α := C.toAffine.Point) m).ker := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk
      right
      by_cases hp2 : p = 2
      · subst p
        exact twoPower_torsion_finite k
      · have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
        have hC : C = NT0428OddBoundPrototype.C := by
          simpa only [NT0428OddBoundPrototype.C] using C_eq_literal
        have hfin := NT0428OddBoundPrototype.odd_torsion_finite
          (m := p ^ k) (pow_ne_zero _ hp.ne_zero) hodd
        change Finite (nsmulAddMonoidHom (α := C.toAffine.Point) (p ^ k)).ker
        rw [hC]
        exact hfin
    · exact Or.inl rfl
    · right
      have hsub : (nsmulAddMonoidHom (α := C.toAffine.Point) 1).ker = ⊥ := by
        ext P
        simp
      rw [hsub]
      infer_instance
    · intro a b ha hb hab hfa hfb
      right
      have hfa' := hfa.resolve_left (by omega)
      have hfb' := hfb.resolve_left (by omega)
      letI : Fintype (nsmulAddMonoidHom (α := C.toAffine.Point) a).ker :=
        Fintype.ofFinite _
      letI : Fintype (nsmulAddMonoidHom (α := C.toAffine.Point) b).ker :=
        Fintype.ofFinite _
      let f : (nsmulAddMonoidHom (α := C.toAffine.Point) (a * b)).ker →
          (nsmulAddMonoidHom (α := C.toAffine.Point) a).ker ×
          (nsmulAddMonoidHom (α := C.toAffine.Point) b).ker := fun x =>
        (⟨b • x.1, by
            have hx : (a * b) • x.1 = 0 := x.2
            change a • (b • x.1) = 0
            calc
              a • (b • x.1) = (b * a) • x.1 := by rw [← mul_nsmul]
              _ = (a * b) • x.1 := by rw [mul_comm]
              _ = 0 := hx⟩,
         ⟨a • x.1, by
            have hx : (a * b) • x.1 = 0 := x.2
            change b • (a • x.1) = 0
            rw [← mul_nsmul]
            exact hx⟩)
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        have ha' : b • x.1 = b • y.1 := congrArg (fun t => t.1.1) hxy
        have hb' : a • x.1 = a • y.1 := congrArg (fun t => t.2.1) hxy
        have hc : IsCoprime (a : ℤ) (b : ℤ) := hab.isCoprime
        obtain ⟨u, v, huv⟩ := hc
        have hh := congrArg (fun r : ℤ => r • (x.1 - y.1)) huv
        simp only [add_zsmul, one_zsmul, mul_zsmul] at hh
        have ha0 : (a : ℤ) • (x.1 - y.1) = 0 := by
          simpa only [zsmul_sub, natCast_zsmul, sub_eq_zero] using hb'
        have hb0 : (b : ℤ) • (x.1 - y.1) = 0 := by
          simpa only [zsmul_sub, natCast_zsmul, sub_eq_zero] using ha'
        rw [ha0, hb0] at hh
        have hsub : x.1 - y.1 = 0 := by
          have hz : u • (0 : C.toAffine.Point) + v • 0 = 0 := by
            simp only [zsmul_zero, add_zero]
          exact hh.symm.trans hz
        exact sub_eq_zero.mp hsub
      exact Finite.of_injective f hf
  exact (hall n).resolve_left hn

#print axioms all_nonzero_torsion_gaussian_generator
#print axioms galois_actions_commute_on_all_torsion
#print axioms all_nonzero_torsion_finite

end NT0428AllTorsionCyclic


set_option maxHeartbeats 1000000

namespace NT0428AlgebraicCoords

open NT0428ActualCMEndomorphismAction
open WeierstrassCurve WeierstrassCurve.Affine
open Polynomial

private instance : C.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [C_eq_literal, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem torsion_x_algebraic (n : ℕ) (hn : n ≠ 0)
    {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    (htor : n • (Point.some x y h : C.toAffine.Point) = 0) :
    IsAlgebraic ℚ x := by
  have hψ : NT0213Closure.NT0213WardCurve.v C (n : ℤ) x y = 0 := by
    by_contra hψ
    obtain ⟨v, hv⟩ := C_has_y
      (NT0213Closure.NT0213WardCurve.wardX C (n : ℤ) x y)
    have hx := NT0213Closure.NT0213EndpointWard.nsmul_xRep_eq_of_wardX_eq
      C h hv hn hψ rfl
    rw [htor] at hx
    have hh := congrArg (fun f : Fin 2 → ℂ => f 1) hx
    simp [Point.xRep] at hh
  have heq : (C.ψ (n : ℤ)).evalEval x y = 0 := by
    simpa [NT0213Closure.NT0213WardCurve.v, Polynomial.evalEval] using hψ
  have hmk := WeierstrassCurve.Affine.CoordinateRing.mk_ψ C.toAffine (n : ℤ)
  have heval := congrArg (AdjoinRoot.evalEval h.1) hmk
  simp only [AdjoinRoot.evalEval_mk] at heval
  rw [heq] at heval
  by_cases hodd : Odd n
  · have hroot : (C.preΨ (n : ℤ)).IsRoot x := by
      have hneven : ¬Even (n : ℤ) := by
        have hodd' : Odd (n : ℤ) := by exact_mod_cast hodd
        exact Int.not_even_iff_odd.mpr hodd'
      simpa [Polynomial.IsRoot, WeierstrassCurve.Ψ, hneven,
        Polynomial.evalEval_C] using heval.symm
    have hqroot : (Cq.preΨ (n : ℤ)).map (algebraMap ℚ ℂ) |>.IsRoot x := by
      simpa [Polynomial.IsRoot, NT0428ActualCMEndomorphismAction.C,
        Cq.baseChange_preΨ,
        Polynomial.eval_map] using hroot
    have hqne : Cq.preΨ (n : ℤ) ≠ 0 := by
      apply Cq.preΨ_ne_zero
      exact_mod_cast hn
    exact ⟨Cq.preΨ (n : ℤ), hqne, by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hqroot⟩
  · have heven : Even (n : ℤ) := by
      have hevenNat : Even n := Nat.not_odd_iff_even.mp hodd
      exact_mod_cast hevenNat
    have hprod : (C.preΨ (n : ℤ)).eval x * (2 * y) = 0 := by
      simpa [WeierstrassCurve.Ψ, heven,
        Polynomial.evalEval_C, WeierstrassCurve.ψ₂,
        WeierstrassCurve.Affine.evalEval_polynomialY,
        C_eq_literal] using heval.symm
    rcases mul_eq_zero.mp hprod with hroot | hyzero
    · have hqroot : ((Cq.preΨ (n : ℤ)).map (algebraMap ℚ ℂ)).IsRoot x := by
        simpa [Polynomial.IsRoot, NT0428ActualCMEndomorphismAction.C,
          Cq.baseChange_preΨ,
          Polynomial.eval_map] using hroot
      have hqne : Cq.preΨ (n : ℤ) ≠ 0 := by
        apply Cq.preΨ_ne_zero
        exact_mod_cast hn
      exact ⟨Cq.preΨ (n : ℤ), hqne, by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hqroot⟩
    · have hy : y = 0 := by linear_combination hyzero / 2
      have heq : x ^ 3 + x = 0 := by
        have hh : y ^ 2 = x ^ 3 + x := by
          have he := h.1
          simp only [WeierstrassCurve.Affine.equation_iff', C_eq_literal] at he
          linear_combination he
        simpa [hy] using hh.symm
      refine ⟨Polynomial.X ^ 3 + Polynomial.X, ?_, ?_⟩
      · intro hh
        have hcoeff := congrArg (fun q : ℚ[X] => q.coeff 3) hh
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_zero] at hcoeff
        norm_num at hcoeff
      · simpa [Polynomial.aeval_def, Polynomial.eval_add,
          Polynomial.eval_pow] using heq

theorem torsion_y_algebraic (n : ℕ) (hn : n ≠ 0)
    {x y : ℂ} (h : C.toAffine.Nonsingular x y)
    (htor : n • (Point.some x y h : C.toAffine.Point) = 0) :
    IsAlgebraic ℚ y := by
  have hx := torsion_x_algebraic n hn h htor
  have heq : y ^ 2 = x ^ 3 + x := by
    have hh := h.1
    simp only [WeierstrassCurve.Affine.equation_iff', C_eq_literal] at hh
    linear_combination hh
  apply IsAlgebraic.of_pow (by norm_num : 0 < 2)
  rw [heq]
  exact (hx.pow 3).add hx

#print axioms torsion_x_algebraic
#print axioms torsion_y_algebraic

end NT0428AlgebraicCoords


namespace NT0428NormalFieldRoot

open Polynomial

/-- Normality from stability under embeddings into an algebraically closed
ambient field. No algebraicity assumption on the ambient extension is needed. -/
theorem normal_of_embedding_stability
    {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (E : IntermediateField F L) [FiniteDimensional F E]
    (hstable : ∀ f : E →ₐ[F] L, ∀ x : E, f x ∈ E) :
    Normal F E := by
  apply normal_iff.mpr
  intro x
  have hx : IsIntegral F x := IsIntegral.of_finite F x
  refine ⟨hx, ?_⟩
  have hs : ((minpoly F x).map (algebraMap F L)).Splits := IsAlgClosed.splits _
  have hs' : (((minpoly F x).map (algebraMap F E)).map E.val.toRingHom).Splits := by
    simpa only [Polynomial.map_map, IsScalarTower.algebraMap_eq F E L] using hs
  apply Splits.of_splits_map E.val.toRingHom hs'
  intro a ha
  have haroot : aeval a (minpoly F x) = 0 := by
    have har : (((minpoly F x).map (algebraMap F E)).map E.val.toRingHom).IsRoot a :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero (Polynomial.map_ne_zero
        (minpoly.ne_zero hx)))).mp ha
    simpa only [Polynomial.IsRoot, Polynomial.map_map,
      E.val.comp_algebraMap, Polynomial.eval_map, Polynomial.aeval_def] using har
  obtain ⟨f, hfa⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun z => ⟨IsIntegral.of_finite F z, IsAlgClosed.splits _⟩) haroot
  exact ⟨⟨a, hfa ▸ hstable f x⟩, rfl⟩

/-- A finite algebraic generator set stable under all embeddings of its
adjoin defines a finite normal extension in an algebraically closed field. -/
theorem finite_normal_adjoin_of_generator_embedding_stability
    {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (S : Set L) (hfin : S.Finite) (hint : ∀ x ∈ S, IsIntegral F x)
    (hstable : ∀ f : IntermediateField.adjoin F S →ₐ[F] L,
      ∀ x (hx : x ∈ S), f ⟨x, IntermediateField.subset_adjoin F S hx⟩ ∈ S) :
    FiniteDimensional F (IntermediateField.adjoin F S) ∧
      Normal F (IntermediateField.adjoin F S) := by
  letI : Finite S := hfin.to_subtype
  letI : FiniteDimensional F (IntermediateField.adjoin F S) :=
    IntermediateField.finiteDimensional_adjoin hint
  refine ⟨inferInstance, normal_of_embedding_stability _ ?_⟩
  intro f x
  rcases x with ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin F S (hstable f x hx)
  | algebraMap x =>
      change f (algebraMap F (IntermediateField.adjoin F S) x) ∈ _
      rw [f.commutes]
      exact (IntermediateField.adjoin F S).algebraMap_mem x
  | add x y hx hy ihx ihy =>
      change f (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _
      rw [map_add]
      exact (IntermediateField.adjoin F S).add_mem ihx ihy
  | inv x hx ihx =>
      change f (⟨x, hx⟩⁻¹) ∈ _
      rw [map_inv₀]
      exact (IntermediateField.adjoin F S).inv_mem ihx
  | mul x y hx hy ihx ihy =>
      change f (⟨x, hx⟩ * ⟨y, hy⟩) ∈ _
      rw [map_mul]
      exact (IntermediateField.adjoin F S).mul_mem ihx ihy

#print axioms finite_normal_adjoin_of_generator_embedding_stability

#print axioms normal_of_embedding_stability

end NT0428NormalFieldRoot


set_option maxHeartbeats 1000000

namespace NT0428FieldBridge

open NT0428ActualCMEndomorphismAction
open WeierstrassCurve WeierstrassCurve.Affine

noncomputable def torsionCoords (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ (x y : ℂ) (h : C.toAffine.Nonsingular x y),
    n • (Point.some x y h) = (0 : C.toAffine.Point) ∧ (z = x ∨ z = y)}

noncomputable def Qi : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

noncomputable def K (n : ℕ) : IntermediateField Qi ℂ :=
  IntermediateField.adjoin Qi (torsionCoords n)

private def pointX : C.toAffine.Point → ℂ
  | .zero => 0
  | .some x _ _ => x

private def pointY : C.toAffine.Point → ℂ
  | .zero => 0
  | .some _ y _ => y

theorem torsionCoords_finite (n : ℕ) (hn : n ≠ 0) :
    (torsionCoords n).Finite := by
  let T := {P : C.toAffine.Point // n • P = 0}
  letI : Finite T := by
    change Finite (nsmulAddMonoidHom (α := C.toAffine.Point) n).ker
    exact NT0428AllTorsionCyclic.all_nonzero_torsion_finite n hn
  have hsub : torsionCoords n ⊆
      Set.range (fun P : T => pointX P.1) ∪
        Set.range (fun P : T => pointY P.1) := by
    intro z hz
    rcases hz with ⟨x, y, h, htor, hzx | hzy⟩
    · subst z
      exact Or.inl ⟨⟨Point.some x y h, htor⟩, rfl⟩
    · subst z
      exact Or.inr ⟨⟨Point.some x y h, htor⟩, rfl⟩
  exact (Set.finite_range (fun P : T => pointX P.1) |>.union
    (Set.finite_range (fun P : T => pointY P.1))).subset hsub

theorem torsionCoords_integral (n : ℕ) (hn : n ≠ 0)
    (z : ℂ) (hz : z ∈ torsionCoords n) : IsIntegral Qi z := by
  rcases hz with ⟨x, y, h, htor, rfl | rfl⟩
  · exact IsIntegral.tower_top
      (NT0428AlgebraicCoords.torsion_x_algebraic n hn h htor).isIntegral
  · exact IsIntegral.tower_top
      (NT0428AlgebraicCoords.torsion_y_algebraic n hn h htor).isIntegral

theorem torsionCoords_embedding_stable (n : ℕ)
    (f : K n →ₐ[Qi] ℂ) (z : ℂ) (hz : z ∈ torsionCoords n) :
    f ⟨z, IntermediateField.subset_adjoin Qi (torsionCoords n) hz⟩ ∈
      torsionCoords n := by
  rcases hz with ⟨x, y, h, htor, hcoord⟩
  have hx : x ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
    ⟨x, y, h, htor, Or.inl rfl⟩
  have hy : y ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
    ⟨x, y, h, htor, Or.inr rfl⟩
  let xK : K n := ⟨x, hx⟩
  let yK : K n := ⟨y, hy⟩
  have hK : (Cq.baseChange (K n)).toAffine.Nonsingular xK yK := by
    exact ((Cq.toAffine.baseChange_nonsingular xK yK
      (f := Algebra.ofId (K n) ℂ) Subtype.val_injective).mp h)
  let PK : (Cq.baseChange (K n)).toAffine.Point := Point.some xK yK hK
  have hmap : Point.map (Algebra.ofId (K n) ℂ) PK =
      (Point.some x y h : C.toAffine.Point) := by
    rfl
  have htorK : n • PK = 0 := by
    apply Point.map_injective (f := Algebra.ofId (K n) ℂ)
    simpa only [map_nsmul, hmap, map_zero] using htor
  have htorf : n • Point.map (f.restrictScalars ℚ) PK = 0 := by
    rw [← map_nsmul, htorK, map_zero]
  have hsome : Point.map (f.restrictScalars ℚ) PK =
      Point.some (f xK) (f yK)
        ((Cq.toAffine.baseChange_nonsingular xK yK
          (f := f.restrictScalars ℚ) f.injective).mpr hK) := rfl
  rw [hsome] at htorf
  rcases hcoord with rfl | rfl
  · exact ⟨f xK, f yK, _, htorf, Or.inl rfl⟩
  · exact ⟨f xK, f yK, _, htorf, Or.inr rfl⟩

theorem finite_normal_K (n : ℕ) (hn : n ≠ 0) :
    FiniteDimensional Qi (K n) ∧ Normal Qi (K n) := by
  exact NT0428NormalFieldRoot.finite_normal_adjoin_of_generator_embedding_stability
    (torsionCoords n) (torsionCoords_finite n hn)
    (torsionCoords_integral n hn) (torsionCoords_embedding_stable n)

theorem isGalois_K (n : ℕ) (hn : n ≠ 0) : IsGalois Qi (K n) := by
  letI : Normal Qi (K n) := (finite_normal_K n hn).2
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

theorem I_mem_Qi : Complex.I ∈ Qi :=
  IntermediateField.subset_adjoin ℚ {Complex.I} (Set.mem_singleton _)

theorem I_mem_K (n : ℕ) : Complex.I ∈ K n := by
  exact (K n).algebraMap_mem (⟨Complex.I, I_mem_Qi⟩ : Qi)

theorem aut_fixes_I (n : ℕ) (σ : K n ≃ₐ[Qi] K n) :
    σ (⟨Complex.I, I_mem_K n⟩ : K n) = ⟨Complex.I, I_mem_K n⟩ := by
  have h : (⟨Complex.I, I_mem_K n⟩ : K n) =
      algebraMap Qi (K n) ⟨Complex.I, I_mem_Qi⟩ := rfl
  rw [h, σ.commutes]

private noncomputable def autPoint (n : ℕ) (σ : K n ≃ₐ[Qi] K n) :
    (Cq.baseChange (K n)).toAffine.Point →+
      (Cq.baseChange (K n)).toAffine.Point :=
  Point.map (σ.restrictScalars ℚ).toAlgHom

private theorem autPoint_some (n : ℕ) (σ : K n ≃ₐ[Qi] K n)
    {x y : K n} (h : (Cq.baseChange (K n)).toAffine.Nonsingular x y) :
    autPoint n σ (.some x y h) =
      .some (σ x) (σ y)
        ((Cq.toAffine.baseChange_nonsingular x y
          (f := (σ.restrictScalars ℚ).toAlgHom) σ.injective).mpr h) := rfl

private noncomputable def incPoint (n : ℕ) :
    (Cq.baseChange (K n)).toAffine.Point →+ C.toAffine.Point :=
  Point.map (Algebra.ofId (K n) ℂ)

private theorem incPoint_injective (n : ℕ) : Function.Injective (incPoint n) :=
  Point.map_injective (f := Algebra.ofId (K n) ℂ)

private noncomputable def cmPointK (n : ℕ) :
    (Cq.baseChange (K n)).toAffine.Point →
      (Cq.baseChange (K n)).toAffine.Point
  | .zero => .zero
  | .some x y h =>
      .some (-x) ((⟨Complex.I, I_mem_K n⟩ : K n) * y) (by
        have hC : C.toAffine.Nonsingular (x : ℂ) (y : ℂ) :=
          ((Cq.toAffine.baseChange_nonsingular x y
            (f := Algebra.ofId (K n) ℂ) Subtype.val_injective).mpr h)
        have hCM := by
          exact NT0428ActualCMEndomorphismAction.cmPoint_some hC
        have hN : C.toAffine.Nonsingular (-(x : ℂ)) (Complex.I * (y : ℂ)) := by
          exact NT0428ActualCMEndomorphismAction.cm_nonsingular hC
        exact ((Cq.toAffine.baseChange_nonsingular
          (-x) ((⟨Complex.I, I_mem_K n⟩ : K n) * y)
          (f := Algebra.ofId (K n) ℂ) Subtype.val_injective).mp hN))

private theorem inc_cmPointK (n : ℕ)
    (P : (Cq.baseChange (K n)).toAffine.Point) :
    incPoint n (cmPointK n P) = cmEnd (incPoint n P) := by
  cases P with
  | zero => rfl
  | some x y h => rfl

private noncomputable def cmEndK (n : ℕ) :
    (Cq.baseChange (K n)).toAffine.Point →+
      (Cq.baseChange (K n)).toAffine.Point where
  toFun := cmPointK n
  map_zero' := rfl
  map_add' P Q := by
    apply incPoint_injective n
    simp only [map_add, inc_cmPointK]

private theorem autPoint_cm_comm (n : ℕ) (σ : K n ≃ₐ[Qi] K n)
    (P : (Cq.baseChange (K n)).toAffine.Point) :
    autPoint n σ (cmEndK n P) = cmEndK n (autPoint n σ P) := by
  cases P with
  | zero => rfl
  | some x y h =>
      change Point.some (σ (-x)) (σ ((⟨Complex.I, I_mem_K n⟩ : K n) * y)) _ =
        Point.some (-(σ x)) ((⟨Complex.I, I_mem_K n⟩ : K n) * σ y) _
      congr 1
      · exact map_neg σ x
      · rw [map_mul, aut_fixes_I]

private noncomputable def liftTorsionPoint (n : ℕ) :
    {P : C.toAffine.Point // n • P = 0} →
      (Cq.baseChange (K n)).toAffine.Point
  | ⟨.zero, _⟩ => .zero
  | ⟨.some x y h, htor⟩ =>
      let hx : x ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
        ⟨x, y, h, htor, Or.inl rfl⟩
      let hy : y ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
        ⟨x, y, h, htor, Or.inr rfl⟩
      let xK : K n := ⟨x, hx⟩
      let yK : K n := ⟨y, hy⟩
      .some xK yK ((Cq.toAffine.baseChange_nonsingular xK yK
        (f := Algebra.ofId (K n) ℂ) Subtype.val_injective).mp h)

private theorem inc_liftTorsionPoint (n : ℕ)
    (P : {P : C.toAffine.Point // n • P = 0}) :
    incPoint n (liftTorsionPoint n P) = P.1 := by
  rcases P with ⟨_ | ⟨x, y, h⟩, htor⟩ <;> rfl

private theorem liftTorsionPoint_torsion (n : ℕ)
    (P : {P : C.toAffine.Point // n • P = 0}) :
    n • liftTorsionPoint n P = 0 := by
  apply incPoint_injective n
  simpa only [map_nsmul, inc_liftTorsionPoint, map_zero] using P.2

private theorem liftTorsionPoint_surjective_on_torsion (n : ℕ)
    (P : (Cq.baseChange (K n)).toAffine.Point)
    (hinc : n • incPoint n P = 0) :
    liftTorsionPoint n ⟨incPoint n P, hinc⟩ = P := by
  apply incPoint_injective n
  simp only [inc_liftTorsionPoint]

private noncomputable def gaussianSmulK (n : ℕ) (z : GaussianInt)
    (P : (Cq.baseChange (K n)).toAffine.Point) :=
  z.re • P + z.im • cmEndK n P

private theorem inc_gaussianSmulK (n : ℕ) (z : GaussianInt)
    (P : (Cq.baseChange (K n)).toAffine.Point) :
    incPoint n (gaussianSmulK n z P) = gaussianSmul z (incPoint n P) := by
  simp only [gaussianSmulK, gaussianSmul, map_add, map_zsmul]
  rw [show incPoint n (cmEndK n P) = cmEnd (incPoint n P) from inc_cmPointK n P]

private theorem aut_gaussianSmulK (n : ℕ) (σ : K n ≃ₐ[Qi] K n)
    (z : GaussianInt) (P : (Cq.baseChange (K n)).toAffine.Point) :
    autPoint n σ (gaussianSmulK n z P) =
      gaussianSmulK n z (autPoint n σ P) := by
  simp only [gaussianSmulK, map_add, map_zsmul, autPoint_cm_comm]

private theorem gaussianSmulK_comm (n : ℕ) (a b : GaussianInt)
    (P : (Cq.baseChange (K n)).toAffine.Point) :
    gaussianSmulK n a (gaussianSmulK n b P) =
      gaussianSmulK n b (gaussianSmulK n a P) := by
  apply incPoint_injective n
  simp only [inc_gaussianSmulK]
  letI : Module GaussianInt C.toAffine.Point := gaussianModule
  change a • (b • incPoint n P) = b • (a • incPoint n P)
  exact smul_comm a b _

private theorem torsion_K_cyclic (n : ℕ) (hn : n ≠ 0) :
    ∃ g : (Cq.baseChange (K n)).toAffine.Point,
      n • g = 0 ∧
      ∀ P : (Cq.baseChange (K n)).toAffine.Point, n • P = 0 →
        ∃ z : GaussianInt, gaussianSmulK n z g = P := by
  obtain ⟨g, hg, hspan⟩ :=
    NT0428AllTorsionCyclic.all_nonzero_torsion_gaussian_generator n hn
  refine ⟨liftTorsionPoint n ⟨g, hg⟩,
    liftTorsionPoint_torsion n ⟨g, hg⟩, ?_⟩
  intro P hP
  have hinc : n • incPoint n P = 0 := by
    simpa only [map_nsmul, map_zero] using congrArg (incPoint n) hP
  obtain ⟨z, hz⟩ := hspan (incPoint n P) hinc
  refine ⟨z, ?_⟩
  apply incPoint_injective n
  simpa only [inc_gaussianSmulK, inc_liftTorsionPoint] using hz

private theorem autPoint_comm_on_torsion (n : ℕ) (hn : n ≠ 0)
    (σ τ : K n ≃ₐ[Qi] K n)
    (P : (Cq.baseChange (K n)).toAffine.Point) (hP : n • P = 0) :
    autPoint n σ (autPoint n τ P) =
      autPoint n τ (autPoint n σ P) := by
  obtain ⟨g, hg, hspan⟩ := torsion_K_cyclic n hn
  have hσtor : n • autPoint n σ g = 0 := by
    rw [← map_nsmul, hg, map_zero]
  have hτtor : n • autPoint n τ g = 0 := by
    rw [← map_nsmul, hg, map_zero]
  obtain ⟨a, ha⟩ := hspan _ hσtor
  obtain ⟨b, hb⟩ := hspan _ hτtor
  have hbase : autPoint n σ (autPoint n τ g) =
      autPoint n τ (autPoint n σ g) := by
    rw [← hb, ← ha, aut_gaussianSmulK, aut_gaussianSmulK]
    rw [← ha, ← hb]
    exact gaussianSmulK_comm n b a g
  obtain ⟨z, rfl⟩ := hspan P hP
  rw [aut_gaussianSmulK, aut_gaussianSmulK,
      aut_gaussianSmulK, aut_gaussianSmulK, hbase]

theorem gal_K_comm (n : ℕ) (hn : n ≠ 0)
    (σ τ : K n ≃ₐ[Qi] K n) : σ * τ = τ * σ := by
  apply AlgEquiv.ext
  intro x
  have heq : (σ.trans τ).toAlgHom = (τ.trans σ).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext Qi
    intro z hz
    rcases hz with ⟨u, v, h, htor, hcoord⟩
    have hu : u ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
      ⟨u, v, h, htor, Or.inl rfl⟩
    have hv : v ∈ K n := IntermediateField.subset_adjoin Qi (torsionCoords n)
      ⟨u, v, h, htor, Or.inr rfl⟩
    let uK : K n := ⟨u, hu⟩
    let vK : K n := ⟨v, hv⟩
    have hK : (Cq.baseChange (K n)).toAffine.Nonsingular uK vK :=
      ((Cq.toAffine.baseChange_nonsingular uK vK
        (f := Algebra.ofId (K n) ℂ) Subtype.val_injective).mp h)
    have htorK : n • (Point.some uK vK hK :
        (Cq.baseChange (K n)).toAffine.Point) = 0 := by
      apply incPoint_injective n
      simpa only [map_nsmul, map_zero] using htor
    have hcomm := autPoint_comm_on_torsion n hn σ τ
      (Point.some uK vK hK) htorK
    cases hcoord with
    | inl hz =>
      subst z
      have hx := congrArg (fun P : (Cq.baseChange (K n)).toAffine.Point =>
        P.xRep 0) hcomm
      have hx' : σ (τ uK) = τ (σ uK) := by
        simpa [autPoint_some, Point.xRep] using hx
      simpa [AlgEquiv.trans_apply, uK] using hx'.symm
    | inr hz =>
      subst z
      have hy := congrArg (fun P : (Cq.baseChange (K n)).toAffine.Point =>
        match P with | .zero => (0 : K n) | .some _ y _ => y) hcomm
      have hy' : σ (τ vK) = τ (σ vK) := by
        simpa [autPoint_some] using hy
      simpa [AlgEquiv.trans_apply, vK] using hy'.symm
  change σ (τ x) = τ (σ x)
  simpa [AlgEquiv.trans_apply] using
    (congrArg (fun f : K n →ₐ[Qi] K n => f x) heq).symm

theorem statement (n : ℕ) (hn : 1 ≤ n) :
    IsGalois Qi (K n) ∧ FiniteDimensional Qi (K n) ∧
      ∀ σ τ : K n ≃ₐ[Qi] K n, σ * τ = τ * σ := by
  have hn0 : n ≠ 0 := by omega
  exact ⟨isGalois_K n hn0, (finite_normal_K n hn0).1,
    gal_K_comm n hn0⟩

#print axioms torsionCoords_finite
#print axioms torsionCoords_integral
#print axioms torsionCoords_embedding_stable
#print axioms finite_normal_K
#print axioms isGalois_K
#print axioms gal_K_comm
#print axioms statement

end NT0428FieldBridge


set_option maxHeartbeats 1000000

namespace SilvermanTate_P236_thm_6_19
namespace P236_thm_6_19

open WeierstrassCurve

def C : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

noncomputable def torsionCoords (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ (x y : ℂ) (h : C.toAffine.Nonsingular x y),
    n • (WeierstrassCurve.Affine.Point.some x y h) =
      (0 : C.toAffine.Point) ∧ (z = x ∨ z = y)}

noncomputable def Qi : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

noncomputable def K (n : ℕ) : IntermediateField Qi ℂ :=
  IntermediateField.adjoin Qi (torsionCoords n)

private theorem C_eq : C = NT0428ActualCMEndomorphismAction.C := by
  exact NT0428ActualCMEndomorphismAction.C_eq_literal.symm

private theorem Qi_eq : Qi = NT0428FieldBridge.Qi := rfl

private theorem torsionCoords_eq (n : ℕ) :
    torsionCoords n = NT0428FieldBridge.torsionCoords n := by
  rw [torsionCoords, NT0428FieldBridge.torsionCoords, C_eq]

private theorem K_eq (n : ℕ) : K n = NT0428FieldBridge.K n := by
  unfold K NT0428FieldBridge.K
  change IntermediateField.adjoin (IntermediateField.adjoin ℚ {Complex.I})
      (torsionCoords n) =
    IntermediateField.adjoin (IntermediateField.adjoin ℚ {Complex.I})
      (NT0428FieldBridge.torsionCoords n)
  simpa only [torsionCoords_eq]

theorem statement (n : ℕ) (hn : 1 ≤ n) :
    IsGalois Qi (K n) ∧ FiniteDimensional Qi (K n) ∧
      ∀ σ τ : K n ≃ₐ[Qi] K n, σ * τ = τ * σ := by
  have h := NT0428FieldBridge.statement n hn
  change IsGalois NT0428FieldBridge.Qi (K n) ∧
    FiniteDimensional NT0428FieldBridge.Qi (K n) ∧
    ∀ σ τ : K n ≃ₐ[NT0428FieldBridge.Qi] K n, σ * τ = τ * σ
  rw [K_eq n]
  exact h

#print axioms statement

end P236_thm_6_19

end SilvermanTate_P236_thm_6_19
