import Mathlib
import Common.EllipticCurve.GaloisTorsion

/- The bounded-torsion proof blocks below are reused from
   `solutions/Greenberg_Ex_2_5.lean` (NT-0213). The elliptic divisibility
   sequence port retains the original attribution to Junyan Xu and
   David Kurniadi Angdinata in its source comments. -/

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
section

set_option autoImplicit false

namespace NT0213FiniteTorsion

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

noncomputable local instance : DecidableEq F := Classical.decEq F

/-- For a fixed x-coordinate, the Weierstrass equation is a nonzero quadratic
polynomial in the y-coordinate. -/
private theorem equationPolynomial_ne_zero (x : F) :
    W.toAffine.polynomial.map (evalRingHom x) ≠ 0 := by
  exact (W.toAffine.monic_polynomial.map (evalRingHom x)).ne_zero

/-- For a fixed x-coordinate there are only finitely many affine points of a
Weierstrass curve. -/
theorem finite_points_with_x (x : F) :
    Set.Finite {P : W.toAffine.Point | P.xRep 0 = x ∧ P.xRep 1 = 1} := by
  let ys : Set F := {y | (W.toAffine.polynomial.map (evalRingHom x)).IsRoot y}
  have hys : ys.Finite := finite_setOf_isRoot (equationPolynomial_ne_zero W x)
  let toY : {P : W.toAffine.Point | P.xRep 0 = x ∧ P.xRep 1 = 1} → F :=
    fun P => match P.1 with
      | .zero => 0
      | .some _ y _ => y
  have hmaps : Set.MapsTo toY Set.univ ys := by
    intro P _
    rcases P with ⟨P, hP⟩
    cases P with
    | zero => simp [WeierstrassCurve.Affine.Point.xRep] at hP
    | some u y h =>
      have hx : u = x := by
        simpa [WeierstrassCurve.Affine.Point.xRep] using hP.1
      subst u
      change (W.toAffine.polynomial.map (evalRingHom x)).IsRoot y
      change (W.toAffine.polynomial.map (evalRingHom x)).eval y = 0
      rw [eval_map]
      have heq : W.toAffine.Equation x y := h.left
      rw [Polynomial.eval₂_evalRingHom]
      exact heq
  have hinj : Function.Injective toY := by
    intro P Q heq
    apply Subtype.ext
    rcases P with ⟨P, hP⟩
    rcases Q with ⟨Q, hQ⟩
    cases P with
    | zero => simp [WeierstrassCurve.Affine.Point.xRep] at hP
    | some px py ph =>
      cases Q with
      | zero => simp [WeierstrassCurve.Affine.Point.xRep] at hQ
      | some qx qy qh =>
        simp only [toY] at heq
        have hx : px = qx := by
          have hpx : px = x := by
            simpa [WeierstrassCurve.Affine.Point.xRep] using hP.1
          have hqx : qx = x := by
            simpa [WeierstrassCurve.Affine.Point.xRep] using hQ.1
          exact hpx.trans hqx.symm
        subst qx
        subst qy
        rfl
  let toRoot : {P : W.toAffine.Point | P.xRep 0 = x ∧ P.xRep 1 = 1} → ys :=
    fun P => ⟨toY P, hmaps (Set.mem_univ P)⟩
  have htoRoot : Function.Injective toRoot := by
    intro P Q h
    apply hinj
    exact congrArg Subtype.val h
  letI : Finite ys := hys.to_subtype
  letI : Finite {P : W.toAffine.Point | P.xRep 0 = x ∧ P.xRep 1 = 1} :=
    Finite.of_injective toRoot htoRoot
  exact Set.finite_coe_iff.mp inferInstance

/-- Points whose finite x-coordinate belongs to a prescribed finite set form
 a finite set. The point at infinity is included. -/
theorem finite_points_over_finite_x {s : Set F} (hs : s.Finite) :
    Set.Finite {P : W.toAffine.Point |
      P = 0 ∨ (P.xRep 0 ∈ s ∧ P.xRep 1 = 1)} := by
  let t : Set W.toAffine.Point := {P | P = 0 ∨ (P.xRep 0 ∈ s ∧ P.xRep 1 = 1)}
  have ht : t ⊆ {0} ∪ ⋃ x ∈ s,
      {P : W.toAffine.Point | P.xRep 0 = x ∧ P.xRep 1 = 1} := by
    intro P hP
    rcases hP with rfl | ⟨hx, hone⟩
    · exact Set.mem_union_left _ (Set.mem_singleton 0)
    · exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨P.xRep 0,
        Set.mem_iUnion.2 ⟨hx, ⟨rfl, hone⟩⟩⟩)
  apply (Set.finite_singleton 0).union
    (hs.biUnion fun x _ => finite_points_with_x W x) |>.subset ht

/-- If every nonzero point in a set has x-coordinate among the roots of one
nonzero polynomial, the set is finite. This is the finite-root endpoint needed
from the division-polynomial torsion criterion. -/
theorem finite_of_x_isRoot {S : Set W.toAffine.Point} (f : F[X]) (hf : f ≠ 0)
    (hroot : ∀ P ∈ S, P ≠ 0 → f.IsRoot (P.xRep 0)) : S.Finite := by
  let roots : Set F := {x | f.IsRoot x}
  have hroots : roots.Finite := finite_setOf_isRoot hf
  apply (finite_points_over_finite_x W hroots).subset
  intro P hP
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · refine Or.inr ⟨hroot P hP hP0, ?_⟩
    cases P with
    | zero => exact (hP0 rfl).elim
    | some => simp [WeierstrassCurve.Affine.Point.xRep]

/-- A concrete bounded torsion layer is finite as soon as a nonzero polynomial
vanishes on the x-coordinate of each nonzero torsion point. -/
theorem finite_torsionBy_of_division_polynomial
    (m : ℕ) (f : F[X]) (hf : f ≠ 0)
    (hroot : ∀ P : W.toAffine.Point, m • P = 0 → P ≠ 0 →
      f.IsRoot (P.xRep 0)) :
    Finite (LeanNTBench.EllipticCurve.torsionBy (K := F) (Kbar := F) W m) := by
  let S : Set W.toAffine.Point := {P | m • P = 0}
  have hS : S.Finite := finite_of_x_isRoot W f hf (by
    intro P hP hP0
    exact hroot P hP hP0)
  exact hS.to_subtype

/-- The direct adapter for Mathlib's squared division polynomial. In
characteristic zero its leading coefficient is nonzero at every positive
index. -/
theorem finite_torsionBy_of_psiSq [CharZero F]
    (m : ℕ) (hm : m ≠ 0)
    (hroot : ∀ P : W.toAffine.Point, m • P = 0 → P ≠ 0 →
      (W.ΨSq (m : ℤ)).IsRoot (P.xRep 0)) :
    Finite (LeanNTBench.EllipticCurve.torsionBy (K := F) (Kbar := F) W m) := by
  apply finite_torsionBy_of_division_polynomial W m (W.ΨSq (m : ℤ))
    (W.ΨSq_ne_zero (by exact_mod_cast hm)) hroot

#print axioms finite_points_with_x
#print axioms finite_points_over_finite_x
#print axioms finite_of_x_isRoot
#print axioms finite_torsionBy_of_division_polynomial
#print axioms finite_torsionBy_of_psiSq

end NT0213FiniteTorsion
end

/-!
Inlined proof support from `.workspace/tmp/NT0213PortOldZSMulActual.lean`.
The EllipticCurves material retains its original attribution and license headers below.
-/
section

set_option autoImplicit false

namespace NT0213PortOldZSMulActual

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic]

noncomputable local instance : DecidableEq F := Classical.decEq F

/-- A nonzero affine point killed by `m` has a vanishing division polynomial
at some positive index at most `m`.  This is the part of the dormant generic
`zsmul_eq_smulEval` proof needed for bounded torsion finiteness. -/
theorem exists_psi_zero_of_nsmul_eq_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) {m : ℕ} (hm : m ≠ 0)
    (htor : m • Point.some x y h = 0) :
    ∃ k ∈ Finset.Icc 1 m,
      (W.ψ (k : ℤ)).evalEval x y = 0 := by
  by_cases hm1 : m = 1
  · subst m
    simp only [one_nsmul] at htor
    exact (Point.some_ne_zero h htor).elim
  by_contra hn
  push Not at hn
  have hψ : ∀ k : ℕ, k ≠ 0 → k ≤ m →
      NT0213WardCurve.v W (k : ℤ) x y ≠ 0 := by
    intro k hk hkm
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    simpa [NT0213WardCurve.v, Polynomial.evalEval] using hn k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)
  have hm2 : 2 ≤ m := by omega
  have h₂ := hψ 2 (by norm_num) hm2
  have hbase := NT0213WardCurve.ward_two_nsmul_generic W h h₂
  obtain ⟨hv, hmul⟩ :=
    NT0213WardCurve.ward_nsmul_of_nonzero_upto W h m hψ h₂ hbase m hm le_rfl
  have hcast : (m : ℤ) • Point.some x y h = m • Point.some x y h := by
    exact natCast_zsmul (Point.some x y h) m
  rw [hcast, htor] at hmul
  exact Point.some_ne_zero _ hmul.symm

/-- The bounded product of squared division polynomials. -/
noncomputable def boundedPsiSq (m : ℕ) : F[X] :=
  ∏ k ∈ Finset.Icc 1 m, W.ΨSq (k : ℤ)

lemma boundedPsiSq_ne_zero {m : ℕ} : boundedPsiSq W m ≠ 0 := by
  simp only [boundedPsiSq, Finset.prod_ne_zero_iff]
  intro k hk
  apply W.ΨSq_ne_zero
  exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)

lemma psiSq_isRoot_of_psi_zero {x y : F}
    (h : W.toAffine.Nonsingular x y) (k : ℕ)
    (hψ : (W.ψ (k : ℤ)).evalEval x y = 0) :
    (W.ΨSq (k : ℤ)).IsRoot x := by
  have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
      (W.ψ (k : ℤ)) ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
        (C (W.ΨSq (k : ℤ))) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have he := congrArg (AdjoinRoot.evalEval h.1) hm
  simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C, hψ] at he
  simpa [Polynomial.IsRoot] using he.symm

/-- Every nonzero point in the `m` torsion layer has x coordinate among the
roots of one explicit nonzero polynomial. -/
theorem boundedPsiSq_isRoot_of_nsmul_eq_zero
    {m : ℕ} (hm : m ≠ 0) (P : W.toAffine.Point)
    (htor : m • P = 0) (hP : P ≠ 0) :
    (boundedPsiSq W m).IsRoot (P.xRep 0) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
      obtain ⟨k, hk, hψ⟩ := exists_psi_zero_of_nsmul_eq_zero W h hm htor
      have hr := psiSq_isRoot_of_psi_zero W h k hψ
      change (boundedPsiSq W m).eval x = 0
      simp only [boundedPsiSq, eval_prod]
      exact Finset.prod_eq_zero hk hr

/-- Every bounded torsion layer is finite in characteristic zero. -/
theorem finite_torsionBy (m : ℕ) (hm : m ≠ 0) :
    Finite (LeanNTBench.EllipticCurve.torsionBy
      (K := F) (Kbar := F) W m) := by
  apply NT0213FiniteTorsion.finite_torsionBy_of_division_polynomial W m
    (boundedPsiSq W m) (boundedPsiSq_ne_zero W)
  intro P htor hP
  exact boundedPsiSq_isRoot_of_nsmul_eq_zero W hm P htor hP

#print axioms exists_psi_zero_of_nsmul_eq_zero
#print axioms finite_torsionBy

end NT0213PortOldZSMulActual
end
noncomputable section
universe u v w
namespace NT0175CocycleAnyUniverse
variable {A : Type u} {B : Type v} {G : Type w} [AddCommGroup A] [AddCommGroup B] [Group G]
  [DistribMulAction G B] [Finite G]

noncomputable def quotMap (f : A →+ B) (m : ℤ) :
    A ⧸ (zsmulAddGroupHom (α := A) m).range →+
      B ⧸ (zsmulAddGroupHom (α := B) m).range :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp f) (by
      rintro _ ⟨a, rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      change (QuotientAddGroup.mk (f (m • a)) :
        B ⧸ (zsmulAddGroupHom (α := B) m).range) = 0
      rw [map_zsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨f a, rfl⟩)

@[simp] theorem quotMap_mk (f : A →+ B) (m : ℤ) (a : A) :
    quotMap f m (QuotientAddGroup.mk a) = QuotientAddGroup.mk (f a) :=
  QuotientAddGroup.lift_mk' _ _ _

/-- Finite torsion and fixed-point descent make the induced quotient kernel finite. -/
theorem finite_kernel
    (f : A →+ B) (m : ℤ)
    (hfixed : ∀ a : A, ∀ σ : G, σ • f a = f a)
    (hdesc : ∀ b : B, (∀ σ : G, σ • b = b) → ∃ a : A, f a = b)
    (hinj : Function.Injective f)
    [Finite (zsmulAddGroupHom (α := B) m).ker] :
    Finite (quotMap f m).ker := by
  classical
  let q := quotMap f m
  let T := (zsmulAddGroupHom (α := B) m).ker
  have hrep (c : q.ker) : ∃ b : B, f c.1.out = m • b := by
    have hc : q c.1 = 0 := c.2
    have he : (QuotientAddGroup.mk (f c.1.out) : B ⧸ (zsmulAddGroupHom (α := B) m).range) = 0 := by
      have hc' : q (QuotientAddGroup.mk c.1.out) = 0 := by
        change q (Quotient.mk'' c.1.out) = 0
        rw [Quotient.out_eq']; exact hc
      simpa only [q, quotMap_mk] using hc'
    obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff (N := (zsmulAddGroupHom (α := B) m).range) _).mp he
    exact ⟨b, hb.symm⟩
  choose b hb using hrep
  let code : q.ker → (G → T) := fun c σ => ⟨σ • b c - b c, by
    change m • (σ • b c - b c) = 0
    rw [smul_sub, smul_comm, ← hb c, hfixed, sub_self]⟩
  apply Finite.of_injective code
  intro c d he
  have hdiff : ∀ σ : G, σ • (b c - b d) = b c - b d := by
    intro σ
    have h := congrArg (fun v : G → T => (v σ : B)) he
    dsimp [code] at h
    rw [smul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    have h' := sub_eq_sub_iff_add_eq_add.mp h
    simpa only [add_comm] using h'
  obtain ⟨a, ha⟩ := hdesc (b c - b d) hdiff
  have hrepdiff : c.1.out - d.1.out = m • a := by
    apply hinj
    rw [map_sub, hb, hb, map_zsmul, ha, smul_sub]
  apply Subtype.ext
  rw [← Quotient.out_eq' c.1, ← Quotient.out_eq' d.1]
  apply QuotientAddGroup.eq.mpr
  refine ⟨-a, ?_⟩
  change m • (-a) = -c.1.out + d.1.out
  rw [smul_neg, ← hrepdiff]
  abel
end NT0175CocycleAnyUniverse
#print axioms NT0175CocycleAnyUniverse.finite_kernel

namespace NT0175FixedPoint

open WeierstrassCurve
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

  [FiniteDimensional K L] [IsGalois K L] (W : WeierstrassCurve K)

private noncomputable def incl : W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K L)

/-- Coordinatewise fixed-point descent for affine Weierstrass points. -/
theorem range_incl_iff_fixed (P : (W.baseChange L).toAffine.Point) :
    P ∈ (incl W).range ↔
      ∀ σ : L ≃ₐ[K] L,
        WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P = P := by
  constructor
  · rintro ⟨Q, rfl⟩ σ
    cases Q with
    | zero => rfl
    | some x y h =>
      change WeierstrassCurve.Affine.Point.some (σ (algebraMap K L x))
          (σ (algebraMap K L y)) _ =
          WeierstrassCurve.Affine.Point.some (algebraMap K L x)
            (algebraMap K L y) _
      simp only [σ.commutes]
  · intro hfixed
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      have hx : ∀ σ : L ≃ₐ[K] L, σ x = x := by
        intro σ
        have hs := hfixed σ
        exact (WeierstrassCurve.Affine.Point.some.inj hs).1
      have hy : ∀ σ : L ≃ₐ[K] L, σ y = y := by
        intro σ
        have hs := hfixed σ
        exact (WeierstrassCurve.Affine.Point.some.inj hs).2
      obtain ⟨x₀, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).2 hx
      obtain ⟨y₀, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).2 hy
      have h₀ : W.toAffine.Nonsingular x₀ y₀ :=
        (WeierstrassCurve.Affine.baseChange_nonsingular
          (W := W.toAffine) (S := K) (A := K) (B := L)
          (f := Algebra.ofId K L) (x := x₀) (y := y₀)
          (Algebra.ofId K L).injective).mp h
      exact ⟨.some x₀ y₀ h₀, rfl⟩

end NT0175FixedPoint

namespace NT0175Action2
open WeierstrassCurve
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] (W : WeierstrassCurve K)

private noncomputable def act (σ : L ≃ₐ[K] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L)

private theorem act_one (P : (W.baseChange L).toAffine.Point) :
    act W (1 : L ≃ₐ[K] L) P = P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

private theorem act_mul (σ τ : L ≃ₐ[K] L)
    (P : (W.baseChange L).toAffine.Point) :
    act W (σ * τ) P = act W σ (act W τ P) := by
  cases P with
  | zero => rfl
  | some x y h => rfl

noncomputable instance : DistribMulAction (L ≃ₐ[K] L)
    (W.baseChange L).toAffine.Point where
  smul σ := act W σ
  one_smul := act_one W
  mul_smul := act_mul W
  smul_zero σ := (act W σ).map_zero
  smul_add σ := (act W σ).map_add

end NT0175Action2

namespace GTM106Arith_Ch8_P208


set_option maxErrors 800
set_option maxHeartbeats 1000000

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## Notation and basic objects

`K` is a field (a number field where the book requires one) and `E = W` an
elliptic curve `W : WeierstrassCurve K` with `[W.IsElliptic]`.  We record the
group of `K`-rational points, the multiplication-by-`m` image `mE(K)`, and the
quotient `E(K)/mE(K)`. -/

section Setup

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- `E(K)`: the group of `K`-rational points of `E = W` (the nonsingular affine
points together with the point at infinity `O = 0`), an `AddCommGroup`. -/
abbrev PointK : Type _ := W.toAffine.Point

/-- `mE(K)`: the image of the multiplication-by-`m` endomorphism on `E(K)`. -/
noncomputable def mulImage (m : ℤ) : AddSubgroup (PointK W) :=
  (zsmulAddGroupHom (α := PointK W) m).range

/-- `E(K)/mE(K)`, the principal object of the weak Mordell–Weil theorem. -/
abbrev QuotMul (m : ℤ) : Type _ := PointK W ⧸ mulImage W m

end Setup

/-! ## §VIII.1 The Weak Mordell–Weil Theorem -/

private theorem finite_quotient_of_finite_torsion
    {K : Type*} [Field K] (W : WeierstrassCurve K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {m : ℤ}
    [Finite (zsmulAddGroupHom
      (α := (W.baseChange L).toAffine.Point) m).ker]
    (hL : Finite ((W.baseChange L).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (W.baseChange L).toAffine.Point) m).range)) :
    Finite (QuotMul W m) := by
  let f : W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K L)
  have hf : Function.Injective f :=
    WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId K L)
  have hfixed (a : W.toAffine.Point) (σ : L ≃ₐ[K] L) : σ • f a = f a := by
    change WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (f a) = f a
    exact (NT0175FixedPoint.range_incl_iff_fixed W (f a)).1 ⟨a, rfl⟩ σ
  have hdesc (b : (W.baseChange L).toAffine.Point)
      (hb : ∀ σ : L ≃ₐ[K] L, σ • b = b) :
      ∃ a : W.toAffine.Point, f a = b := by
    change ∀ σ : L ≃ₐ[K] L,
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) b = b at hb
    exact (NT0175FixedPoint.range_incl_iff_fixed W b).2 hb
  letI : Finite (NT0175CocycleAnyUniverse.quotMap f m).ker :=
    NT0175CocycleAnyUniverse.finite_kernel f m hfixed hdesc hf
  haveI : Finite (NT0175CocycleAnyUniverse.quotMap f m).range :=
    Finite.of_injective Subtype.val Subtype.val_injective
  change Finite (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) m).range)
  exact (AddMonoidHom.finite_iff_finite_ker_range
    (NT0175CocycleAnyUniverse.quotMap f m)).2 ⟨inferInstance, inferInstance⟩

/-- (P208, Lemma 1.1, **Weak Mordell–Weil Theorem** / reduction lemma).
*Let `L/K` be a finite Galois extension of number fields.  If `E(L)/mE(L)` is
finite, then `E(K)/mE(K)` is also finite.*

Here `E(L)` is the point group over the intermediate field `L` (a `K`-algebra,
with the curve base-changed), `mE(L)` is the image of multiplication by `m`, and
the quotient `E(K)/mE(K) = QuotMul W m` is the genuine cokernel of `[m]`.

FIDELITY (audit / correction): the chapter file's `lem_1_1_1` stated this for an
arbitrary `Field K` (no `NumberField K`), whereas the book's Lemma 1.1 is about a
finite Galois extension *of number fields*; we restore `[NumberField K]` so the
hypothesis matches the book exactly (`L`, being a finite extension of the number
field `K`, is then automatically a number field). The reviewed public target
omits `[W.IsElliptic]`, although Silverman VIII §1 states the Weak Mordell–Weil
Theorem for an elliptic curve `E/K` and immediately says that `E/K` and `m`
retain those hypotheses for the rest of the section, including Lemma 1.1.1.
Source: https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf
The only statement correction here is `[W.IsElliptic]`; the proof also covers
all integers `m`, so it leaves the reviewed target's broader integer scope. -/
theorem lem_1_1
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {m : ℤ}
    (hL : Finite ((W.baseChange L).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (W.baseChange L).toAffine.Point) m).range)) :
    Finite (QuotMul W m) := by
  let f : W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K L)
  have hf : Function.Injective f :=
    WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId K L)
  by_cases hm : m = 0
  · subst m
    have hrangeK : (zsmulAddGroupHom (α := W.toAffine.Point) (0 : ℤ)).range = ⊥ := by
      ext x
      simp [AddMonoidHom.mem_range, eq_comm]
    have hrangeL : (zsmulAddGroupHom (α := (W.baseChange L).toAffine.Point) (0 : ℤ)).range = ⊥ := by
      ext x
      simp [AddMonoidHom.mem_range, eq_comm]
    rw [hrangeL] at hL
    haveI : Finite (W.baseChange L).toAffine.Point :=
      Finite.of_equiv _ (QuotientAddGroup.quotientBot (G := (W.baseChange L).toAffine.Point)).toEquiv
    haveI : Finite W.toAffine.Point := Finite.of_injective f hf
    change Finite (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) (0 : ℤ)).range)
    rw [hrangeK]
    infer_instance
  · haveI : W.IsElliptic := by
      infer_instance
    haveI : (W.baseChange L).IsElliptic := inferInstance
    letI : CharZero L :=
      charZero_of_injective_algebraMap (algebraMap K L).injective
    haveI : Finite (zsmulAddGroupHom
        (α := (W.baseChange L).toAffine.Point) m).ker := by
      have hfin := NT0213PortOldZSMulActual.finite_torsionBy
        (W.baseChange L) m.natAbs (Int.natAbs_ne_zero.mpr hm)
      have hset : (zsmulAddGroupHom
          (α := (W.baseChange L).toAffine.Point) m).ker =
          (nsmulAddMonoidHom (α := (W.baseChange L).toAffine.Point) m.natAbs).ker := by
        ext P
        rcases Int.natAbs_eq m with h | h
        · rw [h]
          simp [AddMonoidHom.mem_ker]
        · rw [h]
          simp [AddMonoidHom.mem_ker, neg_zsmul]
      rw [hset]
      simpa only [LeanNTBench.EllipticCurve.torsionBy,
        AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] using hfin
    exact finite_quotient_of_finite_torsion W L hL

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P208

#print axioms GTM106Arith_Ch8_P208.GTM106.NumberTheoryBenchmark.Ch8.lem_1_1
