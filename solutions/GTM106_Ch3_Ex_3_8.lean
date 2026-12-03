/- @problem
id:          NT-0190
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Exercise 3.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:easy/GTM106_Ch3_Ex_3_8.lean
status:      in-review
targets:     ex_3_8_a, ex_3_8_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/200
upstream:
reviewed_by:
defects:
-/
/-
NT-0190 standalone verified solution (2026-10-20).

Assembled and inlined from the verified scratch chain `nt0190_*.lean` (plus the
NT0213 division-polynomial support it relies on) under `.workspace/tmp/`, so
that the only imports are Mathlib and the two Common modules used by the
statement authority file. Final targets are exactly the Bench statements
`ex_3_8_a` / `ex_3_8_b`; both depend only on [propext, Classical.choice,
Quot.sound] (see the `#print axioms` lines at the end of this file).
-/
import Mathlib
import Common.EllipticCurve.IsogenyDegree
import Common.EllipticCurve.ComplexUniformization

set_option autoImplicit false


/-! ===== inlined from `NT0213DivisionPoint.lean` ===== -/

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

/-! ===== inlined from `NEWNT0213WardSpecialization.lean` ===== -/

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

/-! ===== inlined from `NT0213_MultiplicationFiber.lean` ===== -/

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


end NT0213MultiplicationFiber

/-! ===== inlined from `NT0213ActualGeometricSurjectivity.lean` ===== -/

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


end NT0213ActualGeometricSurjectivity

/-! ===== inlined from `NT0213EDSApparitionActual.lean` ===== -/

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


end NT0213EDSApparitionActual

/-! ===== inlined from `NT0213EDSZeroMultiples.lean` ===== -/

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


end NT0213EDSZeroMultiples

/-! ===== inlined from `NT0213FirstPsiZeroTorsion.lean` ===== -/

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


end NT0213FirstPsiZeroTorsion

/-! ===== inlined from `NT0213EndpointWard.lean` ===== -/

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


end NT0213EndpointWard

/-! ===== inlined from `NT0213ActualMultiplicationWard2.lean` ===== -/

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

/-! ===== inlined from `NT0213FiniteTorsion.lean` ===== -/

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


end NT0213FiniteTorsion

/-! ===== inlined from `NT0213PortOldZSMulActual.lean` ===== -/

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


end NT0213PortOldZSMulActual

/-! ### Inlined from `Common.EllipticCurve.AffineEvaluation`,
`Common.EllipticCurve.GeometricPointExistence` and
`Common.EllipticCurve.FiniteZeroSet` — the only declarations from those
modules used below (they are not reachable from the two allowed Common
imports). -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (E : WeierstrassCurve K)

/-- Evaluation of the affine coordinate ring at a genuine point `(x,y)` of
the base-changed curve. The equation proof makes this descend through the
Weierstrass polynomial quotient. -/
noncomputable def coordinateRingEval (x y : Kbar)
    (hxy : (E.baseChange Kbar).toAffine.Equation x y) :
    (E.baseChange Kbar).toAffine.CoordinateRing →+* Kbar :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (RingHom.id Kbar) x) y (by
      have hh := hxy
      rw [WeierstrassCurve.Affine.Equation] at hh
      simpa [Polynomial.eval₂_eval₂RingHom_apply] using hh)

/-- Evaluation after quotienting the Weierstrass polynomial agrees with
ordinary two-variable polynomial evaluation. -/
theorem coordinateRingEval_mk (x y : Kbar)
    (hxy : (E.baseChange Kbar).toAffine.Equation x y)
    (g : Polynomial (Polynomial Kbar)) :
    coordinateRingEval E x y hxy
      (WeierstrassCurve.Affine.CoordinateRing.mk
        (E.baseChange Kbar).toAffine g) = g.evalEval x y := by
  simp [coordinateRingEval, Polynomial.eval₂_eval₂RingHom_apply]

/-- Evaluation of an affine regular function on geometric points. The point
at infinity is outside the affine chart and therefore has no value here. -/
noncomputable def evalAtGeometricPoint
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) :
    E⟮Kbar⟯ → Option Kbar
  | .zero => none
  | .some x y h => some (coordinateRingEval E x y h.1 f)

end LeanNTBench.EllipticCurve

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] (E : WeierstrassCurve K) [E.IsElliptic]

omit [E.IsElliptic] in
/-- Every geometric x-coordinate occurs on the elliptic curve over an
algebraically closed field. -/
theorem exists_geometric_point_with_x (x : Kbar) :
    ∃ y : Kbar, (E.baseChange Kbar).toAffine.Equation x y := by
  let W := (E.baseChange Kbar).toAffine
  let p : Polynomial Kbar := W.polynomial.map (Polynomial.evalRingHom x)
  have hpdeg : p.degree = 2 := by
    exact (W.monic_polynomial.degree_map (Polynomial.evalRingHom x)).trans
      W.degree_polynomial
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (by rw [hpdeg]; decide)
  refine ⟨y, ?_⟩
  change W.polynomial.evalEval x y = 0
  simpa [p, Polynomial.IsRoot, Polynomial.eval_map,
    Polynomial.eval₂_evalRingHom] using hy

omit [IsAlgClosed Kbar] [E.IsElliptic] in
/-- For a fixed x-coordinate, only finitely many y-coordinates lie on the
Weierstrass curve. -/
theorem finite_geometric_y_for_x (x : Kbar) :
    Set.Finite {y : Kbar | (E.baseChange Kbar).toAffine.Equation x y} := by
  let W := (E.baseChange Kbar).toAffine
  let p : Polynomial Kbar := W.polynomial.map (Polynomial.evalRingHom x)
  have hpdeg : p.degree = 2 := by
    exact (W.monic_polynomial.degree_map (Polynomial.evalRingHom x)).trans
      W.degree_polynomial
  have hp : p ≠ 0 := by
    intro hzero
    have := congrArg Polynomial.degree hzero
    simp [hpdeg] at this
  apply (Polynomial.finite_setOf_isRoot hp).subset
  intro y hy
  change W.polynomial.evalEval x y = 0 at hy
  simpa [p, Polynomial.IsRoot, Polynomial.eval_map,
    Polynomial.eval₂_evalRingHom] using hy

/-- Choose one geometric point over each x-coordinate. -/
noncomputable def pointWithX (x : Kbar) : E⟮Kbar⟯ :=
  let h := exists_geometric_point_with_x (Kbar := Kbar) E x
  WeierstrassCurve.Affine.Point.mk h.choose_spec

/-- Distinct x-coordinates give distinct geometric points. -/
theorem pointWithX_injective :
    Function.Injective (pointWithX (Kbar := Kbar) E) := by
  intro x x' h
  change WeierstrassCurve.Affine.Point.some x _ _ =
    WeierstrassCurve.Affine.Point.some x' _ _ at h
  exact (WeierstrassCurve.Affine.Point.some.inj h).1

noncomputable instance : Infinite (E⟮Kbar⟯) :=
  Infinite.of_injective (pointWithX (Kbar := Kbar) E)
    (pointWithX_injective (Kbar := Kbar) E)

end LeanNTBench.EllipticCurve

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]

omit [E.IsElliptic] in
/-- A zero of an affine regular function on the elliptic curve gives a root
of its polynomial norm at the same x-coordinate. -/
theorem norm_eval_zero_of_coordinate_eval_zero
    (x y : Kbar) (hxy : (E.baseChange Kbar).toAffine.Equation x y)
    (f : (E.baseChange Kbar).toAffine.CoordinateRing)
    (hzero : coordinateRingEval E x y hxy f = 0) :
    (Algebra.norm (Polynomial Kbar) f).eval x = 0 := by
  let W := (E.baseChange Kbar).toAffine
  obtain ⟨p, q, hpq⟩ :=
    WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq (W' := W) f
  have hval : p.eval x + q.eval x * y = 0 := by
    rw [← hpq] at hzero
    have hp : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W (Polynomial.C p)) =
        p.eval x := by
      simpa [W, Polynomial.evalEval_C] using
        coordinateRingEval_mk E x y hxy (Polynomial.C p)
    have hq : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W (Polynomial.C q)) =
        q.eval x := by
      simpa [W, Polynomial.evalEval_C] using
        coordinateRingEval_mk E x y hxy (Polynomial.C q)
    have hy : coordinateRingEval E x y hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) = y := by
      simpa [W] using coordinateRingEval_mk E x y hxy Polynomial.X
    simp only [WeierstrassCurve.Affine.CoordinateRing.smul,
      map_add, map_mul, mul_one] at hzero
    simpa only [hp, hq, hy] using hzero
  rw [← hpq, WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hcurve := (W.equation_iff x y).mp hxy
  have hpx : p.eval x = -(q.eval x * y) := by linear_combination hval
  rw [hpx]
  have hmul := congrArg (fun z : Kbar => (q.eval x) ^ 2 * z)
    (sub_eq_zero.mpr hcurve)
  convert hmul using 1 <;> ring

omit [E.IsElliptic] in
/-- A nonzero regular function can vanish only above finitely many affine
x-coordinates. -/
theorem finite_zero_x_coordinates
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    Set.Finite {x : Kbar | ∃ y : Kbar,
      ∃ hxy : (E.baseChange Kbar).toAffine.Equation x y,
        coordinateRingEval E x y hxy f = 0} := by
  let W := (E.baseChange Kbar).toAffine
  have hnorm : Algebra.norm (Polynomial Kbar) f ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis
      (WeierstrassCurve.Affine.CoordinateRing.basis W)).mpr hf
  apply (Polynomial.finite_setOf_isRoot hnorm).subset
  rintro x ⟨y, hxy, hzero⟩
  exact norm_eval_zero_of_coordinate_eval_zero E x y hxy f hzero

/-- Finite affine zero pairs of a nonzero regular function. -/
def affineZeroPairs
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) : Set (Kbar × Kbar) :=
  {xy | ∃ hxy : (E.baseChange Kbar).toAffine.Equation xy.1 xy.2,
    coordinateRingEval E xy.1 xy.2 hxy f = 0}

omit [E.IsElliptic] in
theorem finite_affineZeroPairs
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    (affineZeroPairs E f).Finite := by
  let Z := affineZeroPairs E f
  have hX : ((Prod.fst : Kbar × Kbar → Kbar) '' Z).Finite := by
    apply (finite_zero_x_coordinates E f hf).subset
    rintro x ⟨⟨x', y⟩, hz, rfl⟩
    exact ⟨y, hz⟩
  apply Set.Finite.of_finite_fibers (Prod.fst : Kbar × Kbar → Kbar) hX
  intro x hx
  let F := Z ∩ (Prod.fst : Kbar × Kbar → Kbar) ⁻¹' {x}
  have hY : ((Prod.snd : Kbar × Kbar → Kbar) '' F).Finite := by
    apply (finite_geometric_y_for_x (K := K) E x).subset
    rintro y ⟨⟨x', y'⟩, ⟨hz, hx'⟩, rfl⟩
    have hxx : x' = x := hx'
    rcases hz with ⟨hxy, _⟩
    exact hxx ▸ hxy
  apply Set.Finite.of_finite_fibers (Prod.snd : Kbar × Kbar → Kbar) hY
  intro y hy
  apply (Set.finite_singleton (x, y)).subset
  rintro ⟨x', y'⟩ ⟨⟨_, hx'⟩, hy'⟩
  change x' = x at hx'
  change y' = y at hy'
  simp [hx', hy']

/-- A nonzero affine regular function has finitely many zeros among the
geometric points of the curve. -/
theorem finite_zero_geometric_points
    (f : (E.baseChange Kbar).toAffine.CoordinateRing) (hf : f ≠ 0) :
    Set.Finite {P : E⟮Kbar⟯ | evalAtGeometricPoint E f P = some 0} := by
  classical
  let Z := affineZeroPairs E f
  let toPoint : Z → E⟮Kbar⟯ := fun z =>
    WeierstrassCurve.Affine.Point.mk (Classical.choose z.2)
  haveI : Finite Z := (finite_affineZeroPairs E f hf).to_subtype
  apply (Set.finite_range toPoint).subset
  intro P hP
  cases P with
  | zero => simp [evalAtGeometricPoint] at hP
  | some x y h =>
      have hz : coordinateRingEval E x y h.1 f = 0 := by
        simpa [evalAtGeometricPoint] using hP
      refine ⟨⟨(x, y), ⟨h.1, hz⟩⟩, ?_⟩
      simp [toPoint, WeierstrassCurve.Affine.Point.mk]

end LeanNTBench.EllipticCurve


/-! ===== inlined from `nt0190_pow_two_regular.lean` ===== -/

/-! Local homogeneous charts using the projective addition and duplication formulas
from Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula.
The explicit monomial certificates below expand those Mathlib definitions. -/

open LeanNTBench.EllipticCurve
open WeierstrassCurve
open Polynomial
open WeierstrassCurve.Projective
open scoped Classical WeierstrassCurve.Affine

set_option maxHeartbeats 1200000

namespace GTM106_Ch3_Ex_3_8

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (W : WeierstrassCurve K) [W.IsElliptic]

private noncomputable def addForms
    (F G : Fin 3 → MvPolynomial (Fin 3) K) :
    Fin 3 → MvPolynomial (Fin 3) K :=
  (W.baseChange (MvPolynomial (Fin 3) K)).toProjective.addXYZ F G

private noncomputable def doubleSubForms
    (F : Fin 3 → MvPolynomial (Fin 3) K) :
    Fin 3 → MvPolynomial (Fin 3) K :=
  (W.baseChange (MvPolynomial (Fin 3) K)).toProjective.dblXYZ F

private theorem doubleSubForms_eval (F : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) :
    evaluateForms (doubleSubForms W F) P =
      (W.baseChange Kbar).toProjective.dblXYZ (evaluateForms F P) := by
  funext i
  let f : MvPolynomial (Fin 3) K →+* Kbar :=
    MvPolynomial.eval₂Hom (algebraMap K Kbar) P
  have h := WeierstrassCurve.Projective.map_dblXYZ
    (W' := (W.baseChange (MvPolynomial (Fin 3) K)).toProjective)
    (f := f) (P := F)
  have hW : (W.baseChange (MvPolynomial (Fin 3) K)).map f = W.baseChange Kbar := by
    change W.map (f.comp (algebraMap K (MvPolynomial (Fin 3) K))) = W.map (algebraMap K Kbar)
    congr 1
    ext k
    simp [f]
  simpa [evaluateForms, doubleSubForms, f, hW] using (congrFun h.symm i)

private theorem addForms_eval (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) :
    evaluateForms (addForms W F G) P =
      (W.baseChange Kbar).toProjective.addXYZ (evaluateForms F P) (evaluateForms G P) := by
  funext i
  let f : MvPolynomial (Fin 3) K →+* Kbar :=
    MvPolynomial.eval₂Hom (algebraMap K Kbar) P
  have h := WeierstrassCurve.Projective.map_addXYZ
    (W' := (W.baseChange (MvPolynomial (Fin 3) K)).toProjective)
    (f := f) (P := F) (Q := G)
  have hW : (W.baseChange (MvPolynomial (Fin 3) K)).map f = W.baseChange Kbar := by
    change W.map (f.comp (algebraMap K (MvPolynomial (Fin 3) K))) = W.map (algebraMap K Kbar)
    congr 1
    ext k
    simp [f]
  simpa [evaluateForms, addForms, f, hW] using (congrFun h.symm i)

private theorem addForms_nonsingular (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar)
    (hF : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F P))
    (hG : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms G P))
    (hne : ¬ (evaluateForms F P) ≈ (evaluateForms G P)) :
    (W.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms (addForms W F G) P) := by
  rw [addForms_eval, ← WeierstrassCurve.Projective.add_of_not_equiv hne]
  exact WeierstrassCurve.Projective.nonsingular_add hF hG

private theorem addForms_point (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) (A B : W⟮Kbar⟯)
    (hF : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hG : (WeierstrassCurve.Projective.Point.fromAffine B).point =
      (⟦evaluateForms G P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hne : ¬ (evaluateForms F P) ≈ (evaluateForms G P)) :
    (WeierstrassCurve.Projective.Point.fromAffine (A + B)).point =
      (⟦evaluateForms (addForms W F G) P⟧ :
        WeierstrassCurve.Projective.PointClass Kbar) := by
  classical
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (W.baseChange Kbar).toProjective
  have hadd : WeierstrassCurve.Projective.Point.fromAffine (A + B) =
      WeierstrassCurve.Projective.Point.fromAffine A +
        WeierstrassCurve.Projective.Point.fromAffine B := by
    change e.symm (A + B) = e.symm A + e.symm B
    exact map_add e.symm A B
  rw [hadd, WeierstrassCurve.Projective.Point.add_point,
    hF, hG, WeierstrassCurve.Projective.addMap_eq,
    WeierstrassCurve.Projective.add_of_not_equiv hne, addForms_eval]

private theorem addForms_inputs_distinct (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) (A B : W⟮Kbar⟯)
    (hF : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hG : (WeierstrassCurve.Projective.Point.fromAffine B).point =
      (⟦evaluateForms G P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hAB : A ≠ B) :
    ¬ (evaluateForms F P) ≈ (evaluateForms G P) := by
  intro heq
  apply hAB
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (W.baseChange Kbar).toProjective
  apply e.symm.injective
  change WeierstrassCurve.Projective.Point.fromAffine A =
    WeierstrassCurve.Projective.Point.fromAffine B
  apply WeierstrassCurve.Projective.Point.ext
  rw [hF, hG]
  exact Quotient.eq.mpr heq

private theorem addForms_chart (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) (A B : W⟮Kbar⟯)
    (hF : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hG : (WeierstrassCurve.Projective.Point.fromAffine B).point =
      (⟦evaluateForms G P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hA : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F P))
    (hB : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms G P))
    (hAB : A ≠ B) :
    (W.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms (addForms W F G) P) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (A + B)).point =
      (⟦evaluateForms (addForms W F G) P⟧ :
        WeierstrassCurve.Projective.PointClass Kbar) := by
  have hne := addForms_inputs_distinct W F G P A B hF hG hAB
  exact ⟨addForms_nonsingular W F G P hA hB hne,
    addForms_point W F G P A B hF hG hne⟩

private theorem doubleSubForms_chart (F : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) (A : W⟮Kbar⟯)
    (hF : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hA : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F P)) :
    (W.baseChange Kbar).toProjective.Nonsingular
      (evaluateForms (doubleSubForms W F) P) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (A + A)).point =
      (⟦evaluateForms (doubleSubForms W F) P⟧ :
        WeierstrassCurve.Projective.PointClass Kbar) := by
  classical
  constructor
  · rw [doubleSubForms_eval, ← WeierstrassCurve.Projective.add_self]
    exact WeierstrassCurve.Projective.nonsingular_add hA hA
  · rw [doubleSubForms_eval, ← WeierstrassCurve.Projective.add_self]
    let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (W.baseChange Kbar).toProjective
    have hadd : WeierstrassCurve.Projective.Point.fromAffine (A + A) =
        WeierstrassCurve.Projective.Point.fromAffine A +
          WeierstrassCurve.Projective.Point.fromAffine A := by
      change e.symm (A + A) = e.symm A + e.symm A
      exact map_add e.symm A A
    rw [hadd, WeierstrassCurve.Projective.Point.add_point,
      hF, WeierstrassCurve.Projective.addMap_eq]

private theorem addOrDoubleForms_chart (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) (A B : W⟮Kbar⟯)
    (hF : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hG : (WeierstrassCurve.Projective.Point.fromAffine B).point =
      (⟦evaluateForms G P⟧ : WeierstrassCurve.Projective.PointClass Kbar))
    (hA : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F P))
    (hB : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms G P)) :
    ∃ H : Fin 3 → MvPolynomial (Fin 3) K,
      (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms H P) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A + B)).point =
        (⟦evaluateForms H P⟧ : WeierstrassCurve.Projective.PointClass Kbar) := by
  by_cases hAB : A = B
  · subst B
    exact ⟨doubleSubForms W F, doubleSubForms_chart W F P A hF hA⟩
  · exact ⟨addForms W F G, addForms_chart W F G P A B hF hG hA hB hAB⟩

private noncomputable def identityForms : Fin 3 → MvPolynomial (Fin 3) K :=
  fun i => MvPolynomial.X i

private theorem identityForms_eval (P : Fin 3 → Kbar) :
    evaluateForms (identityForms (K := K)) P = P := by
  funext i
  simp [evaluateForms, identityForms]

private theorem pointCoordinates_nonsingular (P : W⟮Kbar⟯) :
    (W.baseChange Kbar).toProjective.Nonsingular (pointCoordinates W P) := by
  cases P with
  | zero => exact WeierstrassCurve.Projective.nonsingular_zero
  | some x y h =>
      change (W.baseChange Kbar).toProjective.Nonsingular ![x, y, 1]
      exact (WeierstrassCurve.Projective.nonsingular_some ..).mpr h

private theorem pointCoordinates_fromAffine (P : W⟮Kbar⟯) :
    (WeierstrassCurve.Projective.Point.fromAffine P).point =
      (⟦pointCoordinates W P⟧ : WeierstrassCurve.Projective.PointClass Kbar) := by
  cases P with
  | zero => rfl
  | some x y h => rfl

private noncomputable def zeroForms : Fin 3 → MvPolynomial (Fin 3) K :=
  ![0, 1, 0]

private theorem zeroForms_eval (P : Fin 3 → Kbar) :
    evaluateForms (zeroForms (K := K)) P = ![0, 1, 0] := by
  funext i
  fin_cases i <;> simp [evaluateForms, zeroForms]

private theorem multiplication_pointwise_polynomial_chart (m : ℕ)
    (P : W⟮Kbar⟯) :
    ∃ F : Fin 3 → MvPolynomial (Fin 3) K,
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W P)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • P)).point =
        (⟦evaluateForms F (pointCoordinates W P)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
  induction m with
  | zero =>
      refine ⟨zeroForms (K := K), ?_, ?_⟩
      · rw [zeroForms_eval]
        exact WeierstrassCurve.Projective.nonsingular_zero
      · rw [zero_nsmul, zeroForms_eval,
          WeierstrassCurve.Projective.Point.fromAffine_zero]
        exact WeierstrassCurve.Projective.Point.zero_point
  | succ m ih =>
      rcases ih with ⟨F, hFns, hFpt⟩
      have hGpt : (WeierstrassCurve.Projective.Point.fromAffine P).point =
          (⟦evaluateForms (identityForms (K := K)) (pointCoordinates W P)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar) := by
        rw [identityForms_eval]
        exact pointCoordinates_fromAffine W P
      obtain ⟨H, hHns, hHpt⟩ := addOrDoubleForms_chart W F
        (identityForms (K := K)) (pointCoordinates W P) (m • P) P
        hFpt hGpt hFns (by
          rw [identityForms_eval]
          exact pointCoordinates_nonsingular W P)
      refine ⟨H, hHns, ?_⟩
      simpa [succ_nsmul] using hHpt

private noncomputable def xCrossOpen (F G : Fin 3 → MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K :=
  F 0 * G 2 - G 0 * F 2

private noncomputable def yCrossOpen (F G : Fin 3 → MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K :=
  F 1 * G 2 - G 1 * F 2

private theorem xCrossOpen_eval (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (algebraMap K Kbar) P (xCrossOpen F G) =
      (evaluateForms F P) 0 * (evaluateForms G P) 2 -
      (evaluateForms G P) 0 * (evaluateForms F P) 2 := by
  simp [xCrossOpen, evaluateForms]

private theorem yCrossOpen_eval (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (algebraMap K Kbar) P (yCrossOpen F G) =
      (evaluateForms F P) 1 * (evaluateForms G P) 2 -
      (evaluateForms G P) 1 * (evaluateForms F P) 2 := by
  simp [yCrossOpen, evaluateForms]

private theorem xCrossOpen_homogeneous (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (d e : ℕ) (hF : ∀ i, (F i).IsHomogeneous d)
    (hG : ∀ i, (G i).IsHomogeneous e) :
    (xCrossOpen F G).IsHomogeneous (d + e) :=
  ((hF 0).mul (hG 2)).sub (by simpa [add_comm] using (hG 0).mul (hF 2))

private theorem yCrossOpen_homogeneous (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (d e : ℕ) (hF : ∀ i, (F i).IsHomogeneous d)
    (hG : ∀ i, (G i).IsHomogeneous e) :
    (yCrossOpen F G).IsHomogeneous (d + e) :=
  ((hF 1).mul (hG 2)).sub (by simpa [add_comm] using (hG 1).mul (hF 2))

/-- The generic addition formula agrees on the whole basic open, not just at its centre. -/
private theorem addForms_on_crossOpen
    (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (u v : MvPolynomial (Fin 3) K) (A B : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hF : ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (hG : ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) v ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms G (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (B Q)).point =
        (⟦evaluateForms G (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q)
        (u * v * xCrossOpen F G) ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms (addForms W F G) (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q + B Q)).point =
        (⟦evaluateForms (addForms W F G) (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
  intro Q hQ
  simp only [MvPolynomial.eval₂_mul, mul_ne_zero_iff] at hQ
  obtain ⟨hFns, hFpt⟩ := hF Q hQ.1.1
  obtain ⟨hGns, hGpt⟩ := hG Q hQ.1.2
  have hne : ¬ evaluateForms F (pointCoordinates W Q) ≈
      evaluateForms G (pointCoordinates W Q) := by
    apply WeierstrassCurve.Projective.not_equiv_of_X_ne
    apply sub_ne_zero.mp
    simpa only [xCrossOpen_eval] using hQ.2
  exact ⟨addForms_nonsingular W F G _ hFns hGns hne,
    addForms_point W F G _ _ _ hFpt hGpt hne⟩

private theorem crossOpen_product_homogeneous
    (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (u v : MvPolynomial (Fin 3) K) (a b d e : ℕ)
    (hu : u.IsHomogeneous a) (hv : v.IsHomogeneous b)
    (hF : ∀ i, (F i).IsHomogeneous d) (hG : ∀ i, (G i).IsHomogeneous e) :
    (u * v * xCrossOpen F G).IsHomogeneous (a + b + (d + e)) :=
  (hu.mul hv).mul (xCrossOpen_homogeneous F G d e hF hG)

private theorem addX_forms_homogeneous
    (F G : Fin 3 → MvPolynomial (Fin 3) K) (d e : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (hG : ∀ i, (G i).IsHomogeneous e) :
    ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.addX F G).IsHomogeneous
      (2 * d + 2 * e) := by
  have h0 : ((-(F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (hF 0).neg using 1 <;> omega
  have h1 : (((G 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 1).pow 2 using 1 <;> omega
  have h2 : (((-(F 0)) * ((G 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h0).mul (h1) using 1 <;> omega
  have h3 : ((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h2).mul (hF 2) using 1 <;> omega
  have h4 : (((F 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 1).pow 2 using 1 <;> omega
  have h5 : (((G 0) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (hG 0).mul (h4) using 1 <;> omega
  have h6 : ((((G 0) * ((F 1) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h5).mul (hG 2) using 1 <;> omega
  have h7 : (((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h3).add (h6) using 1 <;> omega
  have h8 : ((2 * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (hF 0) using 1 <;> omega
  have h9 : (((2 * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h8).mul (hF 1) using 1 <;> omega
  have h10 : ((((2 * (F 0)) * (F 1)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h9).mul (hG 1) using 1 <;> omega
  have h11 : (((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h10).mul (hG 2) using 1 <;> omega
  have h12 : ((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h7).sub (h11) using 1 <;> omega
  have h13 : ((2 * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (hG 0) using 1 <;> omega
  have h14 : (((2 * (G 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h13).mul (hF 1) using 1 <;> omega
  have h15 : ((((2 * (G 0)) * (F 1)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h14).mul (hG 1) using 1 <;> omega
  have h16 : (((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h15).mul (hF 2) using 1 <;> omega
  have h17 : (((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h12).add (h16) using 1 <;> omega
  have h18 : (((F 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 0).pow 2 using 1 <;> omega
  have h19 : (((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (h18) using 1 <;> omega
  have h20 : ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h19).mul (hG 1) using 1 <;> omega
  have h21 : (((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h20).mul (hG 2) using 1 <;> omega
  have h22 : ((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h17).sub (h21) using 1 <;> omega
  have h23 : (((G 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 0).pow 2 using 1 <;> omega
  have h24 : (((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (h23) using 1 <;> omega
  have h25 : ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h24).mul (hF 1) using 1 <;> omega
  have h26 : (((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h25).mul (hF 2) using 1 <;> omega
  have h27 : (((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h22).add (h26) using 1 <;> omega
  have h28 : (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h18) using 1 <;> omega
  have h29 : ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h28).mul (hG 0) using 1 <;> omega
  have h30 : (((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h29).mul (hG 2) using 1 <;> omega
  have h31 : ((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h27).add (h30) using 1 <;> omega
  have h32 : (((MvPolynomial.C W.a₂) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (hF 0) using 1 <;> omega
  have h33 : ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h32).mul (h23) using 1 <;> omega
  have h34 : (((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h33).mul (hF 2) using 1 <;> omega
  have h35 : (((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h31).sub (h34) using 1 <;> omega
  have h36 : (((MvPolynomial.C W.a₃) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (hF 0) using 1 <;> omega
  have h37 : ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h36).mul (hF 1) using 1 <;> omega
  have h38 : (((G 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 2).pow 2 using 1 <;> omega
  have h39 : (((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h37).mul (h38) using 1 <;> omega
  have h40 : ((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h35).sub (h39) using 1 <;> omega
  have h41 : (((MvPolynomial.C W.a₃) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (hG 0) using 1 <;> omega
  have h42 : ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (h41).mul (hG 1) using 1 <;> omega
  have h43 : (((F 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 2).pow 2 using 1 <;> omega
  have h44 : (((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h42).mul (h43) using 1 <;> omega
  have h45 : (((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h40).add (h44) using 1 <;> omega
  have h46 : ((2 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h47 : (((2 * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (h46).mul (hF 0) using 1 <;> omega
  have h48 : ((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h47).mul (hG 1) using 1 <;> omega
  have h49 : (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h48).mul (hF 2) using 1 <;> omega
  have h50 : ((((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h49).mul (hG 2) using 1 <;> omega
  have h51 : ((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h45).sub (h50) using 1 <;> omega
  have h52 : (((2 * (MvPolynomial.C W.a₃)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (h46).mul (hG 0) using 1 <;> omega
  have h53 : ((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h52).mul (hF 1) using 1 <;> omega
  have h54 : (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h53).mul (hF 2) using 1 <;> omega
  have h55 : ((((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h54).mul (hG 2) using 1 <;> omega
  have h56 : (((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h51).add (h55) using 1 <;> omega
  have h57 : (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (h18) using 1 <;> omega
  have h58 : ((((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h57).mul (h38) using 1 <;> omega
  have h59 : ((((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) + (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h56).add (h58) using 1 <;> omega
  have h60 : (((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (h23) using 1 <;> omega
  have h61 : ((((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h60).mul (h43) using 1 <;> omega
  have h62 : (((((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) + (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2))) - (((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h59).sub (h61) using 1 <;> omega
  have h63 : ((3 * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h64 : (((3 * (MvPolynomial.C W.a₆)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (h63).mul (hF 0) using 1 <;> omega
  have h65 : ((((3 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h64).mul (hF 2) using 1 <;> omega
  have h66 : (((((3 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h65).mul (h38) using 1 <;> omega
  have h67 : ((((((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) + (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2))) - (((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h62).add (h66) using 1 <;> omega
  have h68 : (((3 * (MvPolynomial.C W.a₆)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (h63).mul (hG 0) using 1 <;> omega
  have h69 : ((((3 * (MvPolynomial.C W.a₆)) * (G 0)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h68).mul (h43) using 1 <;> omega
  have h70 : (((((3 * (MvPolynomial.C W.a₆)) * (G 0)) * ((F 2) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h69).mul (hG 2) using 1 <;> omega
  have h71 : (((((((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) + (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2))) - (((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 2)) * ((G 2) ^ 2))) - ((((3 * (MvPolynomial.C W.a₆)) * (G 0)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h67).sub (h70) using 1 <;> omega
  change (((((((((((((((((((-(F 0)) * ((G 1) ^ 2)) * (F 2)) + (((G 0) * ((F 1) ^ 2)) * (G 2))) - ((((2 * (F 0)) * (F 1)) * (G 1)) * (G 2))) + ((((2 * (G 0)) * (F 1)) * (G 1)) * (F 2))) - ((((MvPolynomial.C W.a₁) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₁) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 0)) * (G 2))) - ((((MvPolynomial.C W.a₂) * (F 0)) * ((G 0) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₃) * (F 0)) * (F 1)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₃)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₃)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) + (((MvPolynomial.C W.a₄) * ((F 0) ^ 2)) * ((G 2) ^ 2))) - (((MvPolynomial.C W.a₄) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 2)) * ((G 2) ^ 2))) - ((((3 * (MvPolynomial.C W.a₆)) * (G 0)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e)
  exact h71

private theorem addZ_forms_homogeneous
    (F G : Fin 3 → MvPolynomial (Fin 3) K) (d e : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (hG : ∀ i, (G i).IsHomogeneous e) :
    ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.addZ F G).IsHomogeneous
      (2 * d + 2 * e) := by
  have h0 : ((-3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).neg using 1 <;> omega
  have h1 : (((F 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 0).pow 2 using 1 <;> omega
  have h2 : (((-3) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h0).mul (h1) using 1 <;> omega
  have h3 : ((((-3) * ((F 0) ^ 2)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h2).mul (hG 0) using 1 <;> omega
  have h4 : (((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h3).mul (hG 2) using 1 <;> omega
  have h5 : ((3 * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (hF 0) using 1 <;> omega
  have h6 : (((G 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 0).pow 2 using 1 <;> omega
  have h7 : (((3 * (F 0)) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h5).mul (h6) using 1 <;> omega
  have h8 : ((((3 * (F 0)) * ((G 0) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h7).mul (hF 2) using 1 <;> omega
  have h9 : ((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h4).add (h8) using 1 <;> omega
  have h10 : (((F 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 1).pow 2 using 1 <;> omega
  have h11 : (((G 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 2).pow 2 using 1 <;> omega
  have h12 : ((((F 1) ^ 2) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h10).mul (h11) using 1 <;> omega
  have h13 : (((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h9).add (h12) using 1 <;> omega
  have h14 : (((G 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 1).pow 2 using 1 <;> omega
  have h15 : (((F 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 2).pow 2 using 1 <;> omega
  have h16 : ((((G 1) ^ 2) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h14).mul (h15) using 1 <;> omega
  have h17 : ((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h13).sub (h16) using 1 <;> omega
  have h18 : (((MvPolynomial.C W.a₁) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (hF 0) using 1 <;> omega
  have h19 : ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h18).mul (hF 1) using 1 <;> omega
  have h20 : (((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h19).mul (h11) using 1 <;> omega
  have h21 : (((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h17).add (h20) using 1 <;> omega
  have h22 : (((MvPolynomial.C W.a₁) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (hG 0) using 1 <;> omega
  have h23 : ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (h22).mul (hG 1) using 1 <;> omega
  have h24 : (((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h23).mul (h15) using 1 <;> omega
  have h25 : ((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h21).sub (h24) using 1 <;> omega
  have h26 : (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h1) using 1 <;> omega
  have h27 : ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h26).mul (h11) using 1 <;> omega
  have h28 : (((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h25).sub (h27) using 1 <;> omega
  have h29 : (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h6) using 1 <;> omega
  have h30 : ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h29).mul (h15) using 1 <;> omega
  have h31 : ((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h28).add (h30) using 1 <;> omega
  have h32 : (((MvPolynomial.C W.a₃) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (hF 1) using 1 <;> omega
  have h33 : ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h32).mul (hF 2) using 1 <;> omega
  have h34 : (((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h33).mul (h11) using 1 <;> omega
  have h35 : (((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h31).add (h34) using 1 <;> omega
  have h36 : (((MvPolynomial.C W.a₃) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (hG 1) using 1 <;> omega
  have h37 : ((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h36).mul (h15) using 1 <;> omega
  have h38 : (((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h37).mul (hG 2) using 1 <;> omega
  have h39 : ((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h35).sub (h38) using 1 <;> omega
  have h40 : (((MvPolynomial.C W.a₄) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (hF 0) using 1 <;> omega
  have h41 : ((((MvPolynomial.C W.a₄) * (F 0)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h40).mul (hF 2) using 1 <;> omega
  have h42 : (((((MvPolynomial.C W.a₄) * (F 0)) * (F 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h41).mul (h11) using 1 <;> omega
  have h43 : (((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (F 0)) * (F 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h39).sub (h42) using 1 <;> omega
  have h44 : (((MvPolynomial.C W.a₄) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (hG 0) using 1 <;> omega
  have h45 : ((((MvPolynomial.C W.a₄) * (G 0)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h44).mul (h15) using 1 <;> omega
  have h46 : (((((MvPolynomial.C W.a₄) * (G 0)) * ((F 2) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h45).mul (hG 2) using 1 <;> omega
  have h47 : ((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (F 0)) * (F 2)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (G 0)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h43).add (h46) using 1 <;> omega
  change ((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 2)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 2))) + (((F 1) ^ 2) * ((G 2) ^ 2))) - (((G 1) ^ 2) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * (G 1)) * ((F 2) ^ 2))) - (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₃) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((MvPolynomial.C W.a₃) * (G 1)) * ((F 2) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (F 0)) * (F 2)) * ((G 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (G 0)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e)
  exact h47

private theorem negAddY_forms_homogeneous
    (F G : Fin 3 → MvPolynomial (Fin 3) K) (d e : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (hG : ∀ i, (G i).IsHomogeneous e) :
    ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.negAddY F G).IsHomogeneous
      (2 * d + 2 * e) := by
  have h0 : ((-3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).neg using 1 <;> omega
  have h1 : (((F 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 0).pow 2 using 1 <;> omega
  have h2 : (((-3) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h0).mul (h1) using 1 <;> omega
  have h3 : ((((-3) * ((F 0) ^ 2)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h2).mul (hG 0) using 1 <;> omega
  have h4 : (((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h3).mul (hG 1) using 1 <;> omega
  have h5 : ((3 * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (hF 0) using 1 <;> omega
  have h6 : (((G 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 0).pow 2 using 1 <;> omega
  have h7 : (((3 * (F 0)) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h5).mul (h6) using 1 <;> omega
  have h8 : ((((3 * (F 0)) * ((G 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h7).mul (hF 1) using 1 <;> omega
  have h9 : ((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h4).add (h8) using 1 <;> omega
  have h10 : (((F 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 1).pow 2 using 1 <;> omega
  have h11 : ((((F 1) ^ 2) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h10).mul (hG 1) using 1 <;> omega
  have h12 : (((((F 1) ^ 2) * (G 1)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h11).mul (hG 2) using 1 <;> omega
  have h13 : (((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h9).sub (h12) using 1 <;> omega
  have h14 : (((G 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 1).pow 2 using 1 <;> omega
  have h15 : (((F 1) * ((G 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (hF 1).mul (h14) using 1 <;> omega
  have h16 : ((((F 1) * ((G 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h15).mul (hF 2) using 1 <;> omega
  have h17 : ((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h13).add (h16) using 1 <;> omega
  have h18 : (((MvPolynomial.C W.a₁) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (hF 0) using 1 <;> omega
  have h19 : ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h18).mul (h14) using 1 <;> omega
  have h20 : (((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h19).mul (hF 2) using 1 <;> omega
  have h21 : (((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h17).add (h20) using 1 <;> omega
  have h22 : (((MvPolynomial.C W.a₁) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (hG 0) using 1 <;> omega
  have h23 : ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h22).mul (h10) using 1 <;> omega
  have h24 : (((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h23).mul (hG 2) using 1 <;> omega
  have h25 : ((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h21).sub (h24) using 1 <;> omega
  have h26 : (((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h1) using 1 <;> omega
  have h27 : ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h26).mul (hG 1) using 1 <;> omega
  have h28 : (((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h27).mul (hG 2) using 1 <;> omega
  have h29 : (((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h25).sub (h28) using 1 <;> omega
  have h30 : (((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h6) using 1 <;> omega
  have h31 : ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h30).mul (hF 1) using 1 <;> omega
  have h32 : (((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h31).mul (hF 2) using 1 <;> omega
  have h33 : ((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h29).add (h32) using 1 <;> omega
  have h34 : ((2 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h35 : (((2 * (MvPolynomial.C W.a₂)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (h34).mul (hF 0) using 1 <;> omega
  have h36 : ((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h35).mul (hG 0) using 1 <;> omega
  have h37 : (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h36).mul (hF 1) using 1 <;> omega
  have h38 : ((((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h37).mul (hG 2) using 1 <;> omega
  have h39 : (((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h33).add (h38) using 1 <;> omega
  have h40 : (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 2 * e) := by
    convert (h36).mul (hG 1) using 1 <;> omega
  have h41 : ((((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h40).mul (hF 2) using 1 <;> omega
  have h42 : ((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h39).sub (h41) using 1 <;> omega
  have h43 : (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (h10) using 1 <;> omega
  have h44 : (((G 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (hG 2).pow 2 using 1 <;> omega
  have h45 : ((((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h43).mul (h44) using 1 <;> omega
  have h46 : (((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h42).sub (h45) using 1 <;> omega
  have h47 : (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (h14) using 1 <;> omega
  have h48 : (((F 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (hF 2).pow 2 using 1 <;> omega
  have h49 : ((((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h47).mul (h48) using 1 <;> omega
  have h50 : ((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h46).add (h49) using 1 <;> omega
  have h51 : (((MvPolynomial.C W.a₄) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (hF 0) using 1 <;> omega
  have h52 : ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h51).mul (hF 1) using 1 <;> omega
  have h53 : (((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h52).mul (h44) using 1 <;> omega
  have h54 : (((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h50).add (h53) using 1 <;> omega
  have h55 : ((2 * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h56 : (((2 * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (h55).mul (hF 0) using 1 <;> omega
  have h57 : ((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h56).mul (hG 1) using 1 <;> omega
  have h58 : (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h57).mul (hF 2) using 1 <;> omega
  have h59 : ((((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h58).mul (hG 2) using 1 <;> omega
  have h60 : ((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h54).sub (h59) using 1 <;> omega
  have h61 : (((2 * (MvPolynomial.C W.a₄)) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (h55).mul (hG 0) using 1 <;> omega
  have h62 : ((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 1 * e) := by
    convert (h61).mul (hF 1) using 1 <;> omega
  have h63 : (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h62).mul (hF 2) using 1 <;> omega
  have h64 : ((((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h63).mul (hG 2) using 1 <;> omega
  have h65 : (((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h60).add (h64) using 1 <;> omega
  have h66 : (((MvPolynomial.C W.a₄) * (G 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).mul (hG 0) using 1 <;> omega
  have h67 : ((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 2 * e) := by
    convert (h66).mul (hG 1) using 1 <;> omega
  have h68 : (((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h67).mul (h48) using 1 <;> omega
  have h69 : ((((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) * ((F 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h65).sub (h68) using 1 <;> omega
  have h70 : ((3 * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 0 * e) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h71 : (((3 * (MvPolynomial.C W.a₆)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d + 0 * e) := by
    convert (h70).mul (hF 1) using 1 <;> omega
  have h72 : ((((3 * (MvPolynomial.C W.a₆)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 0 * e) := by
    convert (h71).mul (hF 2) using 1 <;> omega
  have h73 : (((((3 * (MvPolynomial.C W.a₆)) * (F 1)) * (F 2)) * ((G 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h72).mul (h44) using 1 <;> omega
  have h74 : (((((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 1)) * (F 2)) * ((G 2) ^ 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h69).add (h73) using 1 <;> omega
  have h75 : (((3 * (MvPolynomial.C W.a₆)) * (G 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d + 1 * e) := by
    convert (h70).mul (hG 1) using 1 <;> omega
  have h76 : ((((3 * (MvPolynomial.C W.a₆)) * (G 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 1 * e) := by
    convert (h75).mul (h48) using 1 <;> omega
  have h77 : (((((3 * (MvPolynomial.C W.a₆)) * (G 1)) * ((F 2) ^ 2)) * (G 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h76).mul (hG 2) using 1 <;> omega
  have h78 : ((((((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((3 * (MvPolynomial.C W.a₆)) * (G 1)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e) := by
    convert (h74).sub (h77) using 1 <;> omega
  change ((((((((((((((((((((((-3) * ((F 0) ^ 2)) * (G 0)) * (G 1)) + (((3 * (F 0)) * ((G 0) ^ 2)) * (F 1))) - ((((F 1) ^ 2) * (G 1)) * (G 2))) + (((F 1) * ((G 1) ^ 2)) * (F 2))) + ((((MvPolynomial.C W.a₁) * (F 0)) * ((G 1) ^ 2)) * (F 2))) - ((((MvPolynomial.C W.a₁) * (G 0)) * ((F 1) ^ 2)) * (G 2))) - ((((MvPolynomial.C W.a₂) * ((F 0) ^ 2)) * (G 1)) * (G 2))) + ((((MvPolynomial.C W.a₂) * ((G 0) ^ 2)) * (F 1)) * (F 2))) + (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (F 1)) * (G 2))) - (((((2 * (MvPolynomial.C W.a₂)) * (F 0)) * (G 0)) * (G 1)) * (F 2))) - (((MvPolynomial.C W.a₃) * ((F 1) ^ 2)) * ((G 2) ^ 2))) + (((MvPolynomial.C W.a₃) * ((G 1) ^ 2)) * ((F 2) ^ 2))) + ((((MvPolynomial.C W.a₄) * (F 0)) * (F 1)) * ((G 2) ^ 2))) - (((((2 * (MvPolynomial.C W.a₄)) * (F 0)) * (G 1)) * (F 2)) * (G 2))) + (((((2 * (MvPolynomial.C W.a₄)) * (G 0)) * (F 1)) * (F 2)) * (G 2))) - ((((MvPolynomial.C W.a₄) * (G 0)) * (G 1)) * ((F 2) ^ 2))) + ((((3 * (MvPolynomial.C W.a₆)) * (F 1)) * (F 2)) * ((G 2) ^ 2))) - ((((3 * (MvPolynomial.C W.a₆)) * (G 1)) * ((F 2) ^ 2)) * (G 2))) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d + 2 * e)
  exact h78

private theorem addForms_homogeneous
    (F G : Fin 3 → MvPolynomial (Fin 3) K) (d e : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (hG : ∀ i, (G i).IsHomogeneous e) :
    ∀ i, (addForms W F G i).IsHomogeneous (2 * d + 2 * e) := by
  intro i
  fin_cases i
  · exact addX_forms_homogeneous W F G d e hF hG
  · change ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.addY F G).IsHomogeneous _
    rw [WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.negY_eq]
    exact ((negAddY_forms_homogeneous W F G d e hF hG).neg.sub
      ((addX_forms_homogeneous W F G d e hF hG).C_mul W.a₁)).sub
      ((addZ_forms_homogeneous W F G d e hF hG).C_mul W.a₃)
  · exact addZ_forms_homogeneous W F G d e hF hG

private theorem dblX_forms_homogeneous
    (F : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) :
    ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.dblX F).IsHomogeneous
      (4 * d) := by
  have h0 : ((2 * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (hF 0) using 1 <;> omega
  have h1 : (((F 1) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 1).pow 3 using 1 <;> omega
  have h2 : (((2 * (F 0)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h0).mul (h1) using 1 <;> omega
  have h3 : ((3 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h4 : (((F 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 0).pow 2 using 1 <;> omega
  have h5 : (((3 * (MvPolynomial.C W.a₁)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h3).mul (h4) using 1 <;> omega
  have h6 : (((F 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 1).pow 2 using 1 <;> omega
  have h7 : ((((3 * (MvPolynomial.C W.a₁)) * ((F 0) ^ 2)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h5).mul (h6) using 1 <;> omega
  have h8 : ((6 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h9 : (((F 0) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 0).pow 3 using 1 <;> omega
  have h10 : (((6 * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h8).mul (h9) using 1 <;> omega
  have h11 : ((((6 * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h10).mul (hF 1) using 1 <;> omega
  have h12 : ((8 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h13 : (((8 * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h12).mul (h1) using 1 <;> omega
  have h14 : ((((8 * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h13).mul (hF 2) using 1 <;> omega
  have h15 : ((9 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h16 : (((F 0) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (hF 0).pow 4 using 1 <;> omega
  have h17 : (((9 * (MvPolynomial.C W.a₃)) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h15).mul (h16) using 1 <;> omega
  have h18 : ((6 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h19 : (((6 * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h18).mul (hF 0) using 1 <;> omega
  have h20 : ((((6 * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h19).mul (h6) using 1 <;> omega
  have h21 : (((((6 * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h20).mul (hF 2) using 1 <;> omega
  have h22 : ((6 * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h23 : (((6 * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h22).mul (h4) using 1 <;> omega
  have h24 : ((((6 * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h23).mul (hF 1) using 1 <;> omega
  have h25 : (((((6 * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h24).mul (hF 2) using 1 <;> omega
  have h26 : ((18 * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (18 : K) : (MvPolynomial.C (18 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 18 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h27 : (((18 * (MvPolynomial.C W.a₆)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h26).mul (hF 0) using 1 <;> omega
  have h28 : ((((18 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h27).mul (hF 1) using 1 <;> omega
  have h29 : (((F 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 2).pow 2 using 1 <;> omega
  have h30 : (((((18 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h28).mul (h29) using 1 <;> omega
  have h31 : (((MvPolynomial.C W.a₁) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 2 using 1 <;> omega
  have h32 : ((3 * ((MvPolynomial.C W.a₁) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h31) using 1 <;> omega
  have h33 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h32).mul (h9) using 1 <;> omega
  have h34 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 3)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h33).mul (hF 1) using 1 <;> omega
  have h35 : ((2 * ((MvPolynomial.C W.a₁) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h31) using 1 <;> omega
  have h36 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h35).mul (h1) using 1 <;> omega
  have h37 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 1) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h36).mul (hF 2) using 1 <;> omega
  have h38 : (((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h3).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h39 : ((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h38).mul (h16) using 1 <;> omega
  have h40 : ((12 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h41 : (((12 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h40).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h42 : ((((12 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h41).mul (hF 0) using 1 <;> omega
  have h43 : (((((12 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h42).mul (h6) using 1 <;> omega
  have h44 : ((((((12 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h43).mul (hF 2) using 1 <;> omega
  have h45 : ((9 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h46 : (((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h45).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h47 : ((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h46).mul (h4) using 1 <;> omega
  have h48 : (((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h47).mul (hF 1) using 1 <;> omega
  have h49 : ((((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h48).mul (hF 2) using 1 <;> omega
  have h50 : (((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h3).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h51 : ((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h50).mul (h9) using 1 <;> omega
  have h52 : (((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h51).mul (hF 2) using 1 <;> omega
  have h53 : (((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h45).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h54 : ((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h53).mul (h4) using 1 <;> omega
  have h55 : (((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h54).mul (h29) using 1 <;> omega
  have h56 : (((MvPolynomial.C W.a₂) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).pow 2 using 1 <;> omega
  have h57 : ((8 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h56) using 1 <;> omega
  have h58 : (((8 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h57).mul (h4) using 1 <;> omega
  have h59 : ((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h58).mul (hF 1) using 1 <;> omega
  have h60 : (((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h59).mul (hF 2) using 1 <;> omega
  have h61 : ((12 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h62 : (((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h61).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h63 : ((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h62).mul (h9) using 1 <;> omega
  have h64 : (((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h63).mul (hF 2) using 1 <;> omega
  have h65 : ((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h62).mul (h6) using 1 <;> omega
  have h66 : (((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h65).mul (h29) using 1 <;> omega
  have h67 : (((8 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h12).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h68 : ((((8 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h67).mul (hF 0) using 1 <;> omega
  have h69 : (((((8 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h68).mul (hF 1) using 1 <;> omega
  have h70 : ((((((8 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h69).mul (h29) using 1 <;> omega
  have h71 : (((MvPolynomial.C W.a₃) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).pow 2 using 1 <;> omega
  have h72 : ((12 * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h71) using 1 <;> omega
  have h73 : (((12 * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h72).mul (hF 0) using 1 <;> omega
  have h74 : ((((12 * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h73).mul (hF 1) using 1 <;> omega
  have h75 : (((((12 * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h74).mul (h29) using 1 <;> omega
  have h76 : (((6 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h18).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h77 : ((((6 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h76).mul (h4) using 1 <;> omega
  have h78 : (((((6 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h77).mul (h29) using 1 <;> omega
  have h79 : (((MvPolynomial.C W.a₄) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).pow 2 using 1 <;> omega
  have h80 : ((2 * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h79) using 1 <;> omega
  have h81 : (((2 * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h80).mul (hF 1) using 1 <;> omega
  have h82 : (((F 2) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 2).pow 3 using 1 <;> omega
  have h83 : ((((2 * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h81).mul (h82) using 1 <;> omega
  have h84 : (((MvPolynomial.C W.a₁) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 3 using 1 <;> omega
  have h85 : ((((MvPolynomial.C W.a₁) ^ 3) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h84).mul (h16) using 1 <;> omega
  have h86 : ((3 * ((MvPolynomial.C W.a₁) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h84) using 1 <;> omega
  have h87 : (((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h86).mul (hF 0) using 1 <;> omega
  have h88 : ((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h87).mul (h6) using 1 <;> omega
  have h89 : (((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h88).mul (hF 2) using 1 <;> omega
  have h90 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h35).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h91 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h90).mul (h4) using 1 <;> omega
  have h92 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h91).mul (hF 1) using 1 <;> omega
  have h93 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h92).mul (hF 2) using 1 <;> omega
  have h94 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h32).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h95 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h94).mul (h6) using 1 <;> omega
  have h96 : (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h95).mul (h29) using 1 <;> omega
  have h97 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h35).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h98 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h97).mul (hF 0) using 1 <;> omega
  have h99 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h98).mul (hF 1) using 1 <;> omega
  have h100 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h99).mul (h29) using 1 <;> omega
  have h101 : ((4 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (4 : K) : (MvPolynomial.C (4 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h102 : (((4 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h101).mul (h56) using 1 <;> omega
  have h103 : ((((4 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h102).mul (h9) using 1 <;> omega
  have h104 : (((((4 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h103).mul (hF 2) using 1 <;> omega
  have h105 : ((8 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h106 : (((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h105).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h107 : ((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h106).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h108 : (((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h107).mul (hF 0) using 1 <;> omega
  have h109 : ((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h108).mul (hF 1) using 1 <;> omega
  have h110 : (((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h109).mul (h29) using 1 <;> omega
  have h111 : (((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h101).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h112 : ((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h111).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h113 : (((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h112).mul (h4) using 1 <;> omega
  have h114 : ((((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h113).mul (h29) using 1 <;> omega
  have h115 : (((3 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h3).mul (h71) using 1 <;> omega
  have h116 : ((((3 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h115).mul (h4) using 1 <;> omega
  have h117 : (((((3 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h116).mul (h29) using 1 <;> omega
  have h118 : ((2 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h119 : (((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h118).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h120 : ((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h119).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h121 : (((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h120).mul (hF 1) using 1 <;> omega
  have h122 : ((((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h121).mul (h82) using 1 <;> omega
  have h123 : (((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (h79) using 1 <;> omega
  have h124 : ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h123).mul (hF 0) using 1 <;> omega
  have h125 : (((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h124).mul (h82) using 1 <;> omega
  have h126 : ((4 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (4 : K) : (MvPolynomial.C (4 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h56) using 1 <;> omega
  have h127 : (((4 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h126).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h128 : ((((4 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h127).mul (h4) using 1 <;> omega
  have h129 : (((((4 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h128).mul (h29) using 1 <;> omega
  have h130 : (((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h8).mul (h71) using 1 <;> omega
  have h131 : ((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h130).mul (hF 1) using 1 <;> omega
  have h132 : (((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h131).mul (h82) using 1 <;> omega
  have h133 : ((4 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (4 : K) : (MvPolynomial.C (4 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h134 : (((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h133).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h135 : ((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h134).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h136 : (((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h135).mul (hF 0) using 1 <;> omega
  have h137 : ((((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h136).mul (h82) using 1 <;> omega
  have h138 : (((MvPolynomial.C W.a₃) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).pow 3 using 1 <;> omega
  have h139 : ((2 * ((MvPolynomial.C W.a₃) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h138) using 1 <;> omega
  have h140 : (((2 * ((MvPolynomial.C W.a₃) ^ 3)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h139).mul (hF 0) using 1 <;> omega
  have h141 : ((((2 * ((MvPolynomial.C W.a₃) ^ 3)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h140).mul (h82) using 1 <;> omega
  have h142 : (((MvPolynomial.C W.a₃) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).mul (h79) using 1 <;> omega
  have h143 : (((F 2) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (hF 2).pow 4 using 1 <;> omega
  have h144 : ((((MvPolynomial.C W.a₃) * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h142).mul (h143) using 1 <;> omega
  have h145 : (((MvPolynomial.C W.a₁) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 4 using 1 <;> omega
  have h146 : ((((MvPolynomial.C W.a₁) ^ 4) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h145).mul (h4) using 1 <;> omega
  have h147 : (((((MvPolynomial.C W.a₁) ^ 4) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h146).mul (hF 1) using 1 <;> omega
  have h148 : ((((((MvPolynomial.C W.a₁) ^ 4) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h147).mul (hF 2) using 1 <;> omega
  have h149 : ((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h84).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h150 : (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h149).mul (h9) using 1 <;> omega
  have h151 : ((((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h150).mul (hF 2) using 1 <;> omega
  have h152 : ((2 * ((MvPolynomial.C W.a₁) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h84) using 1 <;> omega
  have h153 : (((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h152).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h154 : ((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h153).mul (hF 0) using 1 <;> omega
  have h155 : (((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h154).mul (hF 1) using 1 <;> omega
  have h156 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h155).mul (h29) using 1 <;> omega
  have h157 : ((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h84).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h158 : (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h157).mul (h4) using 1 <;> omega
  have h159 : ((((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h158).mul (h29) using 1 <;> omega
  have h160 : ((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h31).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h161 : (((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h160).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h162 : ((((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h161).mul (h4) using 1 <;> omega
  have h163 : (((((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h162).mul (h29) using 1 <;> omega
  have h164 : ((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h31).mul (h71) using 1 <;> omega
  have h165 : (((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h164).mul (hF 1) using 1 <;> omega
  have h166 : ((((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h165).mul (h82) using 1 <;> omega
  have h167 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h35).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h168 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h167).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h169 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h168).mul (hF 0) using 1 <;> omega
  have h170 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h169).mul (h82) using 1 <;> omega
  have h171 : (((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h172 : ((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h171).mul (h71) using 1 <;> omega
  have h173 : (((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h172).mul (hF 0) using 1 <;> omega
  have h174 : ((((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h173).mul (h82) using 1 <;> omega
  have h175 : (((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h138) using 1 <;> omega
  have h176 : ((((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 3)) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h175).mul (h143) using 1 <;> omega
  have h177 : (((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (h71) using 1 <;> omega
  have h178 : ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h177).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h179 : (((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h178).mul (h143) using 1 <;> omega
  change ((((((((((((((((((((((((((((((((((((((((((((((((((2 * (F 0)) * ((F 1) ^ 3)) + (((3 * (MvPolynomial.C W.a₁)) * ((F 0) ^ 2)) * ((F 1) ^ 2))) + (((6 * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 1))) - (((8 * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) * (F 2))) + ((9 * (MvPolynomial.C W.a₃)) * ((F 0) ^ 4))) - ((((6 * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - ((((6 * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) - ((((18 * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 3)) * (F 1))) - (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 1) ^ 3)) * (F 2))) + (((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 4))) - (((((12 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - (((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) - ((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2))) - ((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) + ((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) + ((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 2))) - ((((12 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) + (((((8 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) - ((((12 * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + ((((6 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) + (((2 * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) * ((F 2) ^ 3))) + (((MvPolynomial.C W.a₁) ^ 3) * ((F 0) ^ 4))) - ((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) - ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) + (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + ((((4 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) * (F 2))) - ((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - ((((3 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) + (((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3))) + ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3))) + ((((4 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - ((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3))) + (((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3))) - (((2 * ((MvPolynomial.C W.a₃) ^ 3)) * (F 0)) * ((F 2) ^ 3))) + (((MvPolynomial.C W.a₃) * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 2) ^ 4))) - (((((MvPolynomial.C W.a₁) ^ 4) * ((F 0) ^ 2)) * (F 1)) * (F 2))) + (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 2))) - (((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) + ((((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - (((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3))) + (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3))) - (((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * ((F 2) ^ 3))) - (((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 3)) * ((F 2) ^ 4))) + ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 2) ^ 4))) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d)
  exact (((((((((((((((((((((((((((((((((((((((((((((((h2).add (h7)).add (h11)).sub (h14)).add (h17)).sub (h21)).sub (h25)).sub (h30)).add (h34)).sub (h37)).add (h39)).sub (h44)).sub (h49)).sub (h52)).sub (h55)).add (h60)).add (h64)).sub (h66)).add (h70)).sub (h75)).add (h78)).add (h83)).add (h85)).sub (h89)).sub (h93)).sub (h96)).add (h100)).add (h104)).sub (h110)).add (h114)).sub (h117)).add (h122)).add (h125)).add (h129)).sub (h132)).add (h137)).sub (h141)).add (h144)).sub (h148)).add (h151)).sub (h156)).add (h159)).add (h163)).sub (h166)).add (h170)).sub (h174)).sub (h176)).add (h179)

private theorem negDblY_forms_homogeneous
    (F : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) :
    ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.negDblY F).IsHomogeneous
      (4 * d) := by
  have h0 : (((F 1) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (hF 1).pow 4 using 1 <;> omega
  have h1 : ((-((F 1) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h0).neg using 1 <;> omega
  have h2 : ((3 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h3 : (((3 * (MvPolynomial.C W.a₁)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h2).mul (hF 0) using 1 <;> omega
  have h4 : (((F 1) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 1).pow 3 using 1 <;> omega
  have h5 : ((((3 * (MvPolynomial.C W.a₁)) * (F 0)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h3).mul (h4) using 1 <;> omega
  have h6 : ((9 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h7 : (((F 0) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 0).pow 3 using 1 <;> omega
  have h8 : (((9 * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h6).mul (h7) using 1 <;> omega
  have h9 : ((((9 * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h8).mul (hF 1) using 1 <;> omega
  have h10 : ((3 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h11 : (((3 * (MvPolynomial.C W.a₃)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h10).mul (h4) using 1 <;> omega
  have h12 : ((((3 * (MvPolynomial.C W.a₃)) * ((F 1) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h11).mul (hF 2) using 1 <;> omega
  have h13 : ((3 * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h14 : (((3 * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h13).mul (hF 0) using 1 <;> omega
  have h15 : (((F 1) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 1).pow 2 using 1 <;> omega
  have h16 : ((((3 * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h14).mul (h15) using 1 <;> omega
  have h17 : (((((3 * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h16).mul (hF 2) using 1 <;> omega
  have h18 : ((27 * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (27 : K) : (MvPolynomial.C (27 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 27 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h19 : (((27 * (MvPolynomial.C W.a₆)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h18).mul (h7) using 1 <;> omega
  have h20 : ((((27 * (MvPolynomial.C W.a₆)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h19).mul (hF 2) using 1 <;> omega
  have h21 : ((9 * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h22 : (((9 * (MvPolynomial.C W.a₆)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h21).mul (h15) using 1 <;> omega
  have h23 : (((F 2) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 2).pow 2 using 1 <;> omega
  have h24 : ((((9 * (MvPolynomial.C W.a₆)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h22).mul (h23) using 1 <;> omega
  have h25 : (((MvPolynomial.C W.a₁) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 2 using 1 <;> omega
  have h26 : ((3 * ((MvPolynomial.C W.a₁) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h25) using 1 <;> omega
  have h27 : (((F 0) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (hF 0).pow 2 using 1 <;> omega
  have h28 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h26).mul (h27) using 1 <;> omega
  have h29 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 2)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h28).mul (h15) using 1 <;> omega
  have h30 : ((4 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (4 : K) : (MvPolynomial.C (4 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h31 : (((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h30).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h32 : ((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h31).mul (h4) using 1 <;> omega
  have h33 : (((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h32).mul (hF 2) using 1 <;> omega
  have h34 : (((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h2).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h35 : ((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h34).mul (h7) using 1 <;> omega
  have h36 : (((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h35).mul (hF 1) using 1 <;> omega
  have h37 : ((9 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h38 : (((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h37).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h39 : (((F 0) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (hF 0).pow 4 using 1 <;> omega
  have h40 : ((((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h38).mul (h39) using 1 <;> omega
  have h41 : ((6 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h42 : (((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h41).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h43 : ((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h42).mul (hF 0) using 1 <;> omega
  have h44 : (((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h43).mul (h15) using 1 <;> omega
  have h45 : ((((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h44).mul (hF 2) using 1 <;> omega
  have h46 : ((18 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (18 : K) : (MvPolynomial.C (18 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 18 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h47 : (((18 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h46).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h48 : ((((18 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h47).mul (hF 0) using 1 <;> omega
  have h49 : (((((18 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h48).mul (hF 1) using 1 <;> omega
  have h50 : ((((((18 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h49).mul (h23) using 1 <;> omega
  have h51 : (((MvPolynomial.C W.a₂) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).pow 2 using 1 <;> omega
  have h52 : ((9 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h51) using 1 <;> omega
  have h53 : (((9 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h52).mul (h39) using 1 <;> omega
  have h54 : ((8 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h51) using 1 <;> omega
  have h55 : (((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h54).mul (hF 0) using 1 <;> omega
  have h56 : ((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h55).mul (h15) using 1 <;> omega
  have h57 : (((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h56).mul (hF 2) using 1 <;> omega
  have h58 : ((9 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h59 : (((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h58).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h60 : ((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h59).mul (h27) using 1 <;> omega
  have h61 : (((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h60).mul (hF 1) using 1 <;> omega
  have h62 : ((((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h61).mul (hF 2) using 1 <;> omega
  have h63 : (((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h58).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h64 : ((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h63).mul (h7) using 1 <;> omega
  have h65 : (((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h64).mul (hF 2) using 1 <;> omega
  have h66 : ((4 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (4 : K) : (MvPolynomial.C (4 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h67 : (((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h66).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h68 : ((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h67).mul (h15) using 1 <;> omega
  have h69 : (((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h68).mul (h23) using 1 <;> omega
  have h70 : ((27 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (27 : K) : (MvPolynomial.C (27 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 27 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h71 : (((27 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₆)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h70).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₆) using 1 <;> omega
  have h72 : ((((27 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h71).mul (h27) using 1 <;> omega
  have h73 : (((((27 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h72).mul (h23) using 1 <;> omega
  have h74 : (((MvPolynomial.C W.a₃) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).pow 2 using 1 <;> omega
  have h75 : ((9 * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h74) using 1 <;> omega
  have h76 : (((9 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h75).mul (h7) using 1 <;> omega
  have h77 : ((((9 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h76).mul (hF 2) using 1 <;> omega
  have h78 : ((6 * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h74) using 1 <;> omega
  have h79 : (((6 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h78).mul (h15) using 1 <;> omega
  have h80 : ((((6 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h79).mul (h23) using 1 <;> omega
  have h81 : ((12 * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h82 : (((12 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h81).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h83 : ((((12 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h82).mul (hF 0) using 1 <;> omega
  have h84 : (((((12 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h83).mul (hF 1) using 1 <;> omega
  have h85 : ((((((12 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h84).mul (h23) using 1 <;> omega
  have h86 : (((MvPolynomial.C W.a₄) ^ 2) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).pow 2 using 1 <;> omega
  have h87 : ((9 * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (9 : K) : (MvPolynomial.C (9 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 9 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h86) using 1 <;> omega
  have h88 : (((9 * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h87).mul (h27) using 1 <;> omega
  have h89 : ((((9 * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h88).mul (h23) using 1 <;> omega
  have h90 : (((MvPolynomial.C W.a₁) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 3 using 1 <;> omega
  have h91 : ((2 * ((MvPolynomial.C W.a₁) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h90) using 1 <;> omega
  have h92 : (((2 * ((MvPolynomial.C W.a₁) ^ 3)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h91).mul (h7) using 1 <;> omega
  have h93 : ((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * ((F 0) ^ 3)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h92).mul (hF 1) using 1 <;> omega
  have h94 : ((((MvPolynomial.C W.a₁) ^ 3) * ((F 1) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h90).mul (h4) using 1 <;> omega
  have h95 : (((((MvPolynomial.C W.a₁) ^ 3) * ((F 1) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h94).mul (hF 2) using 1 <;> omega
  have h96 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h26).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h97 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h96).mul (h39) using 1 <;> omega
  have h98 : ((2 * ((MvPolynomial.C W.a₁) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h25) using 1 <;> omega
  have h99 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h98).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h100 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h99).mul (hF 0) using 1 <;> omega
  have h101 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h100).mul (h15) using 1 <;> omega
  have h102 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h101).mul (hF 2) using 1 <;> omega
  have h103 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h26).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h104 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h103).mul (h27) using 1 <;> omega
  have h105 : (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h104).mul (hF 1) using 1 <;> omega
  have h106 : ((((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h105).mul (hF 2) using 1 <;> omega
  have h107 : (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h26).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h108 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h107).mul (h7) using 1 <;> omega
  have h109 : (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h108).mul (hF 2) using 1 <;> omega
  have h110 : ((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h25).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h111 : (((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h110).mul (h15) using 1 <;> omega
  have h112 : ((((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h111).mul (h23) using 1 <;> omega
  have h113 : ((12 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h114 : (((12 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h113).mul (h51) using 1 <;> omega
  have h115 : ((((12 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h114).mul (h27) using 1 <;> omega
  have h116 : (((((12 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h115).mul (hF 1) using 1 <;> omega
  have h117 : ((((((12 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h116).mul (hF 2) using 1 <;> omega
  have h118 : (((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h41).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h119 : ((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h118).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h120 : (((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h119).mul (h7) using 1 <;> omega
  have h121 : ((((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h120).mul (hF 2) using 1 <;> omega
  have h122 : ((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h31).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h123 : (((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h122).mul (h15) using 1 <;> omega
  have h124 : ((((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h123).mul (h23) using 1 <;> omega
  have h125 : ((8 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h126 : (((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h125).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h127 : ((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h126).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h128 : (((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h127).mul (hF 0) using 1 <;> omega
  have h129 : ((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h128).mul (hF 1) using 1 <;> omega
  have h130 : (((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h129).mul (h23) using 1 <;> omega
  have h131 : (((6 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h41).mul (h74) using 1 <;> omega
  have h132 : ((((6 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h131).mul (hF 0) using 1 <;> omega
  have h133 : (((((6 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h132).mul (hF 1) using 1 <;> omega
  have h134 : ((((((6 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h133).mul (h23) using 1 <;> omega
  have h135 : (((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (h86) using 1 <;> omega
  have h136 : ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h135).mul (hF 1) using 1 <;> omega
  have h137 : (((F 2) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (hF 2).pow 3 using 1 <;> omega
  have h138 : (((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h136).mul (h137) using 1 <;> omega
  have h139 : (((MvPolynomial.C W.a₂) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).pow 3 using 1 <;> omega
  have h140 : ((8 * ((MvPolynomial.C W.a₂) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (8 : K) : (MvPolynomial.C (8 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 8 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h139) using 1 <;> omega
  have h141 : (((8 * ((MvPolynomial.C W.a₂) ^ 3)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h140).mul (h7) using 1 <;> omega
  have h142 : ((((8 * ((MvPolynomial.C W.a₂) ^ 3)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h141).mul (hF 2) using 1 <;> omega
  have h143 : (((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h54).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h144 : ((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h143).mul (hF 0) using 1 <;> omega
  have h145 : (((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h144).mul (hF 1) using 1 <;> omega
  have h146 : ((((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h145).mul (h23) using 1 <;> omega
  have h147 : ((12 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (12 : K) : (MvPolynomial.C (12 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 12 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h51) using 1 <;> omega
  have h148 : (((12 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h147).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h149 : ((((12 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h148).mul (h27) using 1 <;> omega
  have h150 : (((((12 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h149).mul (h23) using 1 <;> omega
  have h151 : (((9 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h58).mul (h74) using 1 <;> omega
  have h152 : ((((9 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h151).mul (h27) using 1 <;> omega
  have h153 : (((((9 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h152).mul (h23) using 1 <;> omega
  have h154 : (((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h66).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h155 : ((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h154).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h156 : (((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h155).mul (hF 1) using 1 <;> omega
  have h157 : ((((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h156).mul (h137) using 1 <;> omega
  have h158 : ((6 * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (6 : K) : (MvPolynomial.C (6 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 6 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h159 : (((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h158).mul (h86) using 1 <;> omega
  have h160 : ((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h159).mul (hF 0) using 1 <;> omega
  have h161 : (((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h160).mul (h137) using 1 <;> omega
  have h162 : (((MvPolynomial.C W.a₃) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃).pow 3 using 1 <;> omega
  have h163 : ((((MvPolynomial.C W.a₃) ^ 3) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h162).mul (hF 1) using 1 <;> omega
  have h164 : (((((MvPolynomial.C W.a₃) ^ 3) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h163).mul (h137) using 1 <;> omega
  have h165 : ((3 * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h74) using 1 <;> omega
  have h166 : (((3 * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h165).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h167 : ((((3 * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h166).mul (hF 0) using 1 <;> omega
  have h168 : (((((3 * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h167).mul (h137) using 1 <;> omega
  have h169 : (((MvPolynomial.C W.a₄) ^ 3) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄).pow 3 using 1 <;> omega
  have h170 : (((F 2) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (hF 2).pow 4 using 1 <;> omega
  have h171 : ((((MvPolynomial.C W.a₄) ^ 3) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h169).mul (h170) using 1 <;> omega
  have h172 : (((MvPolynomial.C W.a₁) ^ 4) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).pow 4 using 1 <;> omega
  have h173 : ((((MvPolynomial.C W.a₁) ^ 4) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h172).mul (hF 0) using 1 <;> omega
  have h174 : (((((MvPolynomial.C W.a₁) ^ 4) * (F 0)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h173).mul (h15) using 1 <;> omega
  have h175 : ((((((MvPolynomial.C W.a₁) ^ 4) * (F 0)) * ((F 1) ^ 2)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h174).mul (hF 2) using 1 <;> omega
  have h176 : ((3 * ((MvPolynomial.C W.a₁) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : K) : (MvPolynomial.C (3 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 3 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h90) using 1 <;> omega
  have h177 : (((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h176).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h178 : ((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h177).mul (h27) using 1 <;> omega
  have h179 : (((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h178).mul (hF 1) using 1 <;> omega
  have h180 : ((((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h179).mul (hF 2) using 1 <;> omega
  have h181 : ((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h90).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h182 : (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h181).mul (h15) using 1 <;> omega
  have h183 : ((((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h182).mul (h23) using 1 <;> omega
  have h184 : (((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h91).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h185 : ((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h184).mul (hF 0) using 1 <;> omega
  have h186 : (((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h185).mul (hF 1) using 1 <;> omega
  have h187 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h186).mul (h23) using 1 <;> omega
  have h188 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h98).mul (h51) using 1 <;> omega
  have h189 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (3 * d) := by
    convert (h188).mul (h7) using 1 <;> omega
  have h190 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) * (F 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h189).mul (hF 2) using 1 <;> omega
  have h191 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h99).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h192 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h191).mul (hF 0) using 1 <;> omega
  have h193 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h192).mul (hF 1) using 1 <;> omega
  have h194 : (((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h193).mul (h23) using 1 <;> omega
  have h195 : ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h96).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h196 : (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (2 * d) := by
    convert (h195).mul (h27) using 1 <;> omega
  have h197 : ((((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h196).mul (h23) using 1 <;> omega
  have h198 : (((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h98).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h199 : ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h198).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h200 : (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h199).mul (hF 1) using 1 <;> omega
  have h201 : ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h200).mul (h137) using 1 <;> omega
  have h202 : ((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h25).mul (h86) using 1 <;> omega
  have h203 : (((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h202).mul (hF 0) using 1 <;> omega
  have h204 : ((((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h203).mul (h137) using 1 <;> omega
  have h205 : (((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h206 : ((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h205).mul (h74) using 1 <;> omega
  have h207 : (((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h206).mul (hF 1) using 1 <;> omega
  have h208 : ((((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h207).mul (h137) using 1 <;> omega
  have h209 : ((2 * (MvPolynomial.C W.a₁)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁) using 1 <;> omega
  have h210 : (((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h209).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂) using 1 <;> omega
  have h211 : ((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h210).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h212 : (((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h211).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h213 : ((((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h212).mul (hF 0) using 1 <;> omega
  have h214 : (((((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h213).mul (h137) using 1 <;> omega
  have h215 : (((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₃)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₁).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₃) using 1 <;> omega
  have h216 : ((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₃)) * ((MvPolynomial.C W.a₄) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h215).mul (h86) using 1 <;> omega
  have h217 : (((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₃)) * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h216).mul (h170) using 1 <;> omega
  have h218 : ((2 * ((MvPolynomial.C W.a₂) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (((by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : K) : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 3) K).IsHomogeneous 0)) : ( 2 : MvPolynomial (Fin 3) K).IsHomogeneous 0)).mul (h51) using 1 <;> omega
  have h219 : (((2 * ((MvPolynomial.C W.a₂) ^ 2)) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h218).mul (h74) using 1 <;> omega
  have h220 : ((((2 * ((MvPolynomial.C W.a₂) ^ 2)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) : MvPolynomial (Fin 3) K).IsHomogeneous (1 * d) := by
    convert (h219).mul (hF 0) using 1 <;> omega
  have h221 : (((((2 * ((MvPolynomial.C W.a₂) ^ 2)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * ((F 2) ^ 3)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h220).mul (h137) using 1 <;> omega
  have h222 : (((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 2)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (MvPolynomial.isHomogeneous_C (Fin 3) W.a₂).mul (h74) using 1 <;> omega
  have h223 : ((((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) : MvPolynomial (Fin 3) K).IsHomogeneous (0 * d) := by
    convert (h222).mul (MvPolynomial.isHomogeneous_C (Fin 3) W.a₄) using 1 <;> omega
  have h224 : (((((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 2) ^ 4)) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d) := by
    convert (h223).mul (h170) using 1 <;> omega
  change ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-((F 1) ^ 4)) - (((3 * (MvPolynomial.C W.a₁)) * (F 0)) * ((F 1) ^ 3))) - (((9 * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 1))) + (((3 * (MvPolynomial.C W.a₃)) * ((F 1) ^ 3)) * (F 2))) - ((((3 * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - (((27 * (MvPolynomial.C W.a₆)) * ((F 0) ^ 3)) * (F 2))) + (((9 * (MvPolynomial.C W.a₆)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * ((F 0) ^ 2)) * ((F 1) ^ 2))) + ((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 1) ^ 3)) * (F 2))) - ((((3 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 3)) * (F 1))) - (((9 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 4))) + (((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₃)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) + (((((18 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₆)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + ((9 * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 4))) - ((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - (((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) + ((((9 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2))) - ((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - ((((27 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₆)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - (((9 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 3)) * (F 2))) + (((6 * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - (((((12 * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((9 * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - (((2 * ((MvPolynomial.C W.a₁) ^ 3)) * ((F 0) ^ 3)) * (F 1))) + ((((MvPolynomial.C W.a₁) ^ 3) * ((F 1) ^ 3)) * (F 2))) + (((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 4))) + (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (F 0)) * ((F 1) ^ 2)) * (F 2))) + (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) + ((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 3)) * (F 2))) - (((((MvPolynomial.C W.a₁) ^ 2) * (MvPolynomial.C W.a₄)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - (((((12 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) - (((((6 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 0) ^ 3)) * (F 2))) + (((((4 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - ((((((8 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((((6 * (MvPolynomial.C W.a₁)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) - ((((MvPolynomial.C W.a₁) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 1)) * ((F 2) ^ 3))) + (((8 * ((MvPolynomial.C W.a₂) ^ 3)) * ((F 0) ^ 3)) * (F 2))) - (((((8 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + ((((12 * ((MvPolynomial.C W.a₂) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - ((((9 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - (((((4 * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3))) + ((((6 * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3))) + ((((MvPolynomial.C W.a₃) ^ 3) * (F 1)) * ((F 2) ^ 3))) - ((((3 * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3))) + (((MvPolynomial.C W.a₄) ^ 3) * ((F 2) ^ 4))) + (((((MvPolynomial.C W.a₁) ^ 4) * (F 0)) * ((F 1) ^ 2)) * (F 2))) - (((((3 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₂)) * ((F 0) ^ 2)) * (F 1)) * (F 2))) + (((((MvPolynomial.C W.a₁) ^ 3) * (MvPolynomial.C W.a₃)) * ((F 1) ^ 2)) * ((F 2) ^ 2))) - (((((2 * ((MvPolynomial.C W.a₁) ^ 3)) * (MvPolynomial.C W.a₄)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + ((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * ((MvPolynomial.C W.a₂) ^ 2)) * ((F 0) ^ 3)) * (F 2))) - ((((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (F 0)) * (F 1)) * ((F 2) ^ 2))) + (((((3 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₄)) * ((F 0) ^ 2)) * ((F 2) ^ 2))) - (((((2 * ((MvPolynomial.C W.a₁) ^ 2)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 1)) * ((F 2) ^ 3))) + (((((MvPolynomial.C W.a₁) ^ 2) * ((MvPolynomial.C W.a₄) ^ 2)) * (F 0)) * ((F 2) ^ 3))) + (((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₂)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 1)) * ((F 2) ^ 3))) + ((((((2 * (MvPolynomial.C W.a₁)) * (MvPolynomial.C W.a₂)) * (MvPolynomial.C W.a₃)) * (MvPolynomial.C W.a₄)) * (F 0)) * ((F 2) ^ 3))) + ((((MvPolynomial.C W.a₁) * (MvPolynomial.C W.a₃)) * ((MvPolynomial.C W.a₄) ^ 2)) * ((F 2) ^ 4))) - ((((2 * ((MvPolynomial.C W.a₂) ^ 2)) * ((MvPolynomial.C W.a₃) ^ 2)) * (F 0)) * ((F 2) ^ 3))) - ((((MvPolynomial.C W.a₂) * ((MvPolynomial.C W.a₃) ^ 2)) * (MvPolynomial.C W.a₄)) * ((F 2) ^ 4))) : MvPolynomial (Fin 3) K).IsHomogeneous (4 * d)
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((h1).sub (h5)).sub (h9)).add (h12)).sub (h17)).sub (h20)).add (h24)).sub (h29)).add (h33)).sub (h36)).sub (h40)).add (h45)).add (h50)).add (h53)).sub (h57)).sub (h62)).add (h65)).sub (h69)).sub (h73)).sub (h77)).add (h80)).sub (h85)).add (h89)).sub (h93)).add (h95)).add (h97)).add (h102)).add (h106)).add (h109)).sub (h112)).sub (h117)).sub (h121)).add (h124)).sub (h130)).add (h134)).sub (h138)).add (h142)).sub (h146)).add (h150)).sub (h153)).sub (h157)).add (h161)).add (h164)).sub (h168)).add (h171)).add (h175)).sub (h180)).add (h183)).sub (h187)).add (h190)).sub (h194)).add (h197)).sub (h201)).add (h204)).add (h208)).add (h214)).add (h217)).sub (h221)).sub (h224)

/-- The generic addition formula agrees on the whole basic open, not just at its centre. -/
private theorem addForms_on_yCrossOpen
    (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (u v : MvPolynomial (Fin 3) K) (A B : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hF : ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (hG : ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) v ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms G (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (B Q)).point =
        (⟦evaluateForms G (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q)
        (u * v * yCrossOpen F G) ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms (addForms W F G) (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q + B Q)).point =
        (⟦evaluateForms (addForms W F G) (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
  intro Q hQ
  simp only [MvPolynomial.eval₂_mul, mul_ne_zero_iff] at hQ
  obtain ⟨hFns, hFpt⟩ := hF Q hQ.1.1
  obtain ⟨hGns, hGpt⟩ := hG Q hQ.1.2
  have hne : ¬ evaluateForms F (pointCoordinates W Q) ≈
      evaluateForms G (pointCoordinates W Q) := by
    apply WeierstrassCurve.Projective.not_equiv_of_Y_ne
    apply sub_ne_zero.mp
    simpa only [yCrossOpen_eval] using hQ.2
  exact ⟨addForms_nonsingular W F G _ hFns hGns hne,
    addForms_point W F G _ _ _ hFpt hGpt hne⟩


private theorem doubleSubForms_homogeneous
    (F : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) :
    ∀ i, (doubleSubForms W F i).IsHomogeneous (4 * d) := by
  have hZ : ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.dblZ F).IsHomogeneous
      (4 * d) := by
    rw [WeierstrassCurve.Projective.dblZ, WeierstrassCurve.Projective.negY]
    have hn := ((hF 1).neg.sub ((hF 0).C_mul W.a₁)).sub ((hF 2).C_mul W.a₃)
    convert (hF 2).mul (((hF 1).sub hn).pow 3) using 1 <;> omega
  intro i
  fin_cases i
  · exact dblX_forms_homogeneous W F d hF
  · change ((W.baseChange (MvPolynomial (Fin 3) K)).toProjective.dblY F).IsHomogeneous _
    rw [WeierstrassCurve.Projective.dblY, WeierstrassCurve.Projective.negY_eq]
    exact ((negDblY_forms_homogeneous W F d hF).neg.sub
      ((dblX_forms_homogeneous W F d hF).C_mul W.a₁)).sub (hZ.C_mul W.a₃)
  · exact hZ

def HasPolynomialChart (A : W⟮Kbar⟯ → W⟮Kbar⟯) (P : W⟮Kbar⟯) : Prop :=
  ∃ (u : MvPolynomial (Fin 3) K) (a d : ℕ) (F : Fin 3 → MvPolynomial (Fin 3) K),
    u.IsHomogeneous a ∧ (∀ i, (F i).IsHomogeneous d) ∧
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P) u ≠ 0 ∧
    ∀ Q, MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ : WeierstrassCurve.Projective.PointClass Kbar)

theorem HasPolynomialChart.double (A : W⟮Kbar⟯ → W⟮Kbar⟯) (P : W⟮Kbar⟯)
    (h : HasPolynomialChart W A P) : HasPolynomialChart W (fun Q => A Q + A Q) P := by
  rcases h with ⟨u, a, d, F, hu, hF, hP, hQ⟩
  refine ⟨u, a, 4 * d, doubleSubForms W F, hu,
    doubleSubForms_homogeneous W F d hF, hP, ?_⟩
  intro Q hQu
  obtain ⟨hFns, hFpt⟩ := hQ Q hQu
  exact doubleSubForms_chart W F _ (A Q) hFpt hFns

private theorem crossOpen_covers_distinct (F G : Fin 3 → MvPolynomial (Fin 3) K)
    (P : Fin 3 → Kbar)
    (hF : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms F P))
    (hG : (W.baseChange Kbar).toProjective.Nonsingular (evaluateForms G P))
    (hne : ¬ evaluateForms F P ≈ evaluateForms G P) :
    MvPolynomial.eval₂ (algebraMap K Kbar) P (xCrossOpen F G) ≠ 0 ∨
    MvPolynomial.eval₂ (algebraMap K Kbar) P (yCrossOpen F G) ≠ 0 := by
  rw [xCrossOpen_eval, yCrossOpen_eval]
  let f := evaluateForms F P
  let g := evaluateForms G P
  change f 0 * g 2 - g 0 * f 2 ≠ 0 ∨ f 1 * g 2 - g 1 * f 2 ≠ 0
  by_cases hfz : f 2 = 0
  · by_cases hgz : g 2 = 0
    · exact False.elim (hne (WeierstrassCurve.Projective.equiv_of_Z_eq_zero hF hG hfz hgz))
    · right
      simp only [hfz, mul_zero, sub_zero]
      exact mul_ne_zero (WeierstrassCurve.Projective.Y_ne_zero_of_Z_eq_zero hF hfz) hgz
  · by_cases hgz : g 2 = 0
    · right
      simp only [hgz, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (WeierstrassCurve.Projective.Y_ne_zero_of_Z_eq_zero hG hgz) hfz
    · by_contra hc
      push_neg at hc
      exact hne (WeierstrassCurve.Projective.equiv_of_X_eq_of_Y_eq hfz hgz
        (sub_eq_zero.mp hc.1) (sub_eq_zero.mp hc.2))

theorem HasPolynomialChart.add (A B : W⟮Kbar⟯ → W⟮Kbar⟯) (P : W⟮Kbar⟯)
    (hA : HasPolynomialChart W A P) (hB : HasPolynomialChart W B P)
    (hne : A P ≠ B P) : HasPolynomialChart W (fun Q => A Q + B Q) P := by
  rcases hA with ⟨u, a, d, F, hu, hF, huP, huQ⟩
  rcases hB with ⟨v, b, e, G, hv, hG, hvP, hvQ⟩
  obtain ⟨hFns, hFpt⟩ := huQ P huP
  obtain ⟨hGns, hGpt⟩ := hvQ P hvP
  have hdist := addForms_inputs_distinct W F G _ (A P) (B P) hFpt hGpt hne
  rcases crossOpen_covers_distinct W F G _ hFns hGns hdist with hx | hy
  · refine ⟨u * v * xCrossOpen F G, a + b + (d + e), 2 * d + 2 * e,
      addForms W F G, crossOpen_product_homogeneous F G u v a b d e hu hv hF hG,
      addForms_homogeneous W F G d e hF hG, ?_, ?_⟩
    · simpa only [MvPolynomial.eval₂_mul] using mul_ne_zero (mul_ne_zero huP hvP) hx
    · exact addForms_on_crossOpen W F G u v A B huQ hvQ
  · refine ⟨u * v * yCrossOpen F G, a + b + (d + e), 2 * d + 2 * e,
      addForms W F G, (hu.mul hv).mul (yCrossOpen_homogeneous F G d e hF hG),
      addForms_homogeneous W F G d e hF hG, ?_, ?_⟩
    · simpa only [MvPolynomial.eval₂_mul] using mul_ne_zero (mul_ne_zero huP hvP) hy
    · exact addForms_on_yCrossOpen W F G u v A B huQ hvQ

theorem HasPolynomialChart.id (P : W⟮Kbar⟯) :
    HasPolynomialChart W (fun Q => Q) P := by
  refine ⟨1, 0, 1, identityForms (K := K), MvPolynomial.isHomogeneous_one (Fin 3) K, ?_, ?_, ?_⟩
  · intro i
    exact MvPolynomial.isHomogeneous_X K i
  · simp
  · intro Q _
    rw [identityForms_eval]
    exact ⟨pointCoordinates_nonsingular W Q, pointCoordinates_fromAffine W Q⟩

theorem HasPolynomialChart.zero (P : W⟮Kbar⟯) :
    HasPolynomialChart W (fun _ => 0) P := by
  refine ⟨1, 0, 0, zeroForms (K := K), MvPolynomial.isHomogeneous_one (Fin 3) K, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp only [zeroForms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> first
      | exact MvPolynomial.isHomogeneous_zero (Fin 3) K 0
      | exact MvPolynomial.isHomogeneous_one (Fin 3) K
  · simp
  · intro Q _
    rw [zeroForms_eval, WeierstrassCurve.Projective.Point.fromAffine_zero]
    exact ⟨WeierstrassCurve.Projective.nonsingular_zero,
      WeierstrassCurve.Projective.Point.zero_point⟩

private theorem multiplication_polynomial_chart_away_zero (m : ℕ)
    (P : W⟮Kbar⟯) (hP : P ≠ 0) :
    HasPolynomialChart W (fun Q => m • Q) P := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst m
      simpa using HasPolynomialChart.zero W P
    by_cases hm1 : m = 1
    · subst m
      simpa using HasPolynomialChart.id W P
    have hm : 2 ≤ m := by omega
    let k := m / 2
    have hk : k < m := by dsimp [k]; omega
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with heven | hodd
    · have heq : m = k + k := by dsimp [k]; omega
      have hc := HasPolynomialChart.double W (fun Q => k • Q) P (ih k hk)
      simpa only [heq, add_nsmul] using hc
    · have hk1 : k + 1 < m := by dsimp [k]; omega
      have heq : m = (k + 1) + k := by dsimp [k]; omega
      have hdist : (k + 1) • P ≠ k • P := by
        intro h
        apply hP
        exact add_left_cancel (show k • P + P = k • P + 0 by
          simpa only [succ_nsmul, add_zero] using h)
      have hc := HasPolynomialChart.add W (fun Q => (k + 1) • Q) (fun Q => k • Q) P
        (ih (k + 1) hk1) (ih k hk) hdist
      simpa only [heq, add_nsmul] using hc

private theorem multiplication_pow_two_polynomial_chart (r : ℕ) (P : W⟮Kbar⟯) :
    HasPolynomialChart W (fun Q => (2 ^ r) • Q) P := by
  induction r with
  | zero => simpa using HasPolynomialChart.id W P
  | succ r ih =>
    have h := HasPolynomialChart.double W (fun Q => (2 ^ r) • Q) P ih
    simpa only [pow_succ, Nat.mul_comm (2 ^ r) 2, mul_nsmul, two_nsmul, nsmul_add] using h

private theorem multiplication_localFormula_of_origin (m : ℕ)
    (h0 : HasPolynomialChart W (fun Q : W⟮Kbar⟯ => m • Q) (0 : W⟮Kbar⟯)) :
    ∀ P : W⟮Kbar⟯,
      ∃ (openForm : MvPolynomial (Fin 3) K) (openDegree formDegree : ℕ)
        (forms : Fin 3 → MvPolynomial (Fin 3) K),
        openForm.IsHomogeneous openDegree ∧
        (∀ i, (forms i).IsHomogeneous formDegree) ∧
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P) openForm ≠ 0 ∧
        ∀ Q : W⟮Kbar⟯,
          MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) openForm ≠ 0 →
          (W.baseChange Kbar).toProjective.Nonsingular
            (evaluateForms forms (pointCoordinates W Q)) ∧
          (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
            (⟦evaluateForms forms (pointCoordinates W Q)⟧ :
              WeierstrassCurve.Projective.PointClass Kbar) := by
  intro P
  change HasPolynomialChart W (fun Q => m • Q) P
  by_cases hP : P = 0
  · simpa only [hP] using h0
  · exact multiplication_polynomial_chart_away_zero W m P hP


theorem multiplication_galois_equivariant (m : ℕ)
    (σ : Kbar ≃ₐ[K] Kbar) (P : W⟮Kbar⟯) :
    (nsmulAddMonoidHom m : W⟮Kbar⟯ →+ W⟮Kbar⟯)
      (galoisPointMap W σ P) =
      galoisPointMap W σ ((nsmulAddMonoidHom m : W⟮Kbar⟯ →+ W⟮Kbar⟯) P) := by
  change m • galoisPointMap W σ P = galoisPointMap W σ (m • P)
  exact (map_nsmul (galoisPointMap W σ) m P).symm

private theorem multiplication_finite_kernel [CharZero Kbar] (m : ℕ) (hm : m ≠ 0) :
    Finite (nsmulAddMonoidHom (α := W⟮Kbar⟯) m).ker := by
  have hfin := NT0213PortOldZSMulActual.finite_torsionBy (W.baseChange Kbar) m hm
  simpa only [torsionBy, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] using hfin

private theorem exists_nonzero_geometric_point :
    ∃ P : W⟮Kbar⟯, P ≠ 0 := by
  let V := W.baseChange Kbar
  let q : Kbar[X] := X ^ 2 + C (V.a₃) * X - C V.a₆
  have hdeg : q.degree ≠ 0 := by
    have hc : q.coeff 2 = 1 := by
      dsimp [q]
      simp
    intro hd
    have hz := (Polynomial.degree_le_iff_coeff_zero q 0).mp (le_of_eq hd) 2 (by norm_num)
    rw [hc] at hz
    exact one_ne_zero hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  have hxy : V.toAffine.Equation 0 y := by
    have hy' := hy.eq_zero
    dsimp [q] at hy'
    rw [WeierstrassCurve.Affine.equation_iff']
    simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow] using hy'
  have hns : V.toAffine.Nonsingular 0 y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
  exact ⟨.some 0 y hns, WeierstrassCurve.Affine.Point.some_ne_zero hns⟩

private theorem multiplication_nonconstant [CharZero Kbar] (m : ℕ) (hm : m ≠ 0) :
    ∃ P : W⟮Kbar⟯, (nsmulAddMonoidHom (α := W⟮Kbar⟯) m) P ≠ 0 := by
  obtain ⟨Q, hQ⟩ := exists_nonzero_geometric_point (Kbar := Kbar) W
  obtain ⟨P, hP⟩ := NT0213ActualMultiplicationWard.nsmul_surjective
    (W.baseChange Kbar) m hm Q
  refine ⟨P, ?_⟩
  change m • P ≠ 0
  have hP' : m • P = Q := hP
  exact hP'.symm ▸ hQ

private noncomputable def multiplication_pow_two_regular [CharZero Kbar] (r : ℕ) :
    RegularIsogeny (Kbar := Kbar) W W where
  toPointHom := nsmulAddMonoidHom (2 ^ r)
  localFormula := by
    intro P
    simpa only [nsmulAddMonoidHom_apply] using
      multiplication_pow_two_polynomial_chart W r P
  galoisEquivariant := multiplication_galois_equivariant W (2 ^ r)
  finiteKernel := multiplication_finite_kernel W (2 ^ r) (pow_ne_zero _ (by norm_num))
  nonconstant := multiplication_nonconstant W (2 ^ r) (pow_ne_zero _ (by norm_num))


private noncomputable def constantForms (R : W⟮K⟯) : Fin 3 → MvPolynomial (Fin 3) K :=
  fun i => MvPolynomial.C ((pointCoordinates W R) i)

private theorem constantForms_homogeneous (R : W⟮K⟯) (i : Fin 3) :
    (constantForms W R i).IsHomogeneous 0 := by
  exact MvPolynomial.isHomogeneous_C (σ := Fin 3) ((pointCoordinates W R) i)

private theorem constantForms_eval (R : W⟮K⟯) :
    evaluateForms (constantForms W R) (pointCoordinates W R) = pointCoordinates W R := by
  funext i
  simp [constantForms, evaluateForms]

theorem HasPolynomialChart.add_const [IsAlgClosed K] (A : W⟮K⟯ → W⟮K⟯)
    (P R : W⟮K⟯) (hA : HasPolynomialChart W A P) (hne : A P ≠ R) :
    HasPolynomialChart W (fun Q => A Q + R) P := by
  have hR : HasPolynomialChart W (fun _ : W⟮K⟯ => R) P := by
    refine ⟨1, 0, 0, constantForms W R,
      MvPolynomial.isHomogeneous_one (Fin 3) K,
      constantForms_homogeneous W R, by simp, ?_⟩
    intro Q _
    have heval : evaluateForms (constantForms W R) (pointCoordinates W Q) =
        pointCoordinates W R := by
      funext i
      simp [constantForms, evaluateForms]
    rw [heval]
    exact ⟨pointCoordinates_nonsingular W R, pointCoordinates_fromAffine W R⟩
  exact HasPolynomialChart.add W A (fun _ => R) P hA hR hne

private theorem eval₂_bind₁_forms (H : Fin 3 → MvPolynomial (Fin 3) K)
    (p : MvPolynomial (Fin 3) K) (Q : Fin 3 → K) :
    MvPolynomial.eval₂ (RingHom.id K) Q (MvPolynomial.bind₁ H p) =
      MvPolynomial.eval₂ (RingHom.id K)
        (evaluateForms H Q) p := by
  simpa only [MvPolynomial.coe_eval₂Hom] using
    (MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) Q H p)

private theorem bind₁_forms_homogeneous
    (H : Fin 3 → MvPolynomial (Fin 3) K) (p : MvPolynomial (Fin 3) K)
    (d e : ℕ) (hp : p.IsHomogeneous d)
    (hH : ∀ i, (H i).IsHomogeneous e) :
    (MvPolynomial.bind₁ H p).IsHomogeneous (e * d) := by
  simpa only [← MvPolynomial.eval₂Hom_C_eq_bind₁,
    MvPolynomial.coe_eval₂Hom] using
    (hp.eval₂ MvPolynomial.C H
      (fun c => MvPolynomial.isHomogeneous_C (σ := Fin 3) c) hH)

private theorem homogeneous_eval_smul
    (p : MvPolynomial (Fin 3) K) (d : ℕ) (hp : p.IsHomogeneous d)
    (a : K) (Q : Fin 3 → K) :
    MvPolynomial.eval₂ (RingHom.id K) (a • Q) p =
      a ^ d * MvPolynomial.eval₂ (RingHom.id K) Q p := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib]
  have hsdeg := hp.degree_eq_sum_deg_support hs
  rw [Finset.prod_pow_eq_pow_sum]
  have hsdeg' : d = ∑ i, s i := by
    calc
      d = ∑ i ∈ s.support, s i := hsdeg
      _ = ∑ i, s i := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi
        exact Finsupp.notMem_support_iff.mp hi)
  rw [← hsdeg']
  ring

private theorem homogeneous_forms_preserve_equiv
    (H : Fin 3 → MvPolynomial (Fin 3) K) (e : ℕ)
    (hH : ∀ i, (H i).IsHomogeneous e)
    (P Q : Fin 3 → K) (hPQ : P ≈ Q) :
    evaluateForms H P ≈ evaluateForms H Q := by
  obtain ⟨u, hu⟩ := hPQ
  refine ⟨u ^ e, ?_⟩
  funext i
  change (u : K) ^ e * evaluateForms H Q i = evaluateForms H P i
  rw [← hu]
  exact (homogeneous_eval_smul (H i) e (hH i) (u : K) Q).symm

private theorem homogeneous_eval₂_smul
    (p : MvPolynomial (Fin 3) K) (d : ℕ) (hp : p.IsHomogeneous d)
    (a : Kbar) (Q : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (algebraMap K Kbar) (a • Q) p =
      a ^ d * MvPolynomial.eval₂ (algebraMap K Kbar) Q p := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib]
  have hsdeg := hp.degree_eq_sum_deg_support hs
  rw [Finset.prod_pow_eq_pow_sum]
  have hsdeg' : d = ∑ i, s i := by
    calc
      d = ∑ i ∈ s.support, s i := hsdeg
      _ = ∑ i, s i := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi
        exact Finsupp.notMem_support_iff.mp hi)
  rw [← hsdeg']
  ring

private theorem homogeneous_forms_preserve_equiv₂
    (H : Fin 3 → MvPolynomial (Fin 3) K) (e : ℕ)
    (hH : ∀ i, (H i).IsHomogeneous e)
    (P Q : Fin 3 → Kbar) (hPQ : P ≈ Q) :
    evaluateForms H P ≈ evaluateForms H Q := by
  obtain ⟨u, hu⟩ := hPQ
  refine ⟨u ^ e, ?_⟩
  funext i
  change (u : Kbar) ^ e * evaluateForms H Q i = evaluateForms H P i
  rw [← hu]
  exact (homogeneous_eval₂_smul (H i) e (hH i) (u : Kbar) Q).symm

private theorem eval₂_bind₁_forms_general
    (H : Fin 3 → MvPolynomial (Fin 3) K)
    (p : MvPolynomial (Fin 3) K) (Q : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (algebraMap K Kbar) Q (MvPolynomial.bind₁ H p) =
      MvPolynomial.eval₂ (algebraMap K Kbar) (evaluateForms H Q) p := by
  simpa only [MvPolynomial.coe_eval₂Hom] using
    (MvPolynomial.eval₂Hom_bind₁ (algebraMap K Kbar) Q H p)

theorem HasPolynomialChart.comp (A B : W⟮Kbar⟯ → W⟮Kbar⟯)
    (P : W⟮Kbar⟯) (hA : HasPolynomialChart W A P)
    (hB : HasPolynomialChart W B (A P)) :
    HasPolynomialChart W (fun Q => B (A Q)) P := by
  rcases hA with ⟨u, a, d, F, hu, hF, huP, huQ⟩
  rcases hB with ⟨v, b, e, G, hv, hG, hvP, hvQ⟩
  let w := u * MvPolynomial.bind₁ F v
  let H := fun i => MvPolynomial.bind₁ F (G i)
  refine ⟨w, a + d * b, d * e, H,
    hu.mul (bind₁_forms_homogeneous F v b d hv hF),
    (fun i => bind₁_forms_homogeneous F (G i) e d (hG i) hF), ?_, ?_⟩
  · obtain ⟨_, hFpt⟩ := huQ P huP
    have heq : evaluateForms F (pointCoordinates W P) ≈
        pointCoordinates W (A P) := Quotient.exact
      (hFpt.symm.trans (pointCoordinates_fromAffine W (A P)))
    obtain ⟨s, hs⟩ := heq
    have hvF : MvPolynomial.eval₂ (algebraMap K Kbar)
        (evaluateForms F (pointCoordinates W P)) v ≠ 0 := by
      rw [← hs]
      change MvPolynomial.eval₂ (algebraMap K Kbar)
        ((s : Kbar) • pointCoordinates W (A P)) v ≠ 0
      rw [homogeneous_eval₂_smul v b hv]
      exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hvP
    simp only [w, MvPolynomial.eval₂_mul, eval₂_bind₁_forms_general]
    exact mul_ne_zero huP hvF
  · intro Q hQ
    simp only [w, MvPolynomial.eval₂_mul, mul_ne_zero_iff] at hQ
    have hQu : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 := by
      exact hQ.1
    obtain ⟨hFns, hFpt⟩ := huQ Q hQu
    have heq : evaluateForms F (pointCoordinates W Q) ≈
        pointCoordinates W (A Q) := Quotient.exact
      (hFpt.symm.trans (pointCoordinates_fromAffine W (A Q)))
    obtain ⟨s, hs⟩ := heq
    have hvF : MvPolynomial.eval₂ (algebraMap K Kbar)
        (evaluateForms F (pointCoordinates W Q)) v ≠ 0 := by
      rw [← eval₂_bind₁_forms_general]
      exact hQ.2
    have hvA : MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W (A Q)) v ≠ 0 := by
      intro hz
      apply hvF
      rw [← hs]
      change MvPolynomial.eval₂ (algebraMap K Kbar)
        ((s : Kbar) • pointCoordinates W (A Q)) v = 0
      rw [homogeneous_eval₂_smul v b hv, hz, mul_zero]
    obtain ⟨hGns, hGpt⟩ := hvQ (A Q) hvA
    have heqG : evaluateForms H (pointCoordinates W Q) ≈
        evaluateForms G (pointCoordinates W (A Q)) := by
      have heval : evaluateForms H (pointCoordinates W Q) =
          evaluateForms G (evaluateForms F (pointCoordinates W Q)) := by
        funext i
        exact eval₂_bind₁_forms_general F (G i) (pointCoordinates W Q)
      rw [heval]
      exact homogeneous_forms_preserve_equiv₂ G e hG _ _ ⟨s, hs⟩
    exact ⟨(WeierstrassCurve.Projective.nonsingular_of_equiv heqG).mpr hGns,
      hGpt.trans (Quotient.eq.mpr heqG).symm⟩

theorem multiplication_origin_chart_algClosed
    [IsAlgClosed K] [CharZero K] (m : ℕ) (hm : m ≠ 0) :
    HasPolynomialChart (Kbar := K) W
      (fun Q : W⟮K⟯ => m • Q) 0 := by
  obtain ⟨R, hR2⟩ := multiplication_nonconstant (Kbar := K) W (2 * m)
    (mul_ne_zero (by norm_num) hm)
  change (2 * m) • R ≠ 0 at hR2
  have hR : R ≠ 0 := by
    intro h
    apply hR2
    rw [h]
    simp
  have hR2' : m • R + m • R ≠ 0 := by
    simpa only [mul_nsmul, two_nsmul, nsmul_add] using hR2
  have hRneg : m • R ≠ -(m • R) := by
    intro h
    apply hR2'
    calc
      m • R + m • R = m • R + -(m • R) := congrArg (fun T => m • R + T) h
      _ = 0 := add_neg_cancel _
  have htrans : HasPolynomialChart (Kbar := K) W
      (fun Q : W⟮K⟯ => Q + R) 0 :=
    HasPolynomialChart.add_const W (fun Q : W⟮K⟯ => Q) 0 R
      (HasPolynomialChart.id W 0) (by simpa using hR.symm)
  have hmul : HasPolynomialChart (Kbar := K) W
      (fun Q : W⟮K⟯ => m • Q) R :=
    multiplication_polynomial_chart_away_zero W m R hR
  have hcomp : HasPolynomialChart (Kbar := K) W
      (fun Q : W⟮K⟯ => m • (Q + R)) 0 :=
    HasPolynomialChart.comp W (fun Q : W⟮K⟯ => Q + R)
      (fun Q : W⟮K⟯ => m • Q) 0 htrans (by simpa using hmul)
  have hback : HasPolynomialChart (Kbar := K) W
      (fun Q : W⟮K⟯ => m • (Q + R) + -(m • R)) 0 :=
    HasPolynomialChart.add_const W
      (fun Q : W⟮K⟯ => m • (Q + R)) 0 (-(m • R)) hcomp
      (by simpa using hRneg)
  simpa only [nsmul_add, add_assoc, add_neg_cancel, add_zero] using hback


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_chart_field.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]

private noncomputable def chartCoefficientSet
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) : Finset Kbar := by
  classical
  exact u.coeffs ∪ Finset.univ.biUnion (fun i => (F i).coeffs)

noncomputable def chartGaloisField
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) :
    FiniteGaloisIntermediateField K Kbar := by
  letI : IsAlgClosure K Kbar := ⟨inferInstance, inferInstance⟩
  exact FiniteGaloisIntermediateField.adjoin K
    (chartCoefficientSet u F : Set Kbar)

private theorem chartGaloisField_contains_open
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) :
    (u.coeffs : Set Kbar) ⊆
      (chartGaloisField (K := K) u F).toIntermediateField := by
  classical
  letI : IsAlgClosure K Kbar := ⟨inferInstance, inferInstance⟩
  intro a ha
  apply FiniteGaloisIntermediateField.subset_adjoin K
    (chartCoefficientSet u F : Set Kbar)
  exact Finset.mem_union_left _ ha

private theorem chartGaloisField_contains_form
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) (i : Fin 3) :
    ((F i).coeffs : Set Kbar) ⊆
      (chartGaloisField (K := K) u F).toIntermediateField := by
  classical
  letI : IsAlgClosure K Kbar := ⟨inferInstance, inferInstance⟩
  intro a ha
  apply FiniteGaloisIntermediateField.subset_adjoin K
    (chartCoefficientSet u F : Set Kbar)
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩

theorem chartGaloisField_lift_open
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) :
    ∃ v : MvPolynomial (Fin 3) (chartGaloisField (K := K) u F),
      MvPolynomial.map (algebraMap (chartGaloisField (K := K) u F) Kbar) v = u := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  exact ⟨⟨a, (chartGaloisField_contains_open (K := K) u F) ha⟩, rfl⟩

theorem chartGaloisField_lift_forms
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) :
    ∃ G : Fin 3 → MvPolynomial (Fin 3) (chartGaloisField (K := K) u F),
      ∀ i, MvPolynomial.map
        (algebraMap (chartGaloisField (K := K) u F) Kbar) (G i) = F i := by
  classical
  choose G hG using fun i =>
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      (show ((F i).coeffs : Set Kbar) ⊆ Set.range
          (algebraMap (chartGaloisField (K := K) u F) Kbar) from by
        intro a ha
        exact ⟨⟨a, (chartGaloisField_contains_form (K := K) u F i) ha⟩, rfl⟩)
  exact ⟨G, hG⟩


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_chart_conjugation.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
  LeanNTBench.EllipticCurve

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (W : WeierstrassCurve K) [W.IsElliptic]

theorem pointCoordinates_galois (σ : Kbar ≃ₐ[K] Kbar)
    (P : W⟮Kbar⟯) :
    pointCoordinates W (galoisPointMap W σ P) =
      σ ∘ pointCoordinates W P := by
  cases P with
  | zero =>
      change pointCoordinates W (galoisPointMap W σ (0 : W⟮Kbar⟯)) =
        σ ∘ pointCoordinates W (0 : W⟮Kbar⟯)
      have hz : galoisPointMap W σ (0 : W⟮Kbar⟯) = 0 := map_zero _
      rw [hz]
      funext i
      fin_cases i <;> simp [pointCoordinates]
  | some x y h =>
      funext i
      fin_cases i <;> simp [pointCoordinates, galoisPointMap,
        WeierstrassCurve.Affine.Point.map]

theorem eval₂_galois (σ : Kbar ≃ₐ[K] Kbar)
    (p : MvPolynomial (Fin 3) Kbar) (Q : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (RingHom.id Kbar) Q
      (MvPolynomial.map σ.toRingHom p) =
    σ (MvPolynomial.eval₂ (RingHom.id Kbar) (σ.symm ∘ Q) p) := by
  rw [MvPolynomial.eval₂_map]
  have h := MvPolynomial.eval₂_comp_right σ.toRingHom
    (RingHom.id Kbar) (σ.symm ∘ Q) p
  simpa [Function.comp_def] using h.symm

def closureEval (F : Fin 3 → MvPolynomial (Fin 3) Kbar)
    (Q : Fin 3 → Kbar) : Fin 3 → Kbar :=
  fun i => MvPolynomial.eval₂ (RingHom.id Kbar) Q (F i)

private theorem closureEval_galois (σ : Kbar ≃ₐ[K] Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar) (Q : W⟮Kbar⟯) :
    closureEval (fun i => MvPolynomial.map σ.toRingHom (F i))
        (pointCoordinates W Q) =
      σ ∘ closureEval F (pointCoordinates W (galoisPointMap W σ.symm Q)) := by
  funext i
  change MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
      (MvPolynomial.map σ.toRingHom (F i)) =
    σ (MvPolynomial.eval₂ (RingHom.id Kbar)
      (pointCoordinates W (galoisPointMap W σ.symm Q)) (F i))
  rw [pointCoordinates_galois]
  exact eval₂_galois σ (F i) (pointCoordinates W Q)

theorem closurePoint_nonsingular (P : W⟮Kbar⟯) :
    (W.baseChange Kbar).toProjective.Nonsingular (pointCoordinates W P) := by
  cases P with
  | zero => exact WeierstrassCurve.Projective.nonsingular_zero
  | some x y h =>
      change (W.baseChange Kbar).toProjective.Nonsingular ![x, y, 1]
      exact (WeierstrassCurve.Projective.nonsingular_some ..).mpr h

theorem closurePoint_fromAffine (P : W⟮Kbar⟯) :
    (WeierstrassCurve.Projective.Point.fromAffine P).point =
      (⟦pointCoordinates W P⟧ : WeierstrassCurve.Projective.PointClass Kbar) := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem conjugate_closure_chart
    (A : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hA : ∀ (σ : Kbar ≃ₐ[K] Kbar) P,
      A (galoisPointMap W σ P) = galoisPointMap W σ (A P))
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar)
    (hchart : ∀ R : W⟮Kbar⟯,
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W R) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (closureEval F (pointCoordinates W R)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A R)).point =
        (⟦closureEval F (pointCoordinates W R)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (σ : Kbar ≃ₐ[K] Kbar) (Q : W⟮Kbar⟯)
    (hu : MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
      (MvPolynomial.map σ.toRingHom u) ≠ 0) :
    (W.baseChange Kbar).toProjective.Nonsingular
      (closureEval (fun i => MvPolynomial.map σ.toRingHom (F i))
        (pointCoordinates W Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
      (⟦closureEval (fun i => MvPolynomial.map σ.toRingHom (F i))
        (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
  let Q' := galoisPointMap W σ.symm Q
  have hQ' : galoisPointMap W σ Q' = Q := by
    change σ • σ⁻¹ • Q = Q
    exact smul_inv_smul σ Q
  have hu' : MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q') u ≠ 0 := by
    have heval := eval₂_galois σ u (pointCoordinates W Q)
    rw [← pointCoordinates_galois W σ.symm Q] at heval
    intro hz
    apply hu
    rw [heval, hz, map_zero]
  obtain ⟨hFns, hFpt⟩ := hchart Q' hu'
  have hfequiv : closureEval F (pointCoordinates W Q') ≈
      pointCoordinates W (A Q') := Quotient.exact
    (hFpt.symm.trans (closurePoint_fromAffine W (A Q')))
  have hmap : (σ ∘ closureEval F (pointCoordinates W Q')) ≈
      (σ ∘ pointCoordinates W (A Q')) :=
    (WeierstrassCurve.Projective.comp_equiv_comp σ.toRingHom hFns
      (closurePoint_nonsingular W (A Q'))).mpr hfequiv
  have htarget : galoisPointMap W σ (A Q') = A Q := by
    rw [← hA σ Q', hQ']
  have hequiv :
      closureEval (fun i => MvPolynomial.map σ.toRingHom (F i))
          (pointCoordinates W Q) ≈ pointCoordinates W (A Q) := by
    rw [closureEval_galois W σ F Q]
    convert hmap using 1
    rw [← pointCoordinates_galois W σ (A Q'), htarget]
  exact ⟨(WeierstrassCurve.Projective.nonsingular_of_equiv hequiv).mpr
      (closurePoint_nonsingular W (A Q)),
    (closurePoint_fromAffine W (A Q)).trans (Quotient.eq.mpr hequiv).symm⟩


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_chart_symmetrization.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable local instance : DecidableEq (L ≃ₐ[K] L) := Classical.decEq _

noncomputable def chartDenominator
    (F : Fin 3 → MvPolynomial (Fin 3) L) : MvPolynomial (Fin 3) L := by
  classical
  exact ∏ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom (F 1)

noncomputable def chartNumeratorBase
    (F : Fin 3 → MvPolynomial (Fin 3) L) (j : Fin 3) :
    MvPolynomial (Fin 3) L := by
  classical
  exact F j * ∏ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
    MvPolynomial.map σ.toRingHom (F 1)

noncomputable def chartNumerator
    (F : Fin 3 → MvPolynomial (Fin 3) L) (j : Fin 3) :
    MvPolynomial (Fin 3) L := by
  classical
  exact ∑ σ : L ≃ₐ[K] L,
    MvPolynomial.map σ.toRingHom (chartNumeratorBase (K := K) F j)

theorem chartDenominator_fixed (F : Fin 3 → MvPolynomial (Fin 3) L)
    (τ : L ≃ₐ[K] L) :
    MvPolynomial.map τ.toRingHom (chartDenominator (K := K) F) =
      chartDenominator (K := K) F := by
  classical
  unfold chartDenominator
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft τ)
  intro σ
  rw [MvPolynomial.map_map]
  rfl

theorem chartNumerator_fixed (F : Fin 3 → MvPolynomial (Fin 3) L)
    (j : Fin 3) (τ : L ≃ₐ[K] L) :
    MvPolynomial.map τ.toRingHom (chartNumerator (K := K) F j) =
      chartNumerator (K := K) F j := by
  classical
  unfold chartNumerator
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rw [MvPolynomial.map_map]
  rfl

theorem chartNumeratorBase_one (F : Fin 3 → MvPolynomial (Fin 3) L) :
    chartNumeratorBase (K := K) F 1 = chartDenominator (K := K) F := by
  classical
  unfold chartNumeratorBase chartDenominator
  have hid : MvPolynomial.map (1 : L ≃ₐ[K] L).toRingHom (F 1) = F 1 := by
    change MvPolynomial.map (RingHom.id L) (F 1) = F 1
    exact MvPolynomial.map_id _
  simpa only [hid] using (Finset.mul_prod_erase (Finset.univ : Finset (L ≃ₐ[K] L))
    (fun σ => MvPolynomial.map σ.toRingHom (F 1)) (Finset.mem_univ (1 : L ≃ₐ[K] L)))

theorem chartNumerator_one (F : Fin 3 → MvPolynomial (Fin 3) L) :
    chartNumerator (K := K) F 1 =
      Fintype.card (L ≃ₐ[K] L) • chartDenominator (K := K) F := by
  classical
  unfold chartNumerator
  rw [chartNumeratorBase_one (K := K)]
  calc
    ∑ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom (chartDenominator (K := K) F) =
      ∑ _σ : L ≃ₐ[K] L, chartDenominator (K := K) F := by
        apply Finset.sum_congr rfl
        intro σ _
        exact chartDenominator_fixed (K := K) F σ
    _ = Fintype.card (L ≃ₐ[K] L) • chartDenominator (K := K) F := by simp

private theorem chartNumeratorBase_homogeneous
    (F : Fin 3 → MvPolynomial (Fin 3) L) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (j : Fin 3) :
    (chartNumeratorBase (K := K) F j).IsHomogeneous
      (d + ∑ _σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1, d) := by
  classical
  unfold chartNumeratorBase
  apply (hF j).mul
  apply MvPolynomial.IsHomogeneous.prod
  intro σ _
  exact (hF 1).map σ.toRingHom

theorem chartNumerator_homogeneous
    (F : Fin 3 → MvPolynomial (Fin 3) L) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (j : Fin 3) :
    (chartNumerator (K := K) F j).IsHomogeneous
      (d + ∑ _σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1, d) := by
  classical
  unfold chartNumerator
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  exact (chartNumeratorBase_homogeneous (K := K) F d hF j).map σ.toRingHom


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_galois_norm.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def conjugateProduct (f : MvPolynomial ι L) :
    MvPolynomial ι L := by
  classical
  exact ∏ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom f

theorem conjugateProduct_fixed (f : MvPolynomial ι L)
    (τ : L ≃ₐ[K] L) :
    MvPolynomial.map τ.toRingHom (conjugateProduct (K := K) f) =
      conjugateProduct (K := K) f := by
  classical
  unfold conjugateProduct
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft τ)
  intro σ
  rw [MvPolynomial.map_map]
  rfl

theorem conjugateProduct_descends (f : MvPolynomial ι L) :
    ∃ g : MvPolynomial ι K,
      MvPolynomial.map (algebraMap K L) g = conjugateProduct (K := K) f := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨m, _, hm⟩ := MvPolynomial.mem_coeffs_iff.mp ha
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) a).mpr
  intro σ
  have h := congrArg (MvPolynomial.coeff m) (conjugateProduct_fixed (K := K) f σ)
  simpa only [MvPolynomial.coeff_map, hm] using h

theorem conjugateProduct_homogeneous (f : MvPolynomial ι L) (d : ℕ)
    (hf : f.IsHomogeneous d) :
    (conjugateProduct (K := K) f).IsHomogeneous
      (d * Fintype.card (L ≃ₐ[K] L)) := by
  classical
  unfold conjugateProduct
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun σ : L ≃ₐ[K] L => MvPolynomial.map σ.toRingHom f)
    (fun _ => d) (by
      intro σ _
      exact hf.map σ.toRingHom)
  simpa [mul_comm] using h


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_trace_ratio.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve.Projective

variable {L I : Type*} [Field L] [Fintype I]

theorem trace_forms_equiv_of_ratio
    (B : I → Fin 3 → L) (D : L) (T : Fin 3 → L)
    (hterm : ∀ σ j, B σ j * T 1 = D * T j)
    (hD : D ≠ 0) (hT1 : T 1 ≠ 0)
    (hcard : (Fintype.card I : L) ≠ 0) :
    (fun j => ∑ σ, B σ j) ≈ T := by
  classical
  have hsum (j : Fin 3) :
      (∑ σ, B σ j) * T 1 = (Fintype.card I : L) * D * T j := by
    rw [Finset.sum_mul]
    simp_rw [hterm]
    simp [mul_assoc]
  let a : Lˣ := Units.mk0 ((Fintype.card I : L) * D / T 1)
    (div_ne_zero (mul_ne_zero hcard hD) hT1)
  refine ⟨a, ?_⟩
  funext j
  change ((Fintype.card I : L) * D / T 1) * T j = ∑ σ, B σ j
  apply (mul_right_cancel₀ hT1)
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hT1]
  exact (hsum j).symm


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_finite_aut_extension.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]

theorem finite_aut_extends
    (L : FiniteGaloisIntermediateField K Kbar) (τ : L ≃ₐ[K] L) :
    ∃ σ : Kbar ≃ₐ[K] Kbar, σ.restrictNormal L = τ := by
  letI : IsAlgClosure K Kbar := ⟨inferInstance, inferInstance⟩
  exact (AlgEquiv.restrictNormalHom_surjective
    (F := K) (K₁ := L) (E := Kbar)) τ

theorem map_poly_restrict
    (L : FiniteGaloisIntermediateField K Kbar)
    (p : MvPolynomial (Fin 3) L) (σ : Kbar ≃ₐ[K] Kbar) :
    MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map (σ.restrictNormal L).toRingHom p) =
      MvPolynomial.map σ.toRingHom
        (MvPolynomial.map (algebraMap L Kbar) p) := by
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  have heq : (algebraMap L Kbar).comp (σ.restrictNormal L).toRingHom =
      σ.toRingHom.comp (algebraMap L Kbar) := by
    ext x
    exact AlgEquiv.restrictNormal_commutes σ L x
  rw [heq]


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `NT0190GaloisPolynomialDescent.lean` ===== -/

/- Proof-only scratch for NT-0190. To be inlined into its own solution. -/
namespace NT0190GaloisPolynomialDescent

open scoped BigOperators

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem polynomial_descends_of_fixed (f : MvPolynomial ι L)
    (hf : ∀ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom f = f) :
    ∃ g : MvPolynomial ι K, MvPolynomial.map (algebraMap K L) g = f := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨m, _, hm⟩ := MvPolynomial.mem_coeffs_iff.mp ha
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) a).mpr
  intro σ
  have h := congrArg (MvPolynomial.coeff m) (hf σ)
  simpa only [MvPolynomial.coeff_map, hm] using h

noncomputable def conjugateSum (f : MvPolynomial ι L) : MvPolynomial ι L := by
  classical
  exact ∑ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom f

theorem conjugateSum_fixed (f : MvPolynomial ι L) (τ : L ≃ₐ[K] L) :
    MvPolynomial.map τ.toRingHom (conjugateSum (K := K) f) =
      conjugateSum (K := K) f := by
  classical
  unfold conjugateSum
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rw [MvPolynomial.map_map]
  rfl

theorem conjugateSum_descends (f : MvPolynomial ι L) :
    ∃ g : MvPolynomial ι K,
      MvPolynomial.map (algebraMap K L) g = conjugateSum (K := K) f :=
  polynomial_descends_of_fixed _ (conjugateSum_fixed f)


end NT0190GaloisPolynomialDescent

/-! ===== inlined from `nt0190_chart_descent.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open LeanNTBench.EllipticCurve

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

private theorem finite_chart_conjugate_poly
    (L : FiniteGaloisIntermediateField K Kbar)
    (p : MvPolynomial (Fin 3) L) (τ : L ≃ₐ[K] L) :
    ∃ σ : Kbar ≃ₐ[K] Kbar,
      MvPolynomial.map (algebraMap L Kbar)
          (MvPolynomial.map τ.toRingHom p) =
        MvPolynomial.map σ.toRingHom
          (MvPolynomial.map (algebraMap L Kbar) p) := by
  obtain ⟨σ, hσ⟩ := finite_aut_extends L τ
  refine ⟨σ, ?_⟩
  simpa only [hσ] using map_poly_restrict L p σ

private theorem finite_chart_family_conjugate_poly
    (L : FiniteGaloisIntermediateField K Kbar)
    (u : MvPolynomial (Fin 3) L)
    (F : Fin 3 → MvPolynomial (Fin 3) L)
    (τ : L ≃ₐ[K] L) :
    ∃ σ : Kbar ≃ₐ[K] Kbar,
      MvPolynomial.map (algebraMap L Kbar)
          (MvPolynomial.map τ.toRingHom u) =
        MvPolynomial.map σ.toRingHom
          (MvPolynomial.map (algebraMap L Kbar) u) ∧
      ∀ i, MvPolynomial.map (algebraMap L Kbar)
          (MvPolynomial.map τ.toRingHom (F i)) =
        MvPolynomial.map σ.toRingHom
          (MvPolynomial.map (algebraMap L Kbar) (F i)) := by
  obtain ⟨σ, hσ⟩ := finite_aut_extends L τ
  refine ⟨σ, ?_, ?_⟩
  · simpa only [hσ] using map_poly_restrict L u σ
  · intro i
    simpa only [hσ] using map_poly_restrict L (F i) σ

private theorem eval_lift_poly
    (L : FiniteGaloisIntermediateField K Kbar)
    (p : MvPolynomial (Fin 3) L) (Q : Fin 3 → Kbar) :
    MvPolynomial.eval₂ (algebraMap L Kbar) Q p =
      MvPolynomial.eval₂ (RingHom.id Kbar) Q
        (MvPolynomial.map (algebraMap L Kbar) p) := by
  rw [MvPolynomial.eval₂_map]
  rfl

private theorem finite_conjugate_chart
    (A : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hA : ∀ (σ : Kbar ≃ₐ[K] Kbar) P,
      A (galoisPointMap W σ P) = galoisPointMap W σ (A P))
    (L : FiniteGaloisIntermediateField K Kbar)
    (u : MvPolynomial (Fin 3) L)
    (F : Fin 3 → MvPolynomial (Fin 3) L)
    (hchart : ∀ R : W⟮Kbar⟯,
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W R)
          (MvPolynomial.map (algebraMap L Kbar) u) ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (closureEval (fun i => MvPolynomial.map (algebraMap L Kbar) (F i))
          (pointCoordinates W R)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A R)).point =
        (⟦closureEval (fun i => MvPolynomial.map (algebraMap L Kbar) (F i))
          (pointCoordinates W R)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (τ : L ≃ₐ[K] L) (Q : W⟮Kbar⟯)
    (hu : MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
      (MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom u)) ≠ 0) :
    (W.baseChange Kbar).toProjective.Nonsingular
      (closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom (F i))) (pointCoordinates W Q)) ∧
    (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
      (⟦closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom (F i))) (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
  obtain ⟨σ, hσu, hσF⟩ := finite_chart_family_conjugate_poly L u F τ
  have hres := conjugate_closure_chart W A hA
    (MvPolynomial.map (algebraMap L Kbar) u)
    (fun i => MvPolynomial.map (algebraMap L Kbar) (F i))
    hchart σ Q (by simpa only [hσu] using hu)
  have hforms :
      (fun i => MvPolynomial.map σ.toRingHom
        (MvPolynomial.map (algebraMap L Kbar) (F i))) =
      (fun i => MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom (F i))) := by
    funext i
    exact (hσF i).symm
  simpa only [hforms] using hres

private theorem closure_chart_y_nonzero_at_zero
    (A : W⟮Kbar⟯ → W⟮Kbar⟯) (hA0 : A 0 = 0)
    (u : MvPolynomial (Fin 3) Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) Kbar)
    (hu0 : MvPolynomial.eval₂ (RingHom.id Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) u ≠ 0)
    (hchart : ∀ R : W⟮Kbar⟯,
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W R) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (closureEval F (pointCoordinates W R)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A R)).point =
        (⟦closureEval F (pointCoordinates W R)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    MvPolynomial.eval₂ (RingHom.id Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) (F 1) ≠ 0 := by
  have hpt := (hchart 0 hu0).2
  have hcoord :
      (WeierstrassCurve.Projective.Point.fromAffine (A 0)).point =
        (⟦pointCoordinates W (0 : W⟮Kbar⟯)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
    rw [hA0]
    rfl
  have heq : closureEval F (pointCoordinates W (0 : W⟮Kbar⟯)) ≈
      pointCoordinates W (0 : W⟮Kbar⟯) :=
    Quotient.exact (hpt.symm.trans hcoord)
  obtain ⟨s, hs⟩ := heq
  have hs1 := congrFun hs 1
  have hy : (s : Kbar) = MvPolynomial.eval₂ (RingHom.id Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) (F 1) := by
    simpa [closureEval, pointCoordinates, Pi.smul_apply, Units.smul_def] using hs1
  exact hy ▸ s.ne_zero

private theorem product_conjugates_nonzero_at_zero
    (L : FiniteGaloisIntermediateField K Kbar)
    (p : MvPolynomial (Fin 3) L)
    (hp : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) p ≠ 0) :
    MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯))
      (conjugateProduct (K := K) p) ≠ 0 := by
  classical
  unfold conjugateProduct
  rw [MvPolynomial.eval₂_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro τ _
  obtain ⟨σ, hσ⟩ := finite_aut_extends L τ
  have hpoly := map_poly_restrict L p σ
  rw [← hσ] at *
  rw [eval_lift_poly L]
  rw [hpoly]
  have heval := eval₂_galois σ
    (MvPolynomial.map (algebraMap L Kbar) p)
    (pointCoordinates W (0 : W⟮Kbar⟯))
  have hz : galoisPointMap W σ.symm (0 : W⟮Kbar⟯) = 0 := map_zero _
  rw [← pointCoordinates_galois W σ.symm, hz] at heval
  intro hzero
  apply hp
  exact σ.injective (by
    simpa only [← eval_lift_poly L, map_zero] using heval.symm.trans hzero)

private theorem chartNumeratorBase_ratio
    (L : FiniteGaloisIntermediateField K Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) L)
    (Q : Fin 3 → Kbar) (T : Fin 3 → Kbar)
    (τ : L ≃ₐ[K] L)
    (hτ : closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
      (MvPolynomial.map τ.toRingHom (F i))) Q ≈ T) (j : Fin 3) :
    MvPolynomial.eval₂ (algebraMap L Kbar) Q
      (MvPolynomial.map τ.toRingHom (chartNumeratorBase (K := K) F j)) * T 1 =
    MvPolynomial.eval₂ (algebraMap L Kbar) Q
      (chartDenominator (K := K) F) * T j := by
  classical
  let R : MvPolynomial (Fin 3) L :=
    ∏ ρ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
      MvPolynomial.map ρ.toRingHom (F 1)
  have hbase : chartNumeratorBase (K := K) F j = F j * R := rfl
  have hone : chartNumeratorBase (K := K) F 1 = F 1 * R := rfl
  have hden : chartDenominator (K := K) F = F 1 * R := by
    rw [← chartNumeratorBase_one (K := K) F]
    exact hone
  rw [hbase, hden, map_mul,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul]
  have hcross :
      MvPolynomial.eval₂ (algebraMap L Kbar) Q
        (MvPolynomial.map τ.toRingHom (F j)) * T 1 =
      MvPolynomial.eval₂ (algebraMap L Kbar) Q
        (MvPolynomial.map τ.toRingHom (F 1)) * T j := by
    obtain ⟨a, ha⟩ := hτ
    have hj := congrFun ha j
    have h1 := congrFun ha 1
    have hj' : (a : Kbar) * T j =
        MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom (F j)) := by
      change (a : Kbar) * T j =
        MvPolynomial.eval₂ (RingHom.id Kbar) Q
          (MvPolynomial.map (algebraMap L Kbar)
            (MvPolynomial.map τ.toRingHom (F j))) at hj
      rwa [eval_lift_poly L]
    have h1' : (a : Kbar) * T 1 =
        MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom (F 1)) := by
      change (a : Kbar) * T 1 =
        MvPolynomial.eval₂ (RingHom.id Kbar) Q
          (MvPolynomial.map (algebraMap L Kbar)
            (MvPolynomial.map τ.toRingHom (F 1))) at h1
      rwa [eval_lift_poly L]
    rw [← hj', ← h1']
    ring
  have hfixed := chartDenominator_fixed (K := K) F τ
  have hprod :
      MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom (F 1)) *
        MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom R) =
      MvPolynomial.eval₂ (algebraMap L Kbar) Q (F 1) *
        MvPolynomial.eval₂ (algebraMap L Kbar) Q R := by
    have hh := congrArg (MvPolynomial.eval₂ (algebraMap L Kbar) Q) hfixed
    rw [hden, map_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul] at hh
    exact hh
  calc
    _ = (MvPolynomial.eval₂ (algebraMap L Kbar) Q
        (MvPolynomial.map τ.toRingHom (F j)) * T 1) *
        MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom R) := by ring
    _ = (MvPolynomial.eval₂ (algebraMap L Kbar) Q
        (MvPolynomial.map τ.toRingHom (F 1)) * T j) *
        MvPolynomial.eval₂ (algebraMap L Kbar) Q
          (MvPolynomial.map τ.toRingHom R) := by rw [hcross]
    _ = _ := by linear_combination hprod * T j

private theorem chartNumerator_ratio
    (L : FiniteGaloisIntermediateField K Kbar)
    (F : Fin 3 → MvPolynomial (Fin 3) L)
    (Q : W⟮Kbar⟯)
    (A : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hF : ∀ τ : L ≃ₐ[K] L,
      closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom (F i)))
        (pointCoordinates W Q) ≈ pointCoordinates W (A Q))
    (hF1 : ∀ τ : L ≃ₐ[K] L,
      MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
        (MvPolynomial.map τ.toRingHom (F 1)) ≠ 0) :
    closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
      (chartNumerator (K := K) F i))
        (pointCoordinates W Q) ≈ pointCoordinates W (A Q) := by
  classical
  letI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have hT1 : (pointCoordinates W (A Q)) 1 ≠ 0 := by
    obtain ⟨a, ha⟩ := hF (1 : L ≃ₐ[K] L)
    have h1 := congrFun ha 1
    intro hz
    apply hF1 1
    have h1' : (a : Kbar) * (pointCoordinates W (A Q)) 1 =
        MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
          (MvPolynomial.map (1 : L ≃ₐ[K] L).toRingHom (F 1)) := by
      change (a : Kbar) * (pointCoordinates W (A Q)) 1 =
        MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
          (MvPolynomial.map (algebraMap L Kbar)
            (MvPolynomial.map (1 : L ≃ₐ[K] L).toRingHom (F 1))) at h1
      rwa [eval_lift_poly L]
    rw [← h1', hz, mul_zero]
  have hD : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W Q) (chartDenominator (K := K) F) ≠ 0 := by
    unfold chartDenominator
    rw [MvPolynomial.eval₂_prod]
    exact Finset.prod_ne_zero_iff.mpr (by intro τ _; exact hF1 τ)
  let B : (L ≃ₐ[K] L) → Fin 3 → Kbar := fun τ j =>
    MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
      (MvPolynomial.map τ.toRingHom (chartNumeratorBase (K := K) F j))
  have hterm : ∀ τ j, B τ j * (pointCoordinates W (A Q)) 1 =
      MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
        (chartDenominator (K := K) F) * (pointCoordinates W (A Q)) j := by
    intro τ j
    exact chartNumeratorBase_ratio (K := K) L F
      (pointCoordinates W Q) (pointCoordinates W (A Q)) τ (hF τ) j
  have hcard : (Fintype.card (L ≃ₐ[K] L) : Kbar) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hequiv := trace_forms_equiv_of_ratio B
    (MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W Q) (chartDenominator (K := K) F))
    (pointCoordinates W (A Q)) hterm hD hT1 hcard
  convert hequiv using 1
  funext j
  change MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
      (MvPolynomial.map (algebraMap L Kbar)
        (chartNumerator (K := K) F j)) = ∑ τ, B τ j
  rw [← eval_lift_poly L]
  unfold chartNumerator
  rw [MvPolynomial.eval₂_sum]

theorem descend_identity_chart
    (A : W⟮Kbar⟯ → W⟮Kbar⟯)
    (hA0 : A 0 = 0)
    (hA : ∀ (σ : Kbar ≃ₐ[K] Kbar) P,
      A (galoisPointMap W σ P) = galoisPointMap W σ (A P))
    (u : MvPolynomial (Fin 3) Kbar)
    (a d : ℕ) (F : Fin 3 → MvPolynomial (Fin 3) Kbar)
    (hu : u.IsHomogeneous a)
    (hF : ∀ i, (F i).IsHomogeneous d)
    (hu0 : MvPolynomial.eval₂ (RingHom.id Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) u ≠ 0)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (closureEval F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A Q)).point =
        (⟦closureEval F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    HasPolynomialChart (Kbar := Kbar) W A 0 := by
  classical
  let L := chartGaloisField (K := K) u F
  obtain ⟨v, hv⟩ := chartGaloisField_lift_open (K := K) u F
  obtain ⟨G, hG⟩ := chartGaloisField_lift_forms (K := K) u F
  let U : MvPolynomial (Fin 3) L := conjugateProduct (K := K) (v * G 1)
  let H : Fin 3 → MvPolynomial (Fin 3) L := chartNumerator (K := K) G
  have hUfixed : ∀ τ : L ≃ₐ[K] L, MvPolynomial.map τ.toRingHom U = U :=
    conjugateProduct_fixed (K := K) (v * G 1)
  have hHfixed : ∀ (j : Fin 3) (τ : L ≃ₐ[K] L),
      MvPolynomial.map τ.toRingHom (H j) = H j := by
    intro j (τ : L ≃ₐ[K] L)
    exact chartNumerator_fixed (K := K) G j τ
  obtain ⟨uK, huK⟩ :=
    NT0190GaloisPolynomialDescent.polynomial_descends_of_fixed U hUfixed
  have hHK : ∀ j : Fin 3, ∃ h : MvPolynomial (Fin 3) K,
      MvPolynomial.map (algebraMap K L) h = H j := by
    intro j
    exact NT0190GaloisPolynomialDescent.polynomial_descends_of_fixed (H j) (hHfixed j)
  choose FK hFK using hHK
  have hvhom : v.IsHomogeneous a :=
    MvPolynomial.IsHomogeneous.of_map (algebraMap L Kbar).injective (by rwa [hv])
  have hGhom (i : Fin 3) : (G i).IsHomogeneous d :=
    MvPolynomial.IsHomogeneous.of_map (algebraMap L Kbar).injective (by
      rw [hG i]
      exact hF i)
  have hUhom : U.IsHomogeneous ((a + d) * Fintype.card (L ≃ₐ[K] L)) :=
    conjugateProduct_homogeneous (K := K) (v * G 1) (a + d)
      (hvhom.mul (hGhom 1))
  let e := d + ∑ _τ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1, d
  have hHhom (i : Fin 3) : (H i).IsHomogeneous e :=
    chartNumerator_homogeneous (K := K) G d hGhom i
  have huKhom : uK.IsHomogeneous ((a + d) * Fintype.card (L ≃ₐ[K] L)) :=
    MvPolynomial.IsHomogeneous.of_map (algebraMap K L).injective (by rwa [huK])
  have hFKh (i : Fin 3) : (FK i).IsHomogeneous e :=
    MvPolynomial.IsHomogeneous.of_map (algebraMap K L).injective (by
      rw [hFK i]
      exact hHhom i)
  have hGY0 : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) (G 1) ≠ 0 := by
    rw [eval_lift_poly L, hG 1]
    exact closure_chart_y_nonzero_at_zero W A hA0 u F hu0 hchart
  have hv0 : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) v ≠ 0 := by
    rw [eval_lift_poly L, hv]
    exact hu0
  have hU0 : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) U ≠ 0 := by
    apply product_conjugates_nonzero_at_zero W L (v * G 1)
    simpa only [MvPolynomial.eval₂_mul] using mul_ne_zero hv0 hGY0
  have hU0K : MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates W (0 : W⟮Kbar⟯)) uK ≠ 0 := by
    have heval (Q : Fin 3 → Kbar) :
        MvPolynomial.eval₂ (algebraMap K Kbar) Q uK =
          MvPolynomial.eval₂ (algebraMap L Kbar) Q U := by
      rw [← huK, MvPolynomial.eval₂_map]
      rfl
    rwa [heval]
  refine ⟨uK, _, e, FK, huKhom, hFKh, hU0K, ?_⟩
  intro Q hQ
  have hQU : MvPolynomial.eval₂ (algebraMap L Kbar)
      (pointCoordinates W Q) U ≠ 0 := by
    have heval : MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) uK =
          MvPolynomial.eval₂ (algebraMap L Kbar)
            (pointCoordinates W Q) U := by
      rw [← huK, MvPolynomial.eval₂_map]
      rfl
    exact heval ▸ hQ
  have hfac (τ : L ≃ₐ[K] L) :
      MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
        (MvPolynomial.map τ.toRingHom (v * G 1)) ≠ 0 := by
    have hp : ∀ τ : L ≃ₐ[K] L,
        MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
          (MvPolynomial.map τ.toRingHom (v * G 1)) ≠ 0 := by
      intro ρ
      have hh := Finset.prod_ne_zero_iff.mp (by
        simpa only [U, conjugateProduct, MvPolynomial.eval₂_prod] using hQU)
      exact hh ρ (Finset.mem_univ _)
    exact hp τ
  have hvτ (τ : L ≃ₐ[K] L) :
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W Q)
        (MvPolynomial.map (algebraMap L Kbar)
          (MvPolynomial.map τ.toRingHom v)) ≠ 0 := by
    have h := hfac τ
    rw [map_mul, MvPolynomial.eval₂_mul] at h
    rw [← eval_lift_poly L]
    exact (mul_ne_zero_iff.mp h).1
  have hG1τ (τ : L ≃ₐ[K] L) :
      MvPolynomial.eval₂ (algebraMap L Kbar) (pointCoordinates W Q)
        (MvPolynomial.map τ.toRingHom (G 1)) ≠ 0 := by
    have h := hfac τ
    rw [map_mul, MvPolynomial.eval₂_mul] at h
    exact (mul_ne_zero_iff.mp h).2
  have hchartLift : ∀ R : W⟮Kbar⟯,
      MvPolynomial.eval₂ (RingHom.id Kbar) (pointCoordinates W R)
        (MvPolynomial.map (algebraMap L Kbar) v) ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (closureEval (fun i => MvPolynomial.map (algebraMap L Kbar) (G i))
          (pointCoordinates W R)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (A R)).point =
        (⟦closureEval (fun i => MvPolynomial.map (algebraMap L Kbar) (G i))
          (pointCoordinates W R)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar) := by
    intro R hR
    have hforms : (fun i => MvPolynomial.map (algebraMap L Kbar) (G i)) = F := by
      funext i
      exact hG i
    rw [hforms]
    exact hchart R (by rwa [hv] at hR)
  have hFτ (τ : L ≃ₐ[K] L) :
      closureEval (fun i => MvPolynomial.map (algebraMap L Kbar)
        (MvPolynomial.map τ.toRingHom (G i)))
        (pointCoordinates W Q) ≈ pointCoordinates W (A Q) := by
    have hpt := (finite_conjugate_chart W A hA L v G hchartLift τ Q (hvτ τ)).2
    exact Quotient.exact (hpt.symm.trans (closurePoint_fromAffine W (A Q)))
  have hequiv := chartNumerator_ratio W L G Q A hFτ hG1τ
  have hforms : (fun i => MvPolynomial.map (algebraMap L Kbar) (H i)) =
      (fun i => MvPolynomial.map (algebraMap K Kbar) (FK i)) := by
    funext i
    rw [← hFK i, MvPolynomial.map_map]
    rfl
  have hmain : evaluateForms FK (pointCoordinates W Q) ≈
      pointCoordinates W (A Q) := by
    have heq : closureEval
        (fun i => MvPolynomial.map (algebraMap K Kbar) (FK i))
        (pointCoordinates W Q) = evaluateForms FK (pointCoordinates W Q) := by
      funext i
      simp only [closureEval, evaluateForms, MvPolynomial.eval₂_map]
      rfl
    rw [hforms, heq] at hequiv
    exact hequiv
  exact ⟨(WeierstrassCurve.Projective.nonsingular_of_equiv hmain).mpr
      (closurePoint_nonsingular W (A Q)),
    (closurePoint_fromAffine W (A Q)).trans (Quotient.eq.mpr hmain).symm⟩


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_origin_base.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve
open scoped Classical WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

theorem origin_chart_base (m : ℕ) (hm : m ≠ 0) :
    HasPolynomialChart (Kbar := Kbar) W
      (fun Q : W⟮Kbar⟯ => m • Q) 0 := by
  letI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have h := multiplication_origin_chart_algClosed (W := W.baseChange Kbar) m hm
  change ∃ (u : MvPolynomial (Fin 3) Kbar) (a d : ℕ)
      (F : Fin 3 → MvPolynomial (Fin 3) Kbar),
      u.IsHomogeneous a ∧ (∀ i, (F i).IsHomogeneous d) ∧
      MvPolynomial.eval₂ (algebraMap Kbar Kbar)
        (pointCoordinates (W.baseChange Kbar) (0 : (W.baseChange Kbar)⟮Kbar⟯)) u ≠ 0 ∧
      ∀ Q : (W.baseChange Kbar)⟮Kbar⟯,
        MvPolynomial.eval₂ (algebraMap Kbar Kbar)
          (pointCoordinates (W.baseChange Kbar) Q) u ≠ 0 →
        ((W.baseChange Kbar).baseChange Kbar).toProjective.Nonsingular
          (evaluateForms F (pointCoordinates (W.baseChange Kbar) Q)) ∧
        (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
          (⟦evaluateForms F (pointCoordinates (W.baseChange Kbar) Q)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar) at h
  obtain ⟨u, a, d, F, hu, hF, hu0, hchart⟩ := h
  apply descend_identity_chart W (fun Q : W⟮Kbar⟯ => m • Q)
    (by simp) (multiplication_galois_equivariant W m) u a d F
  · exact hu
  · exact hF
  · simpa only [MvPolynomial.eval₂_eq_eval_map,
      WeierstrassCurve.baseChange, pointCoordinates] using hu0
  · intro Q hQ
    have hW : (W.baseChange Kbar).baseChange Kbar = W.baseChange Kbar := by
      simp [WeierstrassCurve.baseChange]
    have hcoord : pointCoordinates (W.baseChange Kbar) Q = pointCoordinates W Q := by
      cases Q <;> rfl
    have hQ' : MvPolynomial.eval₂ (algebraMap Kbar Kbar)
        (pointCoordinates (W.baseChange Kbar) Q) u ≠ 0 := by
      simpa only [Algebra.algebraMap_self, hcoord] using hQ
    simpa only [hW, Algebra.algebraMap_self, hcoord,
      evaluateForms, closureEval] using
      hchart Q hQ'

theorem multiplication_chart_away_zero (m : ℕ)
    (P : W⟮Kbar⟯) (hP : P ≠ 0) :
    HasPolynomialChart W (fun Q => m • Q) P := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst m
      simpa using HasPolynomialChart.zero W P
    by_cases hm1 : m = 1
    · subst m
      simpa using HasPolynomialChart.id W P
    have hm : 2 ≤ m := by omega
    let k := m / 2
    have hk : k < m := by dsimp [k]; omega
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with heven | hodd
    · have heq : m = k + k := by dsimp [k]; omega
      have hc := HasPolynomialChart.double W (fun Q => k • Q) P (ih k hk)
      simpa only [heq, add_nsmul] using hc
    · have hk1 : k + 1 < m := by dsimp [k]; omega
      have heq : m = (k + 1) + k := by dsimp [k]; omega
      have hdist : (k + 1) • P ≠ k • P := by
        intro h
        apply hP
        exact add_left_cancel (show k • P + P = k • P + 0 by
          simpa only [succ_nsmul, add_zero] using h)
      have hc := HasPolynomialChart.add W (fun Q => (k + 1) • Q) (fun Q => k • Q) P
        (ih (k + 1) hk1) (ih k hk) hdist
      simpa only [heq, add_nsmul] using hc

noncomputable def multiplication_regular (m : ℕ) (hm : m ≠ 0) :
    RegularIsogeny (Kbar := Kbar) W W where
  toPointHom := nsmulAddMonoidHom m
  localFormula := by
    intro P
    simpa only [nsmulAddMonoidHom_apply] using
      (by
        change HasPolynomialChart W (fun Q : W⟮Kbar⟯ => m • Q) P
        by_cases hP : P = 0
        · simpa only [hP] using origin_chart_base W m hm
        · exact multiplication_chart_away_zero W m P hP)
  galoisEquivariant := multiplication_galois_equivariant W m
  finiteKernel := by
    letI : CharZero Kbar := charZero_of_injective_algebraMap
      (algebraMap K Kbar).injective
    have hfin := NT0213PortOldZSMulActual.finite_torsionBy (W.baseChange Kbar) m hm
    simpa only [torsionBy, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] using hfin
  nonconstant := by
    letI : CharZero Kbar := charZero_of_injective_algebraMap
      (algebraMap K Kbar).injective
    let V := W.baseChange Kbar
    let q : Kbar[X] := X ^ 2 + C (V.a₃) * X - C V.a₆
    have hdeg : q.degree ≠ 0 := by
      have hc : q.coeff 2 = 1 := by dsimp [q]; simp
      intro hd
      have hz := (Polynomial.degree_le_iff_coeff_zero q 0).mp (le_of_eq hd) 2 (by norm_num)
      rw [hc] at hz
      exact one_ne_zero hz
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
    have hxy : V.toAffine.Equation 0 y := by
      have hy' := hy.eq_zero
      dsimp [q] at hy'
      rw [WeierstrassCurve.Affine.equation_iff']
      simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow] using hy'
    have hns : V.toAffine.Nonsingular 0 y :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
    let Q : W⟮Kbar⟯ := .some 0 y hns
    have hQ : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
    obtain ⟨P, hP⟩ := NT0213ActualMultiplicationWard.nsmul_surjective
      (W.baseChange Kbar) m hm Q
    refine ⟨P, ?_⟩
    change m • P ≠ 0
    change m • P = Q at hP
    exact hP.symm ▸ hQ

theorem multiplication_has_nonzero_chart (m : ℕ) (hm : m ≠ 0) :
    ∃ (P : W⟮Kbar⟯) (u : MvPolynomial (Fin 3) K) (a d : ℕ)
      (F : Fin 3 → MvPolynomial (Fin 3) K),
      (m • P ≠ 0) ∧ u.IsHomogeneous a ∧
      (∀ i, (F i).IsHomogeneous d) ∧
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P) u ≠ 0 ∧
      (∀ Q : W⟮Kbar⟯,
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
        (W.baseChange Kbar).toProjective.Nonsingular
          (evaluateForms F (pointCoordinates W Q)) ∧
        (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
          (⟦evaluateForms F (pointCoordinates W Q)⟧ :
            WeierstrassCurve.Projective.PointClass Kbar)) := by
  let φ := multiplication_regular W m hm (Kbar := Kbar)
  obtain ⟨P, hP⟩ := φ.nonconstant
  obtain ⟨u, a, d, F, hu, hF, huP, hchart⟩ := φ.localFormula P
  refine ⟨P, u, a, d, F, ?_, hu, hF, huP, ?_⟩
  · simpa [φ, multiplication_regular] using hP
  · intro Q hQ
    simpa [φ, multiplication_regular] using hchart Q hQ


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_x_formula_point.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open LeanNTBench.EllipticCurve
open scoped WeierstrassCurve.Affine
variable {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
  (W : WeierstrassCurve F) [W.IsElliptic]
noncomputable local instance nt0190xformDecidableEqF : DecidableEq F := Classical.decEq F

theorem nsmul_x_of_psi_ne_zero (m : ℕ) (hm : m ≠ 0)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hpsi : NT0213WardCurve.v W (m : ℤ) x y ≠ 0) :
    ∃ z w : F, ∃ hzw : W.toAffine.Nonsingular z w,
      m • (Point.some x y hxy : W⟮F⟯) = (Point.some z w hzw : W⟮F⟯) ∧
      z = (W.Φ (m : ℤ)).eval x / (W.ΨSq (m : ℤ)).eval x := by
  let z := (W.Φ (m : ℤ)).eval x / (W.ΨSq (m : ℤ)).eval x
  obtain ⟨w, hw⟩ := exists_geometric_point_with_x (Kbar := F) W z
  have hzw : W.toAffine.Nonsingular z w :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hw
  have hx : NT0213WardCurve.wardX W (m : ℤ) x y = z := by
    exact NT0213WardCurve.wardX_eq_divisionX W hxy.left (m : ℤ) hpsi
  have hrep := NT0213EndpointWard.nsmul_xRep_eq_of_wardX_eq
    W hxy hzw hm hpsi hx
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with h | h
  · exact ⟨z, w, hzw, h, rfl⟩
  · exact ⟨z, W.toAffine.negY z w,
      (W.toAffine.nonsingular_neg z w).mpr hzw, by simpa using h, rfl⟩

theorem nsmul_x_of_psiSq_ne_zero (m : ℕ) (hm : m ≠ 0)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hpsi : (W.ΨSq (m : ℤ)).eval x ≠ 0) :
    ∃ z w : F, ∃ hzw : W.toAffine.Nonsingular z w,
      m • (Point.some x y hxy : W⟮F⟯) = (Point.some z w hzw : W⟮F⟯) ∧
      z = (W.Φ (m : ℤ)).eval x / (W.ΨSq (m : ℤ)).eval x := by
  have hv : NT0213WardCurve.v W (m : ℤ) x y ≠ 0 := by
    intro hz
    apply hpsi
    have hm : WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ (m : ℤ)) ^ 2 =
        WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
          (C (W.ΨSq (m : ℤ))) := by
      rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
        WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
    have he := congrArg (AdjoinRoot.evalEval hxy.left) hm
    simp only [map_pow, AdjoinRoot.evalEval_mk, Polynomial.evalEval_C] at he
    rw [he.symm]
    change ((W.ψ (m : ℤ)).eval (C y)).eval x ^ 2 = 0
    change NT0213WardCurve.v W (m : ℤ) x y ^ 2 = 0
    rw [hz]
    simp
  exact nsmul_x_of_psi_ne_zero W m hm x y hxy hv

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_density.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable local instance nt0190densityDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

/-- Base change of the affine coordinate ring along `K → KB`. -/
noncomputable def coordRingBaseChange (KB : Type*) [Field KB] [Algebra K KB] :
    W.toAffine.CoordinateRing →+* (W.baseChange KB).toAffine.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.map W.toAffine (algebraMap K KB)

theorem coordRingBaseChange_injective (KB : Type*) [Field KB] [Algebra K KB] :
    Function.Injective (coordRingBaseChange W KB) :=
  WeierstrassCurve.Affine.CoordinateRing.map_injective (algebraMap K KB).injective

theorem coordRingBaseChange_mk (KB : Type*) [Field KB] [Algebra K KB]
    (g : Polynomial (Polynomial K)) :
    coordRingBaseChange W KB
        (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine g) =
      WeierstrassCurve.Affine.CoordinateRing.mk (W.baseChange KB).toAffine
        (g.map (mapRingHom (algebraMap K KB))) :=
  WeierstrassCurve.Affine.CoordinateRing.map_mk (algebraMap K KB) g

/-- Evaluation of a dehomogenized ternary form, pushed to the algebraic
closure, at a geometric affine point agrees with ternary evaluation. -/
theorem coordRingBaseChange_dehomogenize_eval
    (x y : Kbar) (hxy : (W.baseChange Kbar).toAffine.Equation x y)
    (H : MvPolynomial (Fin 3) K) :
    coordinateRingEval W x y hxy
        (coordRingBaseChange W Kbar (dehomogenize W H)) =
      MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] H := by
  have hext :
      (coordinateRingEval W x y hxy).comp
          ((coordRingBaseChange W Kbar).comp (dehomogenize W).toRingHom) =
        MvPolynomial.eval₂Hom (algebraMap K Kbar) ![x, y, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have h1 : dehomogenize W (MvPolynomial.C a) =
          WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (C a)) := by
        rw [dehomogenize, MvPolynomial.aeval_C]
        rfl
      show coordinateRingEval W x y hxy (coordRingBaseChange W Kbar
          (dehomogenize W (MvPolynomial.C a))) = _
      rw [h1, coordRingBaseChange_mk, map_C, Polynomial.coe_mapRingHom, map_C,
        coordinateRingEval_mk, evalEval_C, eval_C, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C]
    · intro i
      fin_cases i
      · have h1 : dehomogenize W (MvPolynomial.X (0 : Fin 3)) =
            WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X) := by
          rw [dehomogenize, MvPolynomial.aeval_X]
          congr 1
        show coordinateRingEval W x y hxy (coordRingBaseChange W Kbar
            (dehomogenize W (MvPolynomial.X (0 : Fin 3)))) = _
        rw [h1, coordRingBaseChange_mk, map_C, Polynomial.coe_mapRingHom, map_X,
          coordinateRingEval_mk, evalEval_C, eval_X, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X]
        rfl
      · have h1 : dehomogenize W (MvPolynomial.X (1 : Fin 3)) =
            WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X := by
          rw [dehomogenize, MvPolynomial.aeval_X]
          congr 1
        show coordinateRingEval W x y hxy (coordRingBaseChange W Kbar
            (dehomogenize W (MvPolynomial.X (1 : Fin 3)))) = _
        rw [h1, coordRingBaseChange_mk, map_X, coordinateRingEval_mk,
          evalEval_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rfl
      · have h1 : dehomogenize W (MvPolynomial.X (2 : Fin 3)) = 1 := by
          rw [dehomogenize, MvPolynomial.aeval_X]
          rfl
        show coordinateRingEval W x y hxy (coordRingBaseChange W Kbar
            (dehomogenize W (MvPolynomial.X (2 : Fin 3)))) = _
        rw [h1, map_one, map_one, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rfl
  exact RingHom.congr_fun hext H

/-- **Density**: a ternary form whose dehomogenization vanishes at every
geometric affine point outside the zero locus of a nonzero regular function
is zero in the coordinate ring. -/
theorem dehomogenize_eq_zero_of_eval_zero
    (H : MvPolynomial (Fin 3) K) (B : W.toAffine.CoordinateRing) (hB : B ≠ 0)
    (hv : ∀ (x y : Kbar) (hxy : (W.baseChange Kbar).toAffine.Equation x y),
      coordinateRingEval W x y hxy (coordRingBaseChange W Kbar B) ≠ 0 →
      MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] H = 0) :
    dehomogenize W H = 0 := by
  classical
  by_contra hH
  have hf : coordRingBaseChange W Kbar (dehomogenize W H) ≠ 0 := by
    intro hfz
    apply hH
    apply coordRingBaseChange_injective W Kbar
    rw [hfz, map_zero]
  have hBf : coordRingBaseChange W Kbar B ≠ 0 := by
    intro hfz
    apply hB
    apply coordRingBaseChange_injective W Kbar
    rw [hfz, map_zero]
  have hZ1 := finite_zero_geometric_points W
    (coordRingBaseChange W Kbar (dehomogenize W H)) hf
  have hZ2 := finite_zero_geometric_points W (coordRingBaseChange W Kbar B) hBf
  have hfin : Set.Finite
      ({P : W⟮Kbar⟯ | evalAtGeometricPoint W
          (coordRingBaseChange W Kbar (dehomogenize W H)) P = some 0} ∪
        {P : W⟮Kbar⟯ | evalAtGeometricPoint W (coordRingBaseChange W Kbar B) P
          = some 0} ∪
        {0}) :=
    (hZ1.union hZ2).union (Set.finite_singleton 0)
  obtain ⟨P, hP⟩ := (hfin.infinite_compl).nonempty
  rw [Set.mem_compl_iff] at hP
  have hP1 : evalAtGeometricPoint W
      (coordRingBaseChange W Kbar (dehomogenize W H)) P ≠ some 0 := by
    intro hz
    apply hP
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact Or.inl (Or.inl hz)
  have hP2 : evalAtGeometricPoint W (coordRingBaseChange W Kbar B) P ≠ some 0 := by
    intro hz
    apply hP
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact Or.inl (Or.inr hz)
  have hP3 : P ≠ 0 := by
    intro hz
    apply hP
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact Or.inr hz
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd rfl hP3
  · have hBv : coordinateRingEval W x y hxy.1 (coordRingBaseChange W Kbar B) ≠ 0 := by
      intro hz
      apply hP2
      simp [evalAtGeometricPoint, hz]
    have hHv := hv x y hxy.1 hBv
    apply hP1
    simp only [evalAtGeometricPoint]
    rw [coordRingBaseChange_dehomogenize_eval W x y hxy.1 H, hHv]

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_generic_equation.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable local instance nt0190geqDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

/-- If the projective class of the form-values at `Q` agrees with the image
point `A`, and the third form does not vanish at `Q`, then `A` is affine with
coordinates given by the form ratios. -/
theorem affine_coords_of_point_class
    (F : Fin 3 → MvPolynomial (Fin 3) K) (Q : W⟮Kbar⟯) (A : W⟮Kbar⟯)
    (hpt : (WeierstrassCurve.Projective.Point.fromAffine A).point =
      (⟦evaluateForms F (pointCoordinates W Q)⟧ :
        WeierstrassCurve.Projective.PointClass Kbar))
    (hF₂ : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ≠ 0) :
    ∃ z w : Kbar, ∃ hzw : (W.baseChange Kbar).toAffine.Nonsingular z w,
      A = WeierstrassCurve.Affine.Point.some z w hzw ∧
      z = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 0) /
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ∧
      w = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 1) /
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) := by
  rw [closurePoint_fromAffine] at hpt
  obtain ⟨u, hu⟩ := Quotient.exact hpt
  rcases A with _ | ⟨z, w, hzw⟩
  · have e2 : (u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) = 0 := congrFun hu 2
    exact absurd ((mul_eq_zero.mp e2).resolve_left (Units.ne_zero u)) hF₂
  · have e0 : (u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 0) = z := congrFun hu 0
    have e1 : (u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 1) = w := congrFun hu 1
    have e2 : (u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) = 1 := congrFun hu 2
    refine ⟨z, w, hzw, rfl, (eq_div_iff hF₂).mpr ?_, (eq_div_iff hF₂).mpr ?_⟩
    · calc z * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2)
          = ((u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
              (pointCoordinates W Q) (F 0)) *
            MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) := by
              rw [← e0]
        _ = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 0) *
            ((u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
              (pointCoordinates W Q) (F 2)) := by ring
        _ = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 0) := by
              rw [e2, mul_one]
    · calc w * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2)
          = ((u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
              (pointCoordinates W Q) (F 1)) *
            MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) := by
              rw [← e1]
        _ = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 1) *
            ((u : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
              (pointCoordinates W Q) (F 2)) := by ring
        _ = MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 1) := by
              rw [e2, mul_one]

/-- The third form of a multiplication chart does not vanish at a point of
the chart whose image is nonzero. -/
theorem chart_formZ_ne_zero_at (m : ℕ) (u : MvPolynomial (Fin 3) K)
    (F : Fin 3 → MvPolynomial (Fin 3) K) (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) (F 2) ≠ 0 := by
  obtain ⟨hns, hpt⟩ := hchart P₀ huP
  rw [closurePoint_fromAffine] at hpt
  obtain ⟨c, hc⟩ := Quotient.exact hpt
  obtain ⟨z, w, hzw, hmz⟩ : ∃ z w hzw, m • P₀ =
      WeierstrassCurve.Affine.Point.some z w hzw := by
    rcases hm : m • P₀ with _ | ⟨z, w, hzw⟩
    · exact absurd hm hmP
    · exact ⟨z, w, hzw, rfl⟩
  have e2 : (c : Kbar) * MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates W P₀) (F 2) = 1 := by
    have h := congrFun hc 2
    rw [hmz] at h
    exact h
  intro hz
  rw [hz, mul_zero] at e2
  exact zero_ne_one e2

/-- The dehomogenized chart open form is nonzero in the coordinate ring. -/
theorem dehomogenize_openForm_ne_zero (m : ℕ) (u : MvPolynomial (Fin 3) K)
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    dehomogenize W u ≠ 0 := by
  obtain ⟨xP, yP, hP, rfl⟩ : ∃ x y h, P₀ =
      WeierstrassCurve.Affine.Point.some x y h := by
    rcases P₀ with _ | ⟨xP, yP, hP⟩
    · exact absurd (smul_zero m) hmP
    · exact ⟨xP, yP, hP, rfl⟩
  intro hd
  have hev := coordRingBaseChange_dehomogenize_eval W xP yP hP.1 u
  rw [hd, map_zero, map_zero] at hev
  exact huP hev.symm

/-- The dehomogenized third chart form is nonzero in the coordinate ring. -/
theorem dehomogenize_formZ_ne_zero (m : ℕ) (u : MvPolynomial (Fin 3) K)
    (F : Fin 3 → MvPolynomial (Fin 3) K) (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar)) :
    dehomogenize W (F 2) ≠ 0 := by
  have hF2 := chart_formZ_ne_zero_at W m u F P₀ hmP huP hchart
  obtain ⟨xP, yP, hP, rfl⟩ : ∃ x y h, P₀ =
      WeierstrassCurve.Affine.Point.some x y h := by
    rcases P₀ with _ | ⟨xP, yP, hP⟩
    · exact absurd (smul_zero m) hmP
    · exact ⟨xP, yP, hP, rfl⟩
  intro hd
  have hev := coordRingBaseChange_dehomogenize_eval W xP yP hP.1 (F 2)
  rw [hd, map_zero, map_zero] at hev
  exact hF2 hev.symm

/-- The homogeneous Weierstrass combination of chart forms, multiplied by a
power of the third form so it specialises to the affine equation. -/
noncomputable def chartEquationForm (W : WeierstrassCurve K)
    (F : Fin 3 → MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  (F 1) ^ 2 * (F 2) ^ 4 +
      MvPolynomial.C W.a₁ * (F 0 * F 1 * (F 2) ^ 4) +
      MvPolynomial.C W.a₃ * (F 1 * (F 2) ^ 5) -
    ((F 0) ^ 3 * (F 2) ^ 3 + MvPolynomial.C W.a₂ * ((F 0) ^ 2 * (F 2) ^ 4) +
      MvPolynomial.C W.a₄ * (F 0 * (F 2) ^ 5) + MvPolynomial.C W.a₆ * (F 2) ^ 6)

/-- The equation form vanishes at every geometric point of the chart whose
third form is nonzero. -/
theorem chartEquationForm_eval_zero (m : ℕ) (u : MvPolynomial (Fin 3) K)
    (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (x y : Kbar) (hxy : (W.baseChange Kbar).toAffine.Equation x y)
    (hu : MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates W (WeierstrassCurve.Affine.Point.mk hxy)) u ≠ 0)
    (hF₂ : MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates W (WeierstrassCurve.Affine.Point.mk hxy)) (F 2) ≠ 0) :
    MvPolynomial.eval₂ (algebraMap K Kbar)
      (pointCoordinates W (WeierstrassCurve.Affine.Point.mk hxy))
      (chartEquationForm W F) = 0 := by
  classical
  set Q := WeierstrassCurve.Affine.Point.mk hxy
  obtain ⟨hns, hpt⟩ := hchart Q hu
  obtain ⟨z, w, hzw, hmz, hzz, hww⟩ :=
    affine_coords_of_point_class W F Q (m • Q) hpt hF₂
  have heq : w ^ 2 + algebraMap K Kbar W.a₁ * z * w + algebraMap K Kbar W.a₃ * w =
      z ^ 3 + algebraMap K Kbar W.a₂ * z ^ 2 + algebraMap K Kbar W.a₄ * z +
        algebraMap K Kbar W.a₆ := by
    have h := ((W.baseChange Kbar).toAffine.equation_iff z w).mp hzw.1
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆] using h
  have hF0 : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 0) =
      z * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) :=
    (div_eq_iff hF₂).mp hzz.symm
  have hF1 : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 1) =
      w * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) :=
    (div_eq_iff hF₂).mp hww.symm
  simp only [chartEquationForm, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C]
  rw [hF0, hF1]
  have hfin : (w * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2)) ^ 2 *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 4 +
      algebraMap K Kbar W.a₁ * (z * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) * (w * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2)) *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 4) +
      algebraMap K Kbar W.a₃ * (w * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 5) -
      ((z * MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2)) ^ 3 *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 3 +
      algebraMap K Kbar W.a₂ * ((z * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2)) ^ 2 *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 4) +
      algebraMap K Kbar W.a₄ * (z * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) *
        MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 5) +
      algebraMap K Kbar W.a₆ * MvPolynomial.eval₂ (algebraMap K Kbar)
        (pointCoordinates W Q) (F 2) ^ 6) =
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) (F 2) ^ 6 *
        (w ^ 2 + algebraMap K Kbar W.a₁ * z * w + algebraMap K Kbar W.a₃ * w -
          (z ^ 3 + algebraMap K Kbar W.a₂ * z ^ 2 + algebraMap K Kbar W.a₄ * z +
            algebraMap K Kbar W.a₆)) := by ring
  rw [hfin, heq, sub_self, mul_zero]

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_zx_identity.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve
open scoped Polynomial.Bivariate

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable local instance nt0190zxDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

noncomputable local instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
noncomputable local instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
noncomputable local instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
noncomputable local instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField

/-- aeval at the coordinate-ring x agrees with the algebra map from `K[X]`. -/
theorem aeval_mkCX_eq_algebraMap (p : K[X]) :
    Polynomial.aeval (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X)) p =
      (algebraMap K[X] W.toAffine.CoordinateRing) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
      have h1 : (algebraMap K[X] W.toAffine.CoordinateRing) (C a) =
          WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (C a)) := rfl
      have h2 : (algebraMap K[X] W.toAffine.CoordinateRing) X =
          WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X) := rfl
      have h3 : (algebraMap K W.toAffine.CoordinateRing) a =
          WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (C a)) := rfl
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
        map_pow, h1, h2, h3]

/-- Dehomogenizing a ternary `X₀`-substitution is the algebra map from `K[X]`. -/
theorem dehomogenize_aeval_X0 (p : K[X]) :
    dehomogenize W (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) p) =
      (algebraMap K[X] W.toAffine.CoordinateRing) p := by
  have h1 : dehomogenize W (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) p) =
      Polynomial.aeval (dehomogenize W (MvPolynomial.X (0 : Fin 3))) p :=
    (Polynomial.aeval_algHom_apply (dehomogenize W) _ p).symm
  have h2 : dehomogenize W (MvPolynomial.X (0 : Fin 3)) =
      WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X) := by
    rw [dehomogenize, MvPolynomial.aeval_X]
    rfl
  rw [h1, h2]
  exact aeval_mkCX_eq_algebraMap W p

/-- Evaluating a ternary `X₀`-substitution at a geometric vector. -/
theorem eval₂_aeval_X0 (v : Fin 3 → Kbar) (p : K[X]) :
    MvPolynomial.eval₂ (algebraMap K Kbar) v
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) p) =
      p.eval₂ (algebraMap K Kbar) (v 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
      simp [Polynomial.aeval_monomial, MvPolynomial.eval₂_monomial]

/-- The algebra map from `K[X]` to the coordinate ring is injective. -/
theorem poly_to_coordinateRing_injective :
    Function.Injective (algebraMap K[X] W.toAffine.CoordinateRing) := by
  intro p q hpq
  have hzero : (algebraMap K[X] W.toAffine.CoordinateRing) (p - q) = 0 := by
    simpa only [map_sub, sub_eq_zero] using hpq
  have hs : (p - q) • (1 : W.toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Y = 0 := by
    simpa [WeierstrassCurve.Affine.CoordinateRing.smul,
      WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.mk_C] using hzero
  exact sub_eq_zero.mp (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero hs).1

/-- A ternary form nonvanishing at a nonzero geometric point has nonzero
dehomogenization in the coordinate ring. -/
theorem chart_dehom_ne_zero {m : ℕ} {P₀ : W⟮Kbar⟯} (hmP : m • P₀ ≠ 0)
    (H : MvPolynomial (Fin 3) K)
    (hH : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) H ≠ 0) :
    dehomogenize W H ≠ 0 := by
  intro hz
  obtain ⟨x0, y0, h0, rfl⟩ : ∃ x y h, P₀ =
      WeierstrassCurve.Affine.Point.some x y h := by
    rcases P₀ with _ | ⟨x0, y0, h0⟩
    · exact absurd (smul_zero m) hmP
    · exact ⟨x0, y0, h0, rfl⟩
  have hev := coordRingBaseChange_dehomogenize_eval W x0 y0 h0.1 H
  rw [hz, map_zero, map_zero] at hev
  exact hH hev.symm

/-- The generic denominator of a multiplication chart is nonzero in the
function field. -/
theorem generic_denominator_nonzero (m : ℕ)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (dehomogenize W (F 2)) ≠ 0 := by
  have hF2P := chart_formZ_ne_zero_at W m u F P₀ hmP huP hchart
  have hd2 : dehomogenize W (F 2) ≠ 0 := chart_dehom_ne_zero W hmP (F 2) hF2P
  intro h
  exact hd2 (IsFractionRing.injective W.toAffine.CoordinateRing
    W.toAffine.FunctionField (h.trans (map_zero _).symm))

/-- The dehomogenized chart equation form vanishes in the coordinate ring. -/
theorem chart_equation_dehom_zero (m : ℕ)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    dehomogenize W (chartEquationForm W F) = 0 := by
  classical
  have hF2P := chart_formZ_ne_zero_at W m u F P₀ hmP huP hchart
  have hd2 : dehomogenize W (F 2) ≠ 0 := chart_dehom_ne_zero W hmP (F 2) hF2P
  have hdu : dehomogenize W u ≠ 0 := chart_dehom_ne_zero W hmP u huP
  have hB0 : dehomogenize W (u * F 2) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hdu hd2
  have hv : ∀ (x y : Kbar) (hxy : (W.baseChange Kbar).toAffine.Equation x y),
      coordinateRingEval W x y hxy
          (coordRingBaseChange W Kbar (dehomogenize W (u * F 2))) ≠ 0 →
      MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1]
        (chartEquationForm W F) = 0 := by
    intro x y hxy hBv
    rw [coordRingBaseChange_dehomogenize_eval W x y hxy,
      MvPolynomial.eval₂_mul] at hBv
    simp only [ne_eq, mul_eq_zero, not_or] at hBv
    obtain ⟨hu2, hF22⟩ := hBv
    exact chartEquationForm_eval_zero W m u F hchart x y hxy hu2 hF22
  exact dehomogenize_eq_zero_of_eval_zero W _ _ hB0 hv

/-- The generic coordinates of a multiplication chart satisfy the Weierstrass
equation over the function field. -/
theorem generic_equation_of_chart (m : ℕ)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation
      (rationalCoordinatesOfForms W F).1 (rationalCoordinatesOfForms W F).2 := by
  classical
  have hE0 := chart_equation_dehom_zero W m u F hchart P₀ hmP huP
  have hf2 := generic_denominator_nonzero W m u F hchart P₀ hmP huP
  have hC : ∀ a : K, (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
        (dehomogenize W (MvPolynomial.C a)) = (algebraMap K W.toAffine.FunctionField) a := by
    intro a
    have h1 : dehomogenize W (MvPolynomial.C a) =
        (algebraMap K W.toAffine.CoordinateRing) a := by
      rw [dehomogenize, MvPolynomial.aeval_C]
    rw [h1]
    exact (IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing
      W.toAffine.FunctionField a).symm
  have hmap : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
        (dehomogenize W (chartEquationForm W F)) = 0 := by
    rw [hE0, map_zero]
  unfold chartEquationForm at hmap
  simp only [map_add, map_sub, map_mul, map_pow, hC] at hmap
  have hFF : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) ^ 2 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4 +
        (algebraMap K W.toAffine.FunctionField) W.a₁ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4) +
        (algebraMap K W.toAffine.FunctionField) W.a₃ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 5) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) ^ 3 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 3 +
        (algebraMap K W.toAffine.FunctionField) W.a₂ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) ^ 2 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4) +
        (algebraMap K W.toAffine.FunctionField) W.a₄ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 5) +
        (algebraMap K W.toAffine.FunctionField) W.a₆ *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 6 :=
    sub_eq_zero.mp hmap
  have h6 : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (dehomogenize W (F 2))) ^ 6 ≠ 0 := pow_ne_zero 6 hf2
  have hrational : (rationalCoordinatesOfForms W F) =
      ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))),
       (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) := rfl
  rw [hrational]
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆]
  apply mul_left_cancel₀ h6
  have e1 : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 6 *
      (((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) ^ 2 +
        (algebraMap K W.toAffine.FunctionField) W.a₁ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) +
        (algebraMap K W.toAffine.FunctionField) W.a₃ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))))) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) ^ 2 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4 +
        (algebraMap K W.toAffine.FunctionField) W.a₁ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4) +
        (algebraMap K W.toAffine.FunctionField) W.a₃ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 1))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 5) := by
    field_simp
  have e2 : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 6 *
      (((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) ^ 3 +
        (algebraMap K W.toAffine.FunctionField) W.a₂ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) ^ 2 +
        (algebraMap K W.toAffine.FunctionField) W.a₄ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) /
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)))) +
        (algebraMap K W.toAffine.FunctionField) W.a₆) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) ^ 3 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 3 +
        (algebraMap K W.toAffine.FunctionField) W.a₂ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) ^ 2 *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 4) +
        (algebraMap K W.toAffine.FunctionField) W.a₄ *
        ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 5) +
        (algebraMap K W.toAffine.FunctionField) W.a₆ *
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) ^ 6 := by
    field_simp
  rw [e1, e2]
  exact hFF

/-- The generic x-coordinate of a multiplication chart agrees with the
division-polynomial formula `Φ_m(x) / Ψ_m(x)^2` in the function field. -/
theorem generic_x_identity (m : ℕ) (hm : m ≠ 0)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0)) /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2)) =
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.Φ (m : ℤ)) /
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.ΨSq (m : ℤ)) := by
  classical
  letI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have hF2P := chart_formZ_ne_zero_at W m u F P₀ hmP huP hchart
  have hd2 : dehomogenize W (F 2) ≠ 0 := chart_dehom_ne_zero W hmP (F 2) hF2P
  have hdu : dehomogenize W u ≠ 0 := chart_dehom_ne_zero W hmP u huP
  have hΨSq : W.ΨSq (m : ℤ) ≠ 0 :=
    W.ΨSq_ne_zero (n := (m : ℤ)) (by exact_mod_cast hm)
  have hdψ : dehomogenize W
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (W.ΨSq (m : ℤ))) ≠ 0 := by
    rw [dehomogenize_aeval_X0]
    intro h
    apply hΨSq
    apply poly_to_coordinateRing_injective W
    rw [h, map_zero]
  set HH : MvPolynomial (Fin 3) K :=
    F 0 * Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (W.ΨSq (m : ℤ)) -
      F 2 * Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (W.Φ (m : ℤ)) with hHH
  have hB0 : dehomogenize W
      (u * F 2 * Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (W.ΨSq (m : ℤ))) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hdu hd2) hdψ
  have hv : ∀ (x y : Kbar) (hxy : (W.baseChange Kbar).toAffine.Equation x y),
      coordinateRingEval W x y hxy
          (coordRingBaseChange W Kbar (dehomogenize W
            (u * F 2 * Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (W.ΨSq (m : ℤ))))) ≠ 0 →
      MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] HH = 0 := by
    intro x y hxy hBv
    rw [coordRingBaseChange_dehomogenize_eval W x y hxy,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, eval₂_aeval_X0] at hBv
    simp only [ne_eq, mul_eq_zero, not_or] at hBv
    obtain ⟨⟨hu2, hF22⟩, hpsi2⟩ := hBv
    simp only [Matrix.cons_val_zero] at hpsi2
    have hpc : pointCoordinates W (WeierstrassCurve.Affine.Point.mk hxy) = ![x, y, 1] := rfl
    obtain ⟨hns', hpt⟩ := hchart (WeierstrassCurve.Affine.Point.mk hxy) (hpc ▸ hu2)
    obtain ⟨z, w, hzw, hmz, hzz, -⟩ := affine_coords_of_point_class W F
      (WeierstrassCurve.Affine.Point.mk hxy) _ hpt (hpc ▸ hF22)
    have hns : (W.baseChange Kbar).toAffine.Nonsingular x y :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
    have hpsiW : ((W.baseChange Kbar).ΨSq (m : ℤ)).eval x ≠ 0 := by
      have hbc : W.baseChange Kbar = W.map (algebraMap K Kbar) := rfl
      rw [hbc, WeierstrassCurve.map_ΨSq, ← Polynomial.eval₂_eq_eval_map]
      exact hpsi2
    obtain ⟨z', w', hzw', hmz', hzz'⟩ :=
      nsmul_x_of_psiSq_ne_zero (W.baseChange Kbar) m hm x y hns hpsiW
    have hmz2 : m • (WeierstrassCurve.Affine.Point.some x y hns : W⟮Kbar⟯) =
        WeierstrassCurve.Affine.Point.some z w hzw := hmz
    have hzz2 : z = z' :=
      ((WeierstrassCurve.Affine.Point.some.injEq z w hzw z' w' hzw').mp
        (hmz2.symm.trans hmz')).1
    have hzzv : z = MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 0) /
        MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 2) := hpc ▸ hzz
    have hzz'v : z' = (W.Φ (m : ℤ)).eval₂ (algebraMap K Kbar) x /
        (W.ΨSq (m : ℤ)).eval₂ (algebraMap K Kbar) x := by
      have hbc : W.baseChange Kbar = W.map (algebraMap K Kbar) := rfl
      rw [hzz', hbc, WeierstrassCurve.map_Φ, WeierstrassCurve.map_ΨSq,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
    have key : MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 0) *
          (W.ΨSq (m : ℤ)).eval₂ (algebraMap K Kbar) x =
        MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 2) *
          (W.Φ (m : ℤ)).eval₂ (algebraMap K Kbar) x := by
      have hdiv : MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 0) /
            MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 2) =
          (W.Φ (m : ℤ)).eval₂ (algebraMap K Kbar) x /
            (W.ΨSq (m : ℤ)).eval₂ (algebraMap K Kbar) x := by
        rw [← hzzv, ← hzz'v]
        exact hzz2
      rw [div_eq_div_iff hF22 hpsi2] at hdiv
      calc MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 0) *
            (W.ΨSq (m : ℤ)).eval₂ (algebraMap K Kbar) x
          = (W.Φ (m : ℤ)).eval₂ (algebraMap K Kbar) x *
            MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 2) := hdiv
      _ = MvPolynomial.eval₂ (algebraMap K Kbar) ![x, y, 1] (F 2) *
            (W.Φ (m : ℤ)).eval₂ (algebraMap K Kbar) x := mul_comm _ _
    rw [hHH, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      eval₂_aeval_X0, eval₂_aeval_X0]
    simp only [Matrix.cons_val_zero]
    rw [key, sub_self]
  have hH0 : dehomogenize W HH = 0 :=
    dehomogenize_eq_zero_of_eval_zero W HH _ hB0 hv
  have hexp : dehomogenize W (F 0) *
        (algebraMap K[X] W.toAffine.CoordinateRing (W.ΨSq (m : ℤ))) =
      dehomogenize W (F 2) *
        (algebraMap K[X] W.toAffine.CoordinateRing (W.Φ (m : ℤ))) := by
    rw [hHH, map_sub, map_mul, map_mul, dehomogenize_aeval_X0,
      dehomogenize_aeval_X0] at hH0
    exact sub_eq_zero.mp hH0
  have hFF : (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 0))) *
        (algebraMap K[X] W.toAffine.FunctionField (W.ΨSq (m : ℤ))) =
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (dehomogenize W (F 2))) *
        (algebraMap K[X] W.toAffine.FunctionField (W.Φ (m : ℤ))) := by
    have h := congrArg
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) hexp
    rw [map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing
        W.toAffine.FunctionField,
      ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing
        W.toAffine.FunctionField] at h
    exact h
  have hf2 := generic_denominator_nonzero W m u F hchart P₀ hmP huP
  have hψFF : (algebraMap K[X] W.toAffine.FunctionField (W.ΨSq (m : ℤ))) ≠ 0 := by
    intro h
    apply hΨSq
    exact FaithfulSMul.algebraMap_injective K[X] W.toAffine.FunctionField
      (h.trans (map_zero _).symm)
  have hae : ∀ p : K[X],
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) p =
        (algebraMap K[X] W.toAffine.FunctionField) p := by
    intro p
    rw [← RatFunc.algebraMap_X]
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
    rw [Polynomial.aeval_def]
    let f : K[X] →+* W.toAffine.FunctionField :=
      Polynomial.eval₂RingHom (algebraMap K W.toAffine.FunctionField)
        ((algebraMap K[X] W.toAffine.FunctionField) X)
    have hfx : f = algebraMap K[X] W.toAffine.FunctionField := by
      apply Polynomial.ringHom_ext
      · intro a
        dsimp [f]
        rw [Polynomial.eval₂_C]
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) ((algebraMap K K[X]) a)
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) (C a)
        rfl
      · simp [f]
    exact congrArg (fun g : K[X] →+* W.toAffine.FunctionField => g p) hfx
  rw [hae (W.Φ (m : ℤ)), hae (W.ΨSq (m : ℤ))]
  rw [div_eq_div_iff hf2 hψFF,
    mul_comm ((algebraMap K[X] W.toAffine.FunctionField) (W.Φ (m : ℤ)))]
  exact hFF

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_pullback_basic.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open LeanNTBench.EllipticCurve
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem coordinateRingPullback_generic_x
    (x' y' : W.toAffine.FunctionField)
    (hxy : (W.baseChange W.toAffine.FunctionField).toAffine.Equation x' y') :
    coordinateRingPullback W W x' y' hxy
      (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X)) = x' := by
  simp [coordinateRingPullback, WeierstrassCurve.Affine.CoordinateRing.mk]

theorem functionFieldPullback_generic_x
    (x' y' : W.toAffine.FunctionField)
    (hxy : (W.baseChange W.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback W W x' y' hxy)) :
    functionFieldPullback W W x' y' hxy hinj
      ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
        (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X))) = x' := by
  rw [functionFieldPullback, IsFractionRing.lift_algebraMap]
  exact coordinateRingPullback_generic_x W x' y' hxy

theorem coordinateRingPullback_generic_y
    (x' y' : W.toAffine.FunctionField)
    (hxy : (W.baseChange W.toAffine.FunctionField).toAffine.Equation x' y') :
    coordinateRingPullback W W x' y' hxy
      (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) = y' := by
  simp [coordinateRingPullback, WeierstrassCurve.Affine.CoordinateRing.mk]

theorem functionFieldPullback_generic_y
    (x' y' : W.toAffine.FunctionField)
    (hxy : (W.baseChange W.toAffine.FunctionField).toAffine.Equation x' y')
    (hinj : Function.Injective (coordinateRingPullback W W x' y' hxy)) :
    functionFieldPullback W W x' y' hxy hinj
      ((algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
        (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X)) = y' := by
  rw [functionFieldPullback, IsFractionRing.lift_algebraMap]
  exact coordinateRingPullback_generic_y W x' y' hxy

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_transcendental_x2.lean` ===== -/

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
private theorem polynomial_to_coordinateRing_injective :
    Function.Injective (algebraMap K[X] W.toAffine.CoordinateRing) := by
  intro p q hpq
  have hzero : (algebraMap K[X] W.toAffine.CoordinateRing) (p - q) = 0 := by
    simpa only [map_sub, sub_eq_zero] using hpq
  have hs : (p - q) • (1 : W.toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Y = 0 := by
    simpa [WeierstrassCurve.Affine.CoordinateRing.smul,
      WeierstrassCurve.Affine.CoordinateRing.mk,
      AdjoinRoot.mk_C] using hzero
  exact sub_eq_zero.mp (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero hs).1
private noncomputable instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
private noncomputable instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
private noncomputable instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
private noncomputable instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
private noncomputable instance : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
private theorem polynomial_to_functionField_injective :
    Function.Injective (algebraMap K[X] W.toAffine.FunctionField) :=
  FaithfulSMul.algebraMap_injective K[X] _
theorem transcendental_generic_x :
    Transcendental K ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) := by
  rw [transcendental_iff_injective]
  intro p q hpq
  have hcomp : ∀ p : K[X],
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) p =
      (algebraMap K[X] W.toAffine.FunctionField) p := by
    intro p
    rw [← RatFunc.algebraMap_X]
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
    rw [Polynomial.aeval_def]
    let f : K[X] →+* W.toAffine.FunctionField :=
      Polynomial.eval₂RingHom (algebraMap K W.toAffine.FunctionField)
        ((algebraMap K[X] W.toAffine.FunctionField) X)
    have hf : f = algebraMap K[X] W.toAffine.FunctionField := by
      apply Polynomial.ringHom_ext
      · intro a
        dsimp [f]
        rw [Polynomial.eval₂_C]
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) ((algebraMap K K[X]) a)
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) (C a)
        rfl
      · simp [f]
    exact congrArg (fun g : K[X] →+* W.toAffine.FunctionField => g p) hf
  exact polynomial_to_functionField_injective W (by
    rw [← hcomp p, ← hcomp q]
    exact hpq)

/-! ===== inlined from `nt0190_transport_degree.lean` ===== -/

open Polynomial
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
theorem transport_ratfunc_degree (x : F) (hx : Transcendental K x)
    (r : RatFunc K) :
    Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) =
      Module.finrank (IntermediateField.adjoin K
        {(RatFunc.algEquivOfTranscendental x hx r : IntermediateField.adjoin K {x})})
        (IntermediateField.adjoin K {x}) := by
  let e := RatFunc.algEquivOfTranscendental x hx
  have htop : (⊤ : IntermediateField K (RatFunc K)).map e.toAlgHom = ⊤ := by
    ext y
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨z, trivial, rfl⟩
  have h := IntermediateField.relfinrank_map_map
    (IntermediateField.adjoin K {r}) (⊤ : IntermediateField K (RatFunc K)) e.toAlgHom
  rw [IntermediateField.adjoin_map, htop] at h
  simp only [Set.image_singleton,
    IntermediateField.relfinrank_top_right] at h
  exact h.symm

/-! ===== inlined from `nt0190_degree_over_base.lean` ===== -/

set_option maxHeartbeats 800000

open Polynomial WeierstrassCurve

namespace GTM106_Ch3_Ex_3_8

variable {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

private theorem division_polynomials_coprime_over_base
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero Kbar]
    (n : ℤ) :
    IsCoprime (W.Φ n) (W.ΨSq n) := by
  have h := NT0213ActualGeometricSurjectivity.coprime_phi_psiSq
    (W.baseChange Kbar) n
  change IsCoprime ((W.map (algebraMap K Kbar)).Φ n)
    ((W.map (algebraMap K Kbar)).ΨSq n) at h
  rw [W.map_Φ, W.map_ΨSq] at h
  exact (Polynomial.isCoprime_map (p := W.Φ n) (q := W.ΨSq n)
    (algebraMap K Kbar)).mp h

private theorem ratfunc_degree_of_coprime_leading (p q : K[X])
    (h : IsCoprime p q) (hq : q ≠ 0) :
    Module.finrank (↥(IntermediateField.adjoin K
      {((algebraMap K[X] (RatFunc K)) p /
      (algebraMap K[X] (RatFunc K)) q)})) (RatFunc K) =
      max p.natDegree q.natDegree := by
  classical
  let f : RatFunc K := (algebraMap K[X] (RatFunc K)) p /
    (algebraMap K[X] (RatFunc K)) q
  have hg : gcd p q = 1 := by
    rw [← normalize_gcd p q, normalize_eq_one]
    exact (_root_.gcd_isUnit_iff p q).mpr h
  have hlead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hn : f.num.natDegree = p.natDegree := by
    rw [RatFunc.num_div, hg]
    simp [EuclideanDomain.div_one]
    exact natDegree_C_mul (inv_ne_zero hlead)
  have hd : f.denom.natDegree = q.natDegree := by
    rw [RatFunc.denom_div p hq, hg]
    simp [EuclideanDomain.div_one]
    exact natDegree_C_mul (inv_ne_zero hlead)
  simpa only [f, hn, hd] using RatFunc.finrank_eq_max_natDegree f

theorem rational_x_degree_over_base
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero Kbar]
    (n : ℕ) (hn : 0 < n) :
    Module.finrank (↥(IntermediateField.adjoin K
      {((algebraMap K[X] (RatFunc K)) (W.Φ (n : ℤ)) /
      (algebraMap K[X] (RatFunc K)) (W.ΨSq (n : ℤ)))})) (RatFunc K) =
      n ^ 2 := by
  have hcop := division_polynomials_coprime_over_base W Kbar (n : ℤ)
  have hcast : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hq : W.ΨSq (n : ℤ) ≠ 0 := W.ΨSq_ne_zero (by exact_mod_cast hcast)
  rw [ratfunc_degree_of_coprime_leading (W.Φ (n : ℤ)) (W.ΨSq (n : ℤ)) hcop hq,
    W.natDegree_Φ, W.natDegree_ΨSq (by exact_mod_cast hcast)]
  simp only [Int.natAbs_natCast]
  omega


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_transport_division_degree.lean` ===== -/

open WeierstrassCurve Polynomial
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace GTM106_Ch3_Ex_3_8
variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F]
  (W : WeierstrassCurve K) [W.IsElliptic]
theorem division_x_subfield_degree
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero Kbar]
    (x : F) (hx : Transcendental K x)
    (m : ℕ) (hm : 0 < m) :
    Module.finrank (IntermediateField.adjoin K
      {((RatFunc.algEquivOfTranscendental x hx)
        ((algebraMap K[X] (RatFunc K)) (W.Φ (m : ℤ)) /
          (algebraMap K[X] (RatFunc K)) (W.ΨSq (m : ℤ))) :
          IntermediateField.adjoin K {x})})
      (IntermediateField.adjoin K {x}) = m ^ 2 := by
  have h := transport_ratfunc_degree x hx
    ((algebraMap K[X] (RatFunc K)) (W.Φ (m : ℤ)) /
      (algebraMap K[X] (RatFunc K)) (W.ΨSq (m : ℤ)))
  rw [rational_x_degree_over_base W Kbar m hm] at h
  exact h.symm
end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_division_coordinate_transport.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8

open Polynomial WeierstrassCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (W : WeierstrassCurve K) [W.IsElliptic]

theorem transported_division_coordinate (x : F) (hx : Transcendental K x)
    (m : ℕ) :
    ((RatFunc.algEquivOfTranscendental x hx)
      ((algebraMap K[X] (RatFunc K)) (W.Φ (m : ℤ)) /
        (algebraMap K[X] (RatFunc K)) (W.ΨSq (m : ℤ))) : F) =
      aeval x (W.Φ (m : ℤ)) / aeval x (W.ΨSq (m : ℤ)) := by
  simp


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `NT0190FieldRangeDegree.lean` ===== -/

namespace NT0190FieldRangeDegree

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The image extension of a self-embedding has the degree computed on any
finite-degree intermediate field carried into itself by the embedding. -/
theorem finrank_fieldRange_eq_finrank_map
    (e : F →ₐ[K] F) (S : IntermediateField K F) (hmap : S.map e ≤ S)
    [FiniteDimensional S F] :
    letI : Algebra (S.map e) S := (IntermediateField.inclusion hmap).toAlgebra
    Module.finrank e.fieldRange F = Module.finrank (S.map e) S := by
  let T := S.map e
  let J := e.fieldRange
  letI : Algebra T S := (IntermediateField.inclusion hmap).toAlgebra
  letI : IsScalarTower T S F := IsScalarTower.of_algebraMap_eq' rfl
  have hTJ : T ≤ J := by
    intro y hy
    change ∃ x ∈ S, e x = y at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hxy⟩
  letI : Algebra T J := (IntermediateField.inclusion hTJ).toAlgebra
  letI : IsScalarTower T J F := IsScalarTower.of_algebraMap_eq' rfl
  let eS : S ≃+* T := (IntermediateField.equivMap S e).toRingEquiv
  let eF : F ≃+* J := (AlgEquiv.ofInjective e e.injective).toRingEquiv
  have hsq : (algebraMap T J).comp eS.toRingHom =
      eF.toRingHom.comp (algebraMap S F) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    rfl
  have hdeg : Module.finrank S F = Module.finrank T J :=
    Algebra.finrank_eq_of_equiv_equiv eS eF hsq
  have hpos : 0 < Module.finrank S F := Module.finrank_pos
  have h1 := Module.finrank_mul_finrank T J F
  have h2 := Module.finrank_mul_finrank T S F
  change Module.finrank J F = Module.finrank T S
  apply mul_left_cancel₀ (Nat.ne_of_gt hpos)
  rw [← hdeg] at h1
  exact h1.trans (by simpa only [mul_comm] using h2.symm)

end NT0190FieldRangeDegree

/-! ===== inlined from `nt0190_typed_degree_bridge.lean` ===== -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve Polynomial

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

private noncomputable instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)

private noncomputable instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing

private noncomputable instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing

private noncomputable instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField

private theorem x_subfield_map_le
    (e : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (x : W.toAffine.FunctionField)
    (hx : e x ∈ IntermediateField.adjoin K {x}) :
    (IntermediateField.adjoin K {x}).map e ≤
      IntermediateField.adjoin K {x} := by
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  simpa only [Set.image_singleton, Set.singleton_subset_iff] using hx

theorem x_subfield_map_le_of_division_coordinate
    (e : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (x : W.toAffine.FunctionField) (m : ℕ)
    (hx : e x =
      Polynomial.aeval x (W.Φ (m : ℤ)) /
        Polynomial.aeval x (W.ΨSq (m : ℤ))) :
    (IntermediateField.adjoin K {x}).map e ≤
      IntermediateField.adjoin K {x} := by
  apply x_subfield_map_le W e x
  rw [hx]
  exact (IntermediateField.mem_adjoin_simple_iff K _).mpr
    ⟨W.Φ (m : ℤ), W.ΨSq (m : ℤ), rfl⟩

theorem multiplication_field_degree_bridge
    (e : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (S : IntermediateField K W.toAffine.FunctionField)
    (hmap : S.map e ≤ S)
    [FiniteDimensional S W.toAffine.FunctionField]
    (m : ℕ)
    (hdegree : (letI : Algebra (S.map e) S :=
      (IntermediateField.inclusion hmap).toAlgebra
      Module.finrank (S.map e) S) = m ^ 2) :
    Module.finrank e.fieldRange W.toAffine.FunctionField = m ^ 2 := by
  letI : Algebra (S.map e) S := (IntermediateField.inclusion hmap).toAlgebra
  exact (NT0190FieldRangeDegree.finrank_fieldRange_eq_finrank_map
    e S hmap).trans hdegree


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_division_degree_bridge.lean` ===== -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

namespace GTM106_Ch3_Ex_3_8

open Polynomial WeierstrassCurve

variable {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]


theorem multiplication_x_subfield_degree
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    [Algebra.IsAlgebraic K Kbar] [CharZero Kbar]
    (e : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (m : ℕ) (hm : 0 < m)
    (hx : e ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X) =
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.Φ (m : ℤ)) /
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.ΨSq (m : ℤ))) :
    let x := (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X
    let S := IntermediateField.adjoin K {x}
    letI : Algebra (S.map e) S :=
      (IntermediateField.inclusion
        (x_subfield_map_le_of_division_coordinate W e x m hx)).toAlgebra
    Module.finrank (S.map e) S = m ^ 2 := by
  let x := (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X
  let S := IntermediateField.adjoin K {x}
  have htrans : Transcendental K x := transcendental_generic_x W
  have hdegree := division_x_subfield_degree W Kbar x htrans m hm
  have hcoord := transported_division_coordinate W x htrans m
  let r : RatFunc K :=
    (algebraMap K[X] (RatFunc K)) (W.Φ (m : ℤ)) /
      (algebraMap K[X] (RatFunc K)) (W.ΨSq (m : ℤ))
  let t : S := RatFunc.algEquivOfTranscendental x htrans r
  have hfield : S.map e = IntermediateField.adjoin K
      {(t : W.toAffine.FunctionField)} := by
    rw [IntermediateField.adjoin_map]
    simp only [Set.image_singleton]
    apply congrArg (IntermediateField.adjoin K)
    apply congrArg Set.singleton
    exact hx.trans hcoord.symm
  have hle : IntermediateField.adjoin K {(t : W.toAffine.FunctionField)} ≤ S := by
    apply IntermediateField.adjoin_le_iff.mpr
    simpa using t.property
  have hmap : (IntermediateField.adjoin K {t}).map
      (IntermediateField.val S) =
      IntermediateField.adjoin K {(t : W.toAffine.FunctionField)} := by
    change IntermediateField.lift (IntermediateField.adjoin K {t}) =
      IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}
    exact IntermediateField.lift_adjoin_simple (F := K) S t
  have hdeg' : IntermediateField.relfinrank
      (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}) S = m ^ 2 := by
    calc
      _ = IntermediateField.relfinrank
          ((IntermediateField.adjoin K {t}).map (IntermediateField.val S))
          ((⊤ : IntermediateField K S).map (IntermediateField.val S)) := by
            rw [hmap]
            change IntermediateField.relfinrank
              (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}) S =
              IntermediateField.relfinrank
                (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)})
                (IntermediateField.lift (⊤ : IntermediateField K S))
            exact congrArg
              (IntermediateField.relfinrank
                (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}))
              (IntermediateField.lift_top (F := K) S).symm
      _ = IntermediateField.relfinrank (IntermediateField.adjoin K {t})
          (⊤ : IntermediateField K S) :=
            IntermediateField.relfinrank_map_map _ _ (IntermediateField.val S)
      _ = m ^ 2 := by
            rw [IntermediateField.relfinrank_top_right]
            exact hdegree
  have hgoal : IntermediateField.relfinrank (S.map e) S = m ^ 2 := by
    rw [hfield]
    exact hdeg'
  dsimp only
  letI : Algebra (S.map e) S :=
    (IntermediateField.inclusion
      (x_subfield_map_le_of_division_coordinate W e x m hx)).toAlgebra
  change Module.finrank ↥(S.map e) ↥S = m ^ 2
  exact (IntermediateField.relfinrank_eq_finrank_of_le
    (x_subfield_map_le_of_division_coordinate W e x m hx)).symm.trans hgoal


end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_xprime_transcend_inj.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve
open scoped Polynomial.Bivariate

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable local instance nt0190xtDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

noncomputable local instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
noncomputable local instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
noncomputable local instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
noncomputable local instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField

/-- The rational x-coordinate `Φ_m(xb)/Ψ_m(xb)²` is transcendental: the
x-line has degree `m²` over it, while algebraic elements have
finite-dimensional adjoins. -/
theorem transcendental_division_x
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    [Algebra.IsAlgebraic K Kbar]
    (m : ℕ) (hm : 0 < m)
    (x' : W.toAffine.FunctionField)
    (hx' : x' =
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.Φ (m : ℤ)) /
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.ΨSq (m : ℤ))) :
    Transcendental K x' := by
  classical
  letI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  intro halg
  set xb : W.toAffine.FunctionField :=
    (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X with hxb
  have htrans : Transcendental K xb := transcendental_generic_x W
  set S : IntermediateField K W.toAffine.FunctionField :=
    IntermediateField.adjoin K {xb} with hS
  set T : IntermediateField K W.toAffine.FunctionField :=
    IntermediateField.adjoin K {x'} with hT
  have hx'S : x' ∈ S := by
    rw [hx']
    exact (IntermediateField.mem_adjoin_simple_iff K _).mpr
      ⟨W.Φ (m : ℤ), W.ΨSq (m : ℤ), rfl⟩
  have hTS : T ≤ S := IntermediateField.adjoin_le_iff.mpr (by
    simpa only [Set.singleton_subset_iff] using hx'S)
  letI : Algebra ↥T ↥S := (IntermediateField.inclusion hTS).toAlgebra
  letI : IsScalarTower K ↥T ↥S := IsScalarTower.of_algebraMap_eq' rfl
  have hdeg : IntermediateField.relfinrank T S = m ^ 2 := by
    let r : RatFunc K := (algebraMap K[X] (RatFunc K)) (W.Φ (m : ℤ)) /
      (algebraMap K[X] (RatFunc K)) (W.ΨSq (m : ℤ))
    let t : S := RatFunc.algEquivOfTranscendental xb htrans r
    have hdegree := division_x_subfield_degree W Kbar xb htrans m hm
    have hcoord := transported_division_coordinate W xb htrans m
    have ht : (t : W.toAffine.FunctionField) = x' := by
      have h1 : (t : W.toAffine.FunctionField) =
          Polynomial.aeval xb (W.Φ (m : ℤ)) /
            Polynomial.aeval xb (W.ΨSq (m : ℤ)) := hcoord
      rw [h1, hx']
    have hfield : T = IntermediateField.adjoin K {(t : W.toAffine.FunctionField)} := by
      rw [hT, ht]
    have hmap : (IntermediateField.adjoin K {t}).map (IntermediateField.val S) =
        IntermediateField.adjoin K {(t : W.toAffine.FunctionField)} := by
      change IntermediateField.lift (IntermediateField.adjoin K {t}) =
        IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}
      exact IntermediateField.lift_adjoin_simple (F := K) S t
    have hle : IntermediateField.adjoin K {(t : W.toAffine.FunctionField)} ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      simpa only [Set.singleton_subset_iff] using t.property
    have hdeg' : IntermediateField.relfinrank
        (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}) S = m ^ 2 := by
      calc
        _ = IntermediateField.relfinrank
            ((IntermediateField.adjoin K {t}).map (IntermediateField.val S))
            ((⊤ : IntermediateField K S).map (IntermediateField.val S)) := by
              rw [hmap]
              change IntermediateField.relfinrank
                (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}) S =
                IntermediateField.relfinrank
                  (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)})
                  (IntermediateField.lift (⊤ : IntermediateField K S))
              exact congrArg
                (IntermediateField.relfinrank
                  (IntermediateField.adjoin K {(t : W.toAffine.FunctionField)}))
                (IntermediateField.lift_top (F := K) S).symm
        _ = IntermediateField.relfinrank (IntermediateField.adjoin K {t})
            (⊤ : IntermediateField K S) :=
              IntermediateField.relfinrank_map_map _ _ (IntermediateField.val S)
        _ = m ^ 2 := by
              rw [IntermediateField.relfinrank_top_right]
              exact hdegree
    rw [hfield]
    exact hdeg'
  have hfinTS : Module.Finite ↥T ↥S := by
    have h1 : IntermediateField.relfinrank T S = Module.finrank ↥T ↥S :=
      IntermediateField.relfinrank_eq_finrank_of_le hTS
    have hdeg2 : Module.finrank ↥T ↥S = m ^ 2 := h1 ▸ hdeg
    exact Module.finite_of_finrank_pos (by rw [hdeg2]; positivity)
  have hfdT : FiniteDimensional K T := by
    rw [hT]
    exact IntermediateField.adjoin.finiteDimensional
      (isAlgebraic_iff_isIntegral.mp halg)
  have hfinKS : Module.Finite K ↥S := Module.Finite.trans ↥T ↥S
  have halgxb : IsAlgebraic K xb := by
    haveI : Algebra.IsAlgebraic K ↥S := Algebra.IsAlgebraic.of_finite K ↥S
    have h1 : IsAlgebraic K (⟨xb, IntermediateField.mem_adjoin_simple_self K xb⟩ : ↥S) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  exact htrans halgxb

/-- The coordinate-ring pullback of multiplication by `m` is injective:
a kernel element would force a polynomial relation on the transcendental
generic x-image, ruled out by a degree-parity argument on its norm. -/
theorem coordinateRingPullback_injective_of_chart (m : ℕ) (hm : 0 < m)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    Function.Injective (coordinateRingPullback W W
      (rationalCoordinatesOfForms W F).1 (rationalCoordinatesOfForms W F).2
      (generic_equation_of_chart W m u F hchart P₀ hmP huP)) := by
  classical
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  set x' : W.toAffine.FunctionField := (rationalCoordinatesOfForms W F).1 with hx'def
  set y' : W.toAffine.FunctionField := (rationalCoordinatesOfForms W F).2 with hy'def
  set hxy := generic_equation_of_chart W m u F hchart P₀ hmP huP with hxydef
  set f := coordinateRingPullback W W x' y' hxy with hfdef
  have hxid : x' =
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.Φ (m : ℤ)) /
      Polynomial.aeval ((algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X)
        (W.ΨSq (m : ℤ)) :=
    generic_x_identity W m hm0 u F hchart P₀ hmP huP
  have hxtrans : Transcendental K x' := transcendental_division_x W Kbar m hm x' hxid
  have hxinj : Function.Injective (Polynomial.aeval x') :=
    transcendental_iff_injective.mp hxtrans
  have hfx : ∀ p : K[X], f (p • (1 : W.toAffine.CoordinateRing)) =
      Polynomial.aeval x' p := by
    intro p
    rw [hfdef, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one]
    simp [coordinateRingPullback, WeierstrassCurve.Affine.CoordinateRing.mk,
      Polynomial.aeval_def]
  have hfy : f (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Y) = y' := by
    rw [hfdef]
    simp [coordinateRingPullback, WeierstrassCurve.Affine.CoordinateRing.mk]
  rw [RingHom.injective_iff_ker_eq_bot, SetLike.ext_iff]
  intro g
  rw [RingHom.mem_ker, Ideal.mem_bot]
  constructor
  swap
  · rintro rfl
    simp
  intro hg0
  by_contra hgne
  obtain ⟨a, b, hab⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq g
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨ha0, hb0⟩ := h
    apply hgne
    rw [← hab, ha0, hb0]
    simp only [WeierstrassCurve.Affine.CoordinateRing.smul, map_zero, zero_mul, add_zero]
  set Yb : W.toAffine.CoordinateRing :=
    WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Y with hYb
  set c : K[X] := C W.toAffine.a₁ * X + C W.toAffine.a₃ with hc
  set Qp : K[X] := X ^ 3 + C W.toAffine.a₂ * X ^ 2 + C W.toAffine.a₄ * X +
    C W.toAffine.a₆ with hQp
  set h : W.toAffine.CoordinateRing := (a - b * c) • 1 + (-b) • Yb with hh
  set N : K[X] := a * (a - b * c) - b * b * Qp with hN
  have hgy : (a • (1 : W.toAffine.CoordinateRing) + b • Yb) * Yb =
      (b * Qp) • 1 + (a - b * c) • Yb :=
    WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_Y a b
  have e1 : (a • (1 : W.toAffine.CoordinateRing) + b • Yb) * ((a - b * c) • 1) =
      (a * (a - b * c)) • 1 + (b * (a - b * c)) • Yb := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul (a - b * c)
        (1 : W.toAffine.CoordinateRing), mul_one]
    exact WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_C (a - b * c) a b
  have e2 : (a • (1 : W.toAffine.CoordinateRing) + b • Yb) * ((-b) • Yb) =
      ((b * Qp) * (-b)) • 1 + ((a - b * c) * (-b)) • Yb := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul (-b) Yb, mul_comm _ Yb,
      ← mul_assoc, hgy]
    exact WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_C (-b) (b * Qp) (a - b * c)
  have hgh : g * h = N • (1 : W.toAffine.CoordinateRing) := by
    have e3 : (b * (a - b * c)) • Yb + ((a - b * c) * (-b)) • Yb =
        (0 : K[X]) • Yb := by
      rw [show (0 : K[X]) = b * (a - b * c) + (a - b * c) * (-b) by ring]
      exact (add_smul _ _ Yb).symm
    have e4 : (a * (a - b * c)) • (1 : W.toAffine.CoordinateRing) +
        ((b * Qp) * (-b)) • 1 = N • 1 := by
      rw [hN, show a * (a - b * c) - b * b * Qp =
        a * (a - b * c) + (b * Qp) * (-b) by ring]
      exact (add_smul _ _ _).symm
    have e5 : (a • (1 : W.toAffine.CoordinateRing) + b • Yb) * h =
        N • 1 + (0 : K[X]) • Yb := by
      rw [hh, mul_add, e1, e2, add_add_add_comm, e4, e3]
    have hz : (0 : K[X]) • Yb = 0 := by
      simp only [WeierstrassCurve.Affine.CoordinateRing.smul, map_zero, zero_mul]
    rw [hz, add_zero] at e5
    rw [← hab]
    exact e5
  have hae0 : Polynomial.aeval x' N = 0 := by
    have e : f (g * h) = 0 := by rw [map_mul, hg0, zero_mul]
    rw [hgh, hfx] at e
    exact e
  have hN0 : N = 0 := hxinj (by rw [map_zero]; exact hae0)
  have hQdeg : Qp.natDegree = 3 := by
    have ha6 : (C W.toAffine.a₆ : K[X]).natDegree ≤ 1 :=
      (le_of_eq (natDegree_C _)).trans (Nat.zero_le 1)
    have ha4 : (C W.toAffine.a₄ * X : K[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (add_le_add (le_of_eq (natDegree_C _)) (le_of_eq natDegree_X))
    have h1 : (C W.toAffine.a₄ * X + C W.toAffine.a₆ : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ha4 ha6)
    have ha2 : (C W.toAffine.a₂ * X ^ 2 : K[X]).natDegree ≤ 2 :=
      natDegree_mul_le.trans (add_le_add (le_of_eq (natDegree_C _))
        (le_of_eq (natDegree_X_pow 2)))
    have h2 : (C W.toAffine.a₂ * X ^ 2 +
        (C W.toAffine.a₄ * X + C W.toAffine.a₆) : K[X]).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ha2 (h1.trans (by norm_num)))
    have h3 : (X ^ 3 + (C W.toAffine.a₂ * X ^ 2 +
        (C W.toAffine.a₄ * X + C W.toAffine.a₆)) : K[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 3
      · rw [natDegree_X_pow 3]
        exact h2.trans_lt (by norm_num)
    rw [hQp]
    convert h3 using 2
    ring
  have hQ0 : Qp ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hQdeg
    norm_num at hQdeg
  have hcdeg : c.natDegree ≤ 1 := by
    have ha3 : (C W.toAffine.a₃ : K[X]).natDegree ≤ 1 :=
      (le_of_eq (natDegree_C _)).trans (Nat.zero_le 1)
    have ha1 : (C W.toAffine.a₁ * X : K[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (add_le_add (le_of_eq (natDegree_C _)) (le_of_eq natDegree_X))
    rw [hc]
    exact (natDegree_add_le _ _).trans (max_le ha1 ha3)
  have hNne : N ≠ 0 := by
    by_cases hb0 : b = 0
    · subst hb0
      have ha : a ≠ 0 := by
        rcases hab' with h1 | h1
        · exact h1
        · exact absurd h1 (by simp)
      have hNs : N = a ^ 2 := by simp [hN, pow_two]
      rw [hNs]
      exact pow_ne_zero 2 ha
    · have hb : b ≠ 0 := hb0
      intro hN0
      have hda2 : (a ^ 2).natDegree = 2 * a.natDegree := by
        by_cases ha0 : a = 0
        · subst ha0
          simp
        · rw [pow_two, natDegree_mul ha0 ha0]
          ring
      have hdb2 : (b ^ 2 * Qp).natDegree = 2 * b.natDegree + 3 := by
        have hb2 : (b ^ 2).natDegree = 2 * b.natDegree := by
          rw [pow_two, natDegree_mul hb hb]
          ring
        rw [natDegree_mul (pow_ne_zero 2 hb) hQ0, hb2, hQdeg]
      have habc : (a * b * c).natDegree ≤ a.natDegree + b.natDegree + 1 := by
        have h1' : (a * b).natDegree ≤ a.natDegree + b.natDegree := natDegree_mul_le
        have h2' : ((a * b) * c).natDegree ≤ (a * b).natDegree + c.natDegree :=
          natDegree_mul_le
        calc (a * b * c).natDegree = ((a * b) * c).natDegree := rfl
          _ ≤ (a * b).natDegree + c.natDegree := h2'
          _ ≤ (a.natDegree + b.natDegree) + c.natDegree :=
              Nat.add_le_add_right h1' _
          _ ≤ (a.natDegree + b.natDegree) + 1 := Nat.add_le_add_left hcdeg _
      have hpar : 2 * a.natDegree ≠ 2 * b.natDegree + 3 := by omega
      have hNs : N = a ^ 2 - (a * b * c + b ^ 2 * Qp) := by
        rw [hN]
        ring
      rcases lt_or_gt_of_ne hpar with hlt | hgt
      · have h1 : (a ^ 2 - a * b * c).natDegree < (b ^ 2 * Qp).natDegree := by
          have h2 : (a ^ 2 - a * b * c).natDegree ≤
              max (2 * a.natDegree) (a.natDegree + b.natDegree + 1) :=
            (natDegree_sub_le _ _).trans (max_le_max (le_of_eq hda2) habc)
          rw [hdb2]
          have h3 : max (2 * a.natDegree) (a.natDegree + b.natDegree + 1) <
              2 * b.natDegree + 3 := by omega
          exact h2.trans_lt h3
        have heq : a ^ 2 - a * b * c = b ^ 2 * Qp := by
          have h4 : a ^ 2 - (a * b * c) - b ^ 2 * Qp = 0 := by
            have h5 : N = a ^ 2 - (a * b * c) - b ^ 2 * Qp := by
              rw [hN]
              ring
            rw [h5] at hN0
            exact hN0
          exact sub_eq_zero.mp h4
        have h6 := congrArg Polynomial.natDegree heq
        rw [hdb2] at h6
        omega
      · have h1 : (a * b * c + b ^ 2 * Qp).natDegree < (a ^ 2).natDegree := by
          have h2 : (a * b * c + b ^ 2 * Qp).natDegree ≤
              max (a.natDegree + b.natDegree + 1) (2 * b.natDegree + 3) :=
            (natDegree_add_le _ _).trans (max_le_max habc (le_of_eq hdb2))
          rw [hda2]
          have h3 : max (a.natDegree + b.natDegree + 1) (2 * b.natDegree + 3) <
              2 * a.natDegree := by omega
          exact h2.trans_lt h3
        have heq : a ^ 2 = a * b * c + b ^ 2 * Qp := sub_eq_zero.mp (hNs ▸ hN0)
        have h6 := congrArg Polynomial.natDegree heq
        rw [hda2] at h6
        omega
  exact hNne hN0

end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_functionfield_quadratic.lean` ===== -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
open WeierstrassCurve Polynomial
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
private noncomputable instance : Module.Free F[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
private noncomputable instance : FaithfulSMul F[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial F[X] W.toAffine.CoordinateRing
private noncomputable instance : FaithfulSMul F[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul F[X] W.toAffine.CoordinateRing
theorem function_field_quadratic :
    letI : Algebra (RatFunc F) W.toAffine.FunctionField :=
      RatFunc.liftAlgebra F W.toAffine.FunctionField
    Module.finrank (RatFunc F) W.toAffine.FunctionField = 2 := by
  have hfin : Module.finrank F[X] W.toAffine.CoordinateRing = 2 := by
    simpa using Module.finrank_eq_card_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  haveI : Module.Finite F[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  haveI : Algebra.IsAlgebraic F[X] W.toAffine.CoordinateRing :=
    Algebra.IsAlgebraic.of_finite F[X] W.toAffine.CoordinateRing
  letI : Module.Free F[X] W.toAffine.CoordinateRing :=
    Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  letI : FaithfulSMul F[X] W.toAffine.CoordinateRing :=
    Module.Free.instFaithfulSMulOfNontrivial F[X] W.toAffine.CoordinateRing
  haveI : FaithfulSMul F[X] W.toAffine.FunctionField :=
    FractionRing.instFaithfulSMul F[X] W.toAffine.CoordinateRing
  letI : Algebra (RatFunc F) W.toAffine.FunctionField :=
    RatFunc.liftAlgebra F W.toAffine.FunctionField
  letI : IsScalarTower F[X] (RatFunc F) W.toAffine.FunctionField :=
    RatFunc.isScalarTower_liftAlgebra F W.toAffine.FunctionField
  have h := Algebra.IsAlgebraic.finrank_of_isFractionRing
    F[X] (RatFunc F) W.toAffine.CoordinateRing W.toAffine.FunctionField
  exact h.trans hfin

/-! ===== inlined from `nt0190_finite_degree.lean` ===== -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace GTM106_Ch3_Ex_3_8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial
open LeanNTBench.EllipticCurve
open scoped Polynomial.Bivariate

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable local instance nt0190fdDecidableEq : DecidableEq Kbar := Classical.decEq Kbar

noncomputable local instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
noncomputable local instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
noncomputable local instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
noncomputable local instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField

/-- The function field is finite (degree 2) over the rational x-line. -/
theorem finiteDimensional_adjoin_generic_x :
    FiniteDimensional ↥(IntermediateField.adjoin K
      {(algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X})
      W.toAffine.FunctionField := by
  classical
  set xb : W.toAffine.FunctionField :=
    (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X with hxb
  have htrans : Transcendental K xb := transcendental_generic_x W
  have h2 : Module.finrank (RatFunc K) W.toAffine.FunctionField = 2 :=
    function_field_quadratic W
  have hae : ∀ p : K[X], Polynomial.aeval xb p =
      (algebraMap K[X] W.toAffine.FunctionField) p := by
    intro p
    rw [hxb, ← RatFunc.algebraMap_X]
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
    rw [Polynomial.aeval_def]
    let f : K[X] →+* W.toAffine.FunctionField :=
      Polynomial.eval₂RingHom (algebraMap K W.toAffine.FunctionField)
        ((algebraMap K[X] W.toAffine.FunctionField) X)
    have hfx : f = algebraMap K[X] W.toAffine.FunctionField := by
      apply Polynomial.ringHom_ext
      · intro a
        dsimp [f]
        rw [Polynomial.eval₂_C]
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) ((algebraMap K K[X]) a)
        change (algebraMap K W.toAffine.FunctionField) a =
          (algebraMap K[X] W.toAffine.FunctionField) (C a)
        rfl
      · simp [f]
    exact congrArg (fun g : K[X] →+* W.toAffine.FunctionField => g p) hfx
  have hc : ∀ r : RatFunc K,
      ((RatFunc.algEquivOfTranscendental xb htrans r :
          ↥(IntermediateField.adjoin K {xb})) : W.toAffine.FunctionField) =
      (algebraMap (RatFunc K) W.toAffine.FunctionField) r := by
    intro r
    have hLHS : ((RatFunc.algEquivOfTranscendental xb htrans r :
          ↥(IntermediateField.adjoin K {xb})) : W.toAffine.FunctionField) =
        Polynomial.aeval xb r.num / Polynomial.aeval xb r.denom := by
      simpa using RatFunc.algEquivOfTranscendental_apply xb htrans r
    rw [hLHS, hae, hae]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      W.toAffine.FunctionField]
  have hc' : (algebraMap ↥(IntermediateField.adjoin K {xb})
        W.toAffine.FunctionField).comp
        (RatFunc.algEquivOfTranscendental xb htrans).toRingEquiv.toRingHom =
      (RingEquiv.refl W.toAffine.FunctionField).toRingHom.comp
        (algebraMap (RatFunc K) W.toAffine.FunctionField) := by
    apply RingHom.ext
    intro r
    simpa using hc r
  have hfin : Module.finrank (RatFunc K) W.toAffine.FunctionField =
      Module.finrank ↥(IntermediateField.adjoin K {xb}) W.toAffine.FunctionField :=
    Algebra.finrank_eq_of_equiv_equiv
      (RatFunc.algEquivOfTranscendental xb htrans).toRingEquiv (RingEquiv.refl _) hc'
  rw [h2] at hfin
  exact Module.finite_of_finrank_pos (by rw [← hfin]; norm_num)

/-- Multiplication by `m` gives a finite function-field extension of degree
exactly `m ^ 2`. -/
theorem multiplication_functionField_degree (m : ℕ) (hm : 0 < m)
    (u : MvPolynomial (Fin 3) K) (F : Fin 3 → MvPolynomial (Fin 3) K)
    (hchart : ∀ Q : W⟮Kbar⟯,
      MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W Q) u ≠ 0 →
      (W.baseChange Kbar).toProjective.Nonsingular
        (evaluateForms F (pointCoordinates W Q)) ∧
      (WeierstrassCurve.Projective.Point.fromAffine (m • Q)).point =
        (⟦evaluateForms F (pointCoordinates W Q)⟧ :
          WeierstrassCurve.Projective.PointClass Kbar))
    (P₀ : W⟮Kbar⟯) (hmP : m • P₀ ≠ 0)
    (huP : MvPolynomial.eval₂ (algebraMap K Kbar) (pointCoordinates W P₀) u ≠ 0) :
    let hinj := coordinateRingPullback_injective_of_chart W m hm u F hchart P₀ hmP huP
    ∃ hfin : FunctionFieldFinite W W
      (rationalCoordinatesOfForms W F).1 (rationalCoordinatesOfForms W F).2
      (generic_equation_of_chart W m u F hchart P₀ hmP huP) hinj,
      functionFieldDegree W W
        (rationalCoordinatesOfForms W F).1 (rationalCoordinatesOfForms W F).2
        (generic_equation_of_chart W m u F hchart P₀ hmP huP) hinj hfin = m ^ 2 := by
  classical
  letI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  set x' : W.toAffine.FunctionField := (rationalCoordinatesOfForms W F).1 with hx'def
  set y' : W.toAffine.FunctionField := (rationalCoordinatesOfForms W F).2 with hy'def
  set hxy := generic_equation_of_chart W m u F hchart P₀ hmP huP with hxydef
  set hinj := coordinateRingPullback_injective_of_chart W m hm u F hchart P₀ hmP huP
    with hinjdef
  set e := functionFieldPullback W W x' y' hxy hinj with hedef
  set xb : W.toAffine.FunctionField :=
    (algebraMap (RatFunc K) W.toAffine.FunctionField) RatFunc.X with hxb
  -- the pullback is K-algebraic
  have hcomm : ∀ a : K, e ((algebraMap K W.toAffine.FunctionField) a) =
      (algebraMap K W.toAffine.FunctionField) a := by
    intro a
    have h1 : (algebraMap K W.toAffine.FunctionField) a =
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
          ((algebraMap K W.toAffine.CoordinateRing) a) :=
      (IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing
        W.toAffine.FunctionField a).symm
    rw [h1, hedef, functionFieldPullback, IsFractionRing.lift_algebraMap]
    have h2 : (algebraMap K W.toAffine.CoordinateRing) a =
        WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (C a)) := rfl
    conv_lhs => rw [h2]
    have h3 : coordinateRingPullback W W x' y' hxy
        (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (C a))) =
        (algebraMap K W.toAffine.FunctionField) a := by
      unfold coordinateRingPullback
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C]
      change Polynomial.eval₂ (algebraMap K W.toAffine.FunctionField) x' (C a) = _
      rw [Polynomial.eval₂_C]
    exact h3
  set ealg : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField :=
    { e with commutes' := hcomm } with healg
  -- the generic x and its image
  have hxb' : xb = (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
      (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C X)) := by
    have e1 : xb = (algebraMap K[X] W.toAffine.FunctionField) X := by
      rw [hxb, ← RatFunc.algebraMap_X,
        ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
          W.toAffine.FunctionField]
    rw [e1, IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing
      W.toAffine.FunctionField]
    rfl
  have hex : ealg xb = x' := by
    show e xb = x'
    rw [hxb']
    exact functionFieldPullback_generic_x W x' y' hxy hinj
  have hxid : x' =
      Polynomial.aeval xb (W.Φ (m : ℤ)) /
        Polynomial.aeval xb (W.ΨSq (m : ℤ)) :=
    generic_x_identity W m hm0 u F hchart P₀ hmP huP
  have hx : ealg xb =
      Polynomial.aeval xb (W.Φ (m : ℤ)) /
        Polynomial.aeval xb (W.ΨSq (m : ℤ)) := hex.trans hxid
  set S : IntermediateField K W.toAffine.FunctionField :=
    IntermediateField.adjoin K {xb} with hS
  have hmap : S.map ealg ≤ S := x_subfield_map_le_of_division_coordinate W ealg xb m hx
  have hdeg := multiplication_x_subfield_degree W Kbar ealg m hm hx
  haveI : FiniteDimensional ↥S W.toAffine.FunctionField :=
    finiteDimensional_adjoin_generic_x W
  have hdegF : Module.finrank ↥ealg.fieldRange W.toAffine.FunctionField = m ^ 2 :=
    multiplication_field_degree_bridge W ealg S hmap m hdeg
  -- finiteness over the image
  have hfinFR : Module.Finite ↥ealg.fieldRange W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdegF]; positivity)
  -- transport to the functionFieldPullback algebra
  letI : Algebra W.toAffine.FunctionField W.toAffine.FunctionField :=
    e.toAlgebra
  letI : Module W.toAffine.FunctionField W.toAffine.FunctionField :=
    Algebra.toModule
  -- Pin the `↥ealg.fieldRange`-module on the function field to the exact
  -- instance used by the degree bridge; otherwise the twisted module above
  -- leaks into instance synthesis and `Module.finrank`/`Submodule.span` types
  -- become syntactically different from the bridge's.
  letI : Module ↥ealg.fieldRange W.toAffine.FunctionField :=
    @IntermediateField.instModuleSubtypeMem K W.toAffine.FunctionField _
      (FractionRing.field W.toAffine.CoordinateRing) OreLocalization.instAlgebra
      W.toAffine.FunctionField OreLocalization.instAddCommMonoidOreLocalization
      OreLocalization.instModule ealg.fieldRange
  have hfinFF : Module.Finite W.toAffine.FunctionField W.toAffine.FunctionField := by
    obtain ⟨s, hspan⟩ := hfinFR.fg_top
    refine ⟨s, top_unique ?_⟩
    rintro z -
    have hz : z ∈ Submodule.span ↥ealg.fieldRange
        (s : Set W.toAffine.FunctionField) :=
      hspan.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
        obtain ⟨c, hc⟩ := a.2
        rw [IntermediateField.smul_def a x, ← hc]
        -- `Submodule.smul_mem` produces the twisted smul, which is
        -- definitionally `e c * x`; no bare `•` between the function field and
        -- itself is ever elaborated in this proof.
        exact Submodule.smul_mem _ c hx
  refine ⟨?_, ?_⟩
  · unfold FunctionFieldFinite
    exact hfinFF
  · show Module.finrank W.toAffine.FunctionField W.toAffine.FunctionField = m ^ 2
    let i : W.toAffine.FunctionField ≃+* ↥ealg.fieldRange :=
      (AlgEquiv.ofInjectiveField ealg).toRingEquiv
    have hval : ∀ r : W.toAffine.FunctionField,
        ((i r : ↥ealg.fieldRange) : W.toAffine.FunctionField) = e r :=
      fun r => AlgEquiv.ofInjective_apply ealg ealg.toRingHom.injective r
    have hr : Module.rank W.toAffine.FunctionField W.toAffine.FunctionField =
        Module.rank ↥ealg.fieldRange W.toAffine.FunctionField := by
      refine rank_eq_of_equiv_equiv (fun r => i r) (AddEquiv.refl _) (EquivLike.bijective i) ?_
      intro r m
      simp only [AddEquiv.refl_apply]
      show e r * m = ((i r : ↥ealg.fieldRange) : W.toAffine.FunctionField) * m
      rw [hval]
    exact (congrArg Cardinal.toNat hr).trans hdegF
end GTM106_Ch3_Ex_3_8

/-! ===== inlined from `nt0190_lattice_rank.lean` ===== -/

namespace GTM106_Ch3_Ex_3_8
open LeanNTBench.EllipticCurve

private theorem uniformization_lattice_rank (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (U : ComplexUniformization W) : Module.finrank ℤ U.lattice = 2 := by
  letI : DiscreteTopology U.lattice := U.discrete
  letI : IsZLattice ℝ U.lattice := ⟨U.spans⟩
  rw [ZLattice.rank ℝ U.lattice]
  exact Complex.finrank_real_complex


private theorem uniformization_lattice_mod_card (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (U : ComplexUniformization W) (m : ℕ) [NeZero m] :
    Nat.card (ModN U.lattice m) = m ^ 2 := by
  letI : DiscreteTopology U.lattice := U.discrete
  letI : IsZLattice ℝ U.lattice := ⟨U.spans⟩
  letI : Module.Free ℤ U.lattice := ZLattice.module_free ℝ U.lattice
  letI : Module.Finite ℤ U.lattice := ZLattice.module_finite ℝ U.lattice
  rw [ModN.natCard_eq, uniformization_lattice_rank]


private theorem complex_quotient_nsmul_surjective (L : Submodule ℤ ℂ)
    (m : ℕ) (hm : 0 < m) :
    Function.Surjective (fun z : ℂ ⧸ L.toAddSubgroup => m • z) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    refine ⟨QuotientAddGroup.mk (z / m), ?_⟩
    change m • ((QuotientAddGroup.mk' L.toAddSubgroup) (z / m)) = _
    rw [← map_nsmul]
    apply congrArg
    simpa [nsmul_eq_mul] using (mul_div_cancel₀ z (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))

private noncomputable def latticeDivHom (L : Submodule ℤ ℂ) (m : ℕ) :
    L →+ (ℂ ⧸ L.toAddSubgroup) where
  toFun z := QuotientAddGroup.mk' L.toAddSubgroup (z.1 / m)
  map_zero' := by simp
  map_add' x y := by
    simp only [Submodule.coe_add, add_div]
    exact map_add (QuotientAddGroup.mk' L.toAddSubgroup) _ _

private theorem latticeDivHom_torsion (L : Submodule ℤ ℂ) (m : ℕ) (z : L) :
    m • latticeDivHom L m z = 0 := by
  unfold latticeDivHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← map_nsmul]
  by_cases hm : m = 0
  · subst m; simp
  · have h : m • (z.1 / m) = z.1 := by
      simpa [nsmul_eq_mul] using (mul_div_cancel₀ z.1 (Nat.cast_ne_zero.mpr hm))
    rw [h]
    simp

private theorem latticeDivHom_ker (L : Submodule ℤ ℂ) (m : ℕ)
    (hm : 0 < m) (z : L) :
    latticeDivHom L m z = 0 ↔ ∃ w : L, m • w = z := by
  change QuotientAddGroup.mk' L.toAddSubgroup (z.1 / m) = 0 ↔ _
  simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    refine ⟨⟨z.1 / m, h⟩, ?_⟩
    apply Subtype.ext
    simpa [nsmul_eq_mul] using (mul_div_cancel₀ z.1 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))
  · rintro ⟨w, hw⟩
    have h : z.1 / m = w.1 := by
      have hw' : m • w.1 = z.1 := congrArg Subtype.val hw
      simp only [nsmul_eq_mul] at hw'
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))).mpr (by simpa [mul_comm] using hw'.symm)
    rw [h]
    exact w.2


private noncomputable def latticeModToTorsion (L : Submodule ℤ ℂ)
    (m : ℕ) : ModN L m →+ AddSubgroup.torsionBy (ℂ ⧸ L.toAddSubgroup) m :=
  QuotientAddGroup.lift _
    { toFun := fun z => ⟨latticeDivHom L m z, (AddSubgroup.torsionBy.nsmul_iff).mpr (latticeDivHom_torsion L m z)⟩
      map_zero' := by ext; exact map_zero _
      map_add' := by intro x y; ext; exact map_add _ x y }
    (by rintro z ⟨w, rfl⟩; apply Subtype.ext; change latticeDivHom L m (m • w) = 0; rw [map_nsmul, latticeDivHom_torsion])

private theorem latticeModToTorsion_surjective (L : Submodule ℤ ℂ)
    (m : ℕ) (hm : 0 < m) : Function.Surjective (latticeModToTorsion L m) := by
  intro P
  have hP : m • P.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.2
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup P.1
  rw [← hz] at hP
  change (QuotientAddGroup.mk' L.toAddSubgroup) (m • z) = 0 at hP
  have hmem : m • z ∈ L := by
    change m • z ∈ L.toAddSubgroup
    exact (QuotientAddGroup.eq_zero_iff (m • z)).mp hP
  let w : L := ⟨m • z, hmem⟩
  refine ⟨ModN.mkQ m w, ?_⟩
  apply Subtype.ext
  change QuotientAddGroup.mk' L.toAddSubgroup (w.1 / m) = P.1
  rw [← hz]
  congr 1
  change (m • z) / m = z
  simpa [nsmul_eq_mul] using (mul_div_cancel_left₀ z (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))

private theorem latticeModToTorsion_injective (L : Submodule ℤ ℂ)
    (m : ℕ) (hm : 0 < m) : Function.Injective (latticeModToTorsion L m) := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      have h := congrArg Subtype.val hxy
      change latticeDivHom L m x = latticeDivHom L m y at h
      have h0 : latticeDivHom L m (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h
      obtain ⟨w, hw⟩ := (latticeDivHom_ker L m hm (x - y)).mp h0
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact ⟨w, hw⟩

private theorem uniformization_quotient_torsion_card (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) (hm : 0 < m) :
    Nat.card (AddSubgroup.torsionBy (ℂ ⧸ U.lattice.toAddSubgroup) m) = m ^ 2 := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← uniformization_lattice_mod_card W U m]
  exact Nat.card_congr (Equiv.ofBijective (latticeModToTorsion U.lattice m)
    ⟨latticeModToTorsion_injective U.lattice m hm,
     latticeModToTorsion_surjective U.lattice m hm⟩).symm

private theorem uniformization_curve_torsion_card (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) (hm : 0 < m) :
    Nat.card (torsionBy (Kbar := ℂ) W m) = m ^ 2 := by
  rw [← uniformization_quotient_torsion_card W U m hm]
  let e := U.toAddEquiv
  have heq : (AddSubgroup.torsionBy (ℂ ⧸ U.lattice.toAddSubgroup) m).map
      e.toAddMonoidHom =
      torsionBy (Kbar := ℂ) W m := by
    ext P
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      change m • e Q = 0
      rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff).mp hQ, map_zero]
    · intro hP
      refine ⟨e.symm P, ?_, by simp [e]⟩
      change m • e.symm P = 0
      rw [← map_nsmul, hP, map_zero]
  exact Nat.card_congr ((AddEquiv.addSubgroupCongr heq).toEquiv.symm.trans
    (e.addSubgroupMap _).toEquiv.symm)

private noncomputable def latticeModEquivZModPair (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) (hm : 0 < m) :
    ModN U.lattice m ≃+ (ZMod m × ZMod m) := by
  letI : DiscreteTopology U.lattice := U.discrete
  letI : IsZLattice ℝ U.lattice := ⟨U.spans⟩
  letI : Module.Free ℤ U.lattice := ZLattice.module_free ℝ U.lattice
  letI : Module.Finite ℤ U.lattice := ZLattice.module_finite ℝ U.lattice
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let b : Module.Basis (Fin 2) ℤ U.lattice :=
    Module.finBasisOfFinrankEq ℤ U.lattice (uniformization_lattice_rank W U)
  exact ((ModN.basis b).repr.toAddEquiv).trans
    ((Finsupp.addEquivFunOnFinite).trans
      (LinearEquiv.finTwoArrow (ZMod m) (ZMod m)).toAddEquiv)

private noncomputable def latticeModToTorsionEquiv (L : Submodule ℤ ℂ)
    (m : ℕ) (hm : 0 < m) :
    ModN L m ≃+ AddSubgroup.torsionBy (ℂ ⧸ L.toAddSubgroup) m :=
  AddEquiv.ofBijective (latticeModToTorsion L m)
    ⟨latticeModToTorsion_injective L m hm,
     latticeModToTorsion_surjective L m hm⟩

private theorem uniformization_curve_torsion_eq (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) :
    (AddSubgroup.torsionBy (ℂ ⧸ U.lattice.toAddSubgroup) m).map
      U.toAddEquiv.toAddMonoidHom = torsionBy (Kbar := ℂ) W m := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    change m • U.toAddEquiv Q = 0
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff).mp hQ, map_zero]
  · intro hP
    refine ⟨U.toAddEquiv.symm P, ?_, by simp⟩
    change m • U.toAddEquiv.symm P = 0
    rw [← map_nsmul, hP, map_zero]

private noncomputable def uniformization_curve_torsion_equiv (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) :
    AddSubgroup.torsionBy (ℂ ⧸ U.lattice.toAddSubgroup) m ≃+
      torsionBy (Kbar := ℂ) W m :=
  (U.toAddEquiv.addSubgroupMap _).trans
    (AddEquiv.addSubgroupCongr (uniformization_curve_torsion_eq W U m))

private theorem uniformization_curve_torsion_classification (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (U : ComplexUniformization W) (m : ℕ) (hm : 0 < m) :
    Nonempty ((torsionBy (Kbar := ℂ) W m) ≃+ (ZMod m × ZMod m)) := by
  exact ⟨((uniformization_curve_torsion_equiv W U m).symm.trans
    (latticeModToTorsionEquiv U.lattice m hm).symm).trans
    (latticeModEquivZModPair W U m hm)⟩


end GTM106_Ch3_Ex_3_8

/-! ### Final assembly: NT-0190 (Silverman III Ex. 3.8) -/

namespace GTM106_Ch3_Ex_3_8

open LeanNTBench.EllipticCurve
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Projective
open Polynomial

/-- Multiplication by a positive integer `m` on an elliptic curve, packaged as
a finite regular isogeny of function-field degree `m ^ 2`. -/
theorem exists_finiteRegularIsogeny_nsmul {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) :
    ∃ mulm : FiniteRegularIsogeny (Kbar := Kbar) W W,
      (∀ P, mulm.toRegular.toPointHom P = m • P) ∧ mulm.degree = m ^ 2 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  obtain ⟨P₀, u, a, d, F, hmP, hu, hF, huP, hchart⟩ :=
    multiplication_has_nonzero_chart (K := K) (Kbar := Kbar) W m hm0
  obtain ⟨hfin, hdeg⟩ :=
    multiplication_functionField_degree (K := K) (Kbar := Kbar) W m hm u F hchart P₀ hmP huP
  refine ⟨{ toRegular := multiplication_regular (K := K) (Kbar := Kbar) W m hm0
            genericOpenForm := u
            genericOpenDegree := a
            genericOpenHomogeneous := hu
            genericForms := F
            genericFormDegree := d
            genericFormsHomogeneous := hF
            genericOpenNonempty := ?_
            genericAgreement := ?_
            genericDenominatorNonzero :=
              generic_denominator_nonzero (K := K) (Kbar := Kbar) W m u F hchart P₀ hmP huP
            genericEquation :=
              generic_equation_of_chart (K := K) (Kbar := Kbar) W m u F hchart P₀ hmP huP
            genericInjective :=
              coordinateRingPullback_injective_of_chart (K := K) (Kbar := Kbar) W m hm
                u F hchart P₀ hmP huP
            genericFinite := hfin }, ?_, ?_⟩
  · refine ⟨P₀, huP, ?_⟩
    show (nsmulAddMonoidHom m) P₀ ≠ 0
    rwa [nsmulAddMonoidHom_apply]
  · intro Q hQ
    simpa only [multiplication_regular, nsmulAddMonoidHom_apply] using hchart Q hQ
  · intro P
    show (nsmulAddMonoidHom m) P = m • P
    exact nsmulAddMonoidHom_apply m P
  · exact hdeg

end GTM106_Ch3_Ex_3_8

namespace GTM106_Ch3_Ex_3_8
namespace GTM106.Chapter03Benchmark
namespace Silverman_3_8

open LeanNTBench.EllipticCurve
open scoped Classical WeierstrassCurve.Affine

/-- **Silverman III Exercise 3.8(a).** Assuming complex analytic lattice
uniformization, multiplication by a positive integer m is a finite regular
isogeny of actual function-field degree m^2, and its geometric torsion group
is (Z/mZ)^2. The regular map is constructed in the conclusion; neither its
degree nor its relation to kernel cardinality is supplied as a hypothesis. -/
theorem ex_3_8_a (W : WeierstrassCurve ℂ) [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m)
    (hUniform : Nonempty (ComplexUniformization W)) :
    (∃ mulm : FiniteRegularIsogeny (Kbar := ℂ) W W,
      (∀ P, mulm.toRegular.toPointHom P = m • P) ∧ mulm.degree = m ^ 2) ∧
    Nonempty ((torsionBy (Kbar := ℂ) W m) ≃+ (ZMod m × ZMod m)) := by
  obtain ⟨U⟩ := hUniform
  exact ⟨exists_finiteRegularIsogeny_nsmul W m hm,
    uniformization_curve_torsion_classification W U m hm⟩

/-- **Silverman III Exercise 3.8(b).** Over any characteristic-zero field,
multiplication by a positive integer m is represented by a finite regular
isogeny whose actual function-field degree is m^2. In particular, the
separable degree m^2 is not a hypothesis. -/
theorem ex_3_8_b (K : Type*) [Field K] [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) :
    ∃ mulm : FiniteRegularIsogeny (Kbar := AlgebraicClosure K) W W,
      (∀ P, mulm.toRegular.toPointHom P = m • P) ∧ mulm.degree = m ^ 2 :=
  exists_finiteRegularIsogeny_nsmul W m hm

end Silverman_3_8
end GTM106.Chapter03Benchmark
end GTM106_Ch3_Ex_3_8

#print axioms GTM106_Ch3_Ex_3_8.GTM106.Chapter03Benchmark.Silverman_3_8.ex_3_8_a
#print axioms GTM106_Ch3_Ex_3_8.GTM106.Chapter03Benchmark.Silverman_3_8.ex_3_8_b
