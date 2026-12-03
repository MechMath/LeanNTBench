/- @problem
id:          NT-0390
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_2.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/390
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
The proof-only addition/subtraction and projective-height construction below is
adapted from Mathlib's Affine.AddSubMap and Height.EllipticCurve developments,
with compatibility proofs for the pinned Mathlib version, and kept inline here.
-/

import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring.NamePolyVars
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

private lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ =
      (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

private lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R}
    (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔
      y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]

private lemma den_duplication_ne_zero_or_num_duplication_ne_zero
    {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

private lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y)
    (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

private lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

namespace Point

variable [DecidableEq F]

private lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y)
    (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

private lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) -
         (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

private lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 +
         W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ) -
         (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some]
  simp only [addX_of_X_ne hn]
  grind only [negY]

end Point
end WeierstrassCurve.Affine

/-!
# The addition-and-subtraction map on x-coordinates

We set up the endomorphism of `ℙ²` that on affine points with affine sum is equal to

`(x(P) * x(Q) : x(P) + x(Q) : 1) ↦ (x(P+Q) * x(P-Q) : x(P+Q) + x(P-Q) : 1);`

see `WeierstrassCurve.addSubMap` (this is on coordinate vectors).

TODO: Show that the map really does what it is claimed to do.

This will be used to eventually show the approximate parallelogram law for `K`-points
on an elliptic curve `E`:
`∃ C, ∀ P Q : E(K), |h(P+Q) + h(P-Q) - 2*h(P) - 2*h(Q)| ≤ C`,
where `K` is a field with a height and `h` denotes the (logarithmic) naïve height on `E(K)`.
-/


namespace WeierstrassCurve

/-!
### The addition-and-subtraction map on x-coordinates
-/

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

open MvPolynomial

name_poly_vars s, t, u over R

/-- The polynomial map on coordinate vectors giving
`(x(P) * x(Q) : x(P) + x(Q) : 1) ↦ (x(P+Q) * x(P-Q) : x(P+Q) + x(P-Q) : 1)`
for points `P`, `Q` on the Weierstrass curve `W`. -/
private noncomputable def addSubMap : Fin 3 → MvPolynomial (Fin 3) R :=
  ![s ^ 2 - C W.b₄ * s * u - C W.b₆ * t * u - C W.b₈ * u ^ 2,
    C 2 * t * s + C W.b₂ * s * u + C W.b₄ * t * u + C W.b₆ * u ^ 2,
    t ^ 2 - C 4 * s * u]

/-- The coefficient polynomials in linear combinations of the polynomials in `addSubMap`
that result in the fourth powers of the variables, multiplied by `W.Δ`. -/
private noncomputable def addSubMapCoeff : Fin 3 × Fin 3 → MvPolynomial (Fin 3) R :=
  ![![C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * s ^ 2 +
        C (2 * W.b₂ * W.b₄ * W.b₈ - 2 * W.b₄ ^ 2 * W.b₆ - 10 * W.b₆ * W.b₈) * s * t +
        C (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2) * s * u +
        C (3 * W.b₄ ^ 2 * W.b₈ - 3 * W.b₄ * W.b₆ ^ 2) * t ^ 2 +
        C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t * u,
      C (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) * s ^ 2 +
        C (2 * W.b₂ * W.b₆ * W.b₈ - 2 * W.b₄ * W.b₆ ^ 2 - 10 * W.b₈ ^ 2) * s * t +
        C (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈) * s * u +
        C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t ^ 2 +
        C (3 * W.b₄ * W.b₈ ^ 2 - 3 * W.b₆ ^ 2 * W.b₈) * t * u,
      C (W.b₂ * W.b₆ * W.b₈ - 8 * W.b₄ ^ 2 * W.b₈ + 7 * W.b₄ * W.b₆ ^ 2) * s ^ 2 +
        C (-6 * W.b₄ * W.b₆ * W.b₈ + 6 * W.b₆ ^ 3) * s * t +
        C (-8 * W.b₄ * W.b₈ ^ 2 + 8 * W.b₆ ^ 2 * W.b₈) * s * u],
    ![C (96 * W.b₆) * s * t + C (12 * W.b₂ * W.b₆ - 64 * W.b₈) * t ^ 2 +
        C (16 * W.b₄ * W.b₆) * t * u,
      C (-48 * W.b₆) * s ^ 2 + C (32 * W.b₈) * s * t +
        C (-4 * W.b₂ * W.b₈ + 16 * W.b₄ * W.b₆) * t ^ 2 + C (16 * W.b₄ * W.b₈) * t * u,
      C (-12 * W.b₂ * W.b₆) * s ^ 2 + C (8 * W.b₂ * W.b₈ - 32 * W.b₄ * W.b₆) * s * t +
        C (-12 * W.b₆ ^ 2) * s * u +
        C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * t ^ 2 +
        C (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₂ * W.b₆ ^ 2) * t * u],
    ![C (-12) * t ^ 2 + C (-4 * W.b₂) * t * u + C (W.b₂ ^ 2 - 32 * W.b₄) * u ^ 2,
      C 6 * s * t + C (-W.b₂) * s * u + C (-5 * W.b₄) * t * u + C (W.b₂ * W.b₄ - 27 * W.b₆) * u ^ 2,
      C (-8 * W.b₄) * s * u + C (-12 * W.b₆) * t * u + C (W.b₄ ^ 2 - 28 * W.b₈) * u ^ 2]].uncurry

private lemma CXX {i : Fin 3} {a : R} : (C a * X (R := R) i ^ 2).IsHomogeneous 2 :=
  isHomogeneous_C_mul_X_pow ..

private lemma CXY {i j : Fin 3} {a : R} : (C a * X (R := R) i * X j).IsHomogeneous 2 :=
  .mul (isHomogeneous_C_mul_X ..) (isHomogeneous_X ..)

private lemma isHomogeneous_addSubMap (i : Fin 3) : (addSubMap W i).IsHomogeneous 2 := by
  simp only [addSubMap]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  · exact isHomogeneous_X_pow .. |>.sub CXY |>.sub CXY |>.sub CXX
  · exact CXY.add CXY |>.add CXY |>.add CXX
  · exact isHomogeneous_X_pow .. |>.sub CXY

private lemma isHomogeneous_addSubMapCoeff (ij : Fin 3 × Fin 3) :
    (addSubMapCoeff W ij).IsHomogeneous 2 := by
  simp only [addSubMapCoeff]
  fin_cases ij <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Function.uncurry_apply_pair,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, neg_mul, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta]
    -- The following works, but is slow (44894 vs. 11717 heartbeats):
    -- <;> repeat first | refine .add ?_ CXY | refine .add ?_ CXX | exact CXX | exact CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY
  · exact CXY.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXY |>.add CXX |>.add CXY
  · exact CXX.add CXY |>.add CXX
  · exact CXY.add CXY |>.add CXY |>.add CXX
  · exact CXY.add CXY |>.add CXX

variable [W.IsElliptic]

private lemma addSubMapCoeff_condition (x : Fin 3 → R) (i : Fin 3) :
    ∑ j : Fin 3, (C (↑W.Δ'⁻¹ : R) * addSubMapCoeff W (i, j)).eval x *
      (addSubMap W j).eval x = x i ^ 4 := by
  simp only [eval_mul, eval_C, mul_assoc]
  rw [← Finset.mul_sum, Units.inv_mul_eq_iff_eq_mul, Fin.sum_univ_three, addSubMap, addSubMapCoeff,
    Function.uncurry_apply_pair, coe_Δ', Δ]
  fin_cases i <;> simp <;> grind only [b_relation]

private lemma addSubMap_ne_zero [IsReduced R] {x : Fin 3 → R} (hx : x ≠ 0) :
    (addSubMap W · |>.eval x) ≠ 0 := by
  contrapose hx
  ext i
  simpa [congrFun hx] using (addSubMapCoeff_condition W x i).symm

end WeierstrassCurve

/-!
### The symmetric square of the x-coordinate map

We define `Weierstrass.Affine.Point.sym2x`, which sends a pair `P`, `Q` of nonsingular points in
affine coordinates on a Weierstrass curve to a triple projectively equal to
`(x(P)*x(Q), x(P)+x(Q), 1)`, and provide some API.
-/

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

/-- This map sends a pair `P`, `Q` of nonsingular points in affine coordinates on `W`
to a triple projectively equivalent to `![x(P) * x(Q), x(P) + x(Q), 1]`.

In more geometric terms, this is the map `Sym² W → Sym² ℙ¹ ≃ ℙ²` induced by `x : W → ℙ¹`. -/
private noncomputable def sym2x (P Q : W'.Point) : Fin 3 → R :=
  letI Px := P.xRep
  letI Qx := Q.xRep
  ![Px 0 * Qx 0, Px 0 * Qx 1 + Px 1 * Qx 0, Px 1 * Qx 1]

private lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

@[simp]
private lemma sym2x_zero_zero : (0 : W'.Point).sym2x 0 = ![1, 0, 0] := by
  simp [sym2x]

@[simp]
private lemma sym2x_zero_some {x y : R} (h : W'.Nonsingular x y) :
    (0 : W'.Point).sym2x (some x y h) = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
private lemma sym2x_some_zero {x y : R} (h : W'.Nonsingular x y) :
    (some x y h).sym2x 0 = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
private lemma sym2x_some_some {x y x' y' : R} (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') :
    (some x y h).sym2x (some x' y' h') = ![x * x', x + x', 1] := by
  simp [sym2x]

private lemma sym2x_ne_zero [Nontrivial R] (P Q : W'.Point) : P.sym2x Q ≠ 0 := by
  cases P <;> cases Q <;> simp [sym2x, xRep]

private lemma sym2x_comm (P Q : W'.Point) : P.sym2x Q = Q.sym2x P := by
  cases P <;> cases Q <;> simp [← zero_def, mul_comm, add_comm]

@[simp]
private lemma sym2x_neg_left (P Q : W'.Point) : (-P).sym2x Q = P.sym2x Q := by
  simp [sym2x]

@[simp]
private lemma sym2x_neg_right (P Q : W'.Point) : P.sym2x (-Q) = P.sym2x Q := by
  simp [sym2x]

open Nat in
private lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
private lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
private lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

/- This lemma can be deduced easily from the more general result that follows (it is used in its
proof for the special case `P = Q`), so can be private. -/
private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
private lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    -- The following relations are needed for the `grobner` calls below.
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    have hden : (xP - xQ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ)
    have hdiff : xP - xQ ≠ 0 := sub_ne_zero.mpr hxPQ
    fin_cases i <;> simp [field] <;> grobner

end Field

end WeierstrassCurve.Affine.Point


namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight

/-- The naïve logarithmic height of an affine point on `W`. -/
private noncomputable def Point.naiveHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

private lemma Point.naiveHeight_eq_logHeight (P : W.Point) : P.naiveHeight = logHeight P.xRep :=
  (rfl)

private lemma Point.naiveHeight_eq_logHeight₁ {P : W.Point} :
    P.naiveHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [naiveHeight, xRep]
  | some .. => simpa [naiveHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

private lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.naiveHeight_eq_logHeight, Q.naiveHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]

/-- If `W` is a Weierstrass curve over `F`, then the map `Φ : ℙ² → ℙ²` given by `addSubMap W`
is a morphism.

This implies that `|logHeight (Φ x) - 2 * logHeight x| ≤ C` for a constant `C`,
where `x = ![s, t, u]` and `Φ` acts on the coordinate vector. -/
private theorem abs_logHeight_addSubMap_sub_two_mul_logHeight_le :
    ∃ C, ∀ x : Fin 3 → F,
      |logHeight (fun i ↦ (addSubMap W i).eval x) - 2 * logHeight x| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := logHeight_eval_le' <| isHomogeneous_addSubMap W
  obtain ⟨C₂, h⟩ := logHeight_eval_ge' (N := 2)
    fun ij ↦ (isHomogeneous_addSubMapCoeff W ij).C_mul ↑W.Δ'⁻¹
  have hC₂ := fun x ↦ h _ <| addSubMapCoeff_condition W x
  refine ⟨max C₁ (-C₂), fun x ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;> grind

/-- The **approximate parallelogram law** for the naïve height on an elliptic curve. -/
private theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  -- speed up `grind` below by reducing to the essentials
  generalize (P + Q).naiveHeight + (P - Q).naiveHeight = A at haddsub ⊢
  generalize logHeight ((P + Q).sym2x (P - Q)) = B at hC haddsub
  generalize logHeight (P.sym2x Q) = B' at hPQ hC
  generalize P.naiveHeight + Q.naiveHeight = A' at hPQ ⊢
  grind only [= abs.eq_1, = max_def]

end NaiveHeight


end WeierstrassCurve.Affine

open NumberField Height
private lemma finite_int_le (v : FinitePlace ℚ) (n : ℤ) : v (n : ℚ) ≤ 1 := by
  exact (show IsNonarchimedean v.val from fun x y => v.add_le x y).apply_intCast_le_one_of_isNonarchimedean

private lemma finite_max (x : ℚ) (v : FinitePlace ℚ) :
    max (v (x.num : ℚ)) (v (x.den : ℚ)) = 1 := by
  have hcp : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simpa using x.reduced
  obtain ⟨u, w, huw⟩ := hcp
  have he : (u : ℚ) * x.num + (w : ℚ) * x.den = 1 := by exact_mod_cast huw
  have h1 := v.add_le ((u : ℚ) * x.num) ((w : ℚ) * x.den)
  rw [he] at h1
  simp only [map_one, map_mul] at h1
  apply le_antisymm
  · exact max_le (finite_int_le v _) (by simpa using finite_int_le v (x.den : ℤ))
  · have hu := finite_int_le v u
    have hw := finite_int_le v w
    have hn := apply_nonneg v (x.num : ℚ)
    have hd := apply_nonneg v (x.den : ℚ)
    exact le_trans h1 (max_le_max (by nlinarith) (by nlinarith))

private lemma rational_mulHeight (x : ℚ) :
    Height.mulHeight₁ x = (max x.num.natAbs x.den : ℕ) := by
  conv_lhs => rw [← x.num_div_den, Height.mulHeight₁_div_eq_mulHeight]
  have hx : (![↑x.num, ↑x.den] : Fin 2 → ℚ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
    exact x.den_nz (by exact_mod_cast this)
  rw [NumberField.mulHeight_eq hx]
  have H (v : AbsoluteValue ℚ ℝ) :
      (⨆ i, v (![↑x.num, ↑x.den] i)) = max (v (x.num : ℚ)) (v (x.den : ℚ)) := by
    have hi (i : Fin 2) : v (![↑x.num, ↑x.den] i) = ![v ↑x.num, v ↑x.den] i := by
      fin_cases i <;> simp
    rw [show (fun i : Fin 2 => v (![↑x.num, ↑x.den] i)) =
      ![v ↑x.num, v ↑x.den] from funext hi]
    exact (eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]).symm

  have HI (v : InfinitePlace ℚ) : (⨆ i, v (![↑x.num, ↑x.den] i)) =
      max (v (x.num : ℚ)) (v (x.den : ℚ)) := H v.val
  have HF (v : FinitePlace ℚ) : (⨆ i, v (![↑x.num, ↑x.den] i)) =
      max (v (x.num : ℚ)) (v (x.den : ℚ)) := H v.val
  simp_rw [HI, HF]
  change (∏ v : InfinitePlace ℚ, max (v (x.num : ℚ)) (v (x.den : ℚ)) ^ v.mult) *
    (∏ᶠ v : FinitePlace ℚ, max (v (x.num : ℚ)) (v (x.den : ℚ))) = _
  have hf : (∏ᶠ v : FinitePlace ℚ, max (v (x.num : ℚ)) (v (x.den : ℚ))) = 1 :=
    finprod_eq_one_of_forall_eq_one (finite_max x)
  rw [hf, mul_one]
  rw [Fintype.prod_unique]
  have hm : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨_, by
      change InfinitePlace.IsReal Rat.infinitePlace
      exact Rat.isReal_infinitePlace⟩
  rw [hm, pow_one]
  simp only [Rat.infinitePlace_apply]
  norm_cast
  rw [← Int.natCast_natAbs]
  norm_cast

private lemma rational_logHeight (x : ℚ) :
    Height.logHeight₁ x = Real.log (max x.num.natAbs x.den : ℕ) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, rational_mulHeight]



namespace SilvermanTate_Ch3_Ex_3_2

/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.2.
Shared "height shell" (outer namespace setup) is carried verbatim as a dependency.
-/

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

/-- The cubic curve `C : y² = x³ + a x² + b x + c` with integer coefficients
`a, b, c`, as a Weierstrass curve over `ℚ` (`a₁ = a₃ = 0`, `a₂ = a`, `a₄ = b`,
`a₆ = c`). -/
def cubic (a b c : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (a : ℚ)
  a₃ := 0
  a₄ := (b : ℚ)
  a₆ := (c : ℚ)

/-- `C(ℚ)`: the group of rational points of `C` (nonsingular affine points and
the point at infinity `O = 0`). -/
abbrev Point (a b c : ℤ) : Type := (cubic a b c).toAffine.Point

/-- The naive height of a rational number: `H(p/q) = max(|p|, |q|)` for `p/q`
in lowest terms (`Rat.num`, `Rat.den` are reduced with `den > 0`). -/
def H (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The `x`-coordinate of a rational point, with the junk convention
`xCoord O = 0` (so that `H (xCoord O) = 1` and `smallh O = 0`, matching the
book's convention `h(O) = 0`). -/
def xCoord {a b c : ℤ} : Point a b c → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- The "small h" height `h(P) = log H(x(P))` of a rational point, with
`h(O) = 0` (automatic: `xCoord O = 0`, `H 0 = 1`, `log 1 = 0`). -/
noncomputable def smallh {a b c : ℤ} (P : Point a b c) : ℝ :=
  Real.log (H (xCoord P))

private lemma smallh_eq_naiveHeight {a b c : ℤ} (P : Point a b c) :
    smallh P = P.naiveHeight := by
  cases P with
  | zero => simp [smallh, xCoord, H, WeierstrassCurve.Affine.Point.naiveHeight,
      WeierstrassCurve.Affine.Point.xRep]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [smallh, xCoord, H, WeierstrassCurve.Affine.Point.xRep] using (rational_logHeight x).symm

namespace Ex_3_2
/-- (P111, Exercise 3.2(a)).  *Let `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` be points
on the non-singular cubic `y² = x³ + ax² + bx + c` (`a, b, c ∈ ℤ`), and let
`P₃ = (x₃, y₃) = P₁ + P₂` and `P₄ = (x₄, y₄) = P₁ − P₂.`  Then `x₃ + x₄` and
`x₃ x₄` are given by formulas in `x₁, x₂` only (with `y₁, y₂` eliminated):*

`x₃ + x₄ = (2(x₁+x₂)(x₁x₂+b) + 4a·x₁x₂ + 4c) / (x₁−x₂)²`,
`x₃ x₄  = ((x₁x₂ − b)² − 4c(x₁+x₂+a)) / (x₁−x₂)²`.

FIDELITY (formula encoding): the exercise says "derive formulas"; we encode the
*derived* formulas as identities.  These are the standard symmetric formulas for
the full curve `y² = x³ + ax² + bx + c`; for `a = 0` they reduce to the commonly
quoted `(2(x₁+x₂)(x₁x₂+b)+4c)/(x₁−x₂)²` and `((x₁x₂−b)²−4c(x₁+x₂))/(x₁−x₂)²`.
We require `x₁ ≠ x₂` (so `P₂ ≠ ±P₁`, all four points are affine and the
denominators are nonzero); the conclusion also records `P₁ ± P₂ ≠ O`, so that
the `x`-coordinates extracted by `xCoord` are the genuine ones. -/
theorem statement_a (a b c : ℤ) [(cubic a b c).IsElliptic]
    (x₁ y₁ x₂ y₂ : ℚ)
    (h₁ : (cubic a b c).toAffine.Nonsingular x₁ y₁)
    (h₂ : (cubic a b c).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ ≠ 0 ∧
    Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ ≠ 0 ∧
    xCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) +
        xCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) =
      (2 * (x₁ + x₂) * (x₁ * x₂ + (b : ℚ)) + 4 * (a : ℚ) * (x₁ * x₂) + 4 * (c : ℚ)) /
        (x₁ - x₂) ^ 2 ∧
    xCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) *
        xCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) =
      ((x₁ * x₂ - (b : ℚ)) ^ 2 - 4 * (c : ℚ) * (x₁ + x₂ + (a : ℚ))) /
        (x₁ - x₂) ^ 2 := by
  let W := (cubic a b c).toAffine
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have he₁ : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁ + (c : ℚ) := by
    simpa [W, cubic] using (W.equation_iff x₁ y₁).mp h₁.1
  have he₂ : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂ + (c : ℚ) := by
    simpa [W, cubic] using (W.equation_iff x₂ y₂).mp h₂.1
  have hneg : W.negY x₂ y₂ = -y₂ := by simp [W, cubic, Affine.negY]
  have hxsum : xCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - (a : ℚ) - x₁ - x₂ := by
    rw [Affine.Point.add_of_X_ne hx]
    simp only [xCoord, Affine.addX]
    rw [Affine.slope_of_X_ne hx]
    simp [cubic]
  have hxdiff : xCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) =
      ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - (a : ℚ) - x₁ - x₂ := by
    rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
    simp only [xCoord, Affine.addX]
    rw [Affine.slope_of_X_ne hx]
    simp [cubic]
  constructor
  · rw [Affine.Point.add_of_X_ne hx]
    exact Affine.Point.some_ne_zero _
  constructor
  · rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
    exact Affine.Point.some_ne_zero _
  constructor
  · rw [hxsum, hxdiff]
    field_simp
    nlinarith [he₁, he₂]
  · rw [hxsum, hxdiff]
    field_simp
    calc
      _ = (y₁ ^ 2 - y₂ ^ 2) ^ 2 -
          2 * ((a : ℚ) + x₁ + x₂) * (x₁ - x₂) ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
          ((a : ℚ) + x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 4 := by ring
      _ = _ := by rw [he₁, he₂]; ring

/-- (P111, Exercise 3.2(b)).  *There is a constant `κ`, depending only on
`a, b, c`, so that for all rational points `P₁`, `P₂`:
`h(P₁ + P₂) + h(P₁ − P₂) ≤ 2 h(P₁) + 2 h(P₂) + κ`.* -/
theorem statement_b (a b c : ℤ) [(cubic a b c).IsElliptic] :
    ∃ κ : ℝ, ∀ P₁ P₂ : Point a b c,
      smallh (P₁ + P₂) + smallh (P₁ - P₂) ≤ 2 * smallh P₁ + 2 * smallh P₂ + κ := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law
    (cubic a b c).toAffine
  refine ⟨C, fun P Q => ?_⟩
  simp only [smallh_eq_naiveHeight]
  have hh := (abs_le.mp (hC P Q)).2
  linarith

/-- (P111, Exercise 3.2(c)).  *There is a constant `κ`, depending only on
`a, b, c`, so that for all rational points `P₁`, `P₂`:
`−κ ≤ h(P₁ + P₂) + h(P₁ − P₂) − 2 h(P₁) − 2 h(P₂) ≤ κ`*
(the quasi-parallelogram law for the naive height; stated with `|·|`, which is
exactly the two-sided inequality of the book). -/
theorem statement_c (a b c : ℤ) [(cubic a b c).IsElliptic] :
    ∃ κ : ℝ, ∀ P₁ P₂ : Point a b c,
      |smallh (P₁ + P₂) + smallh (P₁ - P₂) - 2 * smallh P₁ - 2 * smallh P₂| ≤ κ := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law
    (cubic a b c).toAffine
  refine ⟨C, fun P Q => ?_⟩
  simp only [smallh_eq_naiveHeight]
  convert hC P Q using 1 <;> congr 1 <;> ring

private theorem bounded_iterates {G : Type*} [AddCommGroup G] (f : G → ℝ)
    (fzero : f 0 = 0) (feven : ∀ P, f (-P) = f P)
    (κ : ℝ) (hκ : ∀ P Q, |f (P + Q) + f (P - Q) - 2 * f P - 2 * f Q| ≤ κ) :
    ∀ m : ℤ, ∃ C : ℝ, ∀ P : G, |f (m • P) - (m : ℝ) ^ 2 * f P| ≤ C := by
  have hnat : ∀ n : ℕ, ∃ C : ℝ, ∀ P : G,
      |f (n • P) - (n : ℝ) ^ 2 * f P| ≤ C := by
    apply Nat.twoStepInduction
    · exact ⟨0, by simp [fzero]⟩
    · exact ⟨0, by simp⟩
    · intro n hn hn1
      obtain ⟨C₀, hC₀⟩ := hn
      obtain ⟨C₁, hC₁⟩ := hn1
      refine ⟨κ + 2 * C₁ + C₀, fun P => ?_⟩
      have hplus : ((n + 1) : ℕ) • P + P = (n + 2) • P := by
        simp [add_nsmul, two_nsmul, add_assoc]
      have hminus : ((n + 1) : ℕ) • P - P = n • P := by
        simp [add_nsmul]
      have hstep := hκ ((n + 1) • P) P
      rw [hplus, hminus] at hstep
      have hident : f ((n + 2) • P) - ((n + 2 : ℕ) : ℝ) ^ 2 * f P =
          (f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P) +
          2 * (f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P) -
          (f (n • P) - (n : ℝ) ^ 2 * f P) := by
        push_cast
        ring
      rw [hident]
      calc
        _ ≤ |f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P| +
            2 * |f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P| +
            |f (n • P) - (n : ℝ) ^ 2 * f P| := by
              calc
                _ ≤ |(f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P) +
                    2 * (f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P)| +
                    |f (n • P) - (n : ℝ) ^ 2 * f P| := by
                      simpa only [sub_eq_add_neg, abs_neg] using
                        (abs_add_le
                          ((f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P) +
                            2 * (f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P))
                          (-(f (n • P) - (n : ℝ) ^ 2 * f P)))
                _ ≤ (|f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P| +
                    2 * |f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P|) +
                    |f (n • P) - (n : ℝ) ^ 2 * f P| := by
                      calc
                        _ ≤ (|f ((n + 2) • P) + f (n • P) - 2 * f ((n + 1) • P) - 2 * f P| +
                            |2 * (f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P)|) +
                            |f (n • P) - (n : ℝ) ^ 2 * f P| :=
                              add_le_add (abs_add_le _ _) (le_refl _)
                        _ = _ := by
                          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ κ + 2 * C₁ + C₀ := by
          have hmul : 2 * |f ((n + 1) • P) - ((n + 1 : ℕ) : ℝ) ^ 2 * f P| ≤
              2 * C₁ := mul_le_mul_of_nonneg_left (hC₁ P) (by norm_num)
          linarith [hstep, hmul, hC₀ P]
  intro m
  cases m with
  | ofNat n =>
      simpa using hnat n
  | negSucc n =>
      obtain ⟨C, hC⟩ := hnat (n + 1)
      refine ⟨C, fun P => ?_⟩
      have hm : (Int.negSucc n : ℤ) • P = -((n + 1 : ℕ) • P) := by
        rw [Int.negSucc_eq]
        simp [add_nsmul, add_zsmul]
      rw [hm, feven]
      simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_sq] using hC P

/-- (P111, Exercise 3.2(d)).  *For any integer `m` there is a constant `κₘ`,
depending on `a, b, c, m`, so that for all rational points `P`:
`−κₘ ≤ h(mP) − m² h(P) ≤ κₘ`* (stated with `|·|`). -/
theorem statement_d (a b c : ℤ) [(cubic a b c).IsElliptic] (m : ℤ) :
    ∃ κₘ : ℝ, ∀ P : Point a b c,
      |smallh (m • P) - (m : ℝ) ^ 2 * smallh P| ≤ κₘ := by
  obtain ⟨κ, hκ⟩ := statement_c a b c
  apply bounded_iterates smallh (by simp [smallh, xCoord, H]) ?_ κ hκ m
  intro P
  cases P with
  | zero => rw [← Affine.Point.zero_def, neg_zero]
  | some x y h => simp [Affine.Point.neg_some, smallh, xCoord]

end Ex_3_2

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_2
