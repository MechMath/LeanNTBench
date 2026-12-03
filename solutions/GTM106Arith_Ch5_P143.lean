import Mathlib

/-
NT0181 — Silverman, The Arithmetic of Elliptic Curves, V.2.4.
Standalone proof of the exact benchmark statement.

Proof outline: the x-coordinate height on actual odd generic elliptic points
is a nonnegative quadratic form. Genuine function-field substitution proves
multiplicativity on Frobenius polynomials, hence the Newton trace recurrence.
Explicit polynomial root counts identify the one-minus-Frobenius height with
the actual point count, in all characteristics. Admissible variable changes
and finite constant-field extensions preserve this height. The resulting
extension counts determine the formal zeta series and all stated conclusions.

Attribution for reused proofs is retained in the corresponding inlined parts,
including Michael Stoll, David Kurniadi Angdinata, the NT0179 Atlas port
(Meta Platforms, Apache 2.0), and the NT0180 / NT0190 arithmetic arguments.
-/


section NT0181FinalPart1
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE.

The addition/subtraction polynomials, discriminant Bezout identities and point formulas
are ported from mathlib master Affine/AddSubMap.lean, Affine/Formula.lean and
Affine/Point.lean (downloaded 2026-10-24). The NT0181Degree lemmas below prove exact
polynomial degree identities over a constant base field. This is a partial NT0181
artifact, not a proof of the benchmark target.
-/
set_option maxRecDepth 2048
set_option maxHeartbeats 0
section
namespace WeierstrassCurve.Affine
variable {R F : Type*} [CommRing R] [Field F]
  {W' : Affine R} {W : Affine F} [DecidableEq F]
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

/-!
### Some statements about the numerator and denominator of the x-coordinate of 2*P

We add the explicit formula for the duplication map on the `x`-coordinate here
(see `WeierstrassCurve.Affine.addX_self_of_Y_ne` below)
even though this duplicates a small part of the theory of division polynomials.
In this way, we avoid importing all the division polynomial machinery.
We keep the associated API light-weight.
-/

/-- The polynomial on the left is the denominator of the rational expression for the `x`-coordinate
of twice the point `(x, y)`. This is the same as `W'.Ψ₂Sq` evaluated at `x`.
The statement corresponds to `W'.C_Ψ₂Sq` after evaluation (but note that `C_Ψ₂Sq`
is not available in this file). -/
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

/-- The denominator in the rational expression for the `x`-coordinate of twice the point `(x, y)`
vanishes if and only if the point is equal to its negative. -/
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

omit [DecidableEq F] in
/-- If `(x, y)` is a nonsingular point on `W` in affine coordinates, then the `x`-coordinate
of its double is well-defined as a point on the projective line: in the corresponding rational
expression, at least one of the numerator and denominator does not vanish. -/
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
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

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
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

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

/-- We give an explicit expression for `xRep` of `P + P` when `P ≠ 0` and `2*P = 0`. -/
lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

/-- We give an explicit expression for `xRep` of `P + Q` when `P ≠ ±Q`. -/
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

/-- We give an explicit expression for `xRep` of `P - Q` when `P ≠ ±Q`. -/
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end WeierstrassCurve.Affine.Point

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
noncomputable def addSubMap : Fin 3 → MvPolynomial (Fin 3) R :=
  ![s ^ 2 - C W.b₄ * s * u - C W.b₆ * t * u - C W.b₈ * u ^ 2,
    C 2 * t * s + C W.b₂ * s * u + C W.b₄ * t * u + C W.b₆ * u ^ 2,
    t ^ 2 - C 4 * s * u]

/-- The coefficient polynomials in linear combinations of the polynomials in `addSubMap`
that result in the fourth powers of the variables, multiplied by `W.Δ`. -/
noncomputable def addSubMapCoeff : Fin 3 × Fin 3 → MvPolynomial (Fin 3) R :=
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

lemma isHomogeneous_addSubMap (i : Fin 3) : (addSubMap W i).IsHomogeneous 2 := by
  simp only [addSubMap]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  · exact isHomogeneous_X_pow .. |>.sub CXY |>.sub CXY |>.sub CXX
  · exact CXY.add CXY |>.add CXY |>.add CXX
  · exact isHomogeneous_X_pow .. |>.sub CXY

lemma isHomogeneous_addSubMapCoeff (ij : Fin 3 × Fin 3) :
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

@[simp] lemma addSubMap_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin 3) :
    (W.map f).addSubMap i = MvPolynomial.map f (W.addSubMap i) := by
  fin_cases i <;> simp [addSubMap, map_ofNat]

@[simp] lemma addSubMapCoeff_map {S : Type*} [CommRing S] (f : R →+* S)
    (ij : Fin 3 × Fin 3) :
    (W.map f).addSubMapCoeff ij = MvPolynomial.map f (W.addSubMapCoeff ij) := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [addSubMapCoeff, map_ofNat]

variable [W.IsElliptic]

lemma addSubMapCoeff_condition (x : Fin 3 → R) (i : Fin 3) :
    ∑ j : Fin 3, (C (↑W.Δ'⁻¹ : R) * addSubMapCoeff W (i, j)).eval x *
      (addSubMap W j).eval x = x i ^ 4 := by
  simp only [eval_mul, eval_C, mul_assoc]
  rw [← Finset.mul_sum, Units.inv_mul_eq_iff_eq_mul, Fin.sum_univ_three, addSubMap, addSubMapCoeff,
    Function.uncurry_apply_pair, coe_Δ', Δ]
  fin_cases i <;> simp <;> grind only [b_relation]

lemma addSubMap_ne_zero [IsReduced R] {x : Fin 3 → R} (hx : x ≠ 0) :
    (addSubMap W · |>.eval x) ≠ 0 := by
  contrapose hx
  ext i
  simpa [congrFun hx] using (addSubMapCoeff_condition W x i).symm

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

/-- This map sends a pair `P`, `Q` of nonsingular points in affine coordinates on `W`
to a triple projectively equivalent to `![x(P) * x(Q), x(P) + x(Q), 1]`.

In more geometric terms, this is the map `Sym² W → Sym² ℙ¹ ≃ ℙ²` induced by `x : W → ℙ¹`. -/
noncomputable def sym2x (P Q : W'.Point) : Fin 3 → R :=
  letI Px := P.xRep
  letI Qx := Q.xRep
  ![Px 0 * Qx 0, Px 0 * Qx 1 + Px 1 * Qx 0, Px 1 * Qx 1]

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

@[simp]
lemma sym2x_zero_zero : (0 : W'.Point).sym2x 0 = ![1, 0, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_zero_some {x y : R} (h : W'.Nonsingular x y) :
    (0 : W'.Point).sym2x (some x y h) = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_some_zero {x y : R} (h : W'.Nonsingular x y) :
    (some x y h).sym2x 0 = ![x, 1, 0] := by
  simp [sym2x]

@[simp]
lemma sym2x_some_some {x y x' y' : R} (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') :
    (some x y h).sym2x (some x' y' h') = ![x * x', x + x', 1] := by
  simp [sym2x]

lemma sym2x_ne_zero [Nontrivial R] (P Q : W'.Point) : P.sym2x Q ≠ 0 := by
  cases P <;> cases Q <;> simp [sym2x, xRep]

lemma sym2x_comm (P Q : W'.Point) : P.sym2x Q = Q.sym2x P := by
  cases P <;> cases Q <;> simp [← zero_def, mul_comm, add_comm]

@[simp]
lemma sym2x_neg_left (P Q : W'.Point) : (-P).sym2x Q = P.sym2x Q := by
  simp [sym2x]

@[simp]
lemma sym2x_neg_right (P Q : W'.Point) : P.sym2x (-Q) = P.sym2x Q := by
  simp [sym2x]

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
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
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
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
    fin_cases i <;> simp <;> field_simp [sub_ne_zero_of_ne hxPQ] <;> grobner

end Field

end WeierstrassCurve.Affine.Point

end

namespace NT0181Degree

noncomputable section
open Polynomial
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

def height (x : ι → K[X]) : ℕ := Finset.univ.sup fun i => (x i).natDegree

lemma le_height (x : ι → K[X]) (i : ι) : (x i).natDegree ≤ height x :=
  Finset.le_sup (f := fun i => (x i).natDegree) (Finset.mem_univ i)

lemma eval_degree_bound {p : MvPolynomial ι K} {d H : ℕ}
    (hp : p.IsHomogeneous d) (x : ι → K[X]) (hx : ∀ i, (x i).natDegree ≤ H) :
    (MvPolynomial.eval₂ Polynomial.C x p).natDegree ≤ d * H := by
  classical
  change (∑ s ∈ p.support, Polynomial.C (p.coeff s) *
    ∏ i ∈ s.support, x i ^ s i).natDegree ≤ d * H
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  calc
    _ ≤ (Polynomial.C (p.coeff s)).natDegree +
        (∏ i ∈ s.support, x i ^ s i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i ∈ s.support, x i ^ s i).natDegree := by simp
    _ ≤ ∑ i ∈ s.support, (x i ^ s i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i * H := Finset.sum_le_sum fun i hi =>
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hx i))
    _ = d * H := by rw [← Finset.sum_mul, ← hp.degree_eq_sum_deg_support hs]

lemma eval_addSubMap_condition (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) (i : Fin 3) :
    ∑ j : Fin 3,
      (Polynomial.C (↑W.Δ'⁻¹ : K) *
        MvPolynomial.eval₂ Polynomial.C x (W.addSubMapCoeff (i,j))) *
        MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j) = x i ^ 4 := by
  have heq := (W.map Polynomial.C).addSubMapCoeff_condition x i
  simpa only [WeierstrassCurve.addSubMap_map, WeierstrassCurve.addSubMapCoeff_map,
    WeierstrassCurve.coe_inv_map_Δ', MvPolynomial.eval_mul, MvPolynomial.eval_C,
    ← MvPolynomial.eval₂_eq_eval_map] using heq

/-- The addition/subtraction morphism preserves primitive polynomial coordinates. -/
lemma primitive_eval_addSubMap (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) (hx : Ideal.span (Set.range x) = ⊤) :
    Ideal.span (Set.range (fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j))) = ⊤ := by
  classical
  let y := fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)
  let I : Ideal K[X] := Ideal.span (Set.range y)
  have hxmem (i : Fin 3) : x i ∈ I.radical := by
    refine Ideal.mem_radical_iff.mpr ⟨4, ?_⟩
    rw [← eval_addSubMap_condition W x i]
    exact I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← hx]
  exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hxmem i)

lemma height_eval_addSubMap (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K[X]) :
    height (fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)) =
      2 * height x := by
  classical
  let y := fun j => MvPolynomial.eval₂ Polynomial.C x (W.addSubMap j)
  have hy (j : Fin 3) : (y j).natDegree ≤ 2 * height x :=
    eval_degree_bound (W.isHomogeneous_addSubMap j) x (le_height x)
  have hupper : height y ≤ 2 * height x := Finset.sup_le fun i _ => hy i
  have hlower (i : Fin 3) : 4 * (x i).natDegree ≤ 2 * height x + height y := by
    have heq := eval_addSubMap_condition W x i
    have hb (j : Fin 3) :
        ((Polynomial.C (↑W.Δ'⁻¹ : K) *
          MvPolynomial.eval₂ Polynomial.C x (W.addSubMapCoeff (i,j))) * y j).natDegree ≤
            2 * height x + height y := by
      apply Polynomial.natDegree_mul_le.trans
      apply Nat.add_le_add _ (le_height y j)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (eval_degree_bound (W.isHomogeneous_addSubMapCoeff (i,j)) x (le_height x))
    have h := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => hb j)
    rw [heq] at h
    simpa only [Polynomial.natDegree_pow] using h
  have : 4 * height x ≤ 2 * height x + height y := by
    unfold height
    rw [Finset.mul_sup₀]
    exact Finset.sup_le fun i _ => hlower i
  dsimp only [y] at hupper this
  omega


/-- Symmetric product coordinates on a pair of projective lines. -/
def symPair {R : Type*} [CommRing R] (x y : Fin 2 → R) : Fin 3 → R :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1]

lemma symPair_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {x y : Fin 2 → R} (hx : x ≠ 0) (hy : y ≠ 0) : symPair x y ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [symPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.empty_val', Fin.isValue, Pi.zero_apply] at h0 h1 h2
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro hx1
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1]
    have hy1 : y 1 = 0 := (mul_eq_zero.mp h2).resolve_left hx1
    have hy0 : y 0 = 0 := by simpa [hx0, hx1] using h1
    apply hy
    ext i
    fin_cases i <;> simp [hy0, hy1]
  · have hy0 : y 0 = 0 := (mul_eq_zero.mp h0).resolve_left hx0
    have hy1 : y 1 = 0 := by simpa [hy0, hx0] using h1
    apply hy
    ext i
    fin_cases i <;> simp [hy0, hy1]

lemma topCoeff_ne_zero [Nonempty ι] (x : ι → K[X]) (hx : x ≠ 0) :
    (fun i => (x i).coeff (height x)) ≠ 0 := by
  classical
  have hnz : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natDegree)
  by_cases hH : height x = 0
  · obtain ⟨j, hj⟩ := hnz
    have hd : (x j).natDegree = 0 := Nat.eq_zero_of_le_zero (hH ▸ le_height x j)
    intro h
    have hc : (x j).coeff 0 = 0 := by simpa [hH] using congrFun h j
    exact hj (Polynomial.leadingCoeff_eq_zero.mp (by simpa [← Polynomial.coeff_natDegree, hd] using hc))
  · have hxi : x i ≠ 0 := by
      intro hxi
      apply hH
      simpa [height, hxi] using heq
    intro h
    have hc : (x i).coeff (x i).natDegree = 0 := by
      simpa only [← heq] using congrFun h i
    exact hxi (Polynomial.leadingCoeff_eq_zero.mp (by simpa only [Polynomial.coeff_natDegree] using hc))

lemma height_symPair (x y : Fin 2 → K[X]) (hx : x ≠ 0) (hy : y ≠ 0) :
    height (symPair x y) = height x + height y := by
  classical
  have hbound (i : Fin 3) : (symPair x y i).natDegree ≤ height x + height y := by
    fin_cases i
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 0) (le_height y 0))
    · exact Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 0) (le_height y 1)))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 1) (le_height y 0)))
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (le_height x 1) (le_height y 1))
  apply le_antisymm (Finset.sup_le fun i _ => hbound i)
  by_contra! hlt
  have hzero : symPair (fun i => (x i).coeff (height x))
      (fun i => (y i).coeff (height y)) = 0 := by
    ext i
    have hc : (symPair x y i).coeff (height x + height y) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((le_height (symPair x y) i).trans_lt hlt)
    fin_cases i <;>
      simpa [symPair, Polynomial.coeff_add,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (le_height x _) (le_height y _)] using hc
  exact symPair_ne_zero (topCoeff_ne_zero x hx) (topCoeff_ne_zero y hy) hzero


lemma primitive_symPair (x y : Fin 2 → K[X])
    (hx : IsCoprime (x 0) (x 1)) (hy : IsCoprime (y 0) (y 1)) :
    Ideal.span (Set.range (symPair x y)) = ⊤ := by
  let I : Ideal K[X] := Ideal.span (Set.range (symPair x y))
  have hac : x 0 * y 0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hsum : x 0 * y 1 + x 1 * y 0 ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hbd : x 1 * y 1 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have had : x 0 * y 1 ∈ I.radical := by
    apply Ideal.mem_radical_iff.mpr
    refine ⟨2, ?_⟩
    have hm := I.sub_mem (I.mul_mem_left (x 0 * y 1) hsum)
      (I.mul_mem_left (x 1 * y 1) hac)
    convert hm using 1 <;> ring
  have hbc : x 1 * y 0 ∈ I.radical := by
    apply Ideal.mem_radical_iff.mpr
    refine ⟨2, ?_⟩
    have hm := I.sub_mem (I.mul_mem_left (x 1 * y 0) hsum)
      (I.mul_mem_left (x 1 * y 1) hac)
    convert hm using 1 <;> ring
  apply Ideal.radical_eq_top.mp
  apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨a,b,hab⟩ := hx
  obtain ⟨c,d,hcd⟩ := hy
  have hm := I.radical.add_mem
    (I.radical.add_mem
      (I.radical.mul_mem_left (a*c) (Ideal.le_radical hac))
      (I.radical.mul_mem_left (a*d) had))
    (I.radical.add_mem
      (I.radical.mul_mem_left (b*c) hbc)
      (I.radical.mul_mem_left (b*d) (Ideal.le_radical hbd)))
  have heq : a*c*(x 0*y 0) + a*d*(x 0*y 1) +
      (b*c*(x 1*y 0) + b*d*(x 1*y 1)) = 1 := by
    calc
      _ = (a*x 0+b*x 1)*(c*y 0+d*y 1) := by ring
      _ = 1 := by rw [hab,hcd,mul_one]
  exact heq ▸ hm

lemma primitive_scale_in_range {L : Type*} [Field L] (f : K[X] →+* L)
    (hf : Function.Injective f) {x y : ι → K[X]}
    (hy : Ideal.span (Set.range y) = ⊤) {t : L}
    (hxy : ∀ i, f (x i) = t * f (y i)) :
    ∃ u : K[X], f u = t ∧ ∀ i, x i = u * y i := by
  classical
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : K[X]) ∈ Ideal.span (Set.range y) by rw [hy]; trivial)
  let u := ∑ i, a i * x i
  have hu : f u = t := by
    simp only [u, map_sum, map_mul, hxy]
    calc
      _ = t * ∑ i, f (a i) * f (y i) := by rw [Finset.mul_sum]; congr 1; funext i; ring
      _ = t := by simpa only [map_sum, map_mul, map_one, mul_one] using congrArg (fun z => t * f z) ha
  refine ⟨u,hu,fun i => hf ?_⟩
  rw [map_mul,hu,hxy]

lemma height_eq_of_primitive_scale {L : Type*} [Field L] (f : K[X] →+* L)
    (hf : Function.Injective f) {x y : ι → K[X]}
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    {t : L} (ht : t ≠ 0) (hxy : ∀ i, f (x i) = t * f (y i)) :
    height x = height y := by
  obtain ⟨u,hu,hux⟩ := primitive_scale_in_range f hf hy hxy
  obtain ⟨v,hv,hvy⟩ := primitive_scale_in_range f hf (x := y) (y := x) hx
    (t := t⁻¹) (fun i => by rw [hxy,← mul_assoc,inv_mul_cancel₀ ht,one_mul])
  unfold height
  congr 1
  funext i
  apply Polynomial.natDegree_eq_of_degree_eq
  apply Polynomial.degree_eq_degree_of_associated
  apply associated_of_dvd_dvd
  · exact ⟨v, by simpa only [mul_comm] using hvy i⟩
  · exact ⟨u, by simpa only [mul_comm] using hux i⟩


lemma pair_ne_zero_of_coprime (x : Fin 2 → K[X]) (hx : IsCoprime (x 0) (x 1)) :
    x ≠ 0 := by
  intro h
  have hx0 := congrFun h 0
  have hx1 := congrFun h 1
  simp only [Pi.zero_apply] at hx0 hx1
  obtain ⟨u,v,h⟩ := hx
  simp [hx0,hx1] at h

lemma eval_addSubMap_scale {L : Type*} [Field L] (W : WeierstrassCurve K)
    (f : K →+* L) (x : Fin 3 → L) (t : L) (i : Fin 3) :
    MvPolynomial.eval₂ f (fun j => t * x j) (W.addSubMap i) =
      t^2 * MvPolynomial.eval₂ f x (W.addSubMap i) := by
  fin_cases i <;> simp [WeierstrassCurve.addSubMap] <;> ring

lemma map_symPair_reps {L : Type*} [Field L] (f : K[X] →+* L)
    {x y : Fin 2 → K[X]} {u v : Fin 2 → L} {r s : L}
    (hx : ∀ i, f (x i) = r * u i) (hy : ∀ i, f (y i) = s * v i) (i : Fin 3) :
    f (symPair x y i) = (r*s) * symPair u v i := by
  fin_cases i <;> simp [symPair,map_mul,map_add,hx,hy] <;> ring

/-- Exact degree parallelogram law for genuine elliptic points whose four x-coordinate
images are given by primitive polynomial pairs. The field `L` may be the elliptic
function field, so this does not require a nonconstant map from P1 to the curve. -/
theorem x_degree_parallelogram {L : Type*} [Field L] [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (f : K[X] →+* L) (hf : Function.Injective f)
    (P Q : (W.map (f.comp Polynomial.C)).toAffine.Point)
    (xp xq xr xs : Fin 2 → K[X])
    (hxp : IsCoprime (xp 0) (xp 1)) (hxq : IsCoprime (xq 0) (xq 1))
    (hxr : IsCoprime (xr 0) (xr 1)) (hxs : IsCoprime (xs 0) (xs 1))
    (rp rq rr rs : L) (hrp : rp ≠ 0) (hrq : rq ≠ 0) (hrr : rr ≠ 0) (hrs : rs ≠ 0)
    (hp : ∀ i, f (xp i) = rp * P.xRep i)
    (hq : ∀ i, f (xq i) = rq * Q.xRep i)
    (hr : ∀ i, f (xr i) = rr * (P+Q).xRep i)
    (hs : ∀ i, f (xs i) = rs * (P-Q).xRep i) :
    height xr + height xs = 2 * height xp + 2 * height xq := by
  classical
  obtain ⟨t,ht,hteq⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  let out := fun i => MvPolynomial.eval₂ Polynomial.C (symPair xp xq) (W.addSubMap i)
  have hpair (i : Fin 3) : f (symPair xp xq i) = (rp*rq) * P.sym2x Q i :=
    map_symPair_reps f hp hq i
  have hrs_pair (i : Fin 3) : f (symPair xr xs i) = (rr*rs) * (P+Q).sym2x (P-Q) i :=
    map_symPair_reps f hr hs i
  have hout (i : Fin 3) :
      f (out i) = (rp*rq)^2 * t * (P+Q).sym2x (P-Q) i := by
    change f (MvPolynomial.eval₂ Polynomial.C (symPair xp xq) (W.addSubMap i)) = _
    rw [MvPolynomial.eval₂_comp_left]
    change MvPolynomial.eval₂ (f.comp Polynomial.C)
      (fun j => f (symPair xp xq j)) (W.addSubMap i) = _
    simp_rw [hpair]
    rw [eval_addSubMap_scale, MvPolynomial.eval₂_eq_eval_map,
      ← WeierstrassCurve.addSubMap_map]
    have hi := congrFun hteq i
    simp only [Pi.smul_apply,smul_eq_mul] at hi
    rw [← hi]
    ring
  have hscale : (rp*rq)^2 * t / (rr*rs) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hrp hrq)) ht)
      (mul_ne_zero hrr hrs)
  have hheight := height_eq_of_primitive_scale f hf
    (primitive_eval_addSubMap W (symPair xp xq) (primitive_symPair xp xq hxp hxq))
    (primitive_symPair xr xs hxr hxs) hscale
    (fun i => show f (out i) = ((rp*rq)^2*t/(rr*rs))*f (symPair xr xs i) by
      rw [hout,hrs_pair]
      field_simp [hrr,hrs])
  change height out = height (symPair xr xs) at hheight
  dsimp only [out] at hheight
  rw [height_eval_addSubMap,
    height_symPair xp xq (pair_ne_zero_of_coprime xp hxp) (pair_ne_zero_of_coprime xq hxq),
    height_symPair xr xs (pair_ne_zero_of_coprime xr hxr) (pair_ne_zero_of_coprime xs hxs)] at hheight
  omega

end
end NT0181Degree
/-
NT0181: the generic elliptic function field and its negation involution.
The basic generic-point construction is adapted from NT0190CharP's verified
standalone artifact, with attribution to the LeanNTBench NT0190 workers.
-/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
/- Integer polarization construction copied inline from the verified NT0179 worker
reduction. The coordinate degree to which it is applied below is constructed here. -/
namespace NT0181Polar
section Parallelogram

variable {M : Type*} [AddCommGroup M] (d : M → ℤ)
    (hp : ∀ x y, d (x + y) + d (x - y) = 2 * d x + 2 * d y)

include hp

theorem degree_zero_of_parallelogram : d 0 = 0 := by
  have h := hp 0 0
  simp only [zero_add, sub_self] at h
  omega

/-- The parallelogram identity over the integers makes polarization additive;
there is no divisibility assumption on the polar values. -/
theorem polar_add_of_parallelogram (x x' y : M) :
    QuadraticMap.polar d (x + x') y =
      QuadraticMap.polar d x y + QuadraticMap.polar d x' y := by
  have h1 := hp (x + y) (x' + y)
  have h2 := hp (x + x' + y) y
  have h3 := hp x x'
  rw [show (x + y) + (x' + y) = (x + x' + y) + y by abel,
    show (x + y) - (x' + y) = x - x' by abel] at h1
  rw [show (x + x' + y) - y = x + x' by abel] at h2
  unfold QuadraticMap.polar
  omega

/-- Polarization as a homomorphism in its first variable. -/
def polarAddHom (y : M) : M →+ ℤ where
  toFun x := QuadraticMap.polar d x y
  map_zero' := by simp [QuadraticMap.polar, degree_zero_of_parallelogram d hp]
  map_add' x x' := polar_add_of_parallelogram d hp x x' y

theorem polar_zsmul_left_of_parallelogram (a : ℤ) (x y : M) :
    QuadraticMap.polar d (a • x) y = a * QuadraticMap.polar d x y := by
  exact (polarAddHom d hp y).map_zsmul x a

theorem polar_zsmul_right_of_parallelogram (a : ℤ) (x y : M) :
    QuadraticMap.polar d x (a • y) = a * QuadraticMap.polar d x y := by
  rw [QuadraticMap.polar_comm d x, polar_zsmul_left_of_parallelogram d hp,
    QuadraticMap.polar_comm d y]

theorem polar_self_of_parallelogram (x : M) :
    QuadraticMap.polar d x x = 2 * d x := by
  have h := hp x x
  rw [sub_self, degree_zero_of_parallelogram d hp] at h
  unfold QuadraticMap.polar
  omega

theorem degree_zsmul_of_parallelogram (a : ℤ) (x : M) :
    d (a • x) = (a * a) * d x := by
  have h := polar_self_of_parallelogram d hp (a • x)
  rw [polar_zsmul_left_of_parallelogram d hp,
    polar_zsmul_right_of_parallelogram d hp,
    polar_self_of_parallelogram d hp] at h
  nlinarith

/-- Package a degree function obeying the geometric parallelogram identity
as an integral quadratic form. -/
def quadraticDegreeOfParallelogram : QuadraticForm ℤ M :=
  QuadraticMap.ofPolar d
    (fun a x => degree_zsmul_of_parallelogram d hp a x)
    (polar_add_of_parallelogram d hp)
    (fun a x y => polar_zsmul_left_of_parallelogram d hp a x y)

end Parallelogram
theorem trace_sq_of_quadratic_degree {M : Type*} [AddCommGroup M]
    (Q : QuadraticForm ℤ M) (hQ : ∀ x, 0 ≤ Q x)
    (u v : M) (q N : ℤ) (hu : Q u = 1) (hv : Q v = q)
    (hcount : Q (u - v) = N) : (N - q - 1) ^ 2 ≤ 4 * q := by
  have hb : QuadraticMap.polar Q u v = 1 + q - N := by
    have hh := QuadraticMap.map_add (Q : M → ℤ) u (-v)
    rw [← sub_eq_add_neg, hcount, hu, Q.map_neg, hv,
      Q.polar_neg_right] at hh
    omega
  have hh := hQ ((1 + q - N) • u + (-2 : ℤ) • v)
  rw [QuadraticMap.map_add (Q : M → ℤ), Q.map_smul, Q.map_smul,
    Q.polar_smul_left, Q.polar_smul_right, hu, hv, hb] at hh
  simp only [smul_eq_mul] at hh
  nlinarith


end NT0181Polar

namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

local instance : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField

abbrev Coord := W.toAffine.CoordinateRing
abbrev FF := W.toAffine.FunctionField

local instance : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl

def yC : Coord W := AdjoinRoot.root W.toAffine.polynomial
def lin : K[X] := C W.a₁ * X + C W.a₃
def cub : K[X] := X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆

lemma eval_curve (z : Coord W) :
    Polynomial.aeval z W.toAffine.polynomial =
      z^2 + algebraMap K[X] (Coord W) (lin W)*z -
        algebraMap K[X] (Coord W) (cub W) := by
  simp only [lin,cub,Affine.polynomial,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]

lemma yC_equation :
    yC W ^ 2 + algebraMap K[X] (Coord W) (lin W) * yC W -
      algebraMap K[X] (Coord W) (cub W) = 0 := by
  rw [← eval_curve]
  exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)

lemma neg_yC_equation :
    Polynomial.aeval (-yC W - algebraMap K[X] (Coord W) (lin W))
      W.toAffine.polynomial = 0 := by
  rw [eval_curve]
  linear_combination yC_equation W

def coordNeg : Coord W →ₐ[K[X]] Coord W :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId K[X] (Coord W))
    (-yC W - algebraMap K[X] (Coord W) (lin W)) (neg_yC_equation W)

@[simp] lemma coordNeg_yC : coordNeg W (yC W) =
    -yC W - algebraMap K[X] (Coord W) (lin W) := by
  exact AdjoinRoot.liftAlgHom_root ..

lemma coordNeg_involutive : Function.Involutive (coordNeg W) := by
  have h : (coordNeg W).comp (coordNeg W) = AlgHom.id K[X] (Coord W) := by
    apply AdjoinRoot.algHom_ext
    change coordNeg W (coordNeg W (yC W)) = yC W
    simp
  intro z
  exact congrArg (fun g : Coord W →ₐ[K[X]] Coord W => g z) h

def coordNegEquiv : Coord W ≃ₐ[K[X]] Coord W :=
  AlgEquiv.ofBijective (coordNeg W) (coordNeg_involutive W).bijective

def negFF : FF W ≃+* FF W :=
  IsFractionRing.ringEquivOfRingEquiv (coordNegEquiv W).toRingEquiv

@[simp] lemma negFF_coord (z : Coord W) :
    negFF W (algebraMap (Coord W) (FF W) z) =
      algebraMap (Coord W) (FF W) (coordNeg W z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ z

lemma negFF_ratFunc (r : RatFunc K) :
    negFF W (algebraMap (RatFunc K) (FF W) r) =
      algebraMap (RatFunc K) (FF W) r := by
  have h : (negFF W).toRingHom.comp (algebraMap (RatFunc K) (FF W)) =
      algebraMap (RatFunc K) (FF W) := by
    apply IsFractionRing.ringHom_ext (A := K[X])
    intro p
    change negFF W ((algebraMap (RatFunc K) (FF W))
      ((algebraMap K[X] (RatFunc K)) p)) =
      (algebraMap (RatFunc K) (FF W)) ((algebraMap K[X] (RatFunc K)) p)
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W),
      IsScalarTower.algebraMap_apply K[X] (Coord W) (FF W),negFF_coord,AlgHom.commutes]
  exact RingHom.congr_fun h r


def negFFAlg : FF W ≃ₐ[RatFunc K] FF W where
  __ := negFF W
  commutes' := negFF_ratFunc W

set_option backward.isDefEq.respectTransparency false in
lemma coordNeg_yC_ne : coordNeg W (yC W) ≠ yC W := by
  intro h
  rw [coordNeg_yC] at h
  have heq : lin W • (1 : Coord W) + (C (2 : K)) •
      CoordinateRing.mk W.toAffine Y = 0 := by
    simp only [CoordinateRing.smul (W' := W.toAffine)]
    change algebraMap K[X] (Coord W) (lin W) * 1 +
      algebraMap K[X] (Coord W) (C (2:K)) * yC W = 0
    have htwo : algebraMap K[X] (Coord W) (C (2:K)) = 2 := by
      change (AdjoinRoot.of W.toAffine.polynomial) (C (2:K)) = 2
      rw [show (C (2:K) : K[X]) = 2 by exact map_ofNat Polynomial.C 2,map_ofNat]
    rw [htwo]
    linear_combination -h
  obtain ⟨hlin,htwo⟩ := CoordinateRing.smul_basis_eq_zero heq
  have h2 : (2 : K) = 0 := by simpa using congrArg (fun p : K[X] => p.coeff 0) htwo
  have ha1 : W.a₁ = 0 := by
    simpa [lin] using congrArg (fun p : K[X] => p.coeff 1) hlin
  have ha3 : W.a₃ = 0 := by
    simpa [lin] using congrArg (fun p : K[X] => p.coeff 0) hlin
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  have hdelta : W.Δ = 0 := by rw [W.Δ_of_char_two,ha1,ha3]; ring
  exact W.isUnit_Δ.ne_zero hdelta

lemma negFF_ne_id : (negFFAlg W).toAlgHom ≠ AlgHom.id (RatFunc K) (FF W) := by
  intro h
  have hy := congrArg (fun g : FF W →ₐ[RatFunc K] FF W =>
    g (algebraMap (Coord W) (FF W) (yC W))) h
  change negFF W (algebraMap (Coord W) (FF W) (yC W)) =
    algebraMap (Coord W) (FF W) (yC W) at hy
  rw [negFF_coord] at hy
  exact coordNeg_yC_ne W (IsFractionRing.injective (Coord W) (FF W) hy)

lemma finrank_FF : Module.finrank (RatFunc K) (FF W) = 2 := by
  haveI : Module.Finite K[X] (Coord W) := Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
  haveI : Algebra.IsAlgebraic K[X] (Coord W) := Algebra.IsAlgebraic.of_finite K[X] (Coord W)
  have h := Algebra.IsAlgebraic.finrank_of_isFractionRing K[X] (RatFunc K) (Coord W) (FF W)
  exact h.trans (by simpa using Module.finrank_eq_card_basis (CoordinateRing.basis W.toAffine))

def negFixedField : IntermediateField (RatFunc K) (FF W) where
  carrier := {z | negFFAlg W z = z}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' := by intro a b ha hb; change negFFAlg W (a+b)=a+b; rw [map_add,ha,hb]
  mul_mem' := by intro a b ha hb; change negFFAlg W (a*b)=a*b; rw [map_mul,ha,hb]
  algebraMap_mem' := (negFFAlg W).commutes
  inv_mem' := by intro a ha; change negFFAlg W a⁻¹=a⁻¹; rw [map_inv₀,ha]

lemma negFixedField_eq_bot : negFixedField W = ⊥ := by
  letI : FiniteDimensional (RatFunc K) (FF W) :=
    Module.finite_of_finrank_pos (by rw [finrank_FF W]; decide)
  letI : IsSimpleOrder (IntermediateField (RatFunc K) (FF W)) :=
    IntermediateField.isSimpleOrder_of_finrank_prime (RatFunc K) (FF W)
      (by rw [finrank_FF W]; exact Nat.prime_two)
  rcases eq_bot_or_eq_top (negFixedField W) with h | h
  · exact h
  · exfalso
    apply negFF_ne_id W
    ext z
    have hz : z ∈ negFixedField W := by rw [h]; trivial
    exact hz

lemma negFF_fixed_iff (z : FF W) :
    negFF W z = z ↔ ∃ r : RatFunc K, algebraMap (RatFunc K) (FF W) r = z := by
  change z ∈ negFixedField W ↔ _
  rw [negFixedField_eq_bot,IntermediateField.mem_bot]
  rfl

set_option backward.isDefEq.respectTransparency false

lemma negFF_poly (p : K[X]) :
    negFF W (algebraMap K[X] (FF W) p) = algebraMap K[X] (FF W) p := by
  rw [IsScalarTower.algebraMap_apply K[X] (Coord W) (FF W),negFF_coord,AlgHom.commutes]

lemma negFF_base (a : K) :
    negFF W (algebraMap K (FF W) a) = algebraMap K (FF W) a := by
  have hc : algebraMap K (FF W) a = algebraMap K[X] (FF W) (C a) :=
    IsScalarTower.algebraMap_apply K K[X] (FF W) a
  rw [hc,negFF_poly]

def negFFBase : FF W →ₐ[K] FF W where
  __ := (negFF W).toRingHom
  commutes' := negFF_base W

local instance : DecidableEq (FF W) := Classical.decEq _

def pointNeg : (W.baseChange (FF W)).toAffine.Point →+
    (W.baseChange (FF W)).toAffine.Point :=
  Point.map (W' := W) (S := K) (negFFBase W)

/-- Points on which the function-field involution acts as elliptic negation. -/
def oddPoints : AddSubgroup (W.baseChange (FF W)).toAffine.Point where
  carrier := {P | pointNeg W P = -P}
  zero_mem' := by simp
  add_mem' := by intro P Q hP hQ; change pointNeg W (P+Q)=-(P+Q); rw [map_add,hP,hQ,neg_add]
  neg_mem' := by intro P hP; change pointNeg W (-P)=-(-P); rw [map_neg,hP]

lemma odd_point_has_polynomial_x_rep (P : (W.baseChange (FF W)).toAffine.Point)
    (hP : P ∈ oddPoints W) :
    ∃ v : Fin 2 → K[X], IsCoprime (v 0) (v 1) ∧
      ∃ t : FF W, t ≠ 0 ∧ ∀ i, algebraMap K[X] (FF W) (v i) = t * P.xRep i := by
  cases P with
  | zero =>
    refine ⟨![1,0],?_,1,one_ne_zero,?_⟩
    · exact ⟨1,0,by simp⟩
    · intro i; fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    change pointNeg W (Point.some x y h) = -(Point.some x y h) at hP
    simp only [pointNeg,Point.map_some,Point.neg_some] at hP
    have hx := (Point.some.inj hP).1
    obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hx
    let t := algebraMap K[X] (FF W) r.denom
    have ht : t ≠ 0 := by
      simpa only [t,map_zero] using (FaithfulSMul.algebraMap_injective K[X] (FF W)).ne
        (RatFunc.denom_ne_zero r)
    have hn := congrArg (algebraMap (RatFunc K) (FF W)) (RatFunc.num_div_denom r)
    simp only [map_div₀,← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)] at hn
    rw [hr] at hn
    refine ⟨![r.num,r.denom],RatFunc.isCoprime_num_denom r,t,ht,?_⟩
    intro i
    fin_cases i
    · simpa only [Point.xRep_some,Matrix.cons_val_zero,mul_comm] using (div_eq_iff ht).mp hn
    · simp [t]

@[simp] lemma map_C_FF (a : K) : algebraMap K[X] (FF W) (C a) = algebraMap K (FF W) a :=
  (IsScalarTower.algebraMap_apply K K[X] (FF W) a).symm

@[simp] lemma map_poly_FF (p : K[X]) :
    algebraMap (Coord W) (FF W) (algebraMap K[X] (Coord W) p) =
      algebraMap K[X] (FF W) p :=
  (IsScalarTower.algebraMap_apply K[X] (Coord W) (FF W) p).symm

def genericX : FF W := algebraMap K[X] (FF W) X
def genericY : FF W := algebraMap (Coord W) (FF W) (yC W)

lemma generic_equation : (W.baseChange (FF W)).toAffine.Equation (genericX W) (genericY W) := by
  have h := congrArg (algebraMap (Coord W) (FF W)) (yC_equation W)
  simp only [map_sub,map_add,map_mul,map_pow,map_zero,map_poly_FF,lin,cub,map_C_FF] at h
  rw [Affine.equation_iff]
  change genericY W ^ 2 + algebraMap K (FF W) W.a₁ * genericX W * genericY W +
    algebraMap K (FF W) W.a₃ * genericY W = genericX W ^ 3 +
    algebraMap K (FF W) W.a₂ * genericX W ^ 2 +
    algebraMap K (FF W) W.a₄ * genericX W + algebraMap K (FF W) W.a₆
  dsimp only [genericX,genericY]
  linear_combination h

def genericPoint : (W.baseChange (FF W)).toAffine.Point :=
  Point.some (genericX W) (genericY W) (Affine.equation_iff_nonsingular.mp (generic_equation W))

lemma genericPoint_odd : genericPoint W ∈ oddPoints W := by
  change pointNeg W (genericPoint W) = -(genericPoint W)
  unfold genericPoint
  simp only [pointNeg,Point.map_some,Point.neg_some]
  simp only [Point.some.injEq]
  constructor
  · exact negFF_poly W X
  · change negFF W (genericY W) =
      -genericY W - algebraMap K (FF W) W.a₁ * genericX W - algebraMap K (FF W) W.a₃
    simp only [genericY,negFF_coord,coordNeg_yC,map_sub,map_neg,map_poly_FF,lin,
      map_add,map_mul,map_C_FF,genericX]
    ring

open NT0181Degree

lemma primitive_pair (v : Fin 2 → K[X]) (hv : IsCoprime (v 0) (v 1)) :
    Ideal.span (Set.range v) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨a,b,hab⟩ := hv
  have ha : v 0 ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨0,rfl⟩
  have hb : v 1 ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨1,rfl⟩
  exact hab ▸ (Ideal.add_mem _ (Ideal.mul_mem_left _ a ha) (Ideal.mul_mem_left _ b hb))

def repPair (P : oddPoints W) : Fin 2 → K[X] :=
  Classical.choose (odd_point_has_polynomial_x_rep W P.val P.property)

lemma repPair_spec (P : oddPoints W) : IsCoprime (repPair W P 0) (repPair W P 1) ∧
    ∃ t : FF W, t ≠ 0 ∧ ∀ i, algebraMap K[X] (FF W) (repPair W P i) = t * P.val.xRep i :=
  Classical.choose_spec (odd_point_has_polynomial_x_rep W P.val P.property)

def xHeight (P : oddPoints W) : ℕ := height (repPair W P)

lemma xHeight_eq_of_rep (P : oddPoints W) (v : Fin 2 → K[X])
    (hv : IsCoprime (v 0) (v 1)) (t : FF W) (ht : t ≠ 0)
    (h : ∀ i, algebraMap K[X] (FF W) (v i) = t * P.val.xRep i) :
    xHeight W P = height v := by
  obtain ⟨hc,r,hr,hrep⟩ := repPair_spec W P
  apply height_eq_of_primitive_scale (algebraMap K[X] (FF W))
    (FaithfulSMul.algebraMap_injective K[X] (FF W))
    (primitive_pair _ hc) (primitive_pair _ hv) (div_ne_zero hr ht)
  intro i
  rw [hrep,h]
  field_simp [ht]

lemma xHeight_parallelogram (P Q : oddPoints W) :
    xHeight W (P+Q) + xHeight W (P-Q) = 2*xHeight W P + 2*xHeight W Q := by
  obtain ⟨hpc,rp,hrp,hp⟩ := repPair_spec W P
  obtain ⟨hqc,rq,hrq,hq⟩ := repPair_spec W Q
  obtain ⟨hrc,rr,hrr,hr⟩ := repPair_spec W (P+Q)
  obtain ⟨hsc,rs,hrs,hs⟩ := repPair_spec W (P-Q)
  have law := NT0181Degree.x_degree_parallelogram W (algebraMap K[X] (FF W))
    (FaithfulSMul.algebraMap_injective K[X] (FF W))
  have hmap : (algebraMap K[X] (FF W)).comp Polynomial.C = algebraMap K (FF W) :=
    RingHom.ext (map_C_FF W)
  rw [hmap] at law
  exact law P.val Q.val (repPair W P) (repPair W Q) (repPair W (P+Q)) (repPair W (P-Q))
    hpc hqc hrc hsc rp rq rr rs hrp hrq hrr hrs hp hq hr hs

lemma height_pair (a b : K[X]) : height ![a,b] = max a.natDegree b.natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · exact max_le (le_height ![a,b] 0) (le_height ![a,b] 1)

lemma xHeight_zero : xHeight W 0 = 0 := by
  have h := xHeight_eq_of_rep W 0 ![1,0] ⟨1,0,by simp⟩ 1 one_ne_zero
    (by intro i; fin_cases i <;> simp [Point.xRep])
  simpa [height_pair] using h

def genericOddPoint : oddPoints W := ⟨genericPoint W,genericPoint_odd W⟩

lemma xHeight_generic : xHeight W (genericOddPoint W) = 1 := by
  have h := xHeight_eq_of_rep W (genericOddPoint W) ![X,1] ⟨0,1,by simp⟩ 1 one_ne_zero
    (by intro i; fin_cases i <;> simp [genericOddPoint,genericPoint,Point.xRep,genericX])
  simpa [height_pair] using h


def xDegree : QuadraticForm ℤ (oddPoints W) :=
  NT0181Polar.quadraticDegreeOfParallelogram (fun P => (xHeight W P : ℤ))
    (by intro P Q; dsimp only; exact_mod_cast xHeight_parallelogram W P Q)

lemma xDegree_apply (P : oddPoints W) : xDegree W P = (xHeight W P : ℤ) := rfl

lemma xDegree_nonneg (P : oddPoints W) : 0 ≤ xDegree W P := by
  change 0 ≤ (xHeight W P : ℤ)
  positivity

lemma xDegree_generic : xDegree W (genericOddPoint W) = 1 := by
  rw [xDegree_apply,xHeight_generic]
  rfl

variable [Fintype K]

def frobPoints : (W.baseChange (FF W)).toAffine.Point →+
    (W.baseChange (FF W)).toAffine.Point :=
  Point.map (W' := W) (S := K) (FiniteField.frobeniusAlgHom K (FF W))

lemma pointNeg_frob (P : (W.baseChange (FF W)).toAffine.Point) :
    pointNeg W (frobPoints W P) = frobPoints W (pointNeg W P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some _ _ _ = Point.some _ _ _
    simp only [Point.some.injEq]
    constructor <;> exact map_pow (negFF W) _ _

lemma frob_odd {P : (W.baseChange (FF W)).toAffine.Point} (hP : P ∈ oddPoints W) :
    frobPoints W P ∈ oddPoints W := by
  change pointNeg W (frobPoints W P) = -(frobPoints W P)
  rw [pointNeg_frob,hP,map_neg]

def frobOdd : AddMonoid.End (oddPoints W) where
  toFun P := ⟨frobPoints W P.val,frob_odd W P.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

lemma frob_xRep (P : (W.baseChange (FF W)).toAffine.Point) (i : Fin 2) :
    (frobPoints W P).xRep i = (P.xRep i)^Fintype.card K := by
  have hq : 0 < Fintype.card K := Fintype.card_pos
  cases P with
  | zero => fin_cases i <;> simp [frobPoints,Point.map,Point.xRep,hq.ne']
  | some x y h => fin_cases i <;> simp [frobPoints,Point.map,Point.xRep]

lemma xHeight_frob (P : oddPoints W) :
    xHeight W (frobOdd W P) = Fintype.card K * xHeight W P := by
  obtain ⟨hc,t,ht,hrep⟩ := repPair_spec W P
  have h := xHeight_eq_of_rep W (frobOdd W P)
    (fun i => repPair W P i ^ Fintype.card K) hc.pow (t^Fintype.card K) (pow_ne_zero _ ht)
    (by intro i; change algebraMap K[X] (FF W) _ = _ * (frobPoints W P.val).xRep i
        rw [map_pow,hrep,frob_xRep,mul_pow])
  rw [h]
  simp only [height,Polynomial.natDegree_pow,Finset.mul_sup₀,xHeight]


lemma xDegree_frob (P : oddPoints W) :
    xDegree W (frobOdd W P) = (Fintype.card K : ℤ) * xDegree W P := by
  simp only [xDegree_apply,xHeight_frob,Nat.cast_mul]

lemma xDegree_frob_generic : xDegree W (frobOdd W (genericOddPoint W)) = Fintype.card K := by
  rw [xDegree_frob,xDegree_generic,mul_one]


lemma xDegree_frob_pow (n : ℕ) (P : oddPoints W) :
    xDegree W ((frobOdd W ^ n) P) = (Fintype.card K : ℤ)^n * xDegree W P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change xDegree W (frobOdd W ((frobOdd W ^ n) P)) = _
    rw [xDegree_frob,ih,pow_succ]
    ring

lemma xDegree_frob_pow_generic (n : ℕ) :
    xDegree W ((frobOdd W ^ n) (genericOddPoint W)) = (Fintype.card K : ℤ)^n := by
  rw [xDegree_frob_pow,xDegree_generic,mul_one]

/-- An unconditional degree discriminant bound on the actual generic Frobenius orbit.
Identifying the degree appearing here with a rational point count remains separate. -/
lemma generic_trace_sq :
    ((xHeight W (genericOddPoint W - frobOdd W (genericOddPoint W)) : ℤ) -
      Fintype.card K - 1)^2 ≤ 4 * (Fintype.card K : ℤ) := by
  exact NT0181Polar.trace_sq_of_quadratic_degree (xDegree W) (xDegree_nonneg W)
    (genericOddPoint W) (frobOdd W (genericOddPoint W)) (Fintype.card K)
    (xHeight W (genericOddPoint W - frobOdd W (genericOddPoint W)))
    (xDegree_generic W) (xDegree_frob_generic W) rfl

end NT0181Generic
end
#print axioms NT0181Generic.negFF_fixed_iff
#print axioms NT0181Generic.odd_point_has_polynomial_x_rep
#print axioms NT0181Generic.xHeight_parallelogram
#print axioms NT0181Generic.xHeight_generic
#print axioms NT0181Generic.xHeight_frob

#print axioms NT0181Generic.xDegree
#print axioms NT0181Generic.generic_trace_sq

#print axioms NT0181Generic.xDegree_frob_pow_generic
end NT0181FinalPart1


section NT0181FinalPart2

/- NT0181: rational-map degree under genuine field substitution. -/
noncomputable section
namespace NT0181RatDegree
variable {K : Type*} [Field K]
def degree (r : RatFunc K) : ℕ := max r.num.natDegree r.denom.natDegree

lemma degree_eq_finrank (r : RatFunc K) :
    degree r = Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) :=
  (RatFunc.finrank_eq_max_natDegree r).symm

lemma map_top_eq_range (e : RatFunc K →ₐ[K] RatFunc K) :
    (⊤ : IntermediateField K (RatFunc K)).map e = e.fieldRange := by
  ext y
  simp only [IntermediateField.mem_map,IntermediateField.mem_top, true_and,
    AlgHom.mem_fieldRange]

lemma range_eq_adjoin (e : RatFunc K →ₐ[K] RatFunc K) :
    e.fieldRange = IntermediateField.adjoin K {e RatFunc.X} := by
  rw [← map_top_eq_range,← RatFunc.adjoin_X,IntermediateField.adjoin_map,Set.image_singleton]

lemma degree_map (e : RatFunc K →ₐ[K] RatFunc K) (r : RatFunc K) :
    degree (e r) = degree r * degree (e RatFunc.X) := by
  have hle : IntermediateField.adjoin K {e r} ≤ e.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨r,rfl⟩)
  have hmap := IntermediateField.relfinrank_map_map
    (IntermediateField.adjoin K {r}) (⊤ : IntermediateField K (RatFunc K)) e
  rw [IntermediateField.adjoin_map,Set.image_singleton,map_top_eq_range,
    IntermediateField.relfinrank_top_right] at hmap
  rw [degree_eq_finrank,degree_eq_finrank,degree_eq_finrank,
    ← IntermediateField.relfinrank_mul_finrank_top hle, hmap,range_eq_adjoin]

lemma degree_eq_zero_iff (r : RatFunc K) : degree r = 0 ↔ ∃ c, r = RatFunc.C c := by
  simpa only [degree,Nat.max_eq_zero_iff] using (RatFunc.eq_C_iff r).symm

lemma degree_pos_iff (r : RatFunc K) : 0 < degree r ↔ Transcendental K r := by
  rw [Nat.pos_iff_ne_zero,ne_eq,degree_eq_zero_iff]
  constructor
  · exact RatFunc.transcendental_of_ne_C r
  · intro hr ⟨c,hc⟩
    apply hr
    rw [hc]
    exact (isAlgebraic_algebraMap (R := K) (A := RatFunc K) (x := c))

end NT0181RatDegree
end
#print axioms NT0181RatDegree.degree_map
end NT0181FinalPart2


section NT0181FinalPart3

/- NT0181 continuation: genuine function-field substitution at a nonconstant point. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181SubstitutionInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181SubstitutionInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181SubstitutionInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181SubstitutionInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181SubstitutionInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181SubstitutionInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181SubstitutionInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181SubstitutionInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181SubstitutionInstance9 : DecidableEq (FF W) := Classical.decEq _

lemma eval_polynomial_at_point (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Equation x y) :
    W.toAffine.polynomial.eval₂ (Polynomial.aeval x : K[X] →ₐ[K] FF W).toRingHom y = 0 := by
  rw [Affine.equation_iff] at h
  simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,
    eval₂_X,eval₂_C]
  change y^2 + Polynomial.aeval x (lin W) * y - Polynomial.aeval x (cub W) = 0
  simp only [lin,cub,map_add,map_mul,map_pow,aeval_X,aeval_C]
  change y^2 + (algebraMap K (FF W) W.a₁ * x +
    algebraMap K (FF W) W.a₃) * y -
    (x^3 + algebraMap K (FF W) W.a₂ * x^2 +
      algebraMap K (FF W) W.a₄ * x + algebraMap K (FF W) W.a₆) = 0
  change y^2 + algebraMap K (FF W) W.a₁ * x * y +
    algebraMap K (FF W) W.a₃ * y = x^3 +
    algebraMap K (FF W) W.a₂ * x^2 + algebraMap K (FF W) W.a₄ * x +
    algebraMap K (FF W) W.a₆ at h
  linear_combination h

def coordAt (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Equation x y) : Coord W →ₐ[K] FF W :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Polynomial.aeval x) y
    (eval_polynomial_at_point W x y h)

@[simp] lemma coordAt_poly (x y : FF W) (h) (p : K[X]) :
    coordAt W x y h (algebraMap K[X] (Coord W) p) = Polynomial.aeval x p := by
  exact AdjoinRoot.liftAlgHom_of ..

@[simp] lemma coordAt_yC (x y : FF W) (h) : coordAt W x y h (yC W) = y := by
  exact AdjoinRoot.liftAlgHom_root ..

lemma norm_eq_mul_neg (z : Coord W) :
    algebraMap K[X] (Coord W) (Algebra.norm K[X] z) = z * coordNeg W z := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [CoordinateRing.norm_smul_basis]
  simp only [Algebra.smul_def,mul_one]
  change algebraMap K[X] (Coord W)
    (p^2 - p*q*(lin W) - q^2*(cub W)) =
    (algebraMap K[X] (Coord W) p + algebraMap K[X] (Coord W) q * yC W) *
      coordNeg W (algebraMap K[X] (Coord W) p + algebraMap K[X] (Coord W) q * yC W)
  simp only [map_add,map_sub,map_mul,map_pow,AlgHom.commutes,coordNeg_yC]
  have hy := yC_equation W
  dsimp only [lin,cub] at hy ⊢
  simp only [map_add,map_mul,map_pow] at hy ⊢
  linear_combination (algebraMap K[X] (Coord W) q)^2 * hy

lemma coordAt_injective (x y : FF W) (h)
    (hx : Transcendental K x) : Function.Injective (coordAt W x y h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hn := congrArg (coordAt W x y h) (norm_eq_mul_neg W z)
  rw [coordAt_poly,map_mul,hz,zero_mul] at hn
  have hn0 : Algebra.norm K[X] z = 0 :=
    (transcendental_iff_injective.mp hx) (hn.trans (map_zero _).symm)
  exact Algebra.norm_eq_zero_iff.mp hn0

/-- Substitution of a genuinely nonconstant point in the elliptic function field. -/
def fieldAt (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Equation x y)
    (hx : Transcendental K x) : FF W →ₐ[K] FF W :=
  IsFractionRing.liftAlgHom (coordAt_injective W x y h hx)

@[simp] lemma fieldAt_coord (x y : FF W) (h) (hx : Transcendental K x) (z : Coord W) :
    fieldAt W x y h hx (algebraMap (Coord W) (FF W) z) = coordAt W x y h z := by
  exact IsFractionRing.lift_algebraMap (coordAt_injective W x y h hx) z

@[simp] lemma fieldAt_genericX (x y : FF W) (h) (hx : Transcendental K x) :
    fieldAt W x y h hx (genericX W) = x := by
  rw [genericX,IsScalarTower.algebraMap_apply K[X] (Coord W) (FF W),
    fieldAt_coord,coordAt_poly,aeval_X]

@[simp] lemma fieldAt_genericY (x y : FF W) (h) (hx : Transcendental K x) :
    fieldAt W x y h hx (genericY W) = y := by
  rw [genericY,fieldAt_coord,coordAt_yC]

lemma fieldAt_genericPoint (x y : FF W) (h) (hx : Transcendental K x) :
    Point.map (W' := W) (S := K) (fieldAt W x y h hx) (genericPoint W) =
      Point.some x y (Affine.equation_iff_nonsingular.mp h) := by
  simp only [genericPoint,Point.map_some,fieldAt_genericX,fieldAt_genericY]

lemma ff_map_poly (e : FF W →ₐ[K] FF W) (p : K[X]) :
    e (algebraMap K[X] (FF W) p) = Polynomial.aeval (e (genericX W)) p := by
  have he : e.toRingHom.comp (algebraMap K[X] (FF W)) =
      (Polynomial.aeval (e (genericX W)) : K[X] →ₐ[K] FF W).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change e (algebraMap K[X] (FF W) (C a)) =
        Polynomial.aeval (e (genericX W)) (C a)
      rw [map_C_FF,AlgHom.commutes,aeval_C]
    · change e (genericX W) = Polynomial.aeval (e (genericX W)) X
      rw [aeval_X]
  exact RingHom.congr_fun he p

lemma ff_hom_ext (e f : FF W →ₐ[K] FF W)
    (hx : e (genericX W) = f (genericX W))
    (hy : e (genericY W) = f (genericY W)) : e = f := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := Coord W)
  intro z
  change e (algebraMap (Coord W) (FF W) z) = f (algebraMap (Coord W) (FF W) z)
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  simp only [Algebra.smul_def,mul_one,map_add,map_mul,map_poly_FF]
  change e (algebraMap K[X] (FF W) p) +
      e (algebraMap K[X] (FF W) q) * e (genericY W) =
    f (algebraMap K[X] (FF W) p) + f (algebraMap K[X] (FF W) q) * f (genericY W)
  rw [ff_map_poly,ff_map_poly,ff_map_poly,ff_map_poly,hx,hy]

lemma negFF_genericY : negFF W (genericY W) =
    -genericY W - algebraMap K (FF W) W.a₁ * genericX W -
      algebraMap K (FF W) W.a₃ := by
  simp only [genericY,negFF_coord,coordNeg_yC,map_sub,map_neg,map_poly_FF,
    lin,map_add,map_mul,map_C_FF,genericX]
  ring

lemma fieldAt_neg (x y : FF W) (h) (hx : Transcendental K x)
    (hodd : Point.some x y (Affine.equation_iff_nonsingular.mp h) ∈ oddPoints W)
    (z : FF W) :
    negFF W (fieldAt W x y h hx z) = fieldAt W x y h hx (negFF W z) := by
  have hp := hodd
  change pointNeg W (Point.some x y _) = -(Point.some x y _) at hp
  simp only [pointNeg,Point.map_some,Point.neg_some,Point.some.injEq] at hp
  have he : (negFFBase W).comp (fieldAt W x y h hx) =
      (fieldAt W x y h hx).comp (negFFBase W) := by
    apply ff_hom_ext W
    · change negFF W (fieldAt W x y h hx (genericX W)) =
        fieldAt W x y h hx (negFF W (genericX W))
      rw [fieldAt_genericX,show negFF W (genericX W) = genericX W from negFF_poly W X,
        fieldAt_genericX]
      exact hp.1
    · change negFF W (fieldAt W x y h hx (genericY W)) =
        fieldAt W x y h hx (negFF W (genericY W))
      rw [fieldAt_genericY,negFF_genericY]
      simp only [map_sub,map_neg,map_mul,AlgHom.commutes,fieldAt_genericX,fieldAt_genericY]
      exact hp.2
  exact congrArg (fun e : FF W →ₐ[K] FF W => e z) he

lemma xHeight_eq_ratDegree (P : oddPoints W) (x y : FF W)
    (h : (W.baseChange (FF W)).toAffine.Nonsingular x y)
    (hP : P.val = Point.some x y h) (r : RatFunc K)
    (hr : algebraMap (RatFunc K) (FF W) r = x) :
    xHeight W P = NT0181RatDegree.degree r := by
  let t := algebraMap K[X] (FF W) r.denom
  have ht : t ≠ 0 := by
    simpa only [t,map_zero] using (FaithfulSMul.algebraMap_injective K[X] (FF W)).ne
      (RatFunc.denom_ne_zero r)
  have hn := congrArg (algebraMap (RatFunc K) (FF W)) (RatFunc.num_div_denom r)
  simp only [map_div₀,← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)] at hn
  rw [hr] at hn
  have hh := xHeight_eq_of_rep W P ![r.num,r.denom]
    (RatFunc.isCoprime_num_denom r) t ht (by
      intro i
      rw [hP]
      fin_cases i
      · simpa only [Point.xRep_some,Matrix.cons_val_zero,mul_comm] using (div_eq_iff ht).mp hn
      · simp [t])
  simpa only [height_pair,NT0181RatDegree.degree] using hh

section EquivariantMap
variable (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z))

private def ratImage (r : RatFunc K) : RatFunc K :=
  Classical.choose ((negFF_fixed_iff W (e (algebraMap (RatFunc K) (FF W) r))).mp
    (by rw [he,negFF_ratFunc]))

private lemma ratImage_spec (r : RatFunc K) :
    algebraMap (RatFunc K) (FF W) (ratImage W e he r) =
      e (algebraMap (RatFunc K) (FF W) r) := by
  exact Classical.choose_spec
    ((negFF_fixed_iff W (e (algebraMap (RatFunc K) (FF W) r))).mp
      (by rw [he,negFF_ratFunc]))

lemma map_rat_C (c : K) : algebraMap (RatFunc K) (FF W) (RatFunc.C c) =
    algebraMap K (FF W) c := by
  rw [← RatFunc.algebraMap_C,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W),map_C_FF]

/-- Restriction of a negation-equivariant field map to the rational x-line. -/
def rationalMap : RatFunc K →ₐ[K] RatFunc K where
  toFun := ratImage W e he
  map_zero' := by
    apply (algebraMap (RatFunc K) (FF W)).injective
    simp only [ratImage_spec,map_zero]
  map_one' := by
    apply (algebraMap (RatFunc K) (FF W)).injective
    simp only [ratImage_spec,map_one]
  map_add' r s := by
    apply (algebraMap (RatFunc K) (FF W)).injective
    simp only [ratImage_spec,map_add]
  map_mul' r s := by
    apply (algebraMap (RatFunc K) (FF W)).injective
    simp only [ratImage_spec,map_mul]
  commutes' c := by
    apply (algebraMap (RatFunc K) (FF W)).injective
    change algebraMap (RatFunc K) (FF W) (ratImage W e he (RatFunc.C c)) =
      algebraMap (RatFunc K) (FF W) (RatFunc.C c)
    rw [ratImage_spec,map_rat_C,AlgHom.commutes]

lemma rationalMap_spec (r : RatFunc K) :
    algebraMap (RatFunc K) (FF W) (rationalMap W e he r) =
      e (algebraMap (RatFunc K) (FF W) r) := ratImage_spec W e he r

include he in
lemma pointMap_odd (P : (W.baseChange (FF W)).toAffine.Point)
    (hP : P ∈ oddPoints W) :
    Point.map (W' := W) (S := K) e P ∈ oddPoints W := by
  have hcomm : pointNeg W (Point.map (W' := W) (S := K) e P) =
      Point.map (W' := W) (S := K) e (pointNeg W P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Point.some _ _ _ = Point.some _ _ _
      simp only [Point.some.injEq]
      exact ⟨he x,he y⟩
  change pointNeg W (Point.map (W' := W) (S := K) e P) =
    -(Point.map (W' := W) (S := K) e P)
  rw [hcomm,hP,map_neg]

def oddMap : AddMonoid.End (oddPoints W) where
  toFun P := ⟨Point.map (W' := W) (S := K) e P.val,pointMap_odd W e he P.val P.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

lemma xHeight_oddMap (P : oddPoints W) :
    xHeight W (oddMap W e he P) =
      xHeight W P * NT0181RatDegree.degree (rationalMap W e he RatFunc.X) := by
  rcases P with ⟨P,hP⟩
  cases P with
  | zero => simp only [show (⟨Point.zero,hP⟩ : oddPoints W) = 0 from rfl,map_zero,
      xHeight_zero,zero_mul]
  | some x y h =>
    have hx : negFF W x = x := by
      have hp := hP
      change pointNeg W (Point.some x y h) = -(Point.some x y h) at hp
      simp only [pointNeg,Point.map_some,Point.neg_some,Point.some.injEq] at hp
      exact hp.1
    obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hx
    have h0 := xHeight_eq_ratDegree W ⟨Point.some x y h,hP⟩ x y h rfl r hr
    have h1 := xHeight_eq_ratDegree W (oddMap W e he ⟨Point.some x y h,hP⟩)
      (e x) (e y) _ rfl (rationalMap W e he r) (by rw [rationalMap_spec,hr])
    rw [h1,h0,NT0181RatDegree.degree_map]

lemma rationalMap_X_degree :
    NT0181RatDegree.degree (rationalMap W e he RatFunc.X) =
      xHeight W (oddMap W e he (genericOddPoint W)) := by
  rw [xHeight_oddMap,xHeight_generic,one_mul]

lemma xDegree_oddMap (P : oddPoints W) :
    xDegree W (oddMap W e he P) =
      xDegree W P * xDegree W (oddMap W e he (genericOddPoint W)) := by
  simp only [xDegree_apply,xHeight_oddMap,← rationalMap_X_degree W e he,Nat.cast_mul]

end EquivariantMap

/-- A positive-height odd point supplies an actual embedding by substitution. -/
lemma exists_oddMap_generic (P : oddPoints W) (hP : 0 < xHeight W P) :
    ∃ (e : FF W →ₐ[K] FF W)
      (he : ∀ z, negFF W (e z) = e (negFF W z)),
      oddMap W e he (genericOddPoint W) = P := by
  rcases P with ⟨P,hodd⟩
  cases P with
  | zero =>
    have hh : xHeight W (⟨Point.zero,hodd⟩ : oddPoints W) = 0 := xHeight_zero W
    omega
  | some x y h =>
    have hx : negFF W x = x := by
      have hp := hodd
      change pointNeg W (Point.some x y h) = -(Point.some x y h) at hp
      simp only [pointNeg,Point.map_some,Point.neg_some,Point.some.injEq] at hp
      exact hp.1
    obtain ⟨r,hr⟩ := (negFF_fixed_iff W x).mp hx
    have hd := xHeight_eq_ratDegree W ⟨Point.some x y h,hodd⟩ x y h rfl r hr
    have hrt : Transcendental K r := (NT0181RatDegree.degree_pos_iff r).mp (hd ▸ hP)
    letI : IsScalarTower K (RatFunc K) (FF W) := IsScalarTower.of_algebraMap_eq fun c =>
      (map_rat_C W c).symm
    have hxt : Transcendental K x := by
      rw [← hr]
      exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) (FF W)).injective).mpr hrt
    let he := fieldAt_neg W x y (Affine.equation_iff_nonsingular.mpr h) hxt hodd
    refine ⟨fieldAt W x y (Affine.equation_iff_nonsingular.mpr h) hxt,he,?_⟩
    apply Subtype.ext
    exact fieldAt_genericPoint W x y (Affine.equation_iff_nonsingular.mpr h) hxt

variable [Fintype K]
lemma oddMap_frob (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) (P : oddPoints W) :
    oddMap W e he (frobOdd W P) = frobOdd W (oddMap W e he P) := by
  apply Subtype.ext
  change Point.map (W' := W) (S := K) e (frobPoints W P.val) =
    frobPoints W (Point.map (W' := W) (S := K) e P.val)
  rcases P with ⟨P,hP⟩
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some _ _ _ = Point.some _ _ _
    simp only [Point.some.injEq]
    exact ⟨map_pow e x _,map_pow e y _⟩

end NT0181Generic
end
#print axioms NT0181Generic.fieldAt
#print axioms NT0181Generic.fieldAt_genericPoint

#print axioms NT0181Generic.xDegree_oddMap

#print axioms NT0181Generic.exists_oddMap_generic
end NT0181FinalPart3


section NT0181FinalPart4

/- NT0181: algebra of a nonnegative multiplicative integral quadratic form.
Trace/polarization calculations adapted inline from the verified NT0180 reduction.
Here the degree-zero radical is retained; positive definiteness is not assumed. -/
noncomputable section
namespace NT0181SemiNorm

lemma polar_eq_zero_of_map_eq_zero {M : Type*} [AddCommGroup M]
    (Q : QuadraticForm ℤ M) (hQ : ∀ x, 0 ≤ Q x) {x : M} (hx : Q x = 0) (y : M) :
    QuadraticMap.polar Q x y = 0 := by
  let b := QuadraticMap.polar Q x y
  by_contra hb
  have hb0 : b ≠ 0 := hb
  have hb1 : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb0; omega
  have hh := hQ ((-b*(Q y+1)) • x + y)
  rw [QuadraticMap.map_add (Q : M → ℤ),Q.map_smul,Q.polar_smul_left,hx] at hh
  simp only [smul_eq_mul,mul_zero,zero_add] at hh
  change 0 ≤ Q y + (-b * (Q y+1))*b at hh
  nlinarith [hQ y]

lemma map_add_of_map_eq_zero {M : Type*} [AddCommGroup M]
    (Q : QuadraticForm ℤ M) (hQ : ∀ x, 0 ≤ Q x) {x : M} (hx : Q x = 0) (y : M) :
    Q (x+y) = Q y := by
  rw [QuadraticMap.map_add (Q : M → ℤ),hx,polar_eq_zero_of_map_eq_zero Q hQ hx]
  ring

structure SemiDegreeNorm (R : Type*) [CommRing R] where
  Q : QuadraticForm ℤ R
  nonneg : ∀ x, 0 ≤ Q x
  one : Q 1 = 1
  mul : ∀ x y, Q (x*y) = Q x * Q y

namespace SemiDegreeNorm
variable {R : Type*} [CommRing R] (D : SemiDegreeNorm R)

noncomputable def trace : R →+ ℤ where
  toFun x := QuadraticMap.polar D.Q x 1
  map_zero' := by simp
  map_add' x y := by simp

lemma trace_apply (x : R) : D.trace x = D.Q (x + 1) - D.Q x - 1 := by
  simp [trace, QuadraticMap.polar, D.one]

lemma Q_add (x y : R) :
    D.Q (x + y) = D.Q x + D.Q y + QuadraticMap.polar D.Q x y := by
  simp [QuadraticMap.polar]

lemma Q_sub (x y : R) :
    D.Q (x - y) = D.Q x + D.Q y - QuadraticMap.polar D.Q x y := by
  rw [sub_eq_add_neg, D.Q_add, D.Q.map_neg, QuadraticMap.polar_neg_right]
  ring

lemma Q_zsmul (n : ℤ) (x : R) : D.Q (n • x) = n ^ 2 * D.Q x := by
  rw [D.Q.map_smul]
  simp [pow_two]

@[simp] lemma trace_one : D.trace 1 = 2 := by
  simp [trace, QuadraticMap.polar_self, D.one]

lemma polar_mul_left (x y z : R) :
    QuadraticMap.polar D.Q (x * y) (x * z) =
      D.Q x * QuadraticMap.polar D.Q y z := by
  simp only [QuadraticMap.polar, ← mul_add, D.mul]
  ring

lemma trace_sq (x : R) : D.trace (x ^ 2) = (D.trace x) ^ 2 - 2 * D.Q x := by
  have h1 : D.Q (x ^ 2) = D.Q x ^ 2 := by simp [pow_two, D.mul]
  have h2 : D.Q (x + 1) = D.Q x + 1 + D.trace x := by
    rw [D.trace_apply]; ring
  have h3 : D.Q (x - 1) = D.Q x + 1 - D.trace x := by
    simpa [trace, D.one] using D.Q_sub x 1
  have h4 : (x + 1) * (x - 1) = x ^ 2 - 1 := by noncomm_ring
  have h := D.mul (x + 1) (x - 1)
  rw [h4, D.Q_sub, h1, D.one, h2, h3] at h
  change D.Q x ^ 2 + 1 - D.trace (x ^ 2) =
    (D.Q x + 1 + D.trace x) * (D.Q x + 1 - D.trace x) at h
  nlinarith [h]

/-- Positivity of the degree of `[tr x] - [2]x` gives Hasse's inequality. -/
lemma trace_sq_le (x : R) : D.trace x ^ 2 ≤ 4 * D.Q x := by
  have h := D.nonneg ((D.trace x) • (1 : R) - (2 : ℤ) • x)
  rw [D.Q_sub, D.Q_zsmul, D.Q_zsmul, D.one,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right] at h
  have hs : QuadraticMap.polar D.Q 1 x = D.trace x := by
    rw [QuadraticMap.polar_comm]
    rfl
  rw [hs] at h
  simp only [smul_eq_mul] at h
  nlinarith [h]

lemma characteristic_degree_zero (x : R) :
    D.Q (x^2 - D.trace x • x + D.Q x • (1 : R)) = 0 := by
  let t := D.trace x
  let q := D.Q x
  have hxx : QuadraticMap.polar D.Q (x ^ 2) x = q * t := by
    have h := D.polar_mul_left x x 1
    simpa [pow_two, q, t, trace] using h
  have hsq : D.Q (x ^ 2) = q ^ 2 := by simp [pow_two, D.mul, q]
  have htr : QuadraticMap.polar D.Q (x ^ 2) 1 = t ^ 2 - 2 * q :=
    D.trace_sq x
  have hdiag : QuadraticMap.polar D.Q x 1 = t := rfl
  have hz : D.Q (x ^ 2 - t • x + q • (1 : R)) = 0 := by
    rw [D.Q_add, D.Q_sub, D.Q_zsmul, D.Q_zsmul, D.one]
    simp only [QuadraticMap.polar_smul_right, QuadraticMap.polar_sub_left,
      QuadraticMap.polar_smul_left, hxx, hsq, htr, hdiag, smul_eq_mul]
    dsimp [q]
    ring
  simpa [t,q] using hz

@[simp] lemma Q_pow (x : R) (n : ℕ) : D.Q (x^n) = D.Q x ^ n := by
  induction n with
  | zero => simp [D.one]
  | succ n hn => rw [pow_succ,D.mul,hn,pow_succ]

lemma degree_one_sub_pow (x : R) (n : ℕ) :
    D.Q (1-x^n) = 1 + D.Q x ^ n - D.trace (x^n) := by
  rw [D.Q_sub,D.one,D.Q_pow,QuadraticMap.polar_comm]
  rfl

lemma trace_eq_zero_of_Q_eq_zero {x : R} (hx : D.Q x = 0) : D.trace x = 0 :=
  polar_eq_zero_of_map_eq_zero D.Q D.nonneg hx 1

lemma trace_pow_recurrence (x : R) (n : ℕ) :
    D.trace (x^(n+2)) = D.trace x * D.trace (x^(n+1)) -
      D.Q x * D.trace (x^n) := by
  have hz : D.Q (x^n * (x^2 - D.trace x • x + D.Q x • (1 : R))) = 0 := by
    rw [D.mul,D.characteristic_degree_zero,mul_zero]
  have ht := D.trace_eq_zero_of_Q_eq_zero hz
  have hs : x^n * (x^2 - D.trace x • x + D.Q x • (1 : R)) =
      x^(n+2) - D.trace x • x^(n+1) + D.Q x • x^n := by
    simp only [zsmul_eq_mul]
    ring
  rw [hs,map_add,map_sub,map_zsmul,map_zsmul] at ht
  simp only [smul_eq_mul] at ht
  linarith

end SemiDegreeNorm
end NT0181SemiNorm
end
#print axioms NT0181SemiNorm.polar_eq_zero_of_map_eq_zero
#print axioms NT0181SemiNorm.SemiDegreeNorm.trace_pow_recurrence
end NT0181FinalPart4


section NT0181FinalPart5

/- NT0181: the actual Frobenius-polynomial action and its coordinate degree norm. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] [Fintype K]
local instance nt0181OrbitDegreeInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181OrbitDegreeInstance2 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181OrbitDegreeInstance3 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181OrbitDegreeInstance4 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181OrbitDegreeInstance5 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181OrbitDegreeInstance6 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181OrbitDegreeInstance7 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181OrbitDegreeInstance8 : DecidableEq (FF W) := Classical.decEq _

/-- Evaluation of integral polynomials at the genuine point Frobenius. -/
def polyAction : ℤ[X] →+* AddMonoid.End (oddPoints W) :=
  (Polynomial.aeval (frobOdd W) : ℤ[X] →ₐ[ℤ] AddMonoid.End (oddPoints W)).toRingHom

lemma polyAction_monomial_apply (n : ℕ) (z : ℤ) (P : oddPoints W) :
    polyAction W (Polynomial.monomial n z) P = z • ((frobOdd W ^ n) P) := by
  simp only [polyAction,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_monomial]
  rfl

lemma oddMap_frob_pow (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) (n : ℕ) (P : oddPoints W) :
    oddMap W e he ((frobOdd W ^ n) P) = (frobOdd W ^ n) (oddMap W e he P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change oddMap W e he (frobOdd W ((frobOdd W ^ n) P)) =
      frobOdd W ((frobOdd W ^ n) (oddMap W e he P))
    rw [oddMap_frob,ih]

lemma oddMap_polyAction (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) (f : ℤ[X]) (P : oddPoints W) :
    oddMap W e he (polyAction W f P) = polyAction W f (oddMap W e he P) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    change oddMap W e he (polyAction W f P + polyAction W g P) =
      polyAction W f (oddMap W e he P) + polyAction W g (oddMap W e he P)
    rw [map_add,hf,hg]
  | monomial n z =>
    rw [polyAction_monomial_apply,polyAction_monomial_apply,map_zsmul,oddMap_frob_pow]

lemma polyAction_degree_zero (P : oddPoints W) (hP : xDegree W P = 0) (f : ℤ[X]) :
    xDegree W (polyAction W f P) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,AddMonoidHom.add_apply,
      NT0181SemiNorm.map_add_of_map_eq_zero (xDegree W) (xDegree_nonneg W) hf,hg]
  | monomial n z =>
    rw [polyAction_monomial_apply,(xDegree W).map_smul,xDegree_frob_pow,hP]
    simp

def polyPoint : ℤ[X] →+ oddPoints W where
  toFun f := polyAction W f (genericOddPoint W)
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

lemma polyPoint_mul (f g : ℤ[X]) :
    polyPoint W (f*g) = polyAction W f (polyPoint W g) := by
  change polyAction W (f*g) (genericOddPoint W) = _
  rw [map_mul]
  rfl

lemma polyPoint_one : polyPoint W 1 = genericOddPoint W := by
  change polyAction W 1 (genericOddPoint W) = _
  rw [map_one]
  rfl

lemma polyPoint_X_pow (n : ℕ) :
    polyPoint W (Polynomial.X^n) = (frobOdd W ^ n) (genericOddPoint W) := by
  change (Polynomial.aeval (frobOdd W)) (Polynomial.X^n) (genericOddPoint W) = _
  rw [map_pow,aeval_X]

lemma polyPoint_one_sub_X_pow (n : ℕ) :
    polyPoint W (1-Polynomial.X^n) =
      genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W) := by
  rw [map_sub,polyPoint_one,polyPoint_X_pow]

def polyDegree : QuadraticForm ℤ ℤ[X] :=
  (xDegree W).comp (polyPoint W).toIntLinearMap

lemma polyDegree_apply (f : ℤ[X]) : polyDegree W f = xDegree W (polyPoint W f) := rfl

lemma polyDegree_nonneg (f : ℤ[X]) : 0 ≤ polyDegree W f := xDegree_nonneg W _

lemma polyDegree_one : polyDegree W 1 = 1 := by
  rw [polyDegree_apply,polyPoint_one,xDegree_generic]

lemma polyDegree_X : polyDegree W Polynomial.X = Fintype.card K := by
  rw [polyDegree_apply,show Polynomial.X = Polynomial.X^1 by rw [pow_one],
    polyPoint_X_pow,pow_one,xDegree_frob_generic]

lemma polyDegree_mul (f g : ℤ[X]) :
    polyDegree W (f*g) = polyDegree W f * polyDegree W g := by
  rw [polyDegree_apply,polyPoint_mul,polyDegree_apply,polyDegree_apply]
  by_cases hg : xDegree W (polyPoint W g) = 0
  · rw [polyAction_degree_zero W _ hg,hg,mul_zero]
  · have hp : 0 < xHeight W (polyPoint W g) := by
      change (xHeight W (polyPoint W g) : ℤ) ≠ 0 at hg
      exact Nat.pos_of_ne_zero (fun hz => hg (by rw [hz]; rfl))
    obtain ⟨e,he,hgen⟩ := exists_oddMap_generic W (polyPoint W g) hp
    have hs := xDegree_oddMap W e he (polyPoint W f)
    change xDegree W (oddMap W e he (polyAction W f (genericOddPoint W))) = _ at hs
    rw [oddMap_polyAction,hgen] at hs
    exact hs

/-- The degree norm comes from the actual Frobenius action, retaining its radical. -/
def polyDegreeNorm : NT0181SemiNorm.SemiDegreeNorm ℤ[X] where
  Q := polyDegree W
  nonneg := polyDegree_nonneg W
  one := polyDegree_one W
  mul := polyDegree_mul W

/-- Trace of the n-th actual Frobenius, extracted from the coordinate degree form. -/
def degreeTrace (n : ℕ) : ℤ := (polyDegreeNorm W).trace (Polynomial.X^n)

lemma degreeTrace_zero : degreeTrace W 0 = 2 := by
  simp only [degreeTrace,pow_zero,NT0181SemiNorm.SemiDegreeNorm.trace_one]

lemma degreeTrace_recurrence (n : ℕ) :
    degreeTrace W (n+2) = degreeTrace W 1 * degreeTrace W (n+1) -
      (Fintype.card K : ℤ) * degreeTrace W n := by
  have h := (polyDegreeNorm W).trace_pow_recurrence Polynomial.X n
  change (polyDegreeNorm W).trace (Polynomial.X^(n+2)) =
    (polyDegreeNorm W).trace (Polynomial.X^1) * _ - _
  simpa only [pow_one,show (polyDegreeNorm W).Q Polynomial.X = Fintype.card K from
    polyDegree_X W] using h

lemma degree_one_sub_frob_pow (n : ℕ) :
    xDegree W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) =
      (Fintype.card K : ℤ)^n + 1 - degreeTrace W n := by
  have h := (polyDegreeNorm W).degree_one_sub_pow Polynomial.X n
  change polyDegree W (1-Polynomial.X^n) =
    1 + polyDegree W Polynomial.X ^ n - degreeTrace W n at h
  rw [polyDegree_X,polyDegree_apply,polyPoint_one_sub_X_pow] at h
  linarith

lemma degreeTrace_one :
    degreeTrace W 1 = (Fintype.card K : ℤ) + 1 -
      xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) := by
  have h := degree_one_sub_frob_pow W 1
  rw [pow_one,pow_one] at h
  linarith

end NT0181Generic
end
#print axioms NT0181Generic.polyDegree_mul
#print axioms NT0181Generic.degreeTrace_recurrence
#print axioms NT0181Generic.degree_one_sub_frob_pow
end NT0181FinalPart5


section NT0181FinalPart6

/- NT0181: identify the genuine function-field pullback degree with x-height.
The field-range tower comparison is adapted inline from NT0190FieldRangeDegree. -/
noncomputable section
namespace NT0181FieldDegree
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma range_degree_eq_relfinrank (e : F →ₐ[K] F) (S : IntermediateField K F)
    (hmap : S.map e ≤ S) [FiniteDimensional S F] :
    Module.finrank e.fieldRange F = IntermediateField.relfinrank (S.map e) S := by
  let T := S.map e
  let J := e.fieldRange
  letI : Algebra T S := (IntermediateField.inclusion hmap).toAlgebra
  letI : IsScalarTower T S F := IsScalarTower.of_algebraMap_eq' rfl
  have hTJ : T ≤ J := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨x,hxy⟩
  letI : Algebra T J := (IntermediateField.inclusion hTJ).toAlgebra
  letI : IsScalarTower T J F := IsScalarTower.of_algebraMap_eq' rfl
  let eS : S ≃+* T := (IntermediateField.equivMap S e).toRingEquiv
  let eF : F ≃+* J := (AlgEquiv.ofInjective e e.injective).toRingEquiv
  have hsq : (algebraMap T J).comp eS.toRingHom =
      eF.toRingHom.comp (algebraMap S F) := by
    ext x
    rfl
  have hdeg : Module.finrank S F = Module.finrank T J :=
    Algebra.finrank_eq_of_equiv_equiv eS eF hsq
  have hpos : 0 < Module.finrank S F := Module.finrank_pos
  have h1 := Module.finrank_mul_finrank T J F
  have h2 := Module.finrank_mul_finrank T S F
  rw [IntermediateField.relfinrank_eq_finrank_of_le hmap]
  change Module.finrank J F = Module.finrank T S
  apply mul_left_cancel₀ (Nat.ne_of_gt hpos)
  rw [← hdeg] at h1
  exact h1.trans (by simpa only [mul_comm] using h2.symm)
end NT0181FieldDegree
end

set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181FieldDegreeInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181FieldDegreeInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181FieldDegreeInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181FieldDegreeInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181FieldDegreeInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181FieldDegreeInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181FieldDegreeInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181FieldDegreeInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181FieldDegreeInstance9 : DecidableEq (FF W) := Classical.decEq _


/-- The canonical rational x-line embedded as a K-algebra. -/
def ratEmbedding : RatFunc K →ₐ[K] FF W where
  __ := algebraMap (RatFunc K) (FF W)
  commutes' c := map_rat_C W c

def rationalSubfield : IntermediateField K (FF W) := (ratEmbedding W).fieldRange

lemma rationalSubfield_finrank : Module.finrank (rationalSubfield W) (FF W) = 2 := by
  let e : RatFunc K ≃+* rationalSubfield W :=
    (AlgEquiv.ofInjective (ratEmbedding W) (ratEmbedding W).injective).toRingEquiv
  have hs : (algebraMap (rationalSubfield W) (FF W)).comp e.toRingHom =
      (RingEquiv.refl (FF W)).toRingHom.comp (algebraMap (RatFunc K) (FF W)) := by
    ext r
    rfl
  have h := Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl (FF W)) hs
  exact h.symm.trans (finrank_FF W)

lemma rationalSubfield_map_le (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) :
    (rationalSubfield W).map e ≤ rationalSubfield W := by
  rintro y ⟨z,⟨r,hr⟩,hz⟩
  refine ⟨rationalMap W e he r,?_⟩
  change algebraMap (RatFunc K) (FF W) _ = y
  rw [rationalMap_spec]
  change ratEmbedding W r = z at hr
  rw [show algebraMap (RatFunc K) (FF W) r = z from hr]
  exact hz

lemma rationalSubfield_map_eq (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) :
    (rationalSubfield W).map e =
      (rationalMap W e he).fieldRange.map (ratEmbedding W) := by
  ext y
  constructor
  · rintro ⟨z,⟨r,hr⟩,hz⟩
    refine ⟨rationalMap W e he r,⟨r,rfl⟩,?_⟩
    change algebraMap (RatFunc K) (FF W) _ = y
    rw [rationalMap_spec]
    change ratEmbedding W r = z at hr
    rw [show algebraMap (RatFunc K) (FF W) r = z from hr]
    exact hz
  · rintro ⟨r,⟨s,hs⟩,hr⟩
    refine ⟨ratEmbedding W s,⟨s,rfl⟩,?_⟩
    change e (algebraMap (RatFunc K) (FF W) s) = y
    change rationalMap W e he s = r at hs
    rw [← rationalMap_spec W e he s,hs]
    exact hr

lemma functionField_degree_eq_xHeight (e : FF W →ₐ[K] FF W)
    (he : ∀ z, negFF W (e z) = e (negFF W z)) :
    Module.finrank e.fieldRange (FF W) =
      xHeight W (oddMap W e he (genericOddPoint W)) := by
  letI : FiniteDimensional (rationalSubfield W) (FF W) :=
    Module.finite_of_finrank_pos (by rw [rationalSubfield_finrank W]; decide)
  rw [NT0181FieldDegree.range_degree_eq_relfinrank e (rationalSubfield W)
    (rationalSubfield_map_le W e he),rationalSubfield_map_eq W e he]
  have htop : (⊤ : IntermediateField K (RatFunc K)).map (ratEmbedding W) =
      rationalSubfield W := by
    ext y
    simp only [IntermediateField.mem_map,IntermediateField.mem_top,true_and,
      rationalSubfield,AlgHom.mem_fieldRange]
  rw [← htop,IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_top_right,NT0181RatDegree.range_eq_adjoin,
    ← NT0181RatDegree.degree_eq_finrank,rationalMap_X_degree]

end NT0181Generic
end
#print axioms NT0181Generic.functionField_degree_eq_xHeight
end NT0181FinalPart6


section NT0181FinalPart7

/-!
NT0181 checked partial artifact, 2026-10-24.
This file does not prove the unconditional Bench target `thm_2_4`.
It proves all its conclusions given the explicitly named arithmetic obligations
`CurveHasseBound` and `CurveExtensionCountFormula`, and proves the genuine
Frobenius fixed-point/kernel identification unconditionally.

The authority definitions and target conclusion were copied from
`Bench/hard_unproved/GTM106Arith_Ch5_P143.lean`; all proof code here was developed
for NT0181. There are no imports of Bench, solutions, Common, or scratch files.
-/


namespace GTM106Arith_Ch5_P143


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ### Smooth projective varieties and their zeta functions -/

/-- Shell: a **smooth projective variety `V/𝔽_q`** of dimension `N`, recorded by its
sequence of point counts `pointCount n = #V(𝔽_{q^n})` over the degree-`n` extension
(`n ≥ 1`) and its dimension.  This is exactly the arithmetic data on which the
zeta function and the Weil conjectures depend.

FIDELITY: Mathlib has no general projective varieties over `𝔽_q`; the only datum
the chapter uses about `V` is the family `(#V(𝔽_{q^n}))_{n≥1}`, which we carry
directly, together with `dim = N`. -/
structure SmoothProjVariety (q : ℕ) where
  /-- The base field cardinality is `q`. -/
  baseCard : ℕ := q
  /-- Dimension `N` of `V`. -/
  dim : ℕ
  /-- `pointCount n = #V(𝔽_{q^n})`. -/
  pointCount : ℕ → ℕ

/-- The inner series `∑_{n≥1} #V(𝔽_{q^n}) · Tⁿ/n  ∈ ℚ⟦T⟧`, i.e. `log Z(V/𝔽_q;T)`.
This is the series of which the zeta function is the formal exponential. -/
noncomputable def logZetaSeries {q : ℕ} (V : SmoothProjVariety q) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (V.pointCount n : ℚ) / n

/-- **Definition (V §2).** The *zeta function* of `V/𝔽_q` is the power series

`Z(V/𝔽_q;T) = exp(∑_{n≥1} #V(𝔽_{q^n}) Tⁿ/n) ∈ ℚ⟦T⟧`.

A power series `Z ∈ ℚ⟦T⟧` *is* the zeta function of `V` exactly when it has
constant term `1` and satisfies the differential equation `Z' = Z · L'`, where
`L = logZetaSeries V`; this is the formal statement of `Z = exp(L)`. -/
def IsZetaFunction {q : ℕ} (V : SmoothProjVariety q) (Z : ℚ⟦X⟧) : Prop :=
  PowerSeries.constantCoeff Z = 1 ∧
    Z.derivativeFun = Z * (logZetaSeries V).derivativeFun

/-! Verified downstream reductions for NT0181. No arithmetic result is assumed as an axiom. -/

set_option maxHeartbeats 1000000

private noncomputable def numerator (q : ℕ) (a : ℤ) : Polynomial ℚ :=
  1 - Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (q : ℚ) * Polynomial.X ^ 2

private noncomputable def denominator (q : ℕ) : Polynomial ℚ :=
  (1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)

lemma denominator_ne_zero (q : ℕ) : denominator q ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  simp [denominator] at h0

lemma rational_function_equation (q : ℕ) (hq : q ≠ 0) (a : ℤ) :
    (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹) (numerator q a)) /
      (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹) (denominator q)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (numerator q a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (denominator q) := by
  have hq' : (RatFunc.C (q : ℚ) : RatFunc ℚ) ≠ 0 := by
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    simpa only [map_zero] using (RatFunc.C_injective (K := ℚ)).ne hqQ
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hd := RatFunc.algebraMap_ne_zero (denominator_ne_zero q)
  simp only [denominator, map_mul, map_sub, map_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X] at hd
  have hgeneral {k : Type} [Field k] (A Q x : k) (hQ : Q ≠ 0) (hx : x ≠ 0)
      (hD : (1 - x) * (1 - Q * x) ≠ 0) :
      (1 - A * (Q * x)⁻¹ + Q * ((Q * x)⁻¹) ^ 2) /
        ((1 - (Q * x)⁻¹) * (1 - Q * (Q * x)⁻¹)) =
        (1 - A * x + Q * x ^ 2) / ((1 - x) * (1 - Q * x)) := by
    have hN : 1 - A * (Q * x)⁻¹ + Q * ((Q * x)⁻¹) ^ 2 =
        (1 - A * x + Q * x ^ 2) / (Q * x ^ 2) := by
      field_simp
      <;> ring
    have hD' : (1 - (Q * x)⁻¹) * (1 - Q * (Q * x)⁻¹) =
        ((1 - x) * (1 - Q * x)) / (Q * x ^ 2) := by
      field_simp
      <;> ring
    rw [hN, hD', div_div_div_cancel_right₀ (mul_ne_zero hQ (pow_ne_zero _ hx))]
  simp only [numerator, denominator, map_add, map_sub, map_one, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    RatFunc.algebraMap_eq_C]
  simpa only [map_natCast, map_intCast] using hgeneral (RatFunc.C (a : ℚ)) _ _ hq' hX hd

lemma laurent_bridge (q : ℕ) (a : ℤ) (Z : ℚ⟦X⟧)
    (h : (denominator q : ℚ⟦X⟧) * Z = (numerator q a : ℚ⟦X⟧)) :
    (HahnSeries.ofPowerSeries ℤ ℚ) Z =
      ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (numerator q a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (denominator q) : RatFunc ℚ) :
        LaurentSeries ℚ) := by
  have hd : (algebraMap (Polynomial ℚ) (LaurentSeries ℚ) (denominator q)) ≠ 0 :=
    by simpa only [map_zero] using
      (Polynomial.algebraMap_hahnSeries_injective (Γ := ℤ)).ne (denominator_ne_zero q)
  rw [RatFunc.algebraMap_apply_div]
  apply (eq_div_iff hd).mpr
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) h
  simpa only [map_mul, Polynomial.algebraMap_hahnSeries_apply, mul_comm] using hm

section FormalODE
variable {K : Type*} [Field K] [CharZero K]

lemma derivative_map (f : ℚ⟦X⟧) (e : ℚ →+* K) :
    (PowerSeries.map e f).derivativeFun = PowerSeries.map e f.derivativeFun := by
  ext n
  simp [PowerSeries.coeff_derivativeFun]

lemma ode_unique (L f g : K⟦X⟧)
    (hf : f.derivativeFun = f * L) (hg : g.derivativeFun = g * L)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have he : PowerSeries.coeff n f.derivativeFun = PowerSeries.coeff n g.derivativeFun := by
        rw [hf, hg, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        rw [ih ij.1 (by have hh := Finset.mem_antidiagonal.mp hij; omega)]
      rw [PowerSeries.coeff_derivativeFun, PowerSeries.coeff_derivativeFun] at he
      exact mul_right_cancel₀ (show (n + 1 : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n) he

noncomputable def geomSeries (c : K) : K⟦X⟧ := PowerSeries.mk (fun n => c ^ n)

lemma geomSeries_const (c : K) : PowerSeries.constantCoeff (geomSeries c) = 1 := by
  simp [geomSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma geomSeries_inverse (c : K) : (1 - PowerSeries.C c * PowerSeries.X) * geomSeries c = 1 := by
  ext n
  cases n with
  | zero => simp [geomSeries, mul_sub, sub_mul]
  | succ n =>
    simp [sub_mul, mul_assoc, geomSeries, PowerSeries.coeff_succ_X_mul, pow_succ]
    <;> ring

lemma geomSeries_derivative (c : K) :
    (geomSeries c).derivativeFun = geomSeries c * (PowerSeries.C c * geomSeries c) := by
  have hi : geomSeries c = (1 - PowerSeries.C c * PowerSeries.X)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    simpa [mul_comm] using geomSeries_inverse c
  have hd : (1 - PowerSeries.C c * PowerSeries.X : K⟦X⟧).derivativeFun = -PowerSeries.C c := by
    change PowerSeries.derivative K _ = _
    simp [Derivation.leibniz, smul_eq_mul]
  change PowerSeries.derivative K _ = _
  change PowerSeries.derivative K _ = _ at hd
  rw [hi, PowerSeries.derivative_inv', hd]
  ring

lemma linear_derivative (c : K) :
    (1 - PowerSeries.C c * PowerSeries.X : K⟦X⟧).derivativeFun =
      (1 - PowerSeries.C c * PowerSeries.X) * (-PowerSeries.C c * geomSeries c) := by
  have hd : (1 - PowerSeries.C c * PowerSeries.X : K⟦X⟧).derivativeFun = -PowerSeries.C c := by
    change PowerSeries.derivative K _ = _
    simp [Derivation.leibniz, smul_eq_mul]
  rw [hd]
  calc
    -PowerSeries.C c = -PowerSeries.C c * 1 := (mul_one _).symm
    _ = -PowerSeries.C c * ((1 - PowerSeries.C c * PowerSeries.X) * geomSeries c) := by
      rw [geomSeries_inverse]
    _ = _ := by ring

lemma ode_mul (f g l m : K⟦X⟧)
    (hf : f.derivativeFun = f * l) (hg : g.derivativeFun = g * m) :
    (f * g).derivativeFun = (f * g) * (l + m) := by
  rw [PowerSeries.derivativeFun_mul, hf, hg]
  simp only [smul_eq_mul]
  ring

lemma formal_closed_form (a q α β : K) (Z L : K⟦X⟧)
    (hZ : Z.derivativeFun = Z * L) (hZ0 : PowerSeries.constantCoeff Z = 1)
    (hL : L = geomSeries 1 + PowerSeries.C q * geomSeries q -
      PowerSeries.C α * geomSeries α - PowerSeries.C β * geomSeries β)
    (hs : α + β = a) (hp : α * β = q) :
    ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) * Z =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
  let A : K → K⟦X⟧ := fun c => 1 - PowerSeries.C c * PowerSeries.X
  let M := A α * A β * geomSeries (1 : K) * geomSeries q
  have hM : M.derivativeFun = M * L := by
    have h := ode_mul (A α * A β * geomSeries (1 : K)) (geomSeries q)
      ((-PowerSeries.C α * geomSeries α + -PowerSeries.C β * geomSeries β) +
        PowerSeries.C 1 * geomSeries 1) (PowerSeries.C q * geomSeries q)
      (ode_mul (A α * A β) (geomSeries (1 : K))
        (-PowerSeries.C α * geomSeries α + -PowerSeries.C β * geomSeries β)
        (PowerSeries.C 1 * geomSeries 1)
        (ode_mul (A α) (A β) (-PowerSeries.C α * geomSeries α)
          (-PowerSeries.C β * geomSeries β) (linear_derivative α) (linear_derivative β))
        (geomSeries_derivative 1))
      (geomSeries_derivative q)
    dsimp [M]
    rw [h, hL]
    simp only [map_one, one_mul]
    ring
  have hZM : Z = M := ode_unique L Z M hZ hM (by simp [hZ0, M, A, geomSeries_const])
  rw [hZM]
  have hfactor : A α * A β =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp [A]
    rw [← hs, ← hp, map_add, map_mul]
    ring
  calc
    ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) * M =
        (A α * A β) * ((A 1 * geomSeries 1) * (A q * geomSeries q)) := by
      simp only [A, map_one, one_mul, M]
      ring
    _ = A α * A β := by rw [geomSeries_inverse, geomSeries_inverse]; ring
    _ = _ := hfactor

end FormalODE

lemma weil_roots_of_hasse (q : ℕ) (a : ℤ) (ha : (a : ℝ) ^ 2 ≤ 4 * q) :
    ∃ α β : ℂ, α + β = a ∧ α * β = q ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  let u : ℝ := (a : ℝ) / 2
  let v : ℝ := Real.sqrt ((q : ℝ) - u ^ 2)
  let α : ℂ := ⟨u, v⟩
  let β : ℂ := ⟨u, -v⟩
  have hnonneg : 0 ≤ (q : ℝ) - u ^ 2 := by dsimp [u]; nlinarith
  have huv : u ^ 2 + v ^ 2 = q := by
    dsimp [v]
    rw [Real.sq_sqrt hnonneg]
    ring
  refine ⟨α, β, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [α, β, u] <;> ring
  · apply Complex.ext <;> simp [α, β, Complex.mul_re, Complex.mul_im] <;> nlinarith [huv]
  · rw [Complex.norm_def]
    congr 1
    simp only [α, Complex.normSq_mk]
    nlinarith [huv]
  · rw [Complex.norm_def]
    congr 1
    simp only [β, Complex.normSq_mk]
    nlinarith [huv]

lemma weil_factorization (q : ℕ) (a : ℤ) (α β : ℂ)
    (hs : α + β = a) (hp : α * β = q) :
    (1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X +
        Polynomial.C (q : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X) := by
  rw [← hs, ← hp, map_add, map_mul]
  ring

lemma logZeta_derivative_coeff {q : ℕ} (V : SmoothProjVariety q) (n : ℕ) :
    PowerSeries.coeff n (logZetaSeries V).derivativeFun = (V.pointCount (n + 1) : ℚ) := by
  rw [PowerSeries.coeff_derivativeFun]
  simp only [logZetaSeries, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    div_mul_cancel₀ (V.pointCount (n + 1) : ℚ)
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma closed_form_of_counts {q : ℕ} (V : SmoothProjVariety q)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z) (a : ℤ) (α β : ℂ)
    (hs : α + β = a) (hp : α * β = q)
    (hcount : ∀ n : ℕ, 1 ≤ n → (V.pointCount n : ℂ) =
      (q : ℂ) ^ n + 1 - α ^ n - β ^ n) :
    (denominator q : ℚ⟦X⟧) * Z = (numerator q a : ℚ⟦X⟧) := by
  let e : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hL : PowerSeries.map e (logZetaSeries V).derivativeFun =
      geomSeries 1 + PowerSeries.C (q : ℂ) * geomSeries (q : ℂ) -
        PowerSeries.C α * geomSeries α - PowerSeries.C β * geomSeries β := by
    ext n
    simp only [PowerSeries.coeff_map, logZeta_derivative_coeff,
      map_sub, map_add, PowerSeries.coeff_C_mul, geomSeries,
      PowerSeries.coeff_mk, one_pow]
    simp only [map_natCast]
    rw [hcount (n + 1) (by omega)]
    simp only [pow_succ]
    ring
  have hZ' : (PowerSeries.map e Z).derivativeFun =
      PowerSeries.map e Z * PowerSeries.map e (logZetaSeries V).derivativeFun := by
    rw [derivative_map, hZ.2, map_mul]
  have h0 : PowerSeries.constantCoeff (PowerSeries.map e Z) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ.1, map_one]
  have hclosed := formal_closed_form (a : ℂ) (q : ℂ) α β
    (PowerSeries.map e Z) (PowerSeries.map e (logZetaSeries V).derivativeFun)
    hZ' h0 hL hs hp
  apply PowerSeries.map_injective e e.injective
  have hd : (denominator q : ℚ⟦X⟧) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by
    simp only [denominator, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X]
  have hn : (numerator q a : ℚ⟦X⟧) =
      1 - PowerSeries.C (a : ℚ) * PowerSeries.X + PowerSeries.C (q : ℚ) * PowerSeries.X ^ 2 := by
    simp only [numerator, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  rw [hd, hn]
  simpa only [map_mul, map_sub, map_add, map_one, map_pow,
    PowerSeries.map_C, PowerSeries.map_X, map_natCast, map_intCast] using hclosed

/-- The integer Newton-sum sequence determined by the Frobenius polynomial. -/
def frobeniusTrace (q : ℕ) (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * frobeniusTrace q a (n + 1) - q * frobeniusTrace q a n

lemma trace_eq_root_powers (q : ℕ) (a : ℤ) (α β : ℂ)
    (hs : α + β = a) (hp : α * β = q) (n : ℕ) :
    (frobeniusTrace q a n : ℂ) = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [frobeniusTrace]
  | one => simpa [frobeniusTrace] using hs.symm
  | more n ih₀ ih₁ =>
    simp only [frobeniusTrace, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ih₀, ih₁]
    rw [← hs, ← hp]
    simp only [pow_succ]
    ring

/-- Conditional reduction only: the two new hypotheses below are the outstanding
arithmetic theorems, and are deliberately explicit arguments rather than axioms. -/
theorem thm_2_4_of_trace_formula (q : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (V : SmoothProjVariety q) (hdim : V.dim = 1)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z)
    (hVcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          V.pointCount n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hVcount1 : V.pointCount 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point)
    (hhasse : (a : ℝ) ^ 2 ≤ 4 * q)
    (htrace : ∀ n : ℕ, 1 ≤ n → (V.pointCount n : ℤ) =
      (q : ℤ) ^ n + 1 - frobeniusTrace q a n) :
    ∃ (α β : ℂ),
      -- closed rational form, as a power-series identity
      ((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
          Polynomial ℚ) : ℚ⟦X⟧) * Z
        = ((1 - Polynomial.C (a : ℚ) * Polynomial.X
            + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) : ℚ⟦X⟧)) ∧
      -- genuine functional equation Z(1/(qT)) = Z(T): the rational form `Zrat` of Z
      -- (Np/Dp, tied to Z via the LaurentSeries embedding) is invariant under T ↦ 1/(qT)
      (∃ Zrat : RatFunc ℚ,
        -- Zrat is the rational function Np/Dp ...
        Zrat =
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2)
              / algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ∧
        -- ... and it IS the rational form of Z: Z and Zrat agree inside the common
        -- overring LaurentSeries ℚ (this is clause (i) read in the fraction field)
        (HahnSeries.ofPowerSeries ℤ ℚ) Z = (Zrat : LaurentSeries ℚ) ∧
        -- the functional equation: Zrat is invariant under T ↦ 1/(qT)
          (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ))
              / (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
                  Polynomial ℚ))
            = Zrat) ∧
      -- factorization 1 - aT + qT² = (1-αT)(1-βT) with |α|=|β|=√q
      ((1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X
          + Polynomial.C (q : ℂ) * Polynomial.X ^ 2
        = (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q  := by
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := weil_roots_of_hasse q a hhasse
  have hcountC (n : ℕ) (hn : 1 ≤ n) :
      (V.pointCount n : ℂ) = (q : ℂ) ^ n + 1 - α ^ n - β ^ n := by
    have h := congrArg (Int.castRingHom ℂ) (htrace n hn)
    simpa only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_sub, Int.cast_add,
      Int.cast_pow, Int.cast_one, trace_eq_root_powers q a α β hs hp,
      sub_add_eq_sub_sub] using h
  have hclosed := closed_form_of_counts V Z hZ a α β hs hp hcountC
  have hq0 : q ≠ 0 := by
    rw [← hq]
    exact ne_of_gt Fintype.card_pos
  refine ⟨α, β, hclosed, ?_, weil_factorization q a α β hs hp, hα, hβ⟩
  refine ⟨_, rfl, laurent_bridge q a Z hclosed, rational_function_equation q hq0 a⟩

/-- Exact first outstanding arithmetic obligation, for the genuine curve. -/
def CurveHasseBound (F : Type*) [Field F] [Fintype F]
    (W : WeierstrassCurve F) : Prop :=
  (((Fintype.card F : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℝ) ^ 2 ≤
    4 * Fintype.card F

/-- Exact second outstanding arithmetic obligation. No point counts or degrees
are supplied as abstract numerical data; these are the genuine curve points. -/
def CurveExtensionCountFormula (F : Type*) [Field F] [Fintype F]
    (W : WeierstrassCurve F) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Fn : Type) [Field Fn] [Fintype Fn] [Algebra F Fn],
    Module.finrank F Fn = n →
    (Nat.card (W.baseChange Fn).toAffine.Point : ℤ) =
      (Fintype.card F : ℤ) ^ n + 1 -
        frobeniusTrace (Fintype.card F)
          ((Fintype.card F : ℤ) + 1 - Nat.card W.toAffine.Point) n

/-- Every conclusion of the exact Bench statement follows from the two explicit
curve-arithmetic obligations above. This is a conditional auxiliary theorem. -/
theorem thm_2_4_of_curve_arithmetic (q : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (V : SmoothProjVariety q) (hdim : V.dim = 1)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z)
    (hVcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          V.pointCount n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hVcount1 : V.pointCount 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point)
    (hHasse : CurveHasseBound F W)
    (hExtensionCounts : CurveExtensionCountFormula F W) :
    ∃ (α β : ℂ),
      -- closed rational form, as a power-series identity
      ((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
          Polynomial ℚ) : ℚ⟦X⟧) * Z
        = ((1 - Polynomial.C (a : ℚ) * Polynomial.X
            + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) : ℚ⟦X⟧)) ∧
      -- genuine functional equation Z(1/(qT)) = Z(T): the rational form `Zrat` of Z
      -- (Np/Dp, tied to Z via the LaurentSeries embedding) is invariant under T ↦ 1/(qT)
      (∃ Zrat : RatFunc ℚ,
        -- Zrat is the rational function Np/Dp ...
        Zrat =
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2)
              / algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ∧
        -- ... and it IS the rational form of Z: Z and Zrat agree inside the common
        -- overring LaurentSeries ℚ (this is clause (i) read in the fraction field)
        (HahnSeries.ofPowerSeries ℤ ℚ) Z = (Zrat : LaurentSeries ℚ) ∧
        -- the functional equation: Zrat is invariant under T ↦ 1/(qT)
          (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ))
              / (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
                  Polynomial ℚ))
            = Zrat) ∧
      -- factorization 1 - aT + qT² = (1-αT)(1-βT) with |α|=|β|=√q
      ((1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X
          + Polynomial.C (q : ℂ) * Polynomial.X ^ 2
        = (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q  := by
  apply thm_2_4_of_trace_formula q F hq W V hdim Z hZ hVcount hVcount1 a ha
  · simpa only [CurveHasseBound, hq, ← ha] using hHasse
  · intro n hn
    obtain ⟨Fn, hField, hFintype, hAlgebra, hdegree, hcount⟩ := hVcount n hn
    have h := hExtensionCounts n hn Fn hdegree
    simpa only [hq, ← ha, ← hcount] using h

#print axioms thm_2_4_of_curve_arithmetic

#print axioms thm_2_4_of_trace_formula

#print axioms formal_closed_form
#print axioms closed_form_of_counts
#print axioms trace_eq_root_powers

#print axioms rational_function_equation
#print axioms laurent_bridge
#print axioms ode_unique
#print axioms weil_roots_of_hasse

end GTM106.NumberTheoryBenchmark.Ch5
end GTM106Arith_Ch5_P143

/-! Additional unconditional arithmetic boundary result. -/


/-! Elementary Frobenius descent for NT0181. Mathlib only. -/
namespace NT0181Frobenius
open WeierstrassCurve
open scoped Classical
set_option maxHeartbeats 1000000

lemma pow_card_fixed_iff (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    (x : K) : x ^ Fintype.card F = x ↔ ∃ a : F, algebraMap F K a = x := by
  let p : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  have hsplit : p.Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [show p = Polynomial.X ^ Fintype.card F - Polynomial.X from rfl,
      FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  constructor
  · intro hx
    have hroot : (p.map (algebraMap F K)).IsRoot x := by
      simp [p, Polynomial.IsRoot, hx]
    exact hsplit.mem_range_of_isRoot hp0 hroot
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

variable (F : Type*) [Field F] [Fintype F] (W : WeierstrassCurve F)
  (K : Type*) [Field K] [Algebra F K]

noncomputable def frobeniusPoints : (W.baseChange K).toAffine.Point →+
    (W.baseChange K).toAffine.Point :=
  Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom F K)

noncomputable def rationalPointMap : W.toAffine.Point →+ (W.baseChange K).toAffine.Point :=
  Affine.Point.map (W' := W) (Algebra.ofId F K)

lemma rationalPointMap_injective : Function.Injective (rationalPointMap F W K) :=
  Affine.Point.map_injective _

lemma frobeniusPoints_rational (P : W.toAffine.Point) :
    frobeniusPoints F W K (rationalPointMap F W K P) = rationalPointMap F W K P := by
  cases P with
  | zero => rfl
  | some x y hP =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    simp only [Affine.Point.some.injEq]
    constructor <;> change (algebraMap F K _) ^ Fintype.card F = algebraMap F K _
    all_goals rw [← map_pow, FiniteField.pow_card]

lemma fixed_iff_rational (P : (W.baseChange K).toAffine.Point) :
    frobeniusPoints F W K P = P ↔ ∃ Q : W.toAffine.Point, rationalPointMap F W K Q = P := by
  constructor
  · intro hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hns =>
      have hxy := Affine.Point.some.inj hP
      obtain ⟨x₀, hx⟩ := (pow_card_fixed_iff F K x).mp hxy.1
      obtain ⟨y₀, hy⟩ := (pow_card_fixed_iff F K y).mp hxy.2
      have hns₀ : W.toAffine.Nonsingular x₀ y₀ := by
        apply (W.toAffine.map_nonsingular x₀ y₀ (f := algebraMap F K) (algebraMap F K).injective).mp
        simpa only [hx, hy] using hns
      refine ⟨Affine.Point.some x₀ y₀ hns₀, ?_⟩
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      simp only [Affine.Point.some.injEq]
      exact ⟨hx, hy⟩
  · rintro ⟨Q, rfl⟩
    exact frobeniusPoints_rational F W K Q

noncomputable def rationalPointsEquivFixed : W.toAffine.Point ≃
    {P : (W.baseChange K).toAffine.Point // frobeniusPoints F W K P = P} :=
  Equiv.ofBijective (fun Q => ⟨rationalPointMap F W K Q, frobeniusPoints_rational F W K Q⟩)
    ⟨fun Q R h => rationalPointMap_injective F W K (congrArg Subtype.val h), by
      rintro ⟨P, hP⟩
      obtain ⟨Q, hQ⟩ := (fixed_iff_rational F W K P).mp hP
      exact ⟨Q, Subtype.ext hQ⟩⟩

lemma fixed_card : Nat.card {P : (W.baseChange K).toAffine.Point //
    frobeniusPoints F W K P = P} = Nat.card W.toAffine.Point :=
  (Nat.card_congr (rationalPointsEquivFixed F W K)).symm

lemma frobeniusMinusOne_kernel_card :
    Nat.card (frobeniusPoints F W K - AddMonoidHom.id ((W.baseChange K).toAffine.Point)).ker =
      Nat.card W.toAffine.Point := by
  let e : (frobeniusPoints F W K - AddMonoidHom.id ((W.baseChange K).toAffine.Point)).ker ≃
      {P : (W.baseChange K).toAffine.Point // frobeniusPoints F W K P = P} :=
    Equiv.subtypeEquivRight (fun P => by simp [AddMonoidHom.mem_ker, sub_eq_zero])
  exact (Nat.card_congr e).trans (fixed_card F W K)

#print axioms frobeniusMinusOne_kernel_card

#print axioms pow_card_fixed_iff
#print axioms rationalPointsEquivFixed
#print axioms fixed_card
end NT0181Frobenius
end NT0181FinalPart7


section NT0181FinalPart8

/- NT0181: all of the exact zeta conclusion now reduces to one genuine
geometric degree/count identification. This remains a conditional reduction. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] [Fintype K]
local instance nt0181PointCountBridgeInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181PointCountBridgeInstance2 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181PointCountBridgeInstance3 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181PointCountBridgeInstance4 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181PointCountBridgeInstance5 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181PointCountBridgeInstance6 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181PointCountBridgeInstance7 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181PointCountBridgeInstance8 : DecidableEq (FF W) := Classical.decEq _


lemma one_sub_frob_degree_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < xHeight W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) := by
  by_contra hpos
  have hz : xDegree W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) = 0 := by
    rw [xDegree_apply,show xHeight W _ = 0 by omega,Nat.cast_zero]
  have hh := NT0181SemiNorm.map_add_of_map_eq_zero (xDegree W) (xDegree_nonneg W) hz
    ((frobOdd W ^ n) (genericOddPoint W))
  rw [sub_add_cancel,xDegree_generic,xDegree_frob_pow_generic] at hh
  have hq : 1 < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card
  have hpow := one_lt_pow₀ hq (show n ≠ 0 by omega)
  omega

lemma exists_one_sub_frob_field_embedding (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : FF W →ₐ[K] FF W)
      (he : ∀ z, negFF W (e z) = e (negFF W z)),
      oddMap W e he (genericOddPoint W) =
        genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W) ∧
      Module.finrank e.fieldRange (FF W) =
        xHeight W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) ∧
      0 < Module.finrank e.fieldRange (FF W) := by
  obtain ⟨e,he,hgen⟩ := exists_oddMap_generic W _ (one_sub_frob_degree_pos W n hn)
  refine ⟨e,he,hgen,?_,?_⟩
  · rw [functionField_degree_eq_xHeight W e he,hgen]
  · rw [functionField_degree_eq_xHeight W e he,hgen]
    exact one_sub_frob_degree_pos W n hn

open GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5

lemma degreeTrace_eq_Newton (n : ℕ) :
    degreeTrace W n = frobeniusTrace (Fintype.card K)
      ((Fintype.card K : ℤ) + 1 -
        xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W))) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact degreeTrace_zero W
  | one => exact degreeTrace_one W
  | more n ih0 ih1 =>
    rw [degreeTrace_recurrence,degreeTrace_one,ih0,ih1]
    rfl

/-- The single outstanding geometric theorem. Both cardinalities below are of
actual curve points. No arbitrary endomorphism degree is supplied. -/
def GeometricCountIdentity : Prop :=
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      (Nat.card W.toAffine.Point : ℤ) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (Fn : Type) [Field Fn] [Fintype Fn] [Algebra K Fn],
      Module.finrank K Fn = n →
      xDegree W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) =
        (Nat.card (W.baseChange Fn).toAffine.Point : ℤ)

lemma curve_arithmetic_of_geometric_count (hcount : GeometricCountIdentity W) :
    CurveHasseBound K W ∧ CurveExtensionCountFormula K W := by
  constructor
  · have hh := generic_trace_sq W
    change (xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) -
      Fintype.card K - 1)^2 ≤ 4 * (Fintype.card K : ℤ) at hh
    rw [hcount.1] at hh
    have hi : ((Fintype.card K : ℤ) + 1 - Nat.card W.toAffine.Point)^2 ≤
        4 * (Fintype.card K : ℤ) := by nlinarith [hh]
    unfold CurveHasseBound
    exact_mod_cast hi
  · intro n hn Fn _ _ _ hfin
    rw [← hcount.2 n hn Fn hfin,degree_one_sub_frob_pow,degreeTrace_eq_Newton,hcount.1]

end NT0181Generic
end

namespace GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5
open WeierstrassCurve PowerSeries
theorem thm_2_4_of_geometric_count (q : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (V : SmoothProjVariety q) (hdim : V.dim = 1)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z)
    (hVcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          V.pointCount n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hVcount1 : V.pointCount 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point)
    (hGeometricCount : NT0181Generic.GeometricCountIdentity W) :
    ∃ (α β : ℂ),
      -- closed rational form, as a power-series identity
      ((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
          Polynomial ℚ) : ℚ⟦X⟧) * Z
        = ((1 - Polynomial.C (a : ℚ) * Polynomial.X
            + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) : ℚ⟦X⟧)) ∧
      -- genuine functional equation Z(1/(qT)) = Z(T): the rational form `Zrat` of Z
      -- (Np/Dp, tied to Z via the LaurentSeries embedding) is invariant under T ↦ 1/(qT)
      (∃ Zrat : RatFunc ℚ,
        -- Zrat is the rational function Np/Dp ...
        Zrat =
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2)
              / algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ∧
        -- ... and it IS the rational form of Z: Z and Zrat agree inside the common
        -- overring LaurentSeries ℚ (this is clause (i) read in the fraction field)
        (HahnSeries.ofPowerSeries ℤ ℚ) Z = (Zrat : LaurentSeries ℚ) ∧
        -- the functional equation: Zrat is invariant under T ↦ 1/(qT)
          (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ))
              / (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
                  Polynomial ℚ))
            = Zrat) ∧
      -- factorization 1 - aT + qT² = (1-αT)(1-βT) with |α|=|β|=√q
      ((1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X
          + Polynomial.C (q : ℂ) * Polynomial.X ^ 2
        = (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q  := by
  obtain ⟨hHasse,hCounts⟩ := NT0181Generic.curve_arithmetic_of_geometric_count W hGeometricCount
  exact thm_2_4_of_curve_arithmetic q F hq W V hdim Z hZ hVcount hVcount1 a ha hHasse hCounts
end GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5

#print axioms NT0181Generic.degreeTrace_eq_Newton
#print axioms NT0181Generic.exists_one_sub_frob_field_embedding
#print axioms GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5.thm_2_4_of_geometric_count
end NT0181FinalPart8


section NT0181FinalPart9

/- Copyright (c) Meta Platforms, Inc. and affiliates. Apache 2.0.
Selected polynomial root-count proofs copied inline with attribution from the
verified NT0179 Atlas port, NT0179FinalSolution.lean. This file does not prove NT0181. -/
set_option maxHeartbeats 4000000
open Polynomial WeierstrassCurve
noncomputable section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F]
theorem natCard_point_eq_natCard_affineSolutions_add_one [Finite F]
    (W : Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  calc
    Nat.card W.Point = Nat.card (WithZero {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_congr W.pointEquiv
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
      change Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) = _
      exact Finite.card_option
end WeierstrassCurve.Affine
namespace NT0181OddCount
variable {F : Type*} [Field F]
local instance nt0181OddCountDecEq : DecidableEq F := Classical.decEq _
def cubic (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆


lemma cubic_ne_zero (W : WeierstrassCurve F) : cubic W ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 3) h
  simp [cubic] at hcoeff


lemma cubic_monic (W : WeierstrassCurve F) : (cubic W).Monic := by
  unfold cubic
  monicity <;> norm_num


lemma cubic_natDegree (W : WeierstrassCurve F) : (cubic W).natDegree = 3 := by
  unfold cubic
  compute_degree <;> norm_num


lemma cubic_degree (W : WeierstrassCurve F) : (cubic W).degree = 3 := by
  rw [degree_eq_natDegree (cubic_ne_zero W), cubic_natDegree]
  norm_num


lemma cubic_discr (W : WeierstrassCurve F) :
    (cubic W).discr =
      W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ -
        27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three (cubic_degree W)]
  norm_num [cubic]


lemma delta_eq_sixteen_mul_cubic_discr
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    W.Δ = 16 * (cubic W).discr := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF, cubic_discr]
  ring


lemma cubic_discr_ne_zero (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (cubic W).discr ≠ 0 := by
  intro h
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  apply hΔ
  rw [delta_eq_sixteen_mul_cubic_discr, h, mul_zero]


lemma cubic_separable (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (cubic W).Separable := by
  rw [Polynomial.separable_def]
  have hdegDeriv : (cubic W).derivative.natDegree ≤ 2 := by
    simpa [cubic_natDegree] using Polynomial.natDegree_derivative_le (cubic W)
  have hres :
      Polynomial.resultant (cubic W) (cubic W).derivative 3 2 =
        -(cubic W).discr := by
    have h := Polynomial.resultant_deriv (f := cubic W) (by
      rw [cubic_degree]
      norm_num)
    rw [cubic_natDegree] at h
    norm_num [cubic_monic W] at h
    exact h
  have hresne :
      Polynomial.resultant (cubic W) (cubic W).derivative 3 2 ≠ 0 := by
    rw [hres]
    exact neg_ne_zero.mpr (cubic_discr_ne_zero W)
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant
      (cubic W) (cubic W).derivative (m := 3) (n := 2)
        (cubic_natDegree W).le hdegDeriv (by omega)
  refine ⟨C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * p,
    C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * q, ?_⟩
  calc
    (C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * p) *
          cubic W +
        (C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ * q) *
          (cubic W).derivative =
        C (Polynomial.resultant (cubic W) (cubic W).derivative 3 2)⁻¹ *
          (cubic W * p + (cubic W).derivative * q) := by ring
    _ = 1 := by rw [hpq, ← map_mul, inv_mul_cancel₀ hresne, map_one]


lemma card_odd [Finite F] (hchar : ringChar F ≠ 2) : Odd (Nat.card F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  obtain ⟨p, hpF, n, hp, hcard⟩ := @FiniteField.card' F _ fintypeF
  let _ : CharP F p := hpF
  have hpne : p ≠ 2 := by
    intro h
    apply hchar
    rw [ringChar.eq F p, h]
  rw [hcard]
  exact hp.odd_of_ne_two hpne |>.pow


def frobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X


def eulerPolynomial [Finite F] (W : WeierstrassCurve F) : F[X] :=
  cubic W ^ ((Nat.card F - 1) / 2)


def minusOneNumerator [Finite F] (W : WeierstrassCurve F) : F[X] :=
  cubic W * (eulerPolynomial W + 1) ^ 2 -
    (C W.a₂ + X ^ Nat.card F + X) * frobeniusPolynomial ^ 2


lemma card_gt_two [Finite F] (hchar : ringChar F ≠ 2)
     : 2 < Nat.card F := by
  obtain ⟨k, hk⟩ := card_odd hchar
  have hlarge := Finite.one_lt_card (α := F)
  omega


lemma twice_half_card_sub_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F - 1) / 2) = Nat.card F - 1 := by
  obtain ⟨k, hk⟩ := card_odd hchar
  omega


lemma twice_half_card_add_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F + 1) / 2) = Nat.card F + 1 := by
  obtain ⟨k, hk⟩ := card_odd hchar
  omega


lemma cubic_pow_card [Finite F] (W : WeierstrassCurve F) :
    cubic W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) +
        C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rw [← FiniteField.expand_card]
  simp only [cubic, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring


lemma minusOneNumerator_eq [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    minusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
        C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        C W.a₄ * X ^ Nat.card F +
        C 2 * cubic W ^ ((Nat.card F + 1) / 2) + C W.a₄ * X +
        C (2 * W.a₆) := by
  have heven := twice_half_card_sub_one (F := F) hchar
  have hpower :
      cubic W * eulerPolynomial W ^ 2 = cubic W ^ Nat.card F := by
    rw [eulerPolynomial, ← pow_mul]
    rw [show (Nat.card F - 1) / 2 * 2 = Nat.card F - 1 by
      rw [mul_comm, heven]]
    calc
      cubic W * cubic W ^ (Nat.card F - 1) =
          cubic W ^ (Nat.card F - 1 + 1) := (pow_succ' _ _).symm
      _ = cubic W ^ Nat.card F := by
        congr
        have hpos := Nat.card_pos (α := F)
        omega
  have hmiddle :
      cubic W * (C 2 * eulerPolynomial W) =
        C 2 * cubic W ^ ((Nat.card F + 1) / 2) := by
    rw [eulerPolynomial]
    have hadd : (Nat.card F - 1) / 2 + 1 = (Nat.card F + 1) / 2 := by
      obtain ⟨k, hk⟩ := card_odd hchar
      omega
    rw [show cubic W * (C 2 * cubic W ^ ((Nat.card F - 1) / 2)) =
      C 2 * cubic W ^ ((Nat.card F - 1) / 2 + 1) by ring]
    rw [hadd]
  unfold minusOneNumerator
  rw [show (eulerPolynomial W + 1) ^ 2 =
    eulerPolynomial W ^ 2 + C 2 * eulerPolynomial W + 1 by
      rw [Polynomial.C_ofNat]
      ring]
  rw [mul_add, mul_add, hpower, hmiddle, mul_one, cubic_pow_card]
  unfold frobeniusPolynomial
  simp only [cubic, map_mul, map_ofNat]
  ring


lemma natDegree_add_le_of_le {p q : F[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)


lemma minusOneNumerator_natDegree [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
     :
    (minusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  have hq := card_gt_two (F := F) hchar
  have hhalf := twice_half_card_add_one (F := F) hchar
  let remainder : F[X] :=
    X ^ (Nat.card F + 2) +
      (C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        (C W.a₄ * X ^ Nat.card F +
          (C 2 * cubic W ^ ((Nat.card F + 1) / 2) +
            (C W.a₄ * X + C (2 * W.a₆)))))
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    apply natDegree_add_le_of_le
    · rw [Polynomial.natDegree_X_pow]
      omega
    apply natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply natDegree_add_le_of_le
    · calc
        (C 2 * cubic W ^ ((Nat.card F + 1) / 2)).natDegree ≤
            (cubic W ^ ((Nat.card F + 1) / 2)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ = (Nat.card F + 1) / 2 * 3 := by
          rw [Polynomial.natDegree_pow, cubic_natDegree]
        _ ≤ 2 * Nat.card F := by omega
    apply natDegree_add_le_of_le
    · simpa only [pow_one] using
        (Polynomial.natDegree_C_mul_X_pow_le W.a₄ 1).trans (by omega)
    · rw [Polynomial.natDegree_C]
      omega
  have heq :
      minusOneNumerator W = X ^ (2 * Nat.card F + 1) + remainder := by
    rw [minusOneNumerator_eq hchar]
    dsimp only [remainder]
    ring
  rw [heq]
  have hlt :
      remainder.natDegree < (X ^ (2 * Nat.card F + 1) : F[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  calc
    (X ^ (2 * Nat.card F + 1) + remainder).natDegree =
        (X ^ (2 * Nat.card F + 1) : F[X]).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    _ = 2 * Nat.card F + 1 := Polynomial.natDegree_X_pow _


def squareFiber (W : WeierstrassCurve F) (x : F) :=
  {y : F // y ^ 2 = (cubic W).eval x}

private instance squareFiberFinite [Finite F] (W : WeierstrassCurve F)
    (x : F) : Finite (squareFiber W x) := by
  unfold squareFiber
  infer_instance


lemma two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  intro htwo
  have hdvd : ringChar F ∣ 2 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 2).mp htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hone | htwoChar
  · have hcast : ((1 : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by simp [hone])
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa only [Nat.cast_one] using hcast)
  · exact hchar htwoChar


lemma squareFiber_natCard_eq_one [Finite F] (W : WeierstrassCurve F)
    (x : F) (hzero : (cubic W).eval x = 0) :
    Nat.card (squareFiber W x) = 1 := by
  let _ : Nonempty (squareFiber W x) :=
    ⟨⟨0, by simp [hzero]⟩⟩
  let _ : Subsingleton (squareFiber W x) := ⟨by
    intro y z
    apply Subtype.ext
    have hy : y.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using y.2)
    have hz : z.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using z.2)
    rw [hy, hz]⟩
  exact Nat.card_unique


lemma squareFiber_natCard_eq_two [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    Nat.card (squareFiber W x) = 2 := by
  classical
  rcases hsquare with ⟨r, hr⟩
  have hrpow : r ^ 2 = (cubic W).eval x := by
    simpa [pow_two] using hr.symm
  have hrzero : r ≠ 0 := by
    intro hr0
    apply hzero
    rw [← hrpow, hr0]
    simp
  have hneg : -r ≠ r := by
    intro h
    have htwo := two_ne_zero_of_ringChar_ne_two (F := F) hchar
    have hadd : r + r = 0 := by
      calc
        r + r = -r + r := congrArg (fun z : F ↦ z + r) h.symm
        _ = 0 := neg_add_cancel r
    have hproduct : (2 : F) * r = 0 := by
      rw [two_mul]
      exact hadd
    exact hrzero ((mul_eq_zero.mp hproduct).resolve_left htwo)
  let e : squareFiber W x ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun b ↦ match b with
        | true => ⟨r, hrpow⟩
        | false => ⟨-r, by simpa using hrpow⟩
      left_inv := by
        intro y
        have hy : y.1 = r ∨ y.1 = -r :=
          (sq_eq_sq_iff_eq_or_eq_neg).mp (y.2.trans hrpow.symm)
        apply Subtype.ext
        rcases hy with hy | hy
        · simp [hy]
        · simp [hy, hneg]
      right_inv := by
        intro b
        cases b <;> simp [hneg] }
  simpa using Nat.card_congr e


lemma squareFiber_natCard_eq_zero [Finite F]
    (W : WeierstrassCurve F) (x : F)
    (hsquare : ¬IsSquare ((cubic W).eval x)) :
    Nat.card (squareFiber W x) = 0 := by
  let _ : IsEmpty (squareFiber W x) := ⟨fun y ↦ hsquare ⟨y.1, by
    simpa [pow_two] using y.2.symm⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


lemma eval_eulerPolynomial [Fintype F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) (x : F) :
    (eulerPolynomial W).eval x =
      ((quadraticChar F) ((cubic W).eval x) : F) := by
  have hhalf :
      Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := card_odd hchar
    omega
  have hcriterion :=
    quadraticChar_eq_pow_of_char_ne_two' hchar ((cubic W).eval x)
  rw [hhalf] at hcriterion
  unfold eulerPolynomial
  rw [eval_pow, Nat.card_eq_fintype_card]
  exact hcriterion.symm


lemma eval_eulerPolynomial_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x = 0) :
    (eulerPolynomial W).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar, hzero]
  simp


lemma eval_eulerPolynomial_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    (eulerPolynomial W).eval x = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar]
  rw [(quadraticChar_one_iff_isSquare hzero).mpr hsquare]
  simp


lemma eval_eulerPolynomial_eq_neg_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hsquare : ¬IsSquare ((cubic W).eval x)) :
    (eulerPolynomial W).eval x = -1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [eval_eulerPolynomial hchar]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsquare]
  simp


lemma eval_frobeniusPolynomial [Finite F] (x : F) :
    (frobeniusPolynomial : F[X]).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold frobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]


lemma eval_minusOneNumerator [Finite F]
    (W : WeierstrassCurve F) (x : F) :
    (minusOneNumerator W).eval x =
      (cubic W).eval x * ((eulerPolynomial W).eval x + 1) ^ 2 := by
  unfold minusOneNumerator
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one]
  rw [eval_frobeniusPolynomial]
  ring


lemma eval_derivative_minusOneNumerator_of_cubic_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (cubic W).eval x = 0) :
    (minusOneNumerator W).derivative.eval x = (cubic W).derivative.eval x := by
  have heuler := eval_eulerPolynomial_eq_zero hchar W x hzero
  have hfrobenius := eval_frobeniusPolynomial (F := F) x
  unfold minusOneNumerator
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add,
    derivative_one, eval_sub, eval_add, eval_mul, eval_pow, eval_one]
  rw [hzero, heuler, hfrobenius]
  ring


lemma eval_derivative_cubic_ne_zero
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (x : F) (hzero : (cubic W).eval x = 0) :
    (cubic W).derivative.eval x ≠ 0 := by
  intro hderivative
  obtain ⟨u, v, huv⟩ :=
    (Polynomial.separable_def (cubic W)).mp (cubic_separable W)
  have heval := congrArg (Polynomial.eval x) huv
  simp only [eval_add, eval_mul, eval_one] at heval
  rw [hzero, hderivative] at heval
  simp at heval


lemma eval_derivative_eq_zero_of_sq_dvd {p : F[X]} {x : F}
    (hdiv : (X - C x) ^ 2 ∣ p) : p.derivative.eval x = 0 := by
  rcases hdiv with ⟨q, rfl⟩
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring


lemma minusOneNumerator_ne_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
     : minusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := minusOneNumerator_natDegree hchar W
  rw [hzero] at hdegree
  simp at hdegree


lemma rootMultiplicity_minusOneNumerator_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] 
    (x : F) (hzero : (cubic W).eval x = 0) :
    Polynomial.rootMultiplicity x (minusOneNumerator W) = 1 := by
  have hB := minusOneNumerator_ne_zero hchar W
  have hroot : (minusOneNumerator W).IsRoot x := by
    change (minusOneNumerator W).eval x = 0
    rw [eval_minusOneNumerator, hzero]
    ring
  have hlower : 1 ≤ Polynomial.rootMultiplicity x (minusOneNumerator W) := by
    rw [Polynomial.le_rootMultiplicity_iff hB]
    simpa using (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hupper : Polynomial.rootMultiplicity x (minusOneNumerator W) ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hB]
    intro hsquare
    have hderivative := eval_derivative_eq_zero_of_sq_dvd hsquare
    rw [eval_derivative_minusOneNumerator_of_cubic_eq_zero hchar W x hzero]
      at hderivative
    exact eval_derivative_cubic_ne_zero W x hzero hderivative
  omega


lemma rootMultiplicity_minusOneNumerator_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hzero : (cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((cubic W).eval x)) :
    Polynomial.rootMultiplicity x (minusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heuler := eval_eulerPolynomial_eq_one hchar W x hzero hsquare
  have htwo := two_ne_zero_of_ringChar_ne_two (F := F) hchar
  have hsum : (1 + 1 : F) ≠ 0 := by
    intro h
    apply htwo
    norm_num at h ⊢
    exact h
  have heval : (minusOneNumerator W).eval x ≠ 0 := by
    rw [eval_minusOneNumerator, heuler]
    exact mul_ne_zero hzero (pow_ne_zero 2 hsum)
  exact heval hroot


lemma sq_X_sub_C_dvd_minusOneNumerator [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hsquare : ¬IsSquare ((cubic W).eval x)) :
    (X - C x) ^ 2 ∣ minusOneNumerator W := by
  have heuler := eval_eulerPolynomial_eq_neg_one hchar W x hsquare
  have heulerRoot : (eulerPolynomial W + 1).IsRoot x := by
    simp only [IsRoot, eval_add, eval_one, heuler]
    ring
  have hfrobeniusRoot : (frobeniusPolynomial : F[X]).IsRoot x :=
    eval_frobeniusPolynomial x
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr heulerRoot
  obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr hfrobeniusRoot
  refine ⟨cubic W * u ^ 2 - (C W.a₂ + X ^ Nat.card F + X) * v ^ 2, ?_⟩
  unfold minusOneNumerator
  rw [hu, hv]
  ring


lemma count_roots_frobeniusPolynomial [Finite F] (x : F) :
    Multiset.count x (frobeniusPolynomial : F[X]).roots = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X]
  simp


lemma count_roots_frobeniusPolynomial_sq [Finite F] (x : F) :
    Multiset.count x ((frobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    count_roots_frobeniusPolynomial]


lemma frobeniusPolynomial_ne_zero [Finite F] :
    (frobeniusPolynomial : F[X]) ≠ 0 := by
  intro hzero
  have hcount := count_roots_frobeniusPolynomial (F := F) 0
  rw [hzero] at hcount
  simp at hcount


def minusOneGCD [Finite F] (W : WeierstrassCurve F) : F[X] :=
  gcd (minusOneNumerator W) (frobeniusPolynomial ^ 2)


lemma count_roots_minusOneGCD [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] 
    (x : F) :
    Multiset.count x (minusOneGCD W).roots =
      2 - Nat.card (squareFiber W x) := by
  have hB := minusOneNumerator_ne_zero hchar W
  have hL : (frobeniusPolynomial : F[X]) ≠ 0 :=
    frobeniusPolynomial_ne_zero
  have hLsq : (frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hG : minusOneGCD W ≠ 0 := by
    intro hzero
    unfold minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : minusOneGCD W ∣ minusOneNumerator W := by
    unfold minusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : minusOneGCD W ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
    unfold minusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (frobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_frobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣ (frobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hzero : (cubic W).eval x = 0
  · have hlinearB : X - C x ∣ minusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (minusOneNumerator W).eval x = 0
      rw [eval_minusOneNumerator, hzero]
      ring
    have hlinearL' : X - C x ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
      exact hlinearL.trans ⟨frobeniusPolynomial, by ring⟩
    have hcommon : X - C x ∣ minusOneGCD W := by
      unfold minusOneGCD
      exact dvd_gcd hlinearB hlinearL'
    have hlower : 1 ≤ Polynomial.rootMultiplicity x (minusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity x (minusOneGCD W) ≤
            Polynomial.rootMultiplicity x (minusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
        _ = 1 := rootMultiplicity_minusOneNumerator_eq_one
          hchar W x hzero
    have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      squareFiber_natCard_eq_one W x hzero]
  · by_cases hsquare : IsSquare ((cubic W).eval x)
    · have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (minusOneGCD W) ≤
              Polynomial.rootMultiplicity x (minusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
          _ = 0 := rootMultiplicity_minusOneNumerator_eq_zero
            hchar W x hzero hsquare
      have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        squareFiber_natCard_eq_two hchar W x hzero hsquare]
    · have hcommon : (X - C x) ^ 2 ∣ minusOneGCD W := by
        unfold minusOneGCD
        exact dvd_gcd
          (sq_X_sub_C_dvd_minusOneNumerator hchar W x hsquare) hlinearLsq
      have hlower : 2 ≤ Polynomial.rootMultiplicity x (minusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL :
          Polynomial.rootMultiplicity x ((frobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact count_roots_frobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (minusOneGCD W) ≤ 2 := by
        calc
          Polynomial.rootMultiplicity x (minusOneGCD W) ≤
              Polynomial.rootMultiplicity x ((frobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (minusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        squareFiber_natCard_eq_zero W x hsquare]


lemma squareFiber_natCard_le_two [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F) :
    Nat.card (squareFiber W x) ≤ 2 := by
  by_cases hzero : (cubic W).eval x = 0
  · rw [squareFiber_natCard_eq_one W x hzero]
    omega
  by_cases hsquare : IsSquare ((cubic W).eval x)
  · rw [squareFiber_natCard_eq_two hchar W x hzero hsquare]
  · rw [squareFiber_natCard_eq_zero W x hsquare]
    omega


lemma frobeniusPolynomial_splits [Finite F] :
    (frobeniusPolynomial : F[X]).Splits := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp


lemma minusOneGCD_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]  :
    (minusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (squareFiber W x)) := by
  have hL : (frobeniusPolynomial : F[X]) ≠ 0 :=
    frobeniusPolynomial_ne_zero
  have hLsq : (frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hGdivL : minusOneGCD W ∣ (frobeniusPolynomial : F[X]) ^ 2 := by
    unfold minusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (minusOneGCD W).Splits :=
    (frobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (minusOneGCD W).roots) =
        (minusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (minusOneGCD W).roots) (by simp))
  calc
    (minusOneGCD W).natDegree = (minusOneGCD W).roots.card :=
      hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (minusOneGCD W).roots := hsum.symm
    _ = ∑ x : F, (2 - Nat.card (squareFiber W x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_minusOneGCD hchar W x


lemma minusOneGCD_natDegree_add_fiber_sum [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]  :
    (minusOneGCD W).natDegree + ∑ x : F, Nat.card (squareFiber W x) =
      2 * Nat.card F := by
  rw [minusOneGCD_natDegree hchar W]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (squareFiber W x) +
        Nat.card (squareFiber W x))) = ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (squareFiber_natCard_le_two hchar W x)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


lemma equation_iff_square (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = (cubic W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharNeTwoNF,
    WeierstrassCurve.a₃_of_isCharNeTwoNF, zero_mul]
  simp only [cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp


def affineSolutionsEquivSquareFibers (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, squareFiber W x where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (equation_iff_square W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (equation_iff_square W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


lemma pointCount_eq_fiber_sum [Fintype F]
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivSquareFibers W), Nat.card_sigma]


lemma natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q)).natDegree =
      (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul :
      gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)


lemma minusOneQuotient_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]  :
    (minusOneNumerator W / minusOneGCD W).natDegree =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  have hB := minusOneNumerator_ne_zero hchar W
  have hG : minusOneGCD W ≠ 0 := by
    intro hzero
    unfold minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : minusOneGCD W ∣ minusOneNumerator W := by
    unfold minusOneGCD
    exact gcd_dvd_left _ _
  have hmulB :
      minusOneGCD W * (minusOneNumerator W / minusOneGCD W) =
        minusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivB
  have hquotB : minusOneNumerator W / minusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulB
    exact hB hmulB.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotB
  rw [hmulB, minusOneNumerator_natDegree hchar W] at hdegreeProduct
  have hdegreeG := minusOneGCD_natDegree_add_fiber_sum hchar W
  omega


lemma num_natDegree_minusOneRat [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]  :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (minusOneNumerator W) /
        algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) ^ 2)).natDegree =
      (∑ x : F, Nat.card (squareFiber W x)) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (frobeniusPolynomial : F[X]) 2]
  rw [natDegree_num_div _ _ (pow_ne_zero 2 frobeniusPolynomial_ne_zero)]
  exact minusOneQuotient_natDegree hchar W


/-- The actual rational x-coordinate candidate for one minus Frobenius. -/
def minusOneRat [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (minusOneNumerator W) /
    algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) ^ 2

lemma intDegree_minusOneRat [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) : (minusOneRat W).intDegree = 1 := by
  have hn : algebraMap F[X] (RatFunc F) (minusOneNumerator W) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (minusOneNumerator_ne_zero hchar W)
  have hd : algebraMap F[X] (RatFunc F) (frobeniusPolynomial : F[X]) ≠ 0 :=
    RatFunc.algebraMap_ne_zero frobeniusPolynomial_ne_zero
  rw [minusOneRat,RatFunc.intDegree_div hn (pow_ne_zero 2 hd),
    RatFunc.intDegree_polynomial,pow_two,RatFunc.intDegree_mul hd hd,
    RatFunc.intDegree_polynomial,minusOneNumerator_natDegree hchar]
  have hq := Finite.one_lt_card (α := F)
  have hdeg : (frobeniusPolynomial : F[X]).natDegree = Nat.card F := by
    letI : Fintype F := Fintype.ofFinite F
    simpa only [frobeniusPolynomial,Nat.card_eq_fintype_card] using
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card
  rw [hdeg]
  push_cast
  ring

/-- Explicit polynomial root counting gives the projective rational-map degree.
This includes q=3; no exceptional small-field degree sequence is used. -/
lemma degree_minusOneRat [Fintype F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    max (minusOneRat W).num.natDegree (minusOneRat W).denom.natDegree =
      Nat.card W.toAffine.Point := by
  have hn := num_natDegree_minusOneRat hchar W
  change (minusOneRat W).num.natDegree = _ at hn
  have hd := intDegree_minusOneRat hchar W
  unfold RatFunc.intDegree at hd
  rw [max_eq_left (by omega),hn,pointCount_eq_fiber_sum]

end NT0181OddCount
end
#print axioms NT0181OddCount.num_natDegree_minusOneRat

#print axioms NT0181OddCount.degree_minusOneRat
end NT0181FinalPart9


section NT0181FinalPart10
/- Copyright (c) Meta Platforms, Inc. and affiliates. Apache 2.0.
Selected characteristic-two polynomial root-count proofs copied inline with
attribution from the verified NT0179 Atlas port, NT0179FinalSolution.lean. -/
set_option maxHeartbeats 4000000
open Polynomial WeierstrassCurve
noncomputable section
namespace NT0181CharTwoCount
variable {F : Type*} [Field F]
local instance nt0181CharTwoCountDecEq : DecidableEq F := Classical.decEq _
def frobeniusTail (h k : F[X]) : ℕ → F[X]
  | 0 => 0
  | e + 1 => frobeniusTail h k e ^ 2 + k ^ (2 ^ (e + 1) - 2) * h


lemma frobeniusTail_identity [CharP F 2] (h k : F[X]) (e : ℕ) :
    frobeniusTail h k e ^ 2 + k ^ (2 ^ e) * frobeniusTail h k e =
      h ^ (2 ^ e) + k ^ (2 * (2 ^ e - 1)) * h := by
  induction e with
  | zero => simp [frobeniusTail, CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hsq := congrArg (fun p : F[X] ↦ p ^ 2) ih
      dsimp only at hsq
      rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow] at hsq
      have hB4 : (frobeniusTail h k e ^ 2) ^ 2 = frobeniusTail h k e ^ 4 := by
        ring
      have hk2q : (k ^ (2 ^ e)) ^ 2 = k ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hh2q : (h ^ (2 ^ e)) ^ 2 = h ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hk4q : (k ^ (2 * (2 ^ e - 1))) ^ 2 = k ^ (4 * q - 4) := by
        rw [← pow_mul]
        congr 1
        dsimp [q]
        omega
      rw [hB4, hk2q, hh2q, hk4q] at hsq
      have hsq' :
          frobeniusTail h k e ^ 4 + k ^ (2 * q) * frobeniusTail h k e ^ 2 =
            h ^ (2 * q) + k ^ (4 * q - 4) * h ^ 2 := hsq
      rw [frobeniusTail, hq, CharTwo.add_sq]
      rw [show (k ^ (2 * q - 2) * h) ^ 2 =
        k ^ (4 * q - 4) * h ^ 2 by
          rw [mul_pow, ← pow_mul]
          congr 2
          omega]
      rw [mul_add]
      rw [show k ^ (2 * q) * (k ^ (2 * q - 2) * h) =
        k ^ (4 * q - 2) * h by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega]
      rw [show h ^ (2 * q) = (h ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show k ^ (2 * (2 * q - 1)) = k ^ (4 * q - 2) by
        congr 1
        omega]
      have hcancel :
          k ^ (4 * q - 4) * h ^ 2 + k ^ (4 * q - 4) * h ^ 2 = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination hsq' + hcancel


def charTwoExponent [Finite F] : ℕ := Nat.log 2 (Nat.card F)


lemma card_eq_two_pow [Finite F] [CharP F 2] :
    Nat.card F = 2 ^ charTwoExponent (F := F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  obtain ⟨e, _, he⟩ := @FiniteField.card F _ fintypeF 2 _
  unfold charTwoExponent
  rw [@Nat.card_eq_fintype_card F fintypeF, he, Nat.log_pow (by norm_num)]


def charTwoFiber (b c : F) :=
  {y : F // y ^ 2 + b * y = c}

private instance charTwoFiberFinite [Finite F] (b c : F) :
    Finite (charTwoFiber b c) := by
  unfold charTwoFiber
  infer_instance


lemma charTwoFiber_card_eq_one [Finite F] [CharP F 2] (c : F) :
    Nat.card (charTwoFiber 0 c) = 1 := by
  have hsquareInjective : Function.Injective (fun y : F ↦ y ^ 2) := by
    intro y z hyz
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hyz) with hyz | hyz
    · exact hyz
    · simpa only [CharTwo.neg_eq] using hyz
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hsquareInjective c
  let _ : Nonempty (charTwoFiber 0 c) := ⟨⟨r, by simpa using hr⟩⟩
  let _ : Subsingleton (charTwoFiber 0 c) := ⟨by
    intro y z
    apply Subtype.ext
    apply hsquareInjective
    simpa using y.property.trans z.property.symm⟩
  exact Nat.card_unique


lemma charTwoFiber_card_eq_two [Finite F] [CharP F 2]
    {b c r : F} (hb : b ≠ 0) (hr : r ^ 2 + b * r = c) :
    Nat.card (charTwoFiber b c) = 2 := by
  classical
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hrb : (r + b) ^ 2 + b * (r + b) = c := by
    linear_combination hr + (r * b + b ^ 2) * htwo
  have hbr : r + b ≠ r := by
    intro h
    apply hb
    linear_combination h
  let e : charTwoFiber b c ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun value ↦ match value with
        | true => ⟨r, hr⟩
        | false => ⟨r + b, hrb⟩
      left_inv := by
        intro y
        have hfactor : (y.1 + r) * (y.1 + r + b) = 0 := by
          linear_combination y.property + hr + (y.1 * r + c) * htwo
        have hy : y.1 = r ∨ y.1 = r + b := by
          rcases mul_eq_zero.mp hfactor with h | h
          · left
            simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
          · right
            have hyr : y.1 + r = b := by
              simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
            calc
              y.1 = (y.1 + r) + r := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = b + r := by rw [hyr]
              _ = r + b := add_comm _ _
        apply Subtype.ext
        rcases hy with hy | hy
        · simp [hy]
        · simp [hy, hbr]
      right_inv := by
        intro value
        cases value <;> simp [hbr] }
  simpa using Nat.card_congr e


lemma charTwoFiber_card_eq_zero [Finite F] (b c : F)
    (hempty : ¬∃ y, y ^ 2 + b * y = c) :
    Nat.card (charTwoFiber b c) = 0 := by
  let _ : IsEmpty (charTwoFiber b c) := ⟨fun y ↦ hempty ⟨y.1, y.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


lemma charTwoFiber_card_le_two [Finite F] [CharP F 2]
    (b c : F) : Nat.card (charTwoFiber b c) ≤ 2 := by
  by_cases hb : b = 0
  · subst b
    rw [charTwoFiber_card_eq_one]
    omega
  by_cases hexists : ∃ y, y ^ 2 + b * y = c
  · obtain ⟨r, hr⟩ := hexists
    rw [charTwoFiber_card_eq_two hb hr]
  · rw [charTwoFiber_card_eq_zero b c hexists]
    omega


def frobeniusValue (c b : F) : ℕ → F
  | 0 => 0
  | e + 1 => frobeniusValue c b e ^ 2 + b ^ (2 ^ (e + 1) - 2) * c


lemma eval_frobeniusTail (h k : F[X]) (x : F) (e : ℕ) :
    (frobeniusTail h k e).eval x =
      frobeniusValue (h.eval x) (k.eval x) e := by
  induction e with
  | zero => simp [frobeniusTail, frobeniusValue]
  | succ e ih => simp [frobeniusTail, frobeniusValue, ih]


lemma frobenius_pow_eq_linear_add_value [CharP F 2]
    {b c y : F} (hy : y ^ 2 + b * y = c) (e : ℕ) :
    y ^ (2 ^ e) = b ^ (2 ^ e - 1) * y + frobeniusValue c b e := by
  induction e with
  | zero => simp [frobeniusValue]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hy' : y ^ 2 = b * y + c := by
        calc
          y ^ 2 = c - b * y := eq_sub_of_add_eq hy
          _ = c + b * y := by
            simp only [sub_eq_add_neg, CharTwo.neg_eq]
          _ = b * y + c := add_comm _ _
      have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      have hbnext : b ^ (2 * q - 2) * (b * y) = b ^ (2 * q - 1) * y := by
        calc
          b ^ (2 * q - 2) * (b * y) =
              (b ^ (2 * q - 2) * b) * y := by ring
          _ = b ^ (2 * q - 2 + 1) * y := by rw [pow_succ]
          _ = b ^ (2 * q - 1) * y := by congr 2; omega
      rw [hq]
      calc
        y ^ (2 * q) = (y ^ q) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        _ = (b ^ (q - 1) * y + frobeniusValue c b e) ^ 2 := by
          rw [show q = 2 ^ e by rfl, ih]
        _ = b ^ (2 * q - 2) * y ^ 2 + frobeniusValue c b e ^ 2 := by
          rw [CharTwo.add_sq, mul_pow, hbpow]
        _ = b ^ (2 * q - 2) * (b * y + c) +
              frobeniusValue c b e ^ 2 := by rw [hy']
        _ = b ^ (2 * q - 1) * y +
              (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) := by
          rw [mul_add, hbnext]
          ring
        _ = b ^ (2 * q - 1) * y + frobeniusValue c b (e + 1) := by
          rw [frobeniusValue, hq]


lemma frobeniusValue_eq_zero_of_mem_fiber [Finite F] [CharP F 2]
    {b c y : F} (hb : b ≠ 0) (hy : y ^ 2 + b * y = c) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hyq : y ^ Nat.card F = y := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card y
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have h := frobenius_pow_eq_linear_add_value hy
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), hyq, hbq1, one_mul] at h
  have hzero : (0 : F) = frobeniusValue c b (charTwoExponent (F := F)) :=
    add_left_cancel (by simpa only [add_zero] using h)
  exact hzero.symm


lemma frobeniusValue_eq_zero_or_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 ∨
      frobeniusValue c b (charTwoExponent (F := F)) = b := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq : b ^ Nat.card F = b := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card b
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hcq : c ^ Nat.card F = c := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card c
  have htail := congrArg (Polynomial.eval (0 : F))
    (frobeniusTail_identity (C c) (C b) (charTwoExponent (F := F)))
  simp only [eval_add, eval_mul, eval_pow, eval_C] at htail
  rw [eval_frobeniusTail, eval_C, eval_C,
    ← card_eq_two_pow (F := F), hbq, hcq] at htail
  rw [show b ^ (2 * (Nat.card F - 1)) = 1 by
    rw [mul_comm, pow_mul, hbq1, one_pow], one_mul] at htail
  rw [CharTwo.add_self_eq_zero] at htail
  have hfactor :
      frobeniusValue c b (charTwoExponent (F := F)) *
        (frobeniusValue c b (charTwoExponent (F := F)) + b) = 0 := by
    calc
      _ = frobeniusValue c b (charTwoExponent (F := F)) ^ 2 +
          b * frobeniusValue c b (charTwoExponent (F := F)) := by ring
      _ = 0 := htail
  rcases mul_eq_zero.mp hfactor with hzero | heq
  · exact Or.inl hzero
  · exact Or.inr (by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left heq)


def charTwoQuadratic (b c : F) : F[X] :=
  X ^ 2 + C b * X + C c


def frobeniusQuotient (b c : F) : ℕ → F[X]
  | 0 => 0
  | e + 1 =>
      charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
        C (b ^ (2 ^ (e + 1) - 2))


lemma frobenius_polynomial_mod_quadratic [CharP F 2]
    (b c : F) (e : ℕ) :
    X ^ (2 ^ e) + C (b ^ (2 ^ e - 1)) * X + C (frobeniusValue c b e) =
      charTwoQuadratic b c * frobeniusQuotient b c e := by
  induction e with
  | zero => simp [frobeniusValue, frobeniusQuotient,
      CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      have hbnext : b ^ (2 * q - 2) * b = b ^ (2 * q - 1) := by
        calc
          b ^ (2 * q - 2) * b = b ^ (2 * q - 2 + 1) := (pow_succ _ _).symm
          _ = b ^ (2 * q - 1) := by congr 1; omega
      rw [frobeniusValue, frobeniusQuotient, hq]
      rw [show X ^ (2 * q) = (X ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show C (b ^ (2 * q - 1)) * X =
        C (b ^ (2 * q - 2)) * (C b * X) by
          calc
            C (b ^ (2 * q - 1)) * X =
                C (b ^ (2 * q - 2) * b) * X := by rw [hbnext]
            _ = (C (b ^ (2 * q - 2)) * C b) * X := by rw [map_mul]
            _ = C (b ^ (2 * q - 2)) * (C b * X) := by ring]
      rw [show C (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) =
        C (frobeniusValue c b e) ^ 2 +
          C (b ^ (2 * q - 2)) * C c by simp]
      rw [show C (b ^ (2 * q - 2)) = C (b ^ (q - 1)) ^ 2 by
        rw [← map_pow, hbpow]]
      calc
        (X ^ q) ^ 2 + C (b ^ (q - 1)) ^ 2 * (C b * X) +
              (C (frobeniusValue c b e) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * C c) =
            (X ^ q + C (b ^ (q - 1)) * X +
              C (frobeniusValue c b e)) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [CharTwo.add_sq, CharTwo.add_sq]
          unfold charTwoQuadratic
          have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
          linear_combination
            -(X ^ 2 * C (b ^ (q - 1)) ^ 2) * htwo
        _ = (charTwoQuadratic b c * frobeniusQuotient b c e) ^ 2 +
              C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [show X ^ q + C (b ^ (q - 1)) * X +
            C (frobeniusValue c b e) =
              charTwoQuadratic b c * frobeniusQuotient b c e by
                simpa only [q] using ih]
        _ = charTwoQuadratic b c *
              (charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
                C (b ^ (q - 1)) ^ 2) := by ring


def charTwoFrobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X


lemma eval_charTwoFrobeniusPolynomial [Finite F] (x : F) :
    (charTwoFrobeniusPolynomial : F[X]).eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold charTwoFrobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, @Nat.card_eq_fintype_card F fintypeF,
    FiniteField.pow_card, sub_self]


lemma charTwoFrobeniusPolynomial_ne_zero [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]) ≠ 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hdegree := FiniteField.X_pow_card_sub_X_natDegree_eq F
    (@Fintype.one_lt_card F fintypeF _)
  intro hzero
  unfold charTwoFrobeniusPolynomial at hzero
  rw [@Nat.card_eq_fintype_card F fintypeF] at hzero
  rw [hzero] at hdegree
  simp only [natDegree_zero] at hdegree
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega


lemma charTwoFrobeniusPolynomial_splits [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]).Splits := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp


lemma exists_mem_charTwoFiber_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    ∃ y, y ^ 2 + b * y = c := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hmod := frobenius_polynomial_mod_quadratic b c
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), hbq1, hvalue] at hmod
  simp only [map_one, one_mul, map_zero, add_zero] at hmod
  have hmod' :
      charTwoFrobeniusPolynomial =
        charTwoQuadratic b c *
          frobeniusQuotient b c (charTwoExponent (F := F)) := by
    unfold charTwoFrobeniusPolynomial
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using hmod
  have hdiv : charTwoQuadratic b c ∣
      (charTwoFrobeniusPolynomial : F[X]) :=
    ⟨frobeniusQuotient b c (charTwoExponent (F := F)), hmod'⟩
  have hsplit : (charTwoQuadratic b c).Splits :=
    charTwoFrobeniusPolynomial_splits.of_dvd
      charTwoFrobeniusPolynomial_ne_zero hdiv
  have hnatDegree : (charTwoQuadratic b c).natDegree = 2 := by
    exact (Polynomial.isMonicOfDegree_add_add_two b c).natDegree_eq
  have hdegree : (charTwoQuadratic b c).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [hnatDegree]
    norm_num
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdegree
  refine ⟨y, ?_⟩
  unfold charTwoQuadratic at hy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  have hy' : y ^ 2 + b * y = -c := eq_neg_of_add_eq_zero_left hy
  simpa only [CharTwo.neg_eq] using hy'


lemma charTwoFiber_card_eq_two_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    Nat.card (charTwoFiber b c) = 2 := by
  obtain ⟨y, hy⟩ := exists_mem_charTwoFiber_of_value_eq_zero hb hvalue
  exact charTwoFiber_card_eq_two hb hy


lemma charTwoFiber_card_eq_zero_of_value_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = b) :
    Nat.card (charTwoFiber b c) = 0 := by
  apply charTwoFiber_card_eq_zero
  rintro ⟨y, hy⟩
  have hzero := frobeniusValue_eq_zero_of_mem_fiber hb hy
  exact hb (hvalue ▸ hzero)


def ordinaryH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₆


def ordinaryU [Finite F] (W : WeierstrassCurve F) : F[X] :=
  X * frobeniusTail (ordinaryH W) X (charTwoExponent (F := F))


def ordinaryMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + ordinaryU W


lemma ordinaryH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (ordinaryH W).derivative = X ^ 2 := by
  unfold ordinaryH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [htwo, hthree, map_zero, map_one]
  norm_num


lemma derivative_frobeniusTail_ordinary [CharP F 2]
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (ordinaryH W) X e).derivative = X ^ (2 ^ e) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [frobeniusTail]
  have hexponent : 2 ^ (e + 1) - 2 = 2 * (2 ^ e - 1) := by
    rw [pow_succ]
    omega
  rw [hexponent, show X ^ (2 * (2 ^ e - 1)) =
    (X ^ (2 ^ e - 1)) ^ 2 by
      rw [← pow_mul]
      congr 1
      omega]
  rw [derivative_add, derivative_pow, derivative_mul, derivative_pow,
    ordinaryH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num
  rw [← pow_mul, ← pow_add]
  congr 1
  rw [pow_succ]
  have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
  omega


lemma ordinaryU_derivative [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).derivative =
      frobeniusTail (ordinaryH W) X (charTwoExponent (F := F)) +
        X ^ (Nat.card F + 1) := by
  have hexponent : 0 < charTwoExponent (F := F) := by
    have hcard : 1 < Nat.card F := Finite.one_lt_card
    rw [card_eq_two_pow (F := F)] at hcard
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  unfold ordinaryU
  rw [derivative_mul, derivative_X,
    derivative_frobeniusTail_ordinary W _ hexponent]
  rw [← card_eq_two_pow (F := F)]
  simp only [one_mul]
  rw [mul_comm, ← pow_succ]


lemma ordinaryH_natDegree (W : WeierstrassCurve F) :
    (ordinaryH W).natDegree = 3 := by
  unfold ordinaryH
  compute_degree <;> norm_num


lemma frobeniusTail_ordinary_natDegree
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (ordinaryH W) X e).natDegree = 3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusTail, ordinaryH_natDegree]
  | more e ih ih1 =>
      rw [frobeniusTail]
      have htail : frobeniusTail (ordinaryH W) X (e + 1) ≠ 0 := by
        intro hzero
        have hdegree := ih1 (by omega)
        rw [hzero] at hdegree
        simp at hdegree
      have hxpow : X ^ (2 ^ (e + 2) - 2) ≠ (0 : F[X]) :=
        pow_ne_zero _ X_ne_zero
      have hH : ordinaryH W ≠ 0 := by
        intro hzero
        have hdegree := ordinaryH_natDegree W
        rw [hzero] at hdegree
        simp at hdegree
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_pow, ih1 (by omega)]
        simp [pow_succ]
        ring
      · rw [natDegree_mul hxpow hH, natDegree_pow, natDegree_X,
          ordinaryH_natDegree, natDegree_pow, ih1 (by omega)]
        norm_num
        have hpow : 2 ≤ 2 ^ (e + 1) := by
          rw [pow_succ]
          have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
          omega
        rw [pow_succ]
        omega


lemma charTwoExponent_pos [Finite F] [CharP F 2] :
    0 < charTwoExponent (F := F) := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rw [card_eq_two_pow (F := F)] at hcard
  exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard


lemma ordinaryU_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).natDegree =
      1 + 3 * 2 ^ (charTwoExponent (F := F) - 1) := by
  unfold ordinaryU
  have htailDegree := frobeniusTail_ordinary_natDegree W
    (charTwoExponent (F := F)) (charTwoExponent_pos (F := F))
  have htail : frobeniusTail (ordinaryH W) X
      (charTwoExponent (F := F)) ≠ 0 := by
    intro hzero
    rw [hzero] at htailDegree
    simp at htailDegree
  rw [natDegree_mul X_ne_zero htail, natDegree_X, htailDegree]


lemma ordinaryMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk]
    rw [pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hU : (ordinaryU W).natDegree ≤ 2 * Nat.card F := by
    rw [ordinaryU_natDegree W]
    change 1 + 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + ordinaryU W
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hfirst : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    have hsecond : (X ^ (Nat.card F + 1) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le hfirst hsecond)) hU)
  have heq : ordinaryMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold ordinaryMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega


lemma eval_ordinaryU [Finite F] (W : WeierstrassCurve F) (x : F) :
    (ordinaryU W).eval x =
      x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  simp only [ordinaryU, eval_mul, eval_X, eval_frobeniusTail]


lemma eval_ordinaryMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).eval x =
      x ^ 2 + x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  simp only [ordinaryMinusOneNumerator, eval_add, eval_pow, eval_X,
    eval_ordinaryU, hx2q1, hxq2, hxq1]
  have hcancel : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel


lemma eval_derivative_ordinaryMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).derivative.eval x =
      x + frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hcoeff3 : (((Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  have hexponent3 : Nat.card F + 1 - 1 = Nat.card F := by omega
  unfold ordinaryMinusOneNumerator
  simp only [derivative_add, derivative_pow, derivative_X,
    ordinaryU_derivative, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_frobeniusTail, hcoeff1, hcoeff2, hcoeff3, one_mul,
    zero_mul, hexponent1, hexponent3, hx2q, hxq, hxq1]
  have hcancel : x ^ 2 + x ^ 2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel


lemma frobeniusValue_zero_coefficient (c : F) (e : ℕ) (he : 0 < e) :
    frobeniusValue c 0 e = c ^ (2 ^ (e - 1)) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusValue]
  | more e ih ih1 =>
      rw [frobeniusValue, ih1 (by omega)]
      have hexponent : 0 < 2 ^ (e + 2) - 2 := by
        have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
        rw [show e + 2 = (e + 1) + 1 by omega, pow_succ, pow_succ]
        omega
      rw [zero_pow (Nat.ne_of_gt hexponent), zero_mul, add_zero, ← pow_mul]
      congr 1


lemma ordinary_a₆_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    W.a₆ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  exact h


lemma ordinaryTailValue_zero_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    frobeniusValue ((ordinaryH W).eval 0) 0
      (charTwoExponent (F := F)) ≠ 0 := by
  rw [frobeniusValue_zero_coefficient _ _ (charTwoExponent_pos (F := F))]
  simp only [ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add]
  exact pow_ne_zero _ (ordinary_a₆_ne_zero W)


lemma ordinaryEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 + x * y = (ordinaryH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF, one_mul, zero_mul,
    add_zero, ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C]


def affineSolutionsEquivOrdinaryFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, charTwoFiber x ((ordinaryH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (ordinaryEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (ordinaryEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


lemma ordinaryPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivOrdinaryFibers W), Nat.card_sigma]


lemma ordinaryMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : ordinaryMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := ordinaryMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree


lemma rootMultiplicity_ordinaryNumerator_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) = 1 := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hroot : (ordinaryMinusOneNumerator W).IsRoot 0 := by
    change (ordinaryMinusOneNumerator W).eval 0 = 0
    rw [eval_ordinaryMinusOneNumerator]
    simp
  have hpositive : 0 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) :=
    (Polynomial.rootMultiplicity_pos hN).mpr hroot
  have hnotTwo : ¬1 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) := by
    intro htwo
    have hderivativeRoot :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mp htwo |>.2
    have hderivative := eval_derivative_ordinaryMinusOneNumerator W 0
    rw [show (ordinaryMinusOneNumerator W).derivative.eval 0 = 0 from
      hderivativeRoot] at hderivative
    simp only [zero_add] at hderivative
    exact ordinaryTailValue_zero_ne_zero W hderivative.symm
  omega


lemma rootMultiplicity_ordinaryNumerator_eq_zero [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) (hx : x ≠ 0)
    (hvalue : frobeniusValue ((ordinaryH W).eval x) x
      (charTwoExponent (F := F)) = 0) :
    Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := eval_ordinaryMinusOneNumerator W x
  rw [hvalue, mul_zero, add_zero] at heval
  exact (pow_ne_zero 2 hx) (heval.symm.trans hroot)


lemma ordinaryNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F)
    (hvalue : frobeniusValue ((ordinaryH W).eval x) x
      (charTwoExponent (F := F)) = x) :
    (X - C x) ^ 2 ∣ ordinaryMinusOneNumerator W := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hroot : (ordinaryMinusOneNumerator W).IsRoot x := by
    change (ordinaryMinusOneNumerator W).eval x = 0
    rw [eval_ordinaryMinusOneNumerator, hvalue]
    simpa only [pow_two] using CharTwo.add_self_eq_zero (x * x)
  have hderivativeRoot : (ordinaryMinusOneNumerator W).derivative.IsRoot x := by
    change (ordinaryMinusOneNumerator W).derivative.eval x = 0
    rw [eval_derivative_ordinaryMinusOneNumerator, hvalue]
    exact CharTwo.add_self_eq_zero x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega


lemma count_roots_charTwoFrobeniusPolynomial [Finite F] (x : F) :
    Multiset.count x (charTwoFrobeniusPolynomial : F[X]).roots = 1 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X]
  simp


lemma count_roots_charTwoFrobeniusPolynomial_sq [Finite F] (x : F) :
    Multiset.count x ((charTwoFrobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    count_roots_charTwoFrobeniusPolynomial]


def ordinaryMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (ordinaryMinusOneNumerator W) (charTwoFrobeniusPolynomial ^ 2)


lemma count_roots_ordinaryMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (x : F) :
    Multiset.count x (ordinaryMinusOneGCD W).roots =
      2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x)) := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : ordinaryMinusOneGCD W ∣ ordinaryMinusOneNumerator W := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : ordinaryMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hx : x = 0
  · subst x
    have hlinearN : X - C 0 ∣ ordinaryMinusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (ordinaryMinusOneNumerator W).eval 0 = 0
      rw [eval_ordinaryMinusOneNumerator]
      simp
    have hlinearL' : X - C 0 ∣
        (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
      hlinearL.trans ⟨charTwoFrobeniusPolynomial, by ring⟩
    have hcommon : X - C 0 ∣ ordinaryMinusOneGCD W := by
      unfold ordinaryMinusOneGCD
      exact dvd_gcd hlinearN hlinearL'
    have hlower : 1 ≤
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper :
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) ≤
            Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN 0
        _ = 1 := rootMultiplicity_ordinaryNumerator_zero W
    have hroot : Polynomial.rootMultiplicity 0 (ordinaryMinusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot, charTwoFiber_card_eq_one]
  · rcases frobeniusValue_eq_zero_or_eq
        (c := (ordinaryH W).eval x) hx with hvalue | hvalue
    · have hupper :
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x (ordinaryMinusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
          _ = 0 := rootMultiplicity_ordinaryNumerator_eq_zero W x hx hvalue
      have hroot : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        charTwoFiber_card_eq_two_of_value_eq_zero hx hvalue]
    · have hcommon : (X - C x) ^ 2 ∣ ordinaryMinusOneGCD W := by
        unfold ordinaryMinusOneGCD
        exact dvd_gcd (ordinaryNumerator_sq_dvd_of_value_eq W x hvalue)
          hlinearLsq
      have hlower : 2 ≤
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL : Polynomial.rootMultiplicity x
          ((charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact count_roots_charTwoFrobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤ 2 :=
        calc
          Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x
                ((charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (ordinaryMinusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        charTwoFiber_card_eq_zero_of_value_eq hx hvalue]


lemma ordinaryMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x))) := by
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : ordinaryMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (ordinaryMinusOneGCD W).Splits :=
    (charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (ordinaryMinusOneGCD W).roots) =
        (ordinaryMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (ordinaryMinusOneGCD W).roots) (by simp))
  calc
    (ordinaryMinusOneGCD W).natDegree =
        (ordinaryMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (ordinaryMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_ordinaryMinusOneGCD W x


lemma ordinaryMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x)) =
      2 * Nat.card F := by
  rw [ordinaryMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (charTwoFiber x ((ordinaryH W).eval x)) +
        Nat.card (charTwoFiber x ((ordinaryH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (charTwoFiber_card_le_two x _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


lemma charTwo_natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree =
      (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul : gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)


lemma ordinaryMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  have hN := ordinaryMinusOneNumerator_ne_zero W
  have hG : ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : ordinaryMinusOneGCD W ∣ ordinaryMinusOneNumerator W := by
    unfold ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : ordinaryMinusOneGCD W *
      (ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W) =
        ordinaryMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : ordinaryMinusOneNumerator W / ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, ordinaryMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := ordinaryMinusOneGCD_natDegree_add_fiber_sum W
  omega


lemma num_natDegree_ordinaryMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (charTwoFiber x ((ordinaryH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (charTwoFrobeniusPolynomial : F[X]) 2]
  rw [charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero)]
  exact ordinaryMinusOneQuotient_natDegree W


def superH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₄ * X + C W.a₆


def superV [Finite F] (W : WeierstrassCurve F) : F[X] :=
  frobeniusTail (superH W) (C W.a₃) (charTwoExponent (F := F))


lemma super_a₃_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    W.a₃ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
  intro ha
  apply h
  simp [ha]


def superMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * superV W + C (W.a₃ ^ 2)


lemma superH_natDegree (W : WeierstrassCurve F) :
    (superH W).natDegree = 3 := by
  unfold superH
  compute_degree <;> norm_num


lemma frobeniusTail_super_natDegree
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (superH W) (C W.a₃) e).natDegree =
      3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusTail, superH_natDegree]
  | more e ih ih1 =>
      rw [frobeniusTail]
      have htail : frobeniusTail (superH W) (C W.a₃) (e + 1) ≠ 0 := by
        intro hzero
        have hdegree := ih1 (by omega)
        rw [hzero] at hdegree
        simp at hdegree
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_pow, ih1 (by omega)]
        simp [pow_succ]
        ring
      · calc
          (C W.a₃ ^ (2 ^ (e + 2) - 2) * superH W).natDegree =
              (C (W.a₃ ^ (2 ^ (e + 2) - 2)) * superH W).natDegree := by
                rw [map_pow]
          _ ≤ (superH W).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ = 3 := superH_natDegree W
          _ < (frobeniusTail (superH W) (C W.a₃) (e + 1) ^ 2).natDegree := by
            rw [natDegree_pow, ih1 (by omega)]
            rw [show e + 1 - 1 = e by omega]
            have hpow : 0 < 2 ^ e := pow_pos (by norm_num) e
            nlinarith


lemma superV_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superV W).natDegree = 3 * 2 ^ (charTwoExponent (F := F) - 1) :=
  frobeniusTail_super_natDegree W _ (charTwoExponent_pos (F := F))


lemma superMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk, pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hV : (superV W).natDegree ≤ 2 * Nat.card F := by
    rw [superV_natDegree W]
    change 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * superV W + C (W.a₃ ^ 2)
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have h₁ : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by rw [natDegree_X_pow]; omega
    have h₂ : (C W.a₄ * (X ^ Nat.card F + X)).natDegree ≤
        2 * Nat.card F := by
      calc
        _ ≤ (X ^ Nat.card F + X : F[X]).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ ≤ max (Nat.card F) 1 := by
          exact (natDegree_add_le _ _).trans (max_le
            (by rw [natDegree_X_pow]; exact le_max_left _ _)
            (by rw [natDegree_X]; exact le_max_right _ _))
        _ ≤ 2 * Nat.card F := by omega
    have h₃ : (C W.a₃ * superV W).natDegree ≤ 2 * Nat.card F :=
      (Polynomial.natDegree_C_mul_le _ _).trans hV
    have h₄ : (C (W.a₃ ^ 2) : F[X]).natDegree ≤ 2 * Nat.card F := by
      rw [natDegree_C]
      omega
    dsimp only [remainder]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le h₁ h₂)) h₃)) h₄)
  have heq : superMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold superMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega


lemma eval_superV [Finite F] (W : WeierstrassCurve F) (x : F) :
    (superV W).eval x =
      frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) := by
  simp only [superV, eval_frobeniusTail, eval_C]


lemma eval_superMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (superMinusOneNumerator W).eval x =
      W.a₃ * frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) + W.a₃ ^ 2 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  simp only [superMinusOneNumerator, eval_add, eval_mul, eval_pow, eval_X,
    eval_C, eval_superV, hx2q1, hxq2, hxq]
  have hcancel₁ : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have hcancel₂ : W.a₄ * (x + x) = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
  linear_combination hcancel₁ + hcancel₂


lemma superEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔
      y ^ 2 + W.a₃ * y = (superH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF, zero_mul, add_zero,
    superH, eval_add, eval_pow, eval_X, eval_mul, eval_C]


def affineSolutionsEquivSuperFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, charTwoFiber W.a₃ ((superH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (superEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (superEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


lemma superPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (affineSolutionsEquivSuperFibers W), Nat.card_sigma]


lemma superH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (superH W).derivative = X ^ 2 + C W.a₄ := by
  unfold superH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [hthree, map_one]
  norm_num


lemma derivative_frobeniusTail_super [CharP F 2]
    (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
    (frobeniusTail (superH W) (C W.a₃) e).derivative =
      C (W.a₃ ^ (2 ^ e - 2)) * (X ^ 2 + C W.a₄) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [frobeniusTail, derivative_add, derivative_pow, derivative_mul,
    derivative_pow, derivative_C, superH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num


lemma eval_derivative_superMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F) :
    (superMinusOneNumerator W).derivative.eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have ha : W.a₃ ≠ 0 := super_a₃_ne_zero W
  have haq1 : W.a₃ ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one W.a₃ ha
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hamul : W.a₃ * W.a₃ ^ (Nat.card F - 2) = 1 := by
    calc
      W.a₃ * W.a₃ ^ (Nat.card F - 2) =
          W.a₃ ^ (Nat.card F - 2 + 1) := (pow_succ' _ _).symm
      _ = W.a₃ ^ (Nat.card F - 1) := by congr 1; omega
      _ = 1 := haq1
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  unfold superMinusOneNumerator superV
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [derivative_frobeniusTail_super W _ (charTwoExponent_pos (F := F))]
  rw [← card_eq_two_pow (F := F)]
  simp only [derivative_pow, derivative_X, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_one, hcoeff1, hcoeff2, one_mul, zero_mul,
    hexponent1, hx2q, hqcast, add_zero]
  rw [← mul_assoc, hamul, one_mul]
  simp only [mul_one, zero_add]
  exact CharTwo.add_self_eq_zero (x ^ 2 + W.a₄)


lemma superMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : superMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := superMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree


lemma rootMultiplicity_superNumerator_eq_zero [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F)
    (hvalue : frobeniusValue ((superH W).eval x) W.a₃
      (charTwoExponent (F := F)) = 0) :
    Polynomial.rootMultiplicity x (superMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := eval_superMinusOneNumerator W x
  rw [hvalue, mul_zero, zero_add] at heval
  exact (pow_ne_zero 2 (super_a₃_ne_zero W)) (heval.symm.trans hroot)


lemma superNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F)
    (hvalue : frobeniusValue ((superH W).eval x) W.a₃
      (charTwoExponent (F := F)) = W.a₃) :
    (X - C x) ^ 2 ∣ superMinusOneNumerator W := by
  have hN := superMinusOneNumerator_ne_zero W
  have hroot : (superMinusOneNumerator W).IsRoot x := by
    change (superMinusOneNumerator W).eval x = 0
    rw [eval_superMinusOneNumerator, hvalue]
    simpa only [pow_two] using
      CharTwo.add_self_eq_zero (W.a₃ * W.a₃)
  have hderivativeRoot : (superMinusOneNumerator W).derivative.IsRoot x := by
    exact eval_derivative_superMinusOneNumerator W x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (superMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega


def superMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (superMinusOneNumerator W) (charTwoFrobeniusPolynomial ^ 2)


lemma count_roots_superMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F) :
    Multiset.count x (superMinusOneGCD W).roots =
      2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) := by
  have hN := superMinusOneNumerator_ne_zero W
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : superMinusOneGCD W ∣ superMinusOneNumerator W := by
    unfold superMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : superMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold superMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  have ha : W.a₃ ≠ 0 := super_a₃_ne_zero W
  rcases frobeniusValue_eq_zero_or_eq
      (c := (superH W).eval x) ha with hvalue | hvalue
  · have hupper : Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤ 0 := by
      calc
        Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x (superMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
        _ = 0 := rootMultiplicity_superNumerator_eq_zero W x hvalue
    have hroot : Polynomial.rootMultiplicity x (superMinusOneGCD W) = 0 :=
      Nat.eq_zero_of_le_zero hupper
    rw [Polynomial.count_roots, hroot,
      charTwoFiber_card_eq_two_of_value_eq_zero ha hvalue]
  · have hcommon : (X - C x) ^ 2 ∣ superMinusOneGCD W := by
      unfold superMinusOneGCD
      exact dvd_gcd (superNumerator_sq_dvd_of_value_eq W x hvalue)
        hlinearLsq
    have hlower : 2 ≤ Polynomial.rootMultiplicity x (superMinusOneGCD W) :=
      (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
    have hrootL : Polynomial.rootMultiplicity x
        ((charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
      rw [← Polynomial.count_roots]
      exact count_roots_charTwoFrobeniusPolynomial_sq x
    have hupper : Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤ 2 := by
      calc
        Polynomial.rootMultiplicity x (superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x
              ((charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
        _ = 2 := hrootL
    have hroot : Polynomial.rootMultiplicity x (superMinusOneGCD W) = 2 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      charTwoFiber_card_eq_zero_of_value_eq ha hvalue]


lemma superMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) := by
  have hL : (charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : superMinusOneGCD W ∣
      (charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold superMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (superMinusOneGCD W).Splits :=
    (charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (superMinusOneGCD W).roots) =
        (superMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (superMinusOneGCD W).roots) (by simp))
  calc
    (superMinusOneGCD W).natDegree =
        (superMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (superMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact count_roots_superMinusOneGCD W x


lemma superMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) =
      2 * Nat.card F := by
  rw [superMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (charTwoFiber W.a₃ ((superH W).eval x)) +
        Nat.card (charTwoFiber W.a₃ ((superH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (charTwoFiber_card_le_two W.a₃ _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


lemma superMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superMinusOneNumerator W / superMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  have hN := superMinusOneNumerator_ne_zero W
  have hG : superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : superMinusOneGCD W ∣ superMinusOneNumerator W := by
    unfold superMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : superMinusOneGCD W *
      (superMinusOneNumerator W / superMinusOneGCD W) =
        superMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : superMinusOneNumerator W / superMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, superMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := superMinusOneGCD_natDegree_add_fiber_sum W
  omega


lemma num_natDegree_superMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (charTwoFiber W.a₃ ((superH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (charTwoFrobeniusPolynomial : F[X]) 2]
  rw [charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero)]
  exact superMinusOneQuotient_natDegree W


/-- Common denominator of the actual one-minus-Frobenius x-coordinate. -/
def minusOneRat [Finite F] (N : F[X]) : RatFunc F :=
  algebraMap F[X] (RatFunc F) N /
    algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2

lemma intDegree_minusOneRat [Finite F] [CharP F 2] (N : F[X])
    (hN : N.natDegree = 2 * Nat.card F + 1) : (minusOneRat N).intDegree = 1 := by
  have hN0 : N ≠ 0 := by intro hz; simp [hz] at hN
  have hn : algebraMap F[X] (RatFunc F) N ≠ 0 := RatFunc.algebraMap_ne_zero hN0
  have hd : algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ≠ 0 :=
    RatFunc.algebraMap_ne_zero charTwoFrobeniusPolynomial_ne_zero
  rw [minusOneRat,RatFunc.intDegree_div hn (pow_ne_zero 2 hd),
    RatFunc.intDegree_polynomial,pow_two,RatFunc.intDegree_mul hd hd,
    RatFunc.intDegree_polynomial,hN]
  have hdeg : (charTwoFrobeniusPolynomial : F[X]).natDegree = Nat.card F := by
    letI : Fintype F := Fintype.ofFinite F
    simpa only [charTwoFrobeniusPolynomial,Nat.card_eq_fintype_card] using
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card
  rw [hdeg]
  push_cast
  ring

lemma degree_ordinaryMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    max (minusOneRat (ordinaryMinusOneNumerator W)).num.natDegree
      (minusOneRat (ordinaryMinusOneNumerator W)).denom.natDegree =
        Nat.card W.toAffine.Point := by
  have hn := num_natDegree_ordinaryMinusOneRat W
  change (minusOneRat (ordinaryMinusOneNumerator W)).num.natDegree = _ at hn
  have hd := intDegree_minusOneRat _ (ordinaryMinusOneNumerator_natDegree W)
  unfold RatFunc.intDegree at hd
  rw [max_eq_left (by omega),hn,ordinaryPointCount_eq_fiber_sum]

lemma degree_superMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    max (minusOneRat (superMinusOneNumerator W)).num.natDegree
      (minusOneRat (superMinusOneNumerator W)).denom.natDegree =
        Nat.card W.toAffine.Point := by
  have hn := num_natDegree_superMinusOneRat W
  change (minusOneRat (superMinusOneNumerator W)).num.natDegree = _ at hn
  have hd := intDegree_minusOneRat _ (superMinusOneNumerator_natDegree W)
  unfold RatFunc.intDegree at hd
  rw [max_eq_left (by omega),hn,superPointCount_eq_fiber_sum]

end NT0181CharTwoCount
end
#print axioms NT0181CharTwoCount.num_natDegree_ordinaryMinusOneRat
#print axioms NT0181CharTwoCount.num_natDegree_superMinusOneRat

#print axioms NT0181CharTwoCount.degree_ordinaryMinusOneRat
#print axioms NT0181CharTwoCount.degree_superMinusOneRat
end NT0181FinalPart10


section NT0181FinalPart11

/- NT0181: connect the polynomial root count to the genuine generic Frobenius. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181OddGeometryInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181OddGeometryInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181OddGeometryInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181OddGeometryInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181OddGeometryInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181OddGeometryInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181OddGeometryInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181OddGeometryInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181OddGeometryInstance9 : DecidableEq (FF W) := Classical.decEq _


variable [Fintype K] [W.IsCharNeTwoNF]

lemma genericY_sq_of_odd_nf : genericY W ^ 2 =
    algebraMap K[X] (FF W) (NT0181OddCount.cubic W) := by
  have h := generic_equation W
  rw [Affine.equation_iff] at h
  change genericY W ^ 2 + algebraMap K (FF W) W.a₁ * genericX W * genericY W +
    algebraMap K (FF W) W.a₃ * genericY W = _ at h
  simp only [WeierstrassCurve.a₁_of_isCharNeTwoNF,
    WeierstrassCurve.a₃_of_isCharNeTwoNF,map_zero,zero_mul,add_zero] at h
  simpa only [NT0181OddCount.cubic,map_add,map_mul,map_pow,map_C_FF,genericX] using h

lemma genericY_pow_of_odd_nf (hchar : ringChar K ≠ 2) :
    genericY W ^ Fintype.card K = genericY W *
      algebraMap K[X] (FF W) (NT0181OddCount.eulerPolynomial W) := by
  have hq : Fintype.card K = 2*((Nat.card K-1)/2)+1 := by
    have ho := NT0181OddCount.twice_half_card_sub_one (F := K) hchar
    rw [Nat.card_eq_fintype_card] at ho ⊢
    have := Fintype.card_pos (α := K)
    omega
  rw [hq,pow_succ,pow_mul,genericY_sq_of_odd_nf]
  simp only [NT0181OddCount.eulerPolynomial,map_pow]
  ring

lemma genericX_pow_ne (n : ℕ) (hn : 1 < n) : genericX W ^ n ≠ genericX W := by
  intro h
  have hp : (X^n : K[X]) = X :=
    FaithfulSMul.algebraMap_injective K[X] (FF W) (by
      simpa only [map_pow,genericX] using h)
  have hd := congrArg Polynomial.natDegree hp
  simp only [natDegree_pow,natDegree_X,mul_one] at hd
  omega

lemma one_sub_frob_x_of_odd_nf (hchar : ringChar K ≠ 2) :
    ∃ y h, (genericOddPoint W - frobOdd W (genericOddPoint W)).val =
      Point.some (algebraMap (RatFunc K) (FF W) (NT0181OddCount.minusOneRat W)) y h := by
  let x := genericX W
  let y := genericY W
  have hx : x ≠ x^Fintype.card K :=
    (genericX_pow_ne W (Fintype.card K) Fintype.one_lt_card).symm
  have hp := (generic_equation W)
  have hP := Affine.equation_iff_nonsingular.mp hp
  have hQ : (W.baseChange (FF W)).toAffine.Nonsingular
      (x^Fintype.card K) (y^Fintype.card K) := by
    exact (Affine.baseChange_nonsingular (W := W) _ _ (FiniteField.frobeniusAlgHom K (FF W)).injective).mpr hP
  have hQneg := ((W.baseChange (FF W)).toAffine.nonsingular_neg _ _).mpr hQ
  have hadd := Point.add_of_X_ne (W := (W.baseChange (FF W)).toAffine)
    hx (h₁ := hP) (h₂ := hQneg)
  have hcoords : (W.baseChange (FF W)).toAffine.addX x (x^Fintype.card K)
      ((W.baseChange (FF W)).toAffine.slope x (x^Fintype.card K) y
        ((W.baseChange (FF W)).toAffine.negY (x^Fintype.card K) (y^Fintype.card K))) =
      algebraMap (RatFunc K) (FF W) (NT0181OddCount.minusOneRat W) := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX,Affine.negY]
    change ((y - (-y^Fintype.card K - algebraMap K (FF W) W.a₁ *
        x^Fintype.card K - algebraMap K (FF W) W.a₃)) / (x-x^Fintype.card K))^2 +
      algebraMap K (FF W) W.a₁ *
        ((y - (-y^Fintype.card K - algebraMap K (FF W) W.a₁ *
        x^Fintype.card K - algebraMap K (FF W) W.a₃)) / (x-x^Fintype.card K)) -
      algebraMap K (FF W) W.a₂ - x - x^Fintype.card K = _
    simp only [WeierstrassCurve.a₁_of_isCharNeTwoNF,
      WeierstrassCurve.a₃_of_isCharNeTwoNF,map_zero,zero_mul,zero_sub,sub_zero,add_zero]
    dsimp only [x,y]
    rw [genericY_pow_of_odd_nf W hchar]
    have hy := genericY_sq_of_odd_nf W
    simp only [NT0181OddCount.minusOneRat,map_div₀,map_pow,
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)]
    simp only [NT0181OddCount.minusOneNumerator,NT0181OddCount.frobeniusPolynomial,
      map_sub,map_add,map_mul,map_pow,map_one,map_C_FF,genericX]
    change _ = _
    simp only [Nat.card_eq_fintype_card]
    rw [← hy]
    have hdiff : genericX W - genericX W ^ Fintype.card K ≠ 0 := sub_ne_zero.mpr hx
    have hdiff' : genericX W ^ Fintype.card K - genericX W ≠ 0 := sub_ne_zero.mpr hx.symm
    dsimp only [genericX] at hdiff hdiff'
    field_simp [hdiff,hdiff']
    ring
  let z := (W.baseChange (FF W)).toAffine.addY x (x^Fintype.card K) y
    ((W.baseChange (FF W)).toAffine.slope x (x^Fintype.card K) y
      ((W.baseChange (FF W)).toAffine.negY (x^Fintype.card K) (y^Fintype.card K)))
  have hz : (W.baseChange (FF W)).toAffine.Nonsingular
      (algebraMap (RatFunc K) (FF W) (NT0181OddCount.minusOneRat W)) z := by
    have hh := Affine.nonsingular_add hP hQneg (fun heq => hx heq.1)
    rw [hcoords] at hh
    exact hh
  refine ⟨z,hz,?_⟩
  change (genericPoint W - frobPoints W (genericPoint W)) = _
  change (Point.some x y hP -
    Point.some (x^Fintype.card K) (y^Fintype.card K) hQ) = _
  rw [sub_eq_add_neg,Point.neg_some,hadd]
  rw [Point.some.injEq]
  exact ⟨hcoords,rfl⟩

lemma one_sub_frob_degree_count_of_odd_nf (hchar : ringChar K ≠ 2) :
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      (Nat.card W.toAffine.Point : ℤ) := by
  obtain ⟨y,h,hpoint⟩ := one_sub_frob_x_of_odd_nf W hchar
  have hh := xHeight_eq_ratDegree W _ _ y h hpoint (NT0181OddCount.minusOneRat W) rfl
  rw [xDegree_apply,hh]
  simpa only [NT0181RatDegree.degree] using
    congrArg (fun n : ℕ => (n : ℤ)) (NT0181OddCount.degree_minusOneRat hchar W)

end NT0181Generic
end
#print axioms NT0181Generic.one_sub_frob_degree_count_of_odd_nf
end NT0181FinalPart11


section NT0181FinalPart12

/- NT0181: connect the polynomial root count to the genuine generic Frobenius. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181CharTwoGeometryInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181CharTwoGeometryInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181CharTwoGeometryInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181CharTwoGeometryInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181CharTwoGeometryInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181CharTwoGeometryInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181CharTwoGeometryInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181CharTwoGeometryInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181CharTwoGeometryInstance9 : DecidableEq (FF W) := Classical.decEq _


variable [Fintype K] [CharP K 2]
local instance nt0181CharTwoGeometryCharP : CharP (FF W) 2 :=
  charP_of_injective_algebraMap (algebraMap K (FF W)).injective 2

lemma map_frobeniusTail (h k : K[X]) (e : ℕ) :
    algebraMap K[X] (FF W) (NT0181CharTwoCount.frobeniusTail h k e) =
      NT0181CharTwoCount.frobeniusValue (algebraMap K[X] (FF W) h)
        (algebraMap K[X] (FF W) k) e := by
  induction e with
  | zero => simp [NT0181CharTwoCount.frobeniusTail, NT0181CharTwoCount.frobeniusValue]
  | succ e ih => simp [NT0181CharTwoCount.frobeniusTail, NT0181CharTwoCount.frobeniusValue, ih]

lemma genericX_pow_ne_all (n : ℕ) (hn : 1 < n) : genericX W ^ n ≠ genericX W := by
  intro h
  have hp : (X^n : K[X]) = X :=
    FaithfulSMul.algebraMap_injective K[X] (FF W) (by
      simpa only [map_pow,genericX] using h)
  have hd := congrArg Polynomial.natDegree hp
  simp only [natDegree_pow,natDegree_X,mul_one] at hd
  omega

lemma generic_equation_ordinary [W.IsCharTwoJNeZeroNF] :
    genericY W ^ 2 + genericX W * genericY W =
      algebraMap K[X] (FF W) (NT0181CharTwoCount.ordinaryH W) := by
  have h := generic_equation W
  rw [Affine.equation_iff] at h
  change genericY W ^ 2 + algebraMap K (FF W) W.a₁ * genericX W * genericY W +
    algebraMap K (FF W) W.a₃ * genericY W = genericX W ^ 3 +
    algebraMap K (FF W) W.a₂ * genericX W ^ 2 +
    algebraMap K (FF W) W.a₄ * genericX W + algebraMap K (FF W) W.a₆ at h
  simpa only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF, WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF,
    map_zero,map_one,one_mul,zero_mul,add_zero,zero_add,
    NT0181CharTwoCount.ordinaryH,map_add,map_mul,map_pow,map_C_FF,genericX] using h

lemma genericY_pow_ordinary [W.IsCharTwoJNeZeroNF] :
    genericY W ^ Nat.card K = genericX W ^ (Nat.card K-1) * genericY W +
      algebraMap K[X] (FF W) (NT0181CharTwoCount.frobeniusTail
        (NT0181CharTwoCount.ordinaryH W) X (NT0181CharTwoCount.charTwoExponent (F := K))) := by
  have h := NT0181CharTwoCount.frobenius_pow_eq_linear_add_value
    (generic_equation_ordinary W) (NT0181CharTwoCount.charTwoExponent (F := K))
  rw [← NT0181CharTwoCount.card_eq_two_pow (F := K)] at h
  simpa only [map_frobeniusTail,genericX] using h

lemma one_sub_frob_point_of_x (r : RatFunc K)
    (hcoords : (W.baseChange (FF W)).toAffine.addX (genericX W)
      (genericX W ^ Fintype.card K)
      ((W.baseChange (FF W)).toAffine.slope (genericX W) (genericX W ^ Fintype.card K)
        (genericY W) ((W.baseChange (FF W)).toAffine.negY
          (genericX W ^ Fintype.card K) (genericY W ^ Fintype.card K))) =
      algebraMap (RatFunc K) (FF W) r) :
    ∃ y h, (genericOddPoint W - frobOdd W (genericOddPoint W)).val =
      Point.some (algebraMap (RatFunc K) (FF W) r) y h := by
  let x := genericX W
  let y := genericY W
  have hx : x ≠ x^Fintype.card K :=
    (genericX_pow_ne_all W (Fintype.card K) Fintype.one_lt_card).symm
  have hP := Affine.equation_iff_nonsingular.mp (generic_equation W)
  have hQ : (W.baseChange (FF W)).toAffine.Nonsingular
      (x^Fintype.card K) (y^Fintype.card K) :=
    (Affine.baseChange_nonsingular (W := W) _ _
      (FiniteField.frobeniusAlgHom K (FF W)).injective).mpr hP
  have hQneg := ((W.baseChange (FF W)).toAffine.nonsingular_neg _ _).mpr hQ
  have hadd := Point.add_of_X_ne (W := (W.baseChange (FF W)).toAffine)
    hx (h₁ := hP) (h₂ := hQneg)
  let z := (W.baseChange (FF W)).toAffine.addY x (x^Fintype.card K) y
    ((W.baseChange (FF W)).toAffine.slope x (x^Fintype.card K) y
      ((W.baseChange (FF W)).toAffine.negY (x^Fintype.card K) (y^Fintype.card K)))
  have hz : (W.baseChange (FF W)).toAffine.Nonsingular
      (algebraMap (RatFunc K) (FF W) r) z := by
    have hh := Affine.nonsingular_add hP hQneg (fun heq => hx heq.1)
    rw [hcoords] at hh
    exact hh
  refine ⟨z,hz,?_⟩
  change (genericPoint W - frobPoints W (genericPoint W)) = _
  change (Point.some x y hP -
    Point.some (x^Fintype.card K) (y^Fintype.card K) hQ) = _
  rw [sub_eq_add_neg,Point.neg_some,hadd,Point.some.injEq]
  exact ⟨hcoords,rfl⟩

lemma one_sub_frob_x_ordinary [W.IsCharTwoJNeZeroNF] :
    ∃ y h, (genericOddPoint W - frobOdd W (genericOddPoint W)).val =
      Point.some (algebraMap (RatFunc K) (FF W)
        (NT0181CharTwoCount.minusOneRat (NT0181CharTwoCount.ordinaryMinusOneNumerator W))) y h := by
  apply one_sub_frob_point_of_x W
  let x := genericX W
  let y := genericY W
  let q := Fintype.card K
  let a := algebraMap K (FF W) W.a₂
  let c := algebraMap K (FF W) W.a₆
  have hx : x ≠ x^q := (genericX_pow_ne_all W q Fintype.one_lt_card).symm
  have hP : y^2+x*y=x^3+a*x^2+c := by
    simpa only [NT0181CharTwoCount.ordinaryH,map_add,map_mul,map_pow,map_C_FF,genericX]
      using generic_equation_ordinary W
  have hQ : (y^q)^2+x^q*y^q=(x^q)^3+a*(x^q)^2+c := by
    have hh := congrArg (FiniteField.frobeniusAlgHom K (FF W)) hP
    simpa only [map_add,map_mul,map_pow,
      show (FiniteField.frobeniusAlgHom K (FF W)) a = a from AlgHom.commutes _ _,
      show (FiniteField.frobeniusAlgHom K (FF W)) c = c from AlgHom.commutes _ _,
      FiniteField.frobeniusAlgHom_apply] using hh
  have hp := genericY_pow_ordinary W
  simp only [Nat.card_eq_fintype_card] at hp
  change y^q = x^(q-1)*y+_ at hp
  have hxpow : x*x^(q-1)=x^q := by
    rw [← pow_succ',Nat.sub_add_cancel (by exact Fintype.card_pos)]
  have hp' : x*y^q+x^q*y = algebraMap K[X] (FF W) (NT0181CharTwoCount.ordinaryU W) := by
    simp only [NT0181CharTwoCount.ordinaryU,map_mul,genericX]
    change x*y^q+x^q*y=x*_
    rw [hp,mul_add,← mul_assoc,hxpow,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX,Affine.negY]
  change ((y-(-y^q-algebraMap K (FF W) W.a₁*x^q-algebraMap K (FF W) W.a₃))/(x-x^q))^2+
    algebraMap K (FF W) W.a₁*((y-(-y^q-algebraMap K (FF W) W.a₁*x^q-
      algebraMap K (FF W) W.a₃))/(x-x^q))-a-x-x^q = _
  simp only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF,map_one,map_zero,one_mul,sub_zero,
    sub_eq_add_neg,CharTwo.neg_eq]
  simp only [NT0181CharTwoCount.minusOneRat,map_div₀,map_pow,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)]
  simp only [NT0181CharTwoCount.ordinaryMinusOneNumerator,
    NT0181CharTwoCount.charTwoFrobeniusPolynomial,map_sub,map_add,map_pow,
    Nat.card_eq_fintype_card]
  change _ = (x^(2*q+1)+x^(q+2)+x^(q+1)+
    algebraMap K[X] (FF W) (NT0181CharTwoCount.ordinaryU W))/(x^q-x)^2
  rw [← hp']
  have hdiff : x+x^q ≠ 0 := by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using sub_ne_zero.mpr hx
  have hdiff' : x^q-x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  rw [add_comm (x^q) x]
  field_simp [hdiff]
  simp only [pow_add,pow_mul,pow_one]
  linear_combination (norm := (ring_nf <;> simp [show (2 : FF W) = 0 from CharP.cast_eq_zero _ 2])) hP + hQ

lemma one_sub_frob_degree_count_ordinary [W.IsCharTwoJNeZeroNF] :
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      (Nat.card W.toAffine.Point : ℤ) := by
  obtain ⟨y,h,hpoint⟩ := one_sub_frob_x_ordinary W
  have hh := xHeight_eq_ratDegree W _ _ y h hpoint
    (NT0181CharTwoCount.minusOneRat (NT0181CharTwoCount.ordinaryMinusOneNumerator W)) rfl
  rw [xDegree_apply,hh]
  simpa only [NT0181RatDegree.degree] using congrArg (fun n : ℕ => (n : ℤ))
    (NT0181CharTwoCount.degree_ordinaryMinusOneRat W)

lemma generic_equation_super [W.IsCharTwoJEqZeroNF] :
    genericY W ^ 2 + algebraMap K (FF W) W.a₃ * genericY W =
      algebraMap K[X] (FF W) (NT0181CharTwoCount.superH W) := by
  have h := generic_equation W
  rw [Affine.equation_iff] at h
  change genericY W ^ 2 + algebraMap K (FF W) W.a₁ * genericX W * genericY W +
    algebraMap K (FF W) W.a₃ * genericY W = genericX W ^ 3 +
    algebraMap K (FF W) W.a₂ * genericX W ^ 2 +
    algebraMap K (FF W) W.a₄ * genericX W + algebraMap K (FF W) W.a₆ at h
  simpa only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF,map_zero,zero_mul,add_zero,zero_add,
    NT0181CharTwoCount.superH,map_add,map_mul,map_pow,map_C_FF,genericX] using h

lemma genericY_pow_super [W.IsCharTwoJEqZeroNF] :
    genericY W ^ Nat.card K = genericY W +
      algebraMap K[X] (FF W) (NT0181CharTwoCount.superV W) := by
  have h := NT0181CharTwoCount.frobenius_pow_eq_linear_add_value
    (generic_equation_super W) (NT0181CharTwoCount.charTwoExponent (F := K))
  rw [← NT0181CharTwoCount.card_eq_two_pow (F := K)] at h
  have hb : (algebraMap K (FF W) W.a₃) ^ (Nat.card K - 1) = 1 := by
    rw [← map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ (NT0181CharTwoCount.super_a₃_ne_zero W),map_one]
  rw [hb,one_mul] at h
  simpa only [NT0181CharTwoCount.superV,map_frobeniusTail,map_C_FF] using h

lemma one_sub_frob_x_super [W.IsCharTwoJEqZeroNF] :
    ∃ y h, (genericOddPoint W - frobOdd W (genericOddPoint W)).val =
      Point.some (algebraMap (RatFunc K) (FF W)
        (NT0181CharTwoCount.minusOneRat (NT0181CharTwoCount.superMinusOneNumerator W))) y h := by
  apply one_sub_frob_point_of_x W
  let x := genericX W
  let y := genericY W
  let q := Fintype.card K
  let b := algebraMap K (FF W) W.a₃
  let a := algebraMap K (FF W) W.a₄
  let c := algebraMap K (FF W) W.a₆
  have hx : x ≠ x^q := (genericX_pow_ne_all W q Fintype.one_lt_card).symm
  have hP : y^2+b*y=x^3+a*x+c := by
    simpa only [NT0181CharTwoCount.superH,map_add,map_mul,map_pow,map_C_FF,genericX]
      using generic_equation_super W
  have hQ : (y^q)^2+b*y^q=(x^q)^3+a*x^q+c := by
    have hh := congrArg (FiniteField.frobeniusAlgHom K (FF W)) hP
    simpa only [map_add,map_mul,map_pow,
      show (FiniteField.frobeniusAlgHom K (FF W)) b = b from AlgHom.commutes _ _,
      show (FiniteField.frobeniusAlgHom K (FF W)) a = a from AlgHom.commutes _ _,
      show (FiniteField.frobeniusAlgHom K (FF W)) c = c from AlgHom.commutes _ _,
      FiniteField.frobeniusAlgHom_apply] using hh
  have hp := genericY_pow_super W
  simp only [Nat.card_eq_fintype_card] at hp
  change y^q = y+_ at hp
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX,Affine.negY]
  change ((y-(-y^q-algebraMap K (FF W) W.a₁*x^q-b))/(x-x^q))^2+
    algebraMap K (FF W) W.a₁*((y-(-y^q-algebraMap K (FF W) W.a₁*x^q-b))/(x-x^q))-
      algebraMap K (FF W) W.a₂-x-x^q = _
  simp only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF,map_zero,zero_mul,sub_zero,add_zero,
    sub_eq_add_neg,CharTwo.neg_eq]
  simp only [NT0181CharTwoCount.minusOneRat,map_div₀,map_pow,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)]
  simp only [NT0181CharTwoCount.superMinusOneNumerator,
    NT0181CharTwoCount.charTwoFrobeniusPolynomial,map_sub,map_add,map_mul,map_pow,map_C_FF,
    Nat.card_eq_fintype_card]
  change _ = (x^(2*q+1)+x^(q+2)+a*(x^q+x)+b*
    algebraMap K[X] (FF W) (NT0181CharTwoCount.superV W)+b^2)/(x^q-x)^2
  have hp' : algebraMap K[X] (FF W) (NT0181CharTwoCount.superV W) = y^q+y := by
    rw [hp,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [hp']
  have hdiff : x+x^q ≠ 0 := by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using sub_ne_zero.mpr hx
  have hdiff' : x^q-x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  rw [add_comm (x^q) x]
  field_simp [hdiff]
  simp only [pow_add,pow_mul,pow_one]
  linear_combination (norm := (ring_nf <;> simp [show (2 : FF W) = 0 from CharP.cast_eq_zero _ 2])) hP + hQ

lemma one_sub_frob_degree_count_super [W.IsCharTwoJEqZeroNF] :
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      (Nat.card W.toAffine.Point : ℤ) := by
  obtain ⟨y,h,hpoint⟩ := one_sub_frob_x_super W
  have hh := xHeight_eq_ratDegree W _ _ y h hpoint
    (NT0181CharTwoCount.minusOneRat (NT0181CharTwoCount.superMinusOneNumerator W)) rfl
  rw [xDegree_apply,hh]
  simpa only [NT0181RatDegree.degree] using congrArg (fun n : ℕ => (n : ℤ))
    (NT0181CharTwoCount.degree_superMinusOneRat W)

end NT0181Generic
end
#print axioms NT0181Generic.genericY_pow_ordinary

#print axioms NT0181Generic.one_sub_frob_degree_count_ordinary

#print axioms NT0181Generic.one_sub_frob_degree_count_super
end NT0181FinalPart12


section NT0181FinalPart13

/- NT0181 continuation: genuine function-field substitution at a nonconstant point. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181TransportInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181TransportInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181TransportInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181TransportInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181TransportInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181TransportInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181TransportInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181TransportInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181TransportInstance9 : DecidableEq (FF W) := Classical.decEq _

variable {L : Type*} [Field L] [Algebra K L]

lemma eval_polynomial_at_point_to (x y : L)
    (h : (W.baseChange (L)).toAffine.Equation x y) :
    W.toAffine.polynomial.eval₂ (Polynomial.aeval x : K[X] →ₐ[K] L).toRingHom y = 0 := by
  rw [Affine.equation_iff] at h
  simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,
    eval₂_X,eval₂_C]
  change y^2 + Polynomial.aeval x (lin W) * y - Polynomial.aeval x (cub W) = 0
  simp only [lin,cub,map_add,map_mul,map_pow,aeval_X,aeval_C]
  change y^2 + (algebraMap K (L) W.a₁ * x +
    algebraMap K (L) W.a₃) * y -
    (x^3 + algebraMap K (L) W.a₂ * x^2 +
      algebraMap K (L) W.a₄ * x + algebraMap K (L) W.a₆) = 0
  change y^2 + algebraMap K (L) W.a₁ * x * y +
    algebraMap K (L) W.a₃ * y = x^3 +
    algebraMap K (L) W.a₂ * x^2 + algebraMap K (L) W.a₄ * x +
    algebraMap K (L) W.a₆ at h
  linear_combination h

def coordTo (x y : L)
    (h : (W.baseChange (L)).toAffine.Equation x y) : Coord W →ₐ[K] L :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Polynomial.aeval x) y
    (eval_polynomial_at_point_to W x y h)

@[simp] lemma coordTo_poly (x y : L) (h) (p : K[X]) :
    coordTo W x y h (algebraMap K[X] (Coord W) p) = Polynomial.aeval x p := by
  exact AdjoinRoot.liftAlgHom_of ..

@[simp] lemma coordTo_yC (x y : L) (h) : coordTo W x y h (yC W) = y := by
  exact AdjoinRoot.liftAlgHom_root ..

lemma coordTo_injective (x y : L) (h)
    (hx : Transcendental K x) : Function.Injective (coordTo W x y h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hn := congrArg (coordTo W x y h) (norm_eq_mul_neg W z)
  rw [coordTo_poly,map_mul,hz,zero_mul] at hn
  have hn0 : Algebra.norm K[X] z = 0 :=
    (transcendental_iff_injective.mp hx) (hn.trans (map_zero _).symm)
  exact Algebra.norm_eq_zero_iff.mp hn0

/-- Substitution of a genuinely nonconstant point in the elliptic function field. -/
def fieldTo (x y : L) (h : (W.baseChange (L)).toAffine.Equation x y)
    (hx : Transcendental K x) : FF W →ₐ[K] L :=
  IsFractionRing.liftAlgHom (coordTo_injective W x y h hx)

@[simp] lemma fieldTo_coord (x y : L) (h) (hx : Transcendental K x) (z : Coord W) :
    fieldTo W x y h hx (algebraMap (Coord W) (FF W) z) = coordTo W x y h z := by
  exact IsFractionRing.lift_algebraMap (coordTo_injective W x y h hx) z

@[simp] lemma fieldTo_genericX (x y : L) (h) (hx : Transcendental K x) :
    fieldTo W x y h hx (genericX W) = x := by
  rw [genericX,IsScalarTower.algebraMap_apply K[X] (Coord W) (FF W),
    fieldTo_coord,coordTo_poly,aeval_X]

@[simp] lemma fieldTo_genericY (x y : L) (h) (hx : Transcendental K x) :
    fieldTo W x y h hx (genericY W) = y := by
  rw [genericY,fieldTo_coord,coordTo_yC]


lemma genericX_transcendental : Transcendental K (genericX W) := by
  have he : (Polynomial.aeval (genericX W) : K[X] →ₐ[K] FF W).toRingHom =
      algebraMap K[X] (FF W) := by
    apply Polynomial.ringHom_ext
    · intro a
      exact (Polynomial.aeval_C _ _).trans (map_C_FF W a).symm
    · change Polynomial.aeval (genericX W) X = genericX W
      exact Polynomial.aeval_X _
  apply transcendental_iff_injective.mpr
  change Function.Injective (Polynomial.aeval (genericX W) : K[X] →ₐ[K] FF W).toRingHom
  rw [he]
  exact FaithfulSMul.algebraMap_injective K[X] (FF W)

end NT0181Generic
end
#print axioms NT0181Generic.fieldTo_genericX
end NT0181FinalPart13


section NT0181FinalPart14

/- NT0181: degree invariance under affine coordinate changes. -/
noncomputable section
namespace NT0181RatDegree
open Polynomial
variable {K : Type*} [Field K]

lemma adjoin_affine (a b : K) (ha : a ≠ 0) (r : RatFunc K) :
    IntermediateField.adjoin K {RatFunc.C a*r+RatFunc.C b} =
      IntermediateField.adjoin K {r} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
      (IntermediateField.mem_adjoin_simple_self K r))
      (IntermediateField.algebraMap_mem _ b)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := div_mem (sub_mem
      (IntermediateField.mem_adjoin_simple_self K (RatFunc.C a*r+RatFunc.C b))
      (IntermediateField.algebraMap_mem
        (IntermediateField.adjoin K {RatFunc.C a*r+RatFunc.C b}) b))
      (IntermediateField.algebraMap_mem
        (IntermediateField.adjoin K {RatFunc.C a*r+RatFunc.C b}) a)
    have he : (RatFunc.C a*r+RatFunc.C b-RatFunc.C b)/RatFunc.C a = r := by
      rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (by simpa only [map_zero] using (RatFunc.C_injective (K := K)).ne ha)]
    change (RatFunc.C a*r+RatFunc.C b-RatFunc.C b)/RatFunc.C a ∈
      IntermediateField.adjoin K {RatFunc.C a*r+RatFunc.C b} at hm
    rw [he] at hm
    exact hm

lemma degree_affine (a b : K) (ha : a ≠ 0) (r : RatFunc K) :
    degree (RatFunc.C a*r+RatFunc.C b) = degree r := by
  rw [degree_eq_finrank,adjoin_affine a b ha,← degree_eq_finrank]

lemma degree_X : degree (RatFunc.X : RatFunc K) = 1 := by
  simp [degree,RatFunc.num_X,RatFunc.denom_X]

def affineSub (a b : K) (ha : a ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  IsFractionRing.liftAlgHom (transcendental_iff_injective.mp
    ((degree_pos_iff _).mp (by rw [degree_affine a b ha,degree_X]; omega)))

lemma affineSub_poly (a b : K) (ha : a ≠ 0) (p : K[X]) :
    affineSub a b ha (algebraMap K[X] (RatFunc K) p) =
      Polynomial.aeval (RatFunc.C a*RatFunc.X+RatFunc.C b) p := by
  exact IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp
    ((degree_pos_iff _).mp (by rw [degree_affine a b ha,degree_X]; omega))) p

lemma affineSub_X (a b : K) (ha : a ≠ 0) :
    affineSub a b ha RatFunc.X = RatFunc.C a*RatFunc.X+RatFunc.C b := by
  change affineSub a b ha (algebraMap K[X] (RatFunc K) X) = _
  rw [affineSub_poly,Polynomial.aeval_X]

lemma degree_affineSub (a b : K) (ha : a ≠ 0) (r : RatFunc K) :
    degree (affineSub a b ha r) = degree r := by
  rw [degree_map,affineSub_X,degree_affine a b ha,degree_X,mul_one]

end NT0181RatDegree
end
#print axioms NT0181RatDegree.degree_affineSub
end NT0181FinalPart14


section NT0181FinalPart15

/- NT0181 continuation: genuine function-field substitution at a nonconstant point. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181BaseChangeInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181BaseChangeInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181BaseChangeInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181BaseChangeInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181BaseChangeInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181BaseChangeInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181BaseChangeInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181BaseChangeInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181BaseChangeInstance9 : DecidableEq (FF W) := Classical.decEq _


variable (K' : Type*) [Field K'] [Algebra K K']
local instance nt0181BCFree : Module.Free K'[X] (W.baseChange K').toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis _)
local instance nt0181BCFinite : Module.Finite K'[X] (W.baseChange K').toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis _)
local instance nt0181BCFaithful : FaithfulSMul K'[X] (W.baseChange K').toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial _ _
local instance nt0181BCFaithfulFF : FaithfulSMul K'[X] (FF (W.baseChange K')) :=
  FractionRing.instFaithfulSMul K'[X] (W.baseChange K').toAffine.CoordinateRing
local instance nt0181BCAlgebra : Algebra K (FF (W.baseChange K')) :=
  Algebra.compHom _ (algebraMap K K')
local instance nt0181BCSMul : SMul K (FF (W.baseChange K')) :=
  (nt0181BCAlgebra W K').toSMul
local instance nt0181BCSMulBase : SMul K' (FF (W.baseChange K')) :=
  (inferInstance : Algebra K' (FF (W.baseChange K'))).toSMul
local instance nt0181BCTower : IsScalarTower K K' (FF (W.baseChange K')) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance nt0181BCTowerSelfK : IsScalarTower K K (FF (W.baseChange K')) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance nt0181BCTowerPoly : IsScalarTower K' K'[X] (FF (W.baseChange K')) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance nt0181BCTowerSelf : IsScalarTower K' K' (FF (W.baseChange K')) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma baseChange_generic_equation :
    (W.baseChange (FF (W.baseChange K'))).toAffine.Equation
      (genericX (W.baseChange K')) (genericY (W.baseChange K')) := by
  exact generic_equation (W.baseChange K')

def fieldBaseChange : FF W →ₐ[K] FF (W.baseChange K') :=
  fieldTo W _ _ (baseChange_generic_equation W K')
    (Transcendental.restrictScalars (algebraMap K K').injective
      (genericX_transcendental (W.baseChange K')))

@[simp] lemma fieldBaseChange_X : fieldBaseChange W K' (genericX W) =
    genericX (W.baseChange K') := fieldTo_genericX ..
@[simp] lemma fieldBaseChange_Y : fieldBaseChange W K' (genericY W) =
    genericY (W.baseChange K') := fieldTo_genericY ..

lemma fieldBaseChange_poly (p : K[X]) :
    fieldBaseChange W K' (algebraMap K[X] (FF W) p) =
      algebraMap K'[X] (FF (W.baseChange K')) (p.map (algebraMap K K')) := by
  have he : (fieldBaseChange W K').toRingHom.comp (algebraMap K[X] (FF W)) =
      (algebraMap K'[X] (FF (W.baseChange K'))).comp (Polynomial.mapRingHom (algebraMap K K')) := by
    apply Polynomial.ringHom_ext
    · intro a
      change fieldBaseChange W K' (algebraMap K[X] (FF W) (C a)) =
        algebraMap K'[X] (FF (W.baseChange K')) ((C a).map (algebraMap K K'))
      rw [Polynomial.map_C,map_C_FF,map_C_FF,AlgHom.commutes]
      rfl
    · change fieldBaseChange W K' (genericX W) =
        algebraMap K'[X] (FF (W.baseChange K')) (X.map (algebraMap K K'))
      rw [Polynomial.map_X]
      exact fieldBaseChange_X W K'
  exact RingHom.congr_fun he p

def pointBaseChange : (W.baseChange (FF W)).toAffine.Point →+
    ((W.baseChange K').baseChange (FF (W.baseChange K'))).toAffine.Point :=
  Point.map (W' := W) (S := K) (fieldBaseChange W K')

lemma pointBaseChange_xRep (P : (W.baseChange (FF W)).toAffine.Point) (i : Fin 2) :
    (pointBaseChange W K' P).xRep i = fieldBaseChange W K' (P.xRep i) := by
  cases P with
  | zero => fin_cases i <;> simp [pointBaseChange,Point.map,Point.xRep]
  | some x y h => fin_cases i <;> simp [pointBaseChange,Point.map,Point.xRep]

lemma xHeight_baseChange (P : oddPoints W) (Q : oddPoints (W.baseChange K'))
    (hPQ : pointBaseChange W K' P.val = Q.val) :
    xHeight W P = xHeight (W.baseChange K') Q := by
  obtain ⟨hc,r,hr,hrep⟩ := repPair_spec W P
  let v : Fin 2 → K'[X] := fun i => (repPair W P i).map (algebraMap K K')
  have hv : IsCoprime (v 0) (v 1) := hc.map (Polynomial.mapRingHom (algebraMap K K'))
  have hheight := xHeight_eq_of_rep (W.baseChange K') Q v hv
    (fieldBaseChange W K' r) (by simpa only [map_zero] using (fieldBaseChange W K').injective.ne hr) (by
      intro i
      rw [show v i = (repPair W P i).map (algebraMap K K') from rfl,
        ← fieldBaseChange_poly,hrep,map_mul]
      rw [← hPQ,pointBaseChange_xRep])
  rw [hheight]
  unfold xHeight NT0181Degree.height
  apply Finset.sup_congr rfl
  intro i _
  exact (Polynomial.natDegree_map_eq_of_injective (algebraMap K K').injective _).symm

variable [Fintype K] [Fintype K']

lemma frob_pow_generic_coords (n : ℕ) : ∃ h,
    ((frobOdd W ^ n) (genericOddPoint W)).val =
      Point.some (genericX W ^ (Fintype.card K ^ n))
        (genericY W ^ (Fintype.card K ^ n)) h := by
  induction n with
  | zero =>
    refine ⟨?_,?_⟩
    · simpa only [pow_zero,pow_one] using Affine.equation_iff_nonsingular.mp (generic_equation W)
    · simp only [pow_zero,pow_one]
      rfl
  | succ n ih =>
    obtain ⟨h,ih⟩ := ih
    have hp := (Affine.baseChange_nonsingular (W := W) _ _
      (FiniteField.frobeniusAlgHom K (FF W)).injective).mpr h
    have hxpow : (genericX W ^ (Fintype.card K ^ n)) ^ Fintype.card K =
        genericX W ^ (Fintype.card K ^ (n+1)) := by rw [← pow_mul,← pow_succ]
    have hypow : (genericY W ^ (Fintype.card K ^ n)) ^ Fintype.card K =
        genericY W ^ (Fintype.card K ^ (n+1)) := by rw [← pow_mul,← pow_succ]
    refine ⟨?_,?_⟩
    · rw [← hxpow,← hypow]
      exact hp
    · rw [pow_succ']
      change frobPoints W (((frobOdd W ^ n) (genericOddPoint W)).val) = _
      rw [ih]
      simp only [frobPoints,Point.map_some]
      rw [Point.some.injEq]
      exact ⟨hxpow,hypow⟩

lemma pointBaseChange_frob_pow_generic (n : ℕ)
    (hcard : Fintype.card K' = Fintype.card K ^ n) :
    pointBaseChange W K' (((frobOdd W ^ n) (genericOddPoint W)).val) =
      (frobOdd (W.baseChange K') (genericOddPoint (W.baseChange K'))).val := by
  obtain ⟨h,hpoint⟩ := frob_pow_generic_coords W n
  rw [hpoint]
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  simp only [map_pow,fieldBaseChange_X,fieldBaseChange_Y,FiniteField.frobeniusAlgHom_apply,hcard]
  trivial

lemma xDegree_one_sub_frob_pow_baseChange (n : ℕ)
    (hcard : Fintype.card K' = Fintype.card K ^ n) :
    xDegree W (genericOddPoint W - (frobOdd W ^ n) (genericOddPoint W)) =
      xDegree (W.baseChange K')
        (genericOddPoint (W.baseChange K') -
          frobOdd (W.baseChange K') (genericOddPoint (W.baseChange K'))) := by
  rw [xDegree_apply,xDegree_apply]
  apply congrArg (fun m : ℕ => (m : ℤ))
  apply xHeight_baseChange W K'
  change pointBaseChange W K' ((genericOddPoint W).val -
    ((frobOdd W ^ n) (genericOddPoint W)).val) = _
  rw [map_sub,pointBaseChange_frob_pow_generic W K' n hcard]
  change pointBaseChange W K' (genericPoint W) - _ = genericPoint (W.baseChange K') - _
  congr 1
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  exact ⟨fieldBaseChange_X W K',fieldBaseChange_Y W K'⟩

end NT0181Generic
end
#print axioms NT0181Generic.fieldBaseChange_poly

#print axioms NT0181Generic.xHeight_baseChange

#print axioms NT0181Generic.xDegree_one_sub_frob_pow_baseChange
end NT0181FinalPart15


section NT0181FinalPart16

/- NT0181 continuation: genuine function-field substitution at a nonconstant point. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
/- Copyright (c) Meta Platforms, Inc. and affiliates. Apache 2.0.
Variable-change solution equivalences copied inline from NT0179FinalSolution.lean. -/
namespace WeierstrassCurve.VariableChange

universe u

variable {F : Type u} [Field F]

/-- The affine-coordinate map associated to an admissible Weierstrass variable change. -/
def mapAffineCoordinates (C : VariableChange F) (xy : F × F) : F × F :=
  (C.u ^ 2 * xy.1 + C.r,
    C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)

@[simp]
theorem mapAffineCoordinates_one (xy : F × F) :
    mapAffineCoordinates (1 : VariableChange F) xy = xy := by
  ext <;> simp [mapAffineCoordinates, one_def]

theorem mapAffineCoordinates_mul (C C' : VariableChange F) (xy : F × F) :
    mapAffineCoordinates (C * C') xy =
      mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
  ext <;> simp only [mapAffineCoordinates, mul_def, Units.val_mul]
  · ring
  · ring

@[simp]
theorem mapAffineCoordinates_inv_apply (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

@[simp]
theorem mapAffineCoordinates_apply_inv (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

/-- Affine coordinates form an equivalence under an admissible Weierstrass variable change. -/
def affineCoordinatesEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun := mapAffineCoordinates C
  invFun := mapAffineCoordinates C⁻¹
  left_inv := mapAffineCoordinates_inv_apply C
  right_inv := mapAffineCoordinates_apply_inv C

/-- The affine-coordinate map carries the changed Weierstrass equation to the original one. -/
theorem equation_mapAffineCoordinates_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (mapAffineCoordinates C xy).1
        (mapAffineCoordinates C xy).2 := by
  rcases xy with ⟨x, y⟩
  change (C • W).toAffine.Equation x y ↔
    W.toAffine.Equation
      (C.u ^ 2 * x + C.r)
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
  rw [(C • W).toAffine.equation_iff_variableChange,
    W.toAffine.equation_iff_variableChange]
  rw [← mul_smul]
  simp only [Affine.equation_zero, variableChange_a₆]
  simp only [mul_def, one_mul, mul_zero, zero_add, Units.val_inv_eq_inv_val,
    inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
    Units.val_one, one_pow]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- Affine solutions of Weierstrass equations are equivalent under a variable change. -/
def affineEquationEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun xy :=
    ⟨mapAffineCoordinates C xy.1,
      (equation_mapAffineCoordinates_iff C W xy.1).mp xy.2⟩
  invFun xy :=
    ⟨mapAffineCoordinates C⁻¹ xy.1, by
      rw [equation_mapAffineCoordinates_iff]
      simpa using xy.2⟩
  left_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_inv_apply C xy.1
  right_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_apply_inv C xy.1

/-- Rational points of elliptic Weierstrass equations are equivalent under a variable change. -/
noncomputable def pointEquiv (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv |>.trans
    ((affineEquationEquiv C W).optionCongr.trans W.toAffine.pointEquiv.symm)

/-- An admissible variable change preserves the number of rational points of an elliptic
Weierstrass equation over a finite field. -/
theorem natCard_point_eq [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card ((C • W).toAffine.Point) = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv C W)

end WeierstrassCurve.VariableChange

namespace NT0181VariableChange
variable {K : Type*} [Field K] [DecidableEq K]
lemma subX (W : WeierstrassCurve K) (C : VariableChange K)
    (x₁ y₁ x₂ y₂ : K) (hx : x₁ ≠ x₂) :
    W.toAffine.addX (C.u^2*x₁+C.r) (C.u^2*x₂+C.r)
      (W.toAffine.slope (C.u^2*x₁+C.r) (C.u^2*x₂+C.r)
        (C.u^3*y₁+C.u^2*C.s*x₁+C.t)
        (W.toAffine.negY (C.u^2*x₂+C.r) (C.u^3*y₂+C.u^2*C.s*x₂+C.t))) =
      C.u^2*((C • W).toAffine.addX x₁ x₂
        ((C • W).toAffine.slope x₁ x₂ y₁ ((C • W).toAffine.negY x₂ y₂)))+C.r := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hx' : (C.u : K)^2*x₁+C.r ≠ C.u^2*x₂+C.r := by
    intro he
    exact hx ((mul_left_cancel₀ (pow_ne_zero 2 hu)) (add_right_cancel he))
  rw [Affine.slope_of_X_ne hx',Affine.slope_of_X_ne hx]
  simp only [Affine.addX,Affine.negY]
  change _ = C.u^2 * (((y₁-(-y₂-(C • W).a₁*x₂-(C • W).a₃))/(x₁-x₂))^2+
    (C • W).a₁*((y₁-(-y₂-(C • W).a₁*x₂-(C • W).a₃))/(x₁-x₂))-
      (C • W).a₂-x₁-x₂)+C.r
  rw [variableChange_a₁,variableChange_a₂,variableChange_a₃]
  simp only [Units.val_inv_eq_inv_val]
  rw [show (C.u : K)^2*x₁+C.r-(C.u^2*x₂+C.r) = C.u^2*(x₁-x₂) by ring]
  field_simp [hu,sub_ne_zero.mpr hx]
  ring
end NT0181VariableChange

namespace NT0181Generic
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance nt0181VariableChangeInstance1 : Module.Free K[X] W.toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181VariableChangeInstance2 : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
local instance nt0181VariableChangeInstance3 : FaithfulSMul K[X] W.toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial K[X] W.toAffine.CoordinateRing
local instance nt0181VariableChangeInstance4 : FaithfulSMul K[X] W.toAffine.FunctionField :=
  FractionRing.instFaithfulSMul K[X] W.toAffine.CoordinateRing
local instance nt0181VariableChangeInstance5 : Algebra (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.liftAlgebra K W.toAffine.FunctionField
local instance nt0181VariableChangeInstance6 : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
  RatFunc.isScalarTower_liftAlgebra K W.toAffine.FunctionField
local instance nt0181VariableChangeInstance7 : IsScalarTower K K[X] (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181VariableChangeInstance8 : IsScalarTower K K (FF W) :=
  IsScalarTower.of_algebraMap_eq fun a => rfl
local instance nt0181VariableChangeInstance9 : DecidableEq (FF W) := Classical.decEq _


variable (C : VariableChange K)
local instance nt0181VCFree : Module.Free K[X] (C • W).toAffine.CoordinateRing :=
  Module.Free.of_basis (CoordinateRing.basis _)
local instance nt0181VCFinite : Module.Finite K[X] (C • W).toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis _)
local instance nt0181VCFaithful : FaithfulSMul K[X] (C • W).toAffine.CoordinateRing :=
  Module.Free.instFaithfulSMulOfNontrivial _ _
local instance nt0181VCFaithfulFF : FaithfulSMul K[X] (FF (C • W)) :=
  FractionRing.instFaithfulSMul K[X] (C • W).toAffine.CoordinateRing
local instance nt0181VCRat : Algebra (RatFunc K) (FF (C • W)) := RatFunc.liftAlgebra _ _
local instance nt0181VCRatTower : IsScalarTower K[X] (RatFunc K) (FF (C • W)) :=
  RatFunc.isScalarTower_liftAlgebra _ _
local instance nt0181VCTowerPoly : IsScalarTower K K[X] (FF (C • W)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance nt0181VCTowerSelf : IsScalarTower K K (FF (C • W)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance nt0181VCDecEq : DecidableEq (FF (C • W)) := Classical.decEq _

def vcX : FF (C • W) :=
  algebraMap K (FF (C • W)) (C.u : K)^2 * genericX (C • W) + algebraMap K (FF (C • W)) C.r

def vcY : FF (C • W) :=
  algebraMap K (FF (C • W)) (C.u : K)^3 * genericY (C • W) +
    algebraMap K (FF (C • W)) (C.u : K)^2 * algebraMap K (FF (C • W)) C.s *
      genericX (C • W) + algebraMap K (FF (C • W)) C.t

lemma vc_equation : (W.baseChange (FF (C • W))).toAffine.Equation (vcX W C) (vcY W C) := by
  have he := (VariableChange.equation_mapAffineCoordinates_iff
    (C.baseChange (FF (C • W))) (W.baseChange (FF (C • W)))
      (genericX (C • W),genericY (C • W))).mp
  rw [WeierstrassCurve.map_variableChange] at he
  exact he (generic_equation (C • W))

lemma vcX_transcendental : Transcendental K (vcX W C) := by
  have ht := genericX_transcendental (C • W)
  have ha : algebraMap K (FF (C • W)) ((C.u : K)^2) ≠ 0 :=
    by simpa only [map_zero] using
      (algebraMap K (FF (C • W))).injective.ne (pow_ne_zero 2 C.u.ne_zero)
  intro h
  apply ht
  have he : genericX (C • W) =
      (vcX W C - algebraMap K (FF (C • W)) C.r) /
        algebraMap K (FF (C • W)) ((C.u : K)^2) := by
    simp only [vcX,map_pow,add_sub_cancel_right]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 2
      (by simpa only [map_zero] using (algebraMap K (FF (C • W))).injective.ne C.u.ne_zero))).symm
  rw [he]
  rw [div_eq_mul_inv]
  exact (h.sub (isAlgebraic_algebraMap C.r)).mul (isAlgebraic_algebraMap ((C.u : K)^2)).inv

def fieldVariableChange : FF W →ₐ[K] FF (C • W) :=
  fieldTo W _ _ (vc_equation W C) (vcX_transcendental W C)

@[simp] lemma fieldVariableChange_X : fieldVariableChange W C (genericX W) = vcX W C :=
  fieldTo_genericX ..
@[simp] lemma fieldVariableChange_Y : fieldVariableChange W C (genericY W) = vcY W C :=
  fieldTo_genericY ..

lemma map_rat_X : algebraMap (RatFunc K) (FF W) RatFunc.X = genericX W := by
  rw [← RatFunc.algebraMap_X,← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF W)]
  rfl

lemma fieldVariableChange_rat (r : RatFunc K) :
    fieldVariableChange W C (algebraMap (RatFunc K) (FF W) r) =
      algebraMap (RatFunc K) (FF (C • W))
        (NT0181RatDegree.affineSub ((C.u : K)^2) C.r (pow_ne_zero 2 C.u.ne_zero) r) := by
  have he : (fieldVariableChange W C).toRingHom.comp (algebraMap (RatFunc K) (FF W)) =
      (algebraMap (RatFunc K) (FF (C • W))).comp
        (NT0181RatDegree.affineSub ((C.u : K)^2) C.r (pow_ne_zero 2 C.u.ne_zero)).toRingHom := by
    apply IsFractionRing.injective_comp_algebraMap (A := K[X])
    apply Polynomial.ringHom_ext
    · intro a
      change fieldVariableChange W C
        (algebraMap (RatFunc K) (FF W) (algebraMap K[X] (RatFunc K) (Polynomial.C a))) =
        algebraMap (RatFunc K) (FF (C • W))
          (NT0181RatDegree.affineSub _ _ _ (algebraMap K[X] (RatFunc K) (Polynomial.C a)))
      rw [NT0181RatDegree.affineSub_poly,Polynomial.aeval_C]
      simp only [← IsScalarTower.algebraMap_apply K[X] (RatFunc K),map_C_FF,AlgHom.commutes]
      rw [RatFunc.algebraMap_eq_C,map_rat_C]
    · change fieldVariableChange W C
        (algebraMap (RatFunc K) (FF W) (algebraMap K[X] (RatFunc K) X)) =
        algebraMap (RatFunc K) (FF (C • W))
          (NT0181RatDegree.affineSub _ _ _ (algebraMap K[X] (RatFunc K) X))
      change fieldVariableChange W C (algebraMap (RatFunc K) (FF W) RatFunc.X) =
        algebraMap (RatFunc K) (FF (C • W))
          (NT0181RatDegree.affineSub _ _ _ RatFunc.X)
      rw [map_rat_X,fieldVariableChange_X,NT0181RatDegree.affineSub_X]
      simp only [map_add,map_mul,map_pow,map_rat_C,map_rat_X]
      rfl
  exact RingHom.congr_fun he r

lemma exists_rat_data (P : oddPoints W) (hpos : 0 < xHeight W P) :
    ∃ (r : RatFunc K) (x y : FF W) (h : (W.baseChange (FF W)).toAffine.Nonsingular x y),
      P.val = Point.some x y h ∧ algebraMap (RatFunc K) (FF W) r = x ∧
        xDegree W P = (NT0181RatDegree.degree r : ℤ) := by
  obtain ⟨e,he,hgen⟩ := exists_oddMap_generic W P hpos
  let r := rationalMap W e he RatFunc.X
  have hr : algebraMap (RatFunc K) (FF W) r = e (genericX W) := by
    simpa only [r,map_rat_X] using rationalMap_spec W e he RatFunc.X
  have hp : P.val = Point.some (e (genericX W)) (e (genericY W))
      ((Affine.baseChange_nonsingular (W := W) _ _ e.injective).mpr
        (Affine.equation_iff_nonsingular.mp (generic_equation W))) := by
    change P.val = Point.map (W' := W) (S := K) e (genericPoint W)
    exact (congrArg Subtype.val hgen).symm
  refine ⟨r,_,_,_,hp,hr,?_⟩
  rw [xDegree_apply,xHeight_eq_ratDegree W P _ _ _ hp r hr]

variable [Fintype K]

lemma genericX_frob_ne : genericX W ≠ genericX W ^ Fintype.card K := by
  intro h
  have hp : (X : K[X]) = X^Fintype.card K :=
    FaithfulSMul.algebraMap_injective K[X] (FF W) (by
      simpa only [map_pow,genericX] using h)
  have hd := congrArg Polynomial.natDegree hp
  simp only [natDegree_pow,natDegree_X,mul_one] at hd
  have := Fintype.one_lt_card (α := K)
  omega

def frobSubX : FF W := (W.baseChange (FF W)).toAffine.addX (genericX W)
  (genericX W ^ Fintype.card K)
  ((W.baseChange (FF W)).toAffine.slope (genericX W) (genericX W ^ Fintype.card K)
    (genericY W) ((W.baseChange (FF W)).toAffine.negY (genericX W ^ Fintype.card K)
      (genericY W ^ Fintype.card K)))

lemma one_sub_frob_xRep :
    (genericOddPoint W - frobOdd W (genericOddPoint W)).val.xRep = ![frobSubX W,1] := by
  let hP := Affine.equation_iff_nonsingular.mp (generic_equation W)
  let hQ := (Affine.baseChange_nonsingular (W := W) _ _
    (FiniteField.frobeniusAlgHom K (FF W)).injective).mpr hP
  change (Point.some (genericX W) (genericY W) hP -
    Point.some (genericX W ^ Fintype.card K) (genericY W ^ Fintype.card K) hQ).xRep = _
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne (genericX_frob_ne W)]
  rfl

lemma rat_data_x_eq_frobSubX (r : RatFunc K) (x y : FF W) (h)
    (hp : (genericOddPoint W - frobOdd W (genericOddPoint W)).val = Point.some x y h) :
    x = frobSubX W := by
  have hh := congrArg (fun v : Fin 2 → FF W => v 0) (one_sub_frob_xRep W)
  simpa only [hp,Point.xRep_some,Matrix.cons_val_zero] using hh

lemma fieldVariableChange_frobSubX :
    fieldVariableChange W C (frobSubX W) =
      algebraMap K (FF (C • W)) (C.u : K)^2 * frobSubX (C • W) +
        algebraMap K (FF (C • W)) C.r := by
  have hxq : vcX W C ^ Fintype.card K =
      algebraMap K (FF (C • W)) (C.u : K)^2 *
        genericX (C • W) ^ Fintype.card K + algebraMap K (FF (C • W)) C.r := by
    change (FiniteField.frobeniusAlgHom K (FF (C • W))) (vcX W C) = _
    simp only [vcX,map_add,map_mul,map_pow,AlgHom.commutes,FiniteField.frobeniusAlgHom_apply]
  have hyq : vcY W C ^ Fintype.card K =
      algebraMap K (FF (C • W)) (C.u : K)^3 * genericY (C • W) ^ Fintype.card K +
        algebraMap K (FF (C • W)) (C.u : K)^2 * algebraMap K (FF (C • W)) C.s *
          genericX (C • W) ^ Fintype.card K + algebraMap K (FF (C • W)) C.t := by
    change (FiniteField.frobeniusAlgHom K (FF (C • W))) (vcY W C) = _
    simp only [vcY,map_add,map_mul,map_pow,AlgHom.commutes,FiniteField.frobeniusAlgHom_apply]
  have hs := NT0181VariableChange.subX (W.baseChange (FF (C • W)))
    (C.baseChange (FF (C • W))) (genericX (C • W)) (genericY (C • W))
      (genericX (C • W)^Fintype.card K) (genericY (C • W)^Fintype.card K)
        (genericX_frob_ne (C • W))
  rw [WeierstrassCurve.map_variableChange] at hs
  conv_lhs => rw [frobSubX]
  rw [← Affine.baseChange_addX (f := fieldVariableChange W C),
    ← Affine.baseChange_slope (f := fieldVariableChange W C),
    ← Affine.baseChange_negY (f := fieldVariableChange W C)]
  simp only [fieldVariableChange_X,fieldVariableChange_Y,map_pow,hxq,hyq]
  exact hs

lemma xDegree_one_sub_frob_variableChange :
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      xDegree (C • W) (genericOddPoint (C • W) - frobOdd (C • W) (genericOddPoint (C • W))) := by
  have hpos : 0 < xHeight W (genericOddPoint W - frobOdd W (genericOddPoint W)) := by
    simpa only [pow_one] using one_sub_frob_degree_pos W 1 (by omega)
  have hpos' : 0 < xHeight (C • W)
      (genericOddPoint (C • W) - frobOdd (C • W) (genericOddPoint (C • W))) := by
    simpa only [pow_one] using one_sub_frob_degree_pos (C • W) 1 (by omega)
  obtain ⟨r,x,y,h,hp,hr,hd⟩ := exists_rat_data W _ hpos
  obtain ⟨s,x',y',h',hp',hr',hd'⟩ := exists_rat_data (C • W) _ hpos'
  have hx := rat_data_x_eq_frobSubX W r x y h hp
  have hx' := rat_data_x_eq_frobSubX (C • W) s x' y' h' hp'
  have heq : NT0181RatDegree.affineSub ((C.u : K)^2) C.r (pow_ne_zero 2 C.u.ne_zero) r =
      RatFunc.C ((C.u : K)^2)*s+RatFunc.C C.r := by
    apply (algebraMap (RatFunc K) (FF (C • W))).injective
    rw [← fieldVariableChange_rat,hr,hx,fieldVariableChange_frobSubX,← hx',← hr']
    simp only [map_add,map_mul,map_rat_C,map_pow]
  rw [hd,hd']
  apply congrArg (fun m : ℕ => (m : ℤ))
  calc
    NT0181RatDegree.degree r = NT0181RatDegree.degree
        (NT0181RatDegree.affineSub ((C.u : K)^2) C.r (pow_ne_zero 2 C.u.ne_zero) r) :=
      (NT0181RatDegree.degree_affineSub _ _ _ r).symm
    _ = NT0181RatDegree.degree s := by
      rw [heq,NT0181RatDegree.degree_affine _ _ (pow_ne_zero 2 C.u.ne_zero)]

lemma one_sub_frob_degree_count :
    xDegree W (genericOddPoint W - frobOdd W (genericOddPoint W)) =
      (Nat.card W.toAffine.Point : ℤ) := by
  classical
  by_cases hchar : ringChar K = 2
  · haveI : CharP K 2 := ringChar.of_eq hchar
    obtain ⟨C,hC⟩ := W.exists_variableChange_isCharTwoNF
    rw [xDegree_one_sub_frob_variableChange W C]
    have hc : Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
      VariableChange.natCard_point_eq C W
    cases hC with
    | of_j_ne_zero => rw [one_sub_frob_degree_count_ordinary,hc]
    | of_j_eq_zero => rw [one_sub_frob_degree_count_super,hc]
  · letI : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hchar)
    obtain ⟨C,hC⟩ := W.exists_variableChange_isCharNeTwoNF
    letI := hC
    rw [xDegree_one_sub_frob_variableChange W C,one_sub_frob_degree_count_of_odd_nf _ hchar,
      VariableChange.natCard_point_eq C W]

end NT0181Generic
end
#print axioms NT0181Generic.fieldVariableChange_X

#print axioms NT0181Generic.exists_rat_data
#print axioms NT0181Generic.fieldVariableChange_rat

#print axioms NT0181Generic.fieldVariableChange_frobSubX

#print axioms NT0181Generic.one_sub_frob_degree_count
end NT0181FinalPart16


section NT0181FinalPart17

/- NT0181: finish the actual count identity and the exact benchmark target. -/
noncomputable section
namespace NT0181Generic
open WeierstrassCurve
variable {K : Type*} [Field K] [Fintype K] (W : WeierstrassCurve K) [W.IsElliptic]

lemma geometricCountIdentity : GeometricCountIdentity W := by
  constructor
  · exact one_sub_frob_degree_count W
  · intro n hn Fn _ _ _ hfin
    have hcard : Fintype.card Fn = Fintype.card K ^ n := by
      rw [Module.card_eq_pow_finrank (K := K),hfin]
    rw [xDegree_one_sub_frob_pow_baseChange W Fn n hcard]
    exact one_sub_frob_degree_count (W.baseChange Fn)

end NT0181Generic
end

namespace GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5
open WeierstrassCurve PowerSeries
theorem thm_2_4 (q : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = q) (W : WeierstrassCurve F) [W.IsElliptic]
    (V : SmoothProjVariety q) (hdim : V.dim = 1)
    (Z : ℚ⟦X⟧) (hZ : IsZetaFunction V Z)
    (hVcount : ∀ n, 1 ≤ n → ∃ (Fn : Type) (_ : Field Fn) (_ : Fintype Fn)
        (_ : Algebra F Fn),
        Module.finrank F Fn = n ∧
          V.pointCount n = Nat.card (W.baseChange Fn).toAffine.Point)
    (hVcount1 : V.pointCount 1 = Nat.card W.toAffine.Point)
    (a : ℤ) (ha : a = (q : ℤ) + 1 - Nat.card W.toAffine.Point) :
    ∃ (α β : ℂ),
      -- closed rational form, as a power-series identity
      ((((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
          Polynomial ℚ) : ℚ⟦X⟧) * Z
        = ((1 - Polynomial.C (a : ℚ) * Polynomial.X
            + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) : ℚ⟦X⟧)) ∧
      -- genuine functional equation Z(1/(qT)) = Z(T): the rational form `Zrat` of Z
      -- (Np/Dp, tied to Z via the LaurentSeries embedding) is invariant under T ↦ 1/(qT)
      (∃ Zrat : RatFunc ℚ,
        -- Zrat is the rational function Np/Dp ...
        Zrat =
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2)
              / algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X)) ∧
        -- ... and it IS the rational form of Z: Z and Zrat agree inside the common
        -- overring LaurentSeries ℚ (this is clause (i) read in the fraction field)
        (HahnSeries.ofPowerSeries ℤ ℚ) Z = (Zrat : LaurentSeries ℚ) ∧
        -- the functional equation: Zrat is invariant under T ↦ 1/(qT)
          (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                (1 - Polynomial.C (a : ℚ) * Polynomial.X
                  + Polynomial.C (q : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ))
              / (Polynomial.aeval ((RatFunc.C (q : ℚ) * RatFunc.X)⁻¹)
                ((1 - Polynomial.X) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) :
                  Polynomial ℚ))
            = Zrat) ∧
      -- factorization 1 - aT + qT² = (1-αT)(1-βT) with |α|=|β|=√q
      ((1 : Polynomial ℂ) - Polynomial.C (a : ℂ) * Polynomial.X
          + Polynomial.C (q : ℂ) * Polynomial.X ^ 2
        = (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ∧
      ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  exact thm_2_4_of_geometric_count q F hq W V hdim Z hZ hVcount hVcount1 a ha
    (NT0181Generic.geometricCountIdentity W)

end GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5

#print axioms NT0181Generic.geometricCountIdentity
#print axioms GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5.thm_2_4
end NT0181FinalPart17


#print axioms GTM106Arith_Ch5_P143.GTM106.NumberTheoryBenchmark.Ch5.thm_2_4
