/- @problem
id:          NT-0188
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P221
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch8_P221.lean
status:      in-review
targets:     lem_4_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/198
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- NT0188 scratch: elementary height bounds and Northcott over the rationals.
   All proof-only material will be inlined into the final file. -/
namespace NT0188Height
open scoped Classical
open NumberField Height

lemma sup_two (a b : ℝ) : (⨆ i : Fin 2, ![a,b] i) = max a b := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup ![a,b] (0 : Fin 2)) (Finite.le_ciSup ![a,b] (1 : Fin 2))

lemma finitePlace_int_le_one (v : FinitePlace ℚ) (a : ℤ) : v (a : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one_of_isNonarchimedean (f := v.val) v.add_le

lemma finitePlace_coprime (v : FinitePlace ℚ) (a b : ℤ) (hab : IsCoprime a b) :
    max (v (a : ℚ)) (v (b : ℚ)) = 1 := by
  obtain ⟨s, t, hst⟩ := hab
  apply le_antisymm
  · exact max_le (finitePlace_int_le_one v a) (finitePlace_int_le_one v b)
  · have he : (s : ℚ) * a + (t : ℚ) * b = 1 := by exact_mod_cast hst
    have hh := v.add_le ((s : ℚ) * a) ((t : ℚ) * b)
    rw [he, map_one, map_mul, map_mul] at hh
    calc
      1 ≤ max (v (s : ℚ) * v (a : ℚ)) (v (t : ℚ) * v (b : ℚ)) := hh
      _ ≤ max (1 * v (a : ℚ)) (1 * v (b : ℚ)) := by
        gcongr <;> exact finitePlace_int_le_one _ _
      _ = _ := by simp

lemma rat_height_pair (a b : ℤ) (hab : IsCoprime a b) (hb : b ≠ 0) :
    Height.mulHeight ![(a : ℚ), (b : ℚ)] = max (|(a : ℝ)|) (|(b : ℝ)|) := by
  have hvec : ![(a : ℚ), (b : ℚ)] ≠ 0 := by
    intro h
    have := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, Int.cast_eq_zero] at this
    exact hb this
  rw [NumberField.mulHeight_eq hvec]
  have hv (v : FinitePlace ℚ) : (⨆ i : Fin 2, v (![(a : ℚ), (b : ℚ)] i)) = 1 := by
    have hi : (fun i : Fin 2 => v (![(a : ℚ), (b : ℚ)] i)) =
        ![v (a : ℚ), v (b : ℚ)] := by ext i; fin_cases i <;> rfl
    rw [hi, sup_two]
    exact finitePlace_coprime v a b hab
  simp_rw [hv]
  simp only [finprod_one, mul_one, Fintype.prod_unique]
  have hm : (default : InfinitePlace ℚ).mult = 1 := by
    simp only [InfinitePlace.mult, show InfinitePlace.IsReal (default : InfinitePlace ℚ) from Rat.isReal_infinitePlace, ite_true]
  rw [hm, pow_one]
  have hi : (fun i : Fin 2 => (default : InfinitePlace ℚ) (![(a : ℚ), (b : ℚ)] i)) =
      ![|(a : ℝ)|, |(b : ℝ)|] := by
    ext i
    fin_cases i <;> simp [Int.norm_eq_abs, Int.cast_abs]
  rw [hi, sup_two]

lemma rat_height_eq (x : ℚ) :
    Height.mulHeight₁ x = max (|(x.num : ℝ)|) (x.den : ℝ) := by
  conv_lhs => rw [← Rat.num_div_den x, Height.mulHeight₁_div_eq_mulHeight]
  have hc : IsCoprime x.num (x.den : ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  simpa using rat_height_pair x.num x.den hc (by exact_mod_cast x.den_ne_zero)

lemma rational_northcott (C : ℝ) : {x : ℚ | Height.logHeight₁ x ≤ C}.Finite := by
  let N : ℕ := ⌈Real.exp C⌉₊
  have hb : ∀ x : ℚ, Height.logHeight₁ x ≤ C →
      x.num ∈ Finset.Icc (-(N : ℤ)) N ∧ x.den ∈ Finset.range (N + 1) := by
    intro x hx
    have hh : max (|(x.num : ℝ)|) (x.den : ℝ) ≤ N := by
      have he := Real.exp_le_exp.mpr hx
      rw [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (Height.mulHeight₁_pos x),
        rat_height_eq] at he
      exact he.trans (Nat.le_ceil _)
    constructor
    · rw [Finset.mem_Icc]
      have := abs_le.mp ((le_max_left _ _).trans hh)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact_mod_cast (le_max_right _ _).trans hh
  let f : ℚ → ℤ × ℕ := fun x => (x.num, x.den)
  have hf : Function.Injective f := by
    intro x y h
    have hn : x.num = y.num := congrArg Prod.fst h
    have hd : x.den = y.den := congrArg Prod.snd h
    rw [← Rat.num_div_den x, ← Rat.num_div_den y, hn, hd]
  exact ((Finset.finite_toSet ((Finset.Icc (-(N : ℤ)) N).product
    (Finset.range (N + 1)))).preimage hf.injOn).subset fun x hx => by
      simpa [f, Finset.mem_product] using hb x hx

end NT0188Height

namespace NT0188Polynomial
open scoped Classical
open Polynomial

lemma eval_hom_one (p : ℚ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (x : ℚ) :
    MvPolynomial.eval ![x, 1] (p.homogenize n) = p.eval x := by
  simpa using p.eval_homogenize hp ![x, 1] (by simp)

noncomputable def doublePolys (A B : ℚ) : Fin 2 → ℚ[X] :=
  ![X ^ 4 - C (2 * A) * X ^ 2 - C (8 * B) * X + C (A ^ 2),
    C 4 * (X ^ 3 + C A * X + C B)]

lemma double_degree (A B : ℚ) (i : Fin 2) : (doublePolys A B i).natDegree ≤ 4 := by
  fin_cases i <;> simp [doublePolys] <;>
    compute_degree!

noncomputable def doubleBezout (A B : ℚ) : Fin 2 × Fin 2 → ℚ[X] :=
  let D := 4 * A ^ 3 + 27 * B ^ 2
  ![![C (3 * B * (A ^ 3 + 8 * B ^ 2) / D) +
        C (A * (3 * A ^ 3 + 22 * B ^ 2) / D) * X -
        C (A ^ 2 * B / D) * X ^ 2 + X ^ 3,
      C (-3 * A ^ 2 * (A ^ 3 + 8 * B ^ 2) / (4 * D)) +
        C (B * (13 * A ^ 3 + 96 * B ^ 2) / (2 * D)) * X +
        C (A * (5 * A ^ 3 + 32 * B ^ 2) / (4 * D)) * X ^ 2 +
        C (A ^ 2 * B / (4 * D)) * X ^ 3],
    ![C (4 * A / D) + C (3 / D) * X ^ 2,
      C (27 * B / (4 * D)) + C (5 * A / (4 * D)) * X -
        C (3 / (4 * D)) * X ^ 3]].uncurry

lemma double_bezout_degree (A B : ℚ) (i : Fin 2 × Fin 2) :
    (doubleBezout A B i).natDegree ≤ 3 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [doubleBezout] <;> compute_degree!

lemma double_lower (A B : ℚ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, ∀ x : ℚ,
      C + 4 * Height.logHeight₁ x ≤
        Height.logHeight ![x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2,
          4 * (x ^ 3 + A * x + B)] := by
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
    fun i => (doubleBezout A B i).homogenize 3
  obtain ⟨C, hC⟩ := Height.logHeight_eval_ge' (M := 3) (N := 4)
    (fun i => Polynomial.isHomogeneous_homogenize (doubleBezout A B i))
  refine ⟨C, fun x => ?_⟩
  have he (k : Fin 2) :
      ∑ j : Fin 2, MvPolynomial.eval ![x,1] (q (k,j)) *
        MvPolynomial.eval ![x,1] ((doublePolys A B j).homogenize 4) =
          (![x,1] k) ^ (3 + 4) := by
    simp only [q, eval_hom_one _ (double_bezout_degree A B _),
      eval_hom_one _ (double_degree A B _), Fin.sum_univ_two]
    fin_cases k <;>
      dsimp [doubleBezout, doublePolys] <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] <;>
      field_simp [hD] <;> ring_nf <;>
      field_simp [show B ^ 2 * 27 + A ^ 3 * 4 ≠ 0 by intro hh; apply hD; linear_combination hh] <;> ring
  have hh := hC (fun i => (doublePolys A B i).homogenize 4) he
  simp only [eval_hom_one _ (double_degree A B _), ← Height.logHeight₁_eq_logHeight] at hh
  have hv : (fun i => (doublePolys A B i).eval x) =
      ![x ^ 4 - 2*A*x^2 - 8*B*x + A^2, 4*(x^3+A*x+B)] := by
    ext i
    fin_cases i <;> simp [doublePolys]
  simpa only [hv, Nat.cast_ofNat] using hh

noncomputable def translatePolys (A B u : ℚ) : Fin 3 → ℚ[X] :=
  ![(C u * X - C A) ^ 2 - C (4 * B) * (X + C u),
    C 2 * ((X + C u) * (C u * X + C A) + C (2 * B)),
    (X - C u) ^ 2]

lemma translate_degree (A B u : ℚ) (i : Fin 3) :
    (translatePolys A B u i).natDegree ≤ 2 := by
  fin_cases i <;> simp [translatePolys] <;> compute_degree!

lemma translate_upper (A B u : ℚ) :
    ∃ C : ℝ, ∀ x : ℚ,
      Height.logHeight ![(x*u-A)^2-4*B*(x+u),
        2*((x+u)*(x*u+A)+2*B), (x-u)^2] ≤ C + 2 * Height.logHeight₁ x := by
  obtain ⟨C, hC⟩ := Height.logHeight_eval_le'
    (fun i => Polynomial.isHomogeneous_homogenize (translatePolys A B u i) (n := 2))
  refine ⟨C, fun x => ?_⟩
  have hh := hC ![x,1]
  simp only [eval_hom_one _ (translate_degree A B u _),
    ← Height.logHeight₁_eq_logHeight] at hh
  have hv : (fun i => (translatePolys A B u i).eval x) =
      ![(x*u-A)^2-4*B*(x+u), 2*((x+u)*(x*u+A)+2*B), (x-u)^2] := by
    ext i
    fin_cases i <;> dsimp [translatePolys] <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] <;> ring
  simpa only [hv, Nat.cast_ofNat] using hh

end NT0188Polynomial


namespace GTM106Arith_Ch8_P221


set_option maxErrors 800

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

end Setup
/-- The genuine `x`-coordinate `x(P)` of a point `P ∈ E(ℚ)` relative to the given
Weierstrass equation: `x(O) = 0` (convention) and `x(some x y h) = x`.  This is
the real `x`-coordinate extracted by pattern-matching on `W.toAffine.Point`, not a
free function. -/
def xCoordOf (W : WeierstrassCurve ℚ) : PointK W → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- (P221, logarithmic height on `E(ℚ)`).  Relative to a chosen Weierstrass
equation, `h_x : E(ℚ) → ℝ` is the **logarithmic Weil height** `Height.logHeight₁`
of the `x`-coordinate `x(P) ∈ ℚ` (with the convention `x(O) = 0`, giving the
junk value `Height.logHeight₁ 0 = 0`, matching the book's `h_x(O) = 0`).  This is
Mathlib's genuine absolute logarithmic height of a field element, not an ad-hoc
function.

FIDELITY: `Height.logHeight₁ (t : ℚ) = log (Height.mulHeight₁ t)`, and on `ℚ`
(a `NumberField`, via `NumberField.instAdmissibleAbsValues`) the multiplicative
Weil height `Height.mulHeight₁ t` equals exactly the book's naive height
`H(t) = max{|p|, |q|}` for `t = p/q` in lowest terms — by the product formula on
`ℚ`, the single archimedean place contributes `max |t| 1` and the finite places
contribute `(t.den : ℝ)`, whose product is `max |t.num| t.den`.  So this is the
*same* height as the book's `max(|num|, den)`, now supplied as the genuine
Mathlib Weil height `Height.logHeight₁` rather than a hand-rolled `max`. -/
noncomputable def logHeight (W : WeierstrassCurve ℚ) (P : PointK W) : ℝ :=
  Height.logHeight₁ (xCoordOf W P)

lemma finite_x_fiber (W : WeierstrassCurve ℚ) (x : ℚ) : {P : PointK W | xCoordOf W P = x}.Finite := by
  classical
  by_cases he : ∃ y : ℚ, W.toAffine.Nonsingular x y
  · obtain ⟨y, hy⟩ := he
    let Q : PointK W := .some x y hy
    apply (Set.toFinite ({0, Q, -Q} : Set (PointK W))).subset
    intro P hP
    cases P with
    | zero => simp [show (Affine.Point.zero : PointK W) = 0 from rfl]
    | some x' y' h' =>
      change x' = x at hP
      subst x'
      rcases W.toAffine.Y_eq_of_X_eq h'.left hy.left rfl with hh | hh
      · subst y'; simp [Q]
      · subst y'; simp [Q, WeierstrassCurve.Affine.Point.neg_some]
  · apply (Set.finite_singleton (0 : PointK W)).subset
    intro P hP
    cases P with
    | zero => simp [show (Affine.Point.zero : PointK W) = 0 from rfl]
    | some x' y' h' =>
      change x' = x at hP
      subst x'
      exact (he ⟨y', h'⟩).elim

lemma short_equation (W : WeierstrassCurve ℚ) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  simpa [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃] using h.left

lemma short_discr (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  intro h
  apply W.isUnit_Δ.ne_zero
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₂, ha₃]
  linear_combination -16 * h

lemma double_x (W : WeierstrassCurve ℚ) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    xCoordOf W ((2 : ℤ) • (.some x y h : PointK W)) =
      (x ^ 4 - 2 * W.a₄ * x ^ 2 - 8 * W.a₆ * x + W.a₄ ^ 2) /
        (4 * (x ^ 3 + W.a₄ * x + W.a₆)) := by
  rw [show (2 : ℤ) • (.some x y h : PointK W) =
    (.some x y h : PointK W) + .some x y h by simp [two_zsmul]]
  have he := short_equation W ha₁ ha₂ ha₃ h
  by_cases hy : y = 0
  · subst y
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    · simp only [xCoordOf]
      rw [show x ^ 3 + W.a₄ * x + W.a₆ = 0 by nlinarith [he], mul_zero, div_zero]
    · simp [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  · have hn : y ≠ W.toAffine.negY x y := by
      simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃, zero_mul, sub_zero]
      intro hh
      exact hy (by linarith)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn]
    dsimp only [xCoordOf]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      ha₁, ha₂, ha₃, zero_mul, mul_zero, zero_add, sub_zero]
    rw [← he]
    field_simp
    linear_combination -32 * x * he

lemma translate_sym (W : WeierstrassCurve ℚ) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) {x y u v : ℚ} (h : W.toAffine.Nonsingular x y)
    (h₀ : W.toAffine.Nonsingular u v) (hxu : x ≠ u) :
    let P : PointK W := .some x y h
    let Q : PointK W := .some u v h₀
    ![xCoordOf W (P+Q) * xCoordOf W (P-Q), xCoordOf W (P+Q) + xCoordOf W (P-Q), 1] =
      ((x-u)^2)⁻¹ • ![(x*u-W.a₄)^2-4*W.a₆*(x+u),
        2*((x+u)*(x*u+W.a₄)+2*W.a₆), (x-u)^2] := by
  have he := short_equation W ha₁ ha₂ ha₃ h
  have he₀ := short_equation W ha₁ ha₂ ha₃ h₀
  dsimp only
  rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.add_of_X_ne hxu,
    WeierstrassCurve.Affine.Point.add_of_X_ne hxu]
  simp only [xCoordOf, WeierstrassCurve.Affine.slope_of_X_ne hxu,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    ha₁, ha₂, ha₃, zero_mul, mul_zero, zero_add, sub_zero]
  ext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;>
    field_simp [sub_ne_zero.mpr hxu]
  · linear_combination (y^2 - 2*v^2 - x^3 + 2*x^2*u + 2*x*u^2 - 2*u^3 + W.a₄*x + W.a₆) * he +
        (v^2 - 4*x^3 + 2*x^2*u + 2*x*u^2 - u^3 - 2*W.a₄*x + W.a₄*u - W.a₆) * he₀
  · nlinarith [he, he₀]


lemma point_height_nonneg (W : WeierstrassCurve ℚ) (P : PointK W) : 0 ≤ logHeight W P :=
  Height.zero_le_logHeight₁ _

lemma finite_height (W : WeierstrassCurve ℚ) (C : ℝ) : {P : PointK W | logHeight W P ≤ C}.Finite := by
  apply Set.Finite.of_finite_fibers (xCoordOf W)
  · exact (NT0188Height.rational_northcott C).subset (by rintro x ⟨P,hP,rfl⟩; exact hP)
  · intro x hx
    exact (finite_x_fiber W x).subset (by intro P hP; exact hP.2)

lemma double_height (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    ∃ C₂ : ℝ, ∀ P : PointK W,
        logHeight W ((2 : ℤ) • P) ≥ 4 * logHeight W P - C₂ := by
  obtain ⟨C, hC⟩ := NT0188Polynomial.double_lower W.a₄ W.a₆ (short_discr W ha₁ ha₂ ha₃)
  refine ⟨max (-C) 0, fun P => ?_⟩
  cases P with
  | zero =>
    change logHeight W ((2 : ℤ) • (0 : PointK W)) ≥ _
    simp only [smul_zero, logHeight, xCoordOf, Height.logHeight₁_zero, mul_zero, zero_sub]
    exact neg_nonpos.mpr (le_max_right _ _)
  | some x y h =>
    have hh := hC x
    rw [← Height.logHeight₁_div_eq_logHeight] at hh
    change _ ≤ Height.logHeight₁ _ at hh
    rw [← double_x W ha₁ ha₂ ha₃ h] at hh
    change C + 4 * logHeight W (.some x y h) ≤ logHeight W ((2 : ℤ) • (.some x y h : PointK W)) at hh
    have hm := le_max_left (-C) 0
    linarith

lemma translate_height (W : WeierstrassCurve ℚ)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (P₀ : PointK W) :
    ∃ C₁ : ℝ, ∀ P : PointK W, logHeight W (P+P₀) ≤ 2 * logHeight W P + C₁ := by
  classical
  cases P₀ with
  | zero =>
    refine ⟨0, fun P => ?_⟩
    change logHeight W (P+0) ≤ _
    rw [add_zero]
    linarith [point_height_nonneg W P]
  | some u v h₀ =>
    let Q : PointK W := .some u v h₀
    obtain ⟨C, hC⟩ := NT0188Polynomial.translate_upper W.a₄ W.a₆ u
    obtain ⟨D, hD⟩ := Height.logHeight_sym2_ge ℚ
    obtain ⟨M, hM⟩ := ((finite_x_fiber W u).image (fun P => logHeight W (P+Q))).bddAbove
    refine ⟨max (C-D) (max M (logHeight W Q)), fun P => ?_⟩
    change logHeight W (P+Q) ≤ _
    by_cases hxu : xCoordOf W P = u
    · have hm : logHeight W (P+Q) ≤ M := hM (Set.mem_image_of_mem _ hxu)
      have hb : M ≤ max (C-D) (max M (logHeight W Q)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith [point_height_nonneg W P]
    · cases P with
      | zero =>
        change logHeight W (0+Q) ≤ _
        rw [zero_add]
        have hb : logHeight W Q ≤ max (C-D) (max M (logHeight W Q)) :=
          (le_max_right _ _).trans (le_max_right _ _)
        simpa only [logHeight, xCoordOf, Height.logHeight₁_zero, mul_zero, zero_add] using hb
      | some x y h =>
        change x ≠ u at hxu
        let P : PointK W := .some x y h
        have hs := translate_sym W ha₁ ha₂ ha₃ h h₀ hxu
        change ![xCoordOf W (P+Q) * xCoordOf W (P-Q),
          xCoordOf W (P+Q) + xCoordOf W (P-Q), 1] = _ at hs
        have hh := hC x
        have hmul := Height.logHeight_smul_eq_logHeight
          (![(x*u-W.a₄)^2-4*W.a₆*(x+u),
            2*((x+u)*(x*u+W.a₄)+2*W.a₆), (x-u)^2])
          (c := ((x-u)^2)⁻¹) (inv_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hxu)))
        rw [← hmul, ← hs] at hh
        have ha : ![xCoordOf W (P+Q), (1 : ℚ)] ≠ 0 := by
          intro hz
          have := congrFun hz 1
          norm_num at this
        have hb : ![xCoordOf W (P-Q), (1 : ℚ)] ≠ 0 := by
          intro hz
          have := congrFun hz 1
          norm_num at this
        have hl := hD ha hb
        simp only [mul_one, one_mul, ← Height.logHeight₁_eq_logHeight] at hl
        change D + logHeight W (P+Q) + logHeight W (P-Q) ≤ _ at hl
        have hm := le_max_left (C-D) (max M (logHeight W Q))
        change logHeight W (P+Q) ≤ 2 * logHeight W P + _
        change _ ≤ C + 2 * logHeight W P at hh
        linarith [point_height_nonneg W (P-Q)]


/-- (P221, Lemma 4.1) **Height inequalities on `E(ℚ)`.**  Let `E/ℚ` be an elliptic
curve given by a Weierstrass equation `E : y² = x³ + Ax + B` with `A, B ∈ ℤ`, and
let `h_x` be the (logarithmic) height function on `E(ℚ)`.

(a) For every `P₀ ∈ E(ℚ)` there is a constant `C₁` (depending on `P₀, A, B`) with
    `h_x(P + P₀) ≤ 2 h_x(P) + C₁` for all `P ∈ E(ℚ)`.
(b) There is a constant `C₂` (depending on `A, B`) with
    `h_x([2]P) ≥ 4 h_x(P) − C₂` for all `P ∈ E(ℚ)`.
(c) For every constant `C₃` the set `{P ∈ E(ℚ) : h_x(P) ≤ C₃}` is finite.

(These are exactly hypotheses (i),(ii),(iii) of the Descent Theorem with `m = 2`.)

FIDELITY (audit / correction): the book's Lemma 4.1 fixes `E/ℚ` *given by a
Weierstrass equation* `y² = x³ + Ax + B` with `A, B ∈ ℤ`, i.e. a **short**
Weierstrass form (`a₁ = a₂ = a₃ = 0`) with **integral** coefficients
(`a₄ = A`, `a₆ = B`, `A, B ∈ ℤ`).  The earlier statement used a generic
`W : WeierstrassCurve ℚ` with none of these.  We now carry `A B : ℤ` with the
hypotheses `ha₁ : W.a₁ = 0`, `ha₂ : W.a₂ = 0`, `ha₃ : W.a₃ = 0` (short form) and
`hA : W.a₄ = (A : ℚ)`, `hB : W.a₆ = (B : ℚ)` (integrality), matching the book. -/
theorem lem_4_1 (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A B : ℤ) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hA : W.a₄ = (A : ℚ)) (hB : W.a₆ = (B : ℚ)) :
    (∀ P₀ : PointK W, ∃ C₁ : ℝ,
        ∀ P : PointK W, logHeight W (P + P₀) ≤ 2 * logHeight W P + C₁) ∧
    (∃ C₂ : ℝ, ∀ P : PointK W,
        logHeight W ((2 : ℤ) • P) ≥ 4 * logHeight W P - C₂) ∧
    (∀ C₃ : ℝ, {P : PointK W | logHeight W P ≤ C₃}.Finite) := by
  exact ⟨translate_height W ha₁ ha₂ ha₃, double_height W ha₁ ha₂ ha₃, finite_height W⟩

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P221

#print axioms GTM106Arith_Ch8_P221.GTM106.NumberTheoryBenchmark.Ch8.lem_4_1
