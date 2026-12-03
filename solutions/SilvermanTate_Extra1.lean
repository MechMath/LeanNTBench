/- @problem
id:          NT-0422
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Extra1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Extra1.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/422
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.RingTheory.Localization.BaseChange

/- The generic 2-isogeny maps and index argument adapt the verified proof of
SilvermanTate_Ch3_Ex_3_8; the local descent here treats b = -p². -/


namespace NT0422Isogeny

open WeierstrassCurve

def curve (b : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := b
  a₆ := 0

theorem curve_elliptic (b : ℚ) (hb : b ≠ 0) : (curve b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact hb

/-- The affine coordinate formula for the rational 2-isogeny
`y² = x³ + b x` to `Y² = X³ - 4 b X`. -/
def xMap (b x : ℚ) : ℚ := x + b / x
def yMap (b x y : ℚ) : ℚ := y * (1 - b / x ^ 2)

theorem map_equation (b x y : ℚ) (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + b * x) :
    yMap b x y ^ 2 = xMap b x ^ 3 - 4 * b * xMap b x := by
  unfold xMap yMap
  field_simp
  nlinarith [hcurve]

theorem xMap_is_square (b x y : ℚ) (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + b * x) :
    xMap b x = (y / x) ^ 2 := by
  unfold xMap
  field_simp
  nlinarith [hcurve]

/-- For the dual isogeny, `E_{-4b} → E_b`, scale the usual 2-isogeny
coordinates by `(X,Y) ↦ (X/4,Y/8)`. -/
def dualX (b x : ℚ) : ℚ := (x - 4 * b / x) / 4
def dualY (b x y : ℚ) : ℚ := y * (1 + 4 * b / x ^ 2) / 8

theorem dual_equation (b x y : ℚ) (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - 4 * b * x) :
    dualY b x y ^ 2 = dualX b x ^ 3 + b * dualX b x := by
  unfold dualX dualY
  field_simp
  nlinarith [hcurve]

theorem dualX_is_square (b x y : ℚ) (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - 4 * b * x) :
    dualX b x = (y / (2 * x)) ^ 2 := by
  unfold dualX
  field_simp
  nlinarith [hcurve]

def preX (x y u : ℚ) : ℚ := 2 * (x + y / u)
def preY (x y u : ℚ) : ℚ := 2 * u * preX x y u

theorem preX_quadratic (b x y u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) (hcurve : y ^ 2 = x ^ 3 + b * x) :
    preX x y u ^ 2 - 4 * x * preX x y u - 4 * b = 0 := by
  unfold preX
  subst x
  field_simp
  nlinarith [hcurve]

theorem preX_ne_zero (b x y u : ℚ) (hb : b ≠ 0) (hu : u ≠ 0)
    (hx : x = u ^ 2) (hcurve : y ^ 2 = x ^ 3 + b * x) :
    preX x y u ≠ 0 := by
  intro h
  have he := preX_quadratic b x y u hu hx hcurve
  rw [h] at he
  exact hb (by nlinarith)

theorem preimage_equation (b x y u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) (hcurve : y ^ 2 = x ^ 3 + b * x) :
    preY x y u ^ 2 = preX x y u ^ 3 - 4 * b * preX x y u := by
  have he := preX_quadratic b x y u hu hx hcurve
  have hm := congrArg (fun t : ℚ => t * preX x y u) he
  simp only [zero_mul] at hm
  rw [hx] at hm
  unfold preY
  rw [hx]
  nlinarith only [hm]

theorem dualX_preimage (b x y u : ℚ) (hb : b ≠ 0) (hu : u ≠ 0)
    (hx : x = u ^ 2) (hcurve : y ^ 2 = x ^ 3 + b * x) :
    dualX b (preX x y u) = x := by
  have he := preX_quadratic b x y u hu hx hcurve
  have hX := preX_ne_zero b x y u hb hu hx hcurve
  unfold dualX
  field_simp
  nlinarith [he]

theorem dualY_preimage (b x y u : ℚ) (hb : b ≠ 0) (hu : u ≠ 0)
    (hx : x = u ^ 2) (hcurve : y ^ 2 = x ^ 3 + b * x) :
    dualY b (preX x y u) (preY x y u) = y := by
  have he := preX_quadratic b x y u hu hx hcurve
  have hX := preX_ne_zero b x y u hb hu hx hcurve
  unfold dualY preY
  field_simp
  unfold preX at *
  field_simp at *
  nlinarith [he]

private theorem curve_equation_iff (b x y : ℚ) :
    (curve b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + b * x := by
  simpa [curve] using ((curve b).toAffine.equation_iff x y)

noncomputable def pointMap (b : ℚ) (hb : b ≠ 0) :
    (curve b).toAffine.Point → (curve (-4 * b)).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero else
      haveI : (curve (-4 * b)).IsElliptic :=
        curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
      haveI : (curve b).IsElliptic := curve_elliptic b hb
      .mk ((curve_equation_iff (-4 * b) (xMap b x) (yMap b x y)).2
        (by convert map_equation b x y hx ((curve_equation_iff b x y).1
            ((WeierstrassCurve.Affine.equation_iff_nonsingular).mpr h)) using 1 <;> ring))

noncomputable def dualPointMap (b : ℚ) (hb : b ≠ 0) :
    (curve (-4 * b)).toAffine.Point → (curve b).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero else
      haveI : (curve b).IsElliptic := curve_elliptic b hb
      haveI : (curve (-4 * b)).IsElliptic :=
        curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
      .mk ((curve_equation_iff b (dualX b x) (dualY b x y)).2
        (dual_equation b x y hx (by
          convert (curve_equation_iff (-4 * b) x y).1
            ((WeierstrassCurve.Affine.equation_iff_nonsingular).mpr h) using 1 <;> ring)))

theorem pointMap_square_x (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    pointMap b hb P = .zero ∨
      ∃ (X Y : ℚ) (h : (curve (-4 * b)).toAffine.Nonsingular X Y) (u : ℚ),
        pointMap b hb P = .some X Y h ∧ X = u ^ 2 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases hx : x = 0
    · exact Or.inl (by simp [pointMap, hx])
    · right
      letI : (curve b).IsElliptic := curve_elliptic b hb
      have he : y ^ 2 = x ^ 3 + b * x :=
        (curve_equation_iff b x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
      letI : (curve (-4 * b)).IsElliptic :=
        curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
      have htarget : (curve (-4 * b)).toAffine.Nonsingular
          (xMap b x) (yMap b x y) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          ((curve_equation_iff (-4 * b) (xMap b x) (yMap b x y)).2 (by
            convert map_equation b x y hx he using 1 <;> ring))
      refine ⟨xMap b x, yMap b x y, htarget, y / x, ?_, ?_⟩
      · simp [pointMap, hx, WeierstrassCurve.Affine.Point.mk]
      · exact xMap_is_square b x y hx he

theorem dualPointMap_square_x (b : ℚ) (hb : b ≠ 0)
    (P : (curve (-4 * b)).toAffine.Point) :
    dualPointMap b hb P = .zero ∨
      ∃ (X Y : ℚ) (h : (curve b).toAffine.Nonsingular X Y) (u : ℚ),
        dualPointMap b hb P = .some X Y h ∧ X = u ^ 2 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases hx : x = 0
    · exact Or.inl (by simp [dualPointMap, hx])
    · right
      letI : (curve (-4 * b)).IsElliptic :=
        curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
      have he : y ^ 2 = x ^ 3 - 4 * b * x := by
        convert (curve_equation_iff (-4 * b) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      letI : (curve b).IsElliptic := curve_elliptic b hb
      have htarget : (curve b).toAffine.Nonsingular
          (dualX b x) (dualY b x y) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          ((curve_equation_iff b (dualX b x) (dualY b x y)).2
            (dual_equation b x y hx he))
      refine ⟨dualX b x, dualY b x y, htarget, y / (2 * x), ?_, ?_⟩
      · simp [dualPointMap, hx, WeierstrassCurve.Affine.Point.mk]
      · exact dualX_is_square b x y hx he

theorem square_x_has_dual_preimage (b x y u : ℚ) (hb : b ≠ 0)
    (hu : u ≠ 0) (hx : x = u ^ 2)
    (he : y ^ 2 = x ^ 3 + b * x) :
    ∃ Q : (curve (-4 * b)).toAffine.Point,
      dualPointMap b hb Q =
        (haveI : (curve b).IsElliptic := curve_elliptic b hb
         (WeierstrassCurve.Affine.Point.mk ((curve_equation_iff b x y).2 he) :
           (curve b).toAffine.Point)) := by
  letI : (curve (-4 * b)).IsElliptic :=
    curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
  let Q : (curve (-4 * b)).toAffine.Point :=
    .mk ((curve_equation_iff (-4 * b) (preX x y u) (preY x y u)).2 (by
      convert preimage_equation b x y u hu hx he using 1 <;> ring))
  refine ⟨Q, ?_⟩
  have hX := preX_ne_zero b x y u hb hu hx he
  change (if h : preX x y u = 0 then _ else _) = _
  simp only [dif_neg hX]
  simp only [dualX_preimage b x y u hb hu hx he,
    dualY_preimage b x y u hb hu hx he]

theorem secant_x_squareclass_identity (b x₁ x₂ y₁ y₂ : ℚ)
    (hx : x₁ ≠ x₂) (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    x₁ * x₂ * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
      ((x₁ * y₂ - x₂ * y₁) / (x₁ - x₂)) ^ 2 := by
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  linear_combination (x₁ - x₂) * x₂ * h₁ - (x₁ - x₂) * x₁ * h₂

theorem secant_x_mul_square (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    ∃ u : ℚ,
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = x₁ * x₂ * u ^ 2 := by
  refine ⟨(x₁ * y₂ - x₂ * y₁) / ((x₁ - x₂) * x₁ * x₂), ?_⟩
  have h := secant_x_squareclass_identity b x₁ x₂ y₁ y₂ hxx h₁ h₂
  have hprod : x₁ * x₂ ≠ 0 := mul_ne_zero hx₁ hx₂
  apply (mul_left_cancel₀ hprod)
  convert h using 1 <;> field_simp

theorem tangent_x_square (b x y : ℚ) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    ((3 * x ^ 2 + b) / (2 * y)) ^ 2 - 2 * x =
      ((x ^ 2 - b) / (2 * y)) ^ 2 := by
  field_simp
  linear_combination -8 * x * he

theorem translate_two_torsion_x (b x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    (y / x) ^ 2 - x = b / x := by
  field_simp
  linear_combination he

theorem dual_map_x_comp (b x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    dualX b (xMap b x) = ((x ^ 2 - b) / (2 * y)) ^ 2 := by
  have hmap : xMap b x ≠ 0 := by
    rw [xMap_is_square b x y hx he]
    exact pow_ne_zero 2 (div_ne_zero hy hx)
  have hxb : x ^ 2 + b ≠ 0 := by
    intro h
    apply hmap
    unfold xMap
    field_simp
    nlinarith [h]
  calc
    dualX b (xMap b x) = (x ^ 2 - b) ^ 2 / (4 * x * (x ^ 2 + b)) := by
      unfold dualX xMap
      field_simp [hx, hxb]
      ring
    _ = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
      congr 1
      nlinarith [he]
    _ = ((x ^ 2 - b) / (2 * y)) ^ 2 := by ring

theorem positive_x_of_positive_b (b x y : ℚ) (hb : 0 < b)
    (hx : x ≠ 0) (he : y ^ 2 = x ^ 3 + b * x) : 0 < x := by
  by_contra h
  have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
  have hsquare : 0 ≤ y ^ 2 := sq_nonneg y
  have hfactor : x ^ 3 + b * x < 0 := by
    have hpow : x ^ 3 < 0 := by
      nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) hxneg]
    have hbprod := mul_neg_of_pos_of_neg hb hxneg
    linarith
  linarith

abbrev SqClass := ℚˣ ⧸ (powMonoidHom (α := ℚˣ) 2).range

noncomputable def sqClass (x : ℚ) (hx : x ≠ 0) : SqClass :=
  QuotientGroup.mk (Units.mk0 x hx)

theorem sqClass_mul (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass (x * y) (mul_ne_zero hx hy) = sqClass x hx * sqClass y hy := by
  change (↑(Units.mk0 (x * y) (mul_ne_zero hx hy)) : SqClass) =
    (↑(Units.mk0 x hx) : SqClass) * ↑(Units.mk0 y hy)
  rw [← QuotientGroup.mk_mul]
  congr 1
  exact Units.ext rfl

theorem sqClass_square (u : ℚ) (hu : u ≠ 0) :
    sqClass (u ^ 2) (pow_ne_zero 2 hu) = 1 := by
  change (↑(Units.mk0 (u ^ 2) (pow_ne_zero 2 hu)) : SqClass) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 u hu, ?_⟩
  exact Units.ext (by simp)

theorem sqClass_mul_square (x u : ℚ) (hx : x ≠ 0) (hu : u ≠ 0) :
    sqClass (x * u ^ 2) (mul_ne_zero hx (pow_ne_zero 2 hu)) = sqClass x hx := by
  calc
    _ = sqClass x hx * sqClass (u ^ 2) (pow_ne_zero 2 hu) :=
      sqClass_mul x (u ^ 2) hx (pow_ne_zero 2 hu)
    _ = _ := by rw [sqClass_square u hu, mul_one]

theorem sqClass_eq_one_iff_square (x : ℚ) (hx : x ≠ 0) :
    sqClass x hx = 1 ↔ ∃ u : ℚ, x = u ^ 2 := by
  constructor
  · intro h
    change (↑(Units.mk0 x hx) : SqClass) = 1 at h
    rw [QuotientGroup.eq_one_iff] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨(u : ℚ), congrArg Units.val hu.symm⟩
  · rintro ⟨u, rfl⟩
    have hu : u ≠ 0 := by
      intro h
      subst u
      exact hx (by norm_num)
    exact sqClass_square u hu

theorem sqClass_self_mul (x : ℚ) (hx : x ≠ 0) :
    sqClass x hx * sqClass x hx = 1 := by
  rw [← sqClass_mul x x hx hx]
  simpa only [pow_two] using sqClass_square x hx

theorem sqClass_div (b x : ℚ) (hb : b ≠ 0) (hx : x ≠ 0) :
    sqClass (b / x) (div_ne_zero hb hx) = sqClass b hb * sqClass x hx := by
  have hmul : sqClass (b / x) (div_ne_zero hb hx) * sqClass x hx = sqClass b hb := by
    rw [← sqClass_mul]
    congr 1
    exact div_mul_cancel₀ b hx
  calc
    sqClass (b / x) (div_ne_zero hb hx) =
        sqClass (b / x) (div_ne_zero hb hx) * 1 := by rw [mul_one]
    _ = sqClass (b / x) (div_ne_zero hb hx) *
        (sqClass x hx * sqClass x hx) := by rw [sqClass_self_mul]
    _ = (sqClass (b / x) (div_ne_zero hb hx) * sqClass x hx) *
        sqClass x hx := by rw [mul_assoc]
    _ = sqClass b hb * sqClass x hx := by rw [hmul]

noncomputable def delta (b : ℚ) (hb : b ≠ 0) :
    (curve b).toAffine.Point → SqClass
  | .zero => 1
  | .some x _ _ => if hx : x = 0 then sqClass b hb else sqClass x hx

theorem delta_zero (b : ℚ) (hb : b ≠ 0) :
    delta b hb (.zero : (curve b).toAffine.Point) = 1 := rfl

theorem delta_some_x_ne_zero (b : ℚ) (hb : b ≠ 0)
    (x y : ℚ) (h : (curve b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    delta b hb (.some x y h) = sqClass x hx := by
  simp [delta, hx]

theorem delta_some_x_zero (b : ℚ) (hb : b ≠ 0)
    (y : ℚ) (h : (curve b).toAffine.Nonsingular 0 y) :
    delta b hb (.some 0 y h) = sqClass b hb := by
  simp [delta]

theorem delta_add_secant_ne_zero (b : ℚ) (hb : b ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve b).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hsum : (curve b).toAffine.addX x₁ x₂
      ((curve b).toAffine.slope x₁ x₂ y₁ y₂) ≠ 0) :
    delta b hb ((.some x₁ y₁ h₁) + (.some x₂ y₂ h₂)) =
      delta b hb (.some x₁ y₁ h₁) * delta b hb (.some x₂ y₂ h₂) := by
  have he₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁ := by
    letI : (curve b).IsElliptic := curve_elliptic b hb
    exact (curve_equation_iff b x₁ y₁).1
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h₁)
  have he₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂ := by
    letI : (curve b).IsElliptic := curve_elliptic b hb
    exact (curve_equation_iff b x₂ y₂).1
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h₂)
  obtain ⟨u, hu⟩ := secant_x_mul_square b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx he₁ he₂
  have hu0 : u ≠ 0 := by
    intro hu0
    apply hsum
    simpa [curve, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, hxx, hu0] using hu
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]
  simp only [delta, dif_neg hsum, dif_neg hx₁, dif_neg hx₂]
  have hcoord : (curve b).toAffine.addX x₁ x₂
      ((curve b).toAffine.slope x₁ x₂ y₁ y₂) = x₁ * x₂ * u ^ 2 := by
    simpa [curve, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, hxx] using hu
  rw [show sqClass _ hsum = sqClass (x₁ * x₂ * u ^ 2)
      (mul_ne_zero (mul_ne_zero hx₁ hx₂) (pow_ne_zero 2 hu0)) from
      by congr 1]
  calc
    sqClass (x₁ * x₂ * u ^ 2)
        (mul_ne_zero (mul_ne_zero hx₁ hx₂) (pow_ne_zero 2 hu0)) =
        sqClass (x₁ * x₂) (mul_ne_zero hx₁ hx₂) :=
          sqClass_mul_square (x₁ * x₂) u (mul_ne_zero hx₁ hx₂) hu0
    _ = sqClass x₁ hx₁ * sqClass x₂ hx₂ := sqClass_mul x₁ x₂ hx₁ hx₂

theorem secant_zero_product (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (he₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂)
    (hzero : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = 0) :
    x₁ * x₂ = b := by
  have hsquare := secant_x_squareclass_identity b x₁ x₂ y₁ y₂ hxx he₁ he₂
  rw [hzero, mul_zero] at hsquare
  have hnum : x₁ * y₂ - x₂ * y₁ = 0 := by
    have hdiv := sq_eq_zero_iff.mp hsquare.symm
    exact (div_eq_zero_iff).mp hdiv |>.resolve_right (sub_ne_zero.mpr hxx)
  have hprod : (x₁ * x₂ * (x₂ - x₁)) * (x₁ * x₂ - b) = 0 := by
    linear_combination -(x₁ ^ 2) * he₂ + x₂ ^ 2 * he₁ +
      (x₁ * y₂ + x₂ * y₁) * hnum
  have hleft : x₁ * x₂ * (x₂ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx₁ hx₂) (sub_ne_zero.mpr (Ne.symm hxx))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hleft)

theorem delta_add_secant_zero (b : ℚ) (hb : b ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve b).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hsum : (curve b).toAffine.addX x₁ x₂
      ((curve b).toAffine.slope x₁ x₂ y₁ y₂) = 0) :
    delta b hb ((.some x₁ y₁ h₁) + (.some x₂ y₂ h₂)) =
      delta b hb (.some x₁ y₁ h₁) * delta b hb (.some x₂ y₂ h₂) := by
  have he₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁ := by
    letI : (curve b).IsElliptic := curve_elliptic b hb
    exact (curve_equation_iff b x₁ y₁).1
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h₁)
  have he₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂ := by
    letI : (curve b).IsElliptic := curve_elliptic b hb
    exact (curve_equation_iff b x₂ y₂).1
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h₂)
  have hzero : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = 0 := by
    simpa [curve, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, hxx] using hsum
  have hprod := secant_zero_product b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx he₁ he₂ hzero
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]
  simp only [delta, dif_pos hsum, dif_neg hx₁, dif_neg hx₂]
  rw [← sqClass_mul x₁ x₂ hx₁ hx₂]
  congr 1
  exact hprod.symm

theorem tangent_point_x_square (b x y : ℚ) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    (curve b).toAffine.addX x x ((curve b).toAffine.slope x x y y) =
      ((x ^ 2 - b) / (2 * y)) ^ 2 := by
  have hnot : y ≠ (curve b).toAffine.negY x y := by
    simp only [curve, WeierstrassCurve.Affine.negY]
    intro h
    apply hy
    nlinarith
  have hnot' : y ≠ -y := by simpa [curve, WeierstrassCurve.Affine.negY] using hnot
  simpa [curve, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope, hnot', two_mul, sub_sub] using
      tangent_x_square b x y hy he

theorem delta_add_tangent (b : ℚ) (hb : b ≠ 0) (x y : ℚ)
    (h : (curve b).toAffine.Nonsingular x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    delta b hb ((.some x y h) + (.some x y h)) =
      delta b hb (.some x y h) * delta b hb (.some x y h) := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  have he : y ^ 2 = x ^ 3 + b * x :=
    (curve_equation_iff b x y).1
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
  have hnot : y ≠ (curve b).toAffine.negY x y := by
    simp only [curve, WeierstrassCurve.Affine.negY]
    intro heq
    apply hy
    nlinarith
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnot]
  have hsquare := tangent_point_x_square b x y hy he
  have hrhs : delta b hb (.some x y h) * delta b hb (.some x y h) = 1 := by
    rw [delta_some_x_ne_zero b hb x y h hx]
    exact sqClass_self_mul x hx
  rw [hrhs]
  by_cases hsum : (curve b).toAffine.addX x x
      ((curve b).toAffine.slope x x y y) = 0
  · have hbsq : b = x ^ 2 := by
      rw [hsum] at hsquare
      have hfrac := sq_eq_zero_iff.mp hsquare.symm
      have hnum : x ^ 2 - b = 0 :=
        (div_eq_zero_iff).mp hfrac |>.resolve_right (mul_ne_zero (by norm_num) hy)
      linarith
    simp only [delta, dif_pos hsum]
    exact (sqClass_eq_one_iff_square b hb).2 ⟨x, hbsq⟩
  · simp only [delta, dif_neg hsum]
    exact (sqClass_eq_one_iff_square _ hsum).2
      ⟨(x ^ 2 - b) / (2 * y), hsquare⟩

theorem x_zero_y_zero (b y : ℚ)
    (h : (curve b).toAffine.Nonsingular 0 y) : y = 0 := by
  have he : (curve b).toAffine.Equation 0 y := h.1
  have he' := (curve_equation_iff b 0 y).1 he
  nlinarith

theorem torsion_add_x (b x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    (curve b).toAffine.addX 0 x ((curve b).toAffine.slope 0 x 0 y) = b / x := by
  have h0x : (0 : ℚ) ≠ x := Ne.symm hx
  simpa [curve, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope, h0x, sub_sub] using
      translate_two_torsion_x b x y hx he

theorem delta_add_torsion (b : ℚ) (hb : b ≠ 0)
    (y₀ x y : ℚ)
    (h₀ : (curve b).toAffine.Nonsingular 0 y₀)
    (h : (curve b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    delta b hb ((.some 0 y₀ h₀) + (.some x y h)) =
      delta b hb (.some 0 y₀ h₀) * delta b hb (.some x y h) := by
  have hy₀ := x_zero_y_zero b y₀ h₀
  subst y₀
  have he : y ^ 2 = x ^ 3 + b * x :=
    (curve_equation_iff b x y).1 h.1
  have h0x : (0 : ℚ) ≠ x := Ne.symm hx
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne h0x]
  have hcoord := torsion_add_x b x y hx he
  have hsum : (curve b).toAffine.addX 0 x
      ((curve b).toAffine.slope 0 x 0 y) ≠ 0 := by
    rw [hcoord]
    exact div_ne_zero hb hx
  simp only [delta, dif_neg hx, dif_neg hsum]
  rw [show sqClass _ hsum = sqClass (b / x) (div_ne_zero hb hx) from by congr 1]
  exact sqClass_div b x hb hx

theorem delta_add_vertical (b : ℚ) (hb : b ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve b).toAffine.Nonsingular x₂ y₂)
    (hxx : x₁ = x₂) (hyy : y₁ = (curve b).toAffine.negY x₂ y₂) :
    delta b hb ((.some x₁ y₁ h₁) + (.some x₂ y₂ h₂)) =
      delta b hb (.some x₁ y₁ h₁) * delta b hb (.some x₂ y₂ h₂) := by
  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxx hyy]
  subst x₂
  by_cases hx : x₁ = 0
  · subst x₁
    simp only [delta]
    exact (sqClass_self_mul b hb).symm
  · simp only [delta, dif_neg hx]
    exact (sqClass_self_mul x₁ hx).symm

theorem delta_map_add (b : ℚ) (hb : b ≠ 0)
    (P Q : (curve b).toAffine.Point) :
    delta b hb (P + Q) = delta b hb P * delta b hb Q := by
  rcases P with (_ | ⟨x₁, y₁, h₁⟩)
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    change delta b hb Q = 1 * delta b hb Q
    simp
  rcases Q with (_ | ⟨x₂, y₂, h₂⟩)
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
    change delta b hb (.some x₁ y₁ h₁) = delta b hb (.some x₁ y₁ h₁) * 1
    simp
  by_cases hxx : x₁ = x₂
  · by_cases hyy : y₁ = (curve b).toAffine.negY x₂ y₂
    · exact delta_add_vertical b hb x₁ x₂ y₁ y₂ h₁ h₂ hxx hyy
    · have he₁ : (curve b).toAffine.Equation x₁ y₁ := h₁.1
      have he₂ : (curve b).toAffine.Equation x₂ y₂ := h₂.1
      have hy : y₁ = y₂ :=
        (curve b).toAffine.Y_eq_of_Y_ne he₁ he₂ hxx hyy
      subst x₂
      subst y₂
      have hproof : h₁ = h₂ := Subsingleton.elim _ _
      subst h₂
      by_cases hx : x₁ = 0
      · subst x₁
        have hy₀ := x_zero_y_zero b y₁ h₁
        subst y₁
        exact delta_add_vertical b hb 0 0 0 0 h₁ h₁ rfl (by simp [curve, WeierstrassCurve.Affine.negY])
      · have hy : y₁ ≠ 0 := by
          intro hy
          apply hyy
          subst y₁
          simp [curve, WeierstrassCurve.Affine.negY]
        exact delta_add_tangent b hb x₁ y₁ h₁ hx hy
  · by_cases hx₁ : x₁ = 0
    · subst x₁
      exact delta_add_torsion b hb y₁ x₂ y₂ h₁ h₂ (Ne.symm hxx)
    · by_cases hx₂ : x₂ = 0
      · subst x₂
        rw [add_comm, mul_comm]
        exact delta_add_torsion b hb y₂ x₁ y₁ h₂ h₁ hx₁
      · by_cases hsum : (curve b).toAffine.addX x₁ x₂
          ((curve b).toAffine.slope x₁ x₂ y₁ y₂) = 0
        · exact delta_add_secant_zero b hb x₁ x₂ y₁ y₂ h₁ h₂ hx₁ hx₂ hxx hsum
        · exact delta_add_secant_ne_zero b hb x₁ x₂ y₁ y₂ h₁ h₂ hx₁ hx₂ hxx hsum

noncomputable def deltaHom (b : ℚ) (hb : b ≠ 0) :
    (curve b).toAffine.Point →+ Additive SqClass where
  toFun := delta b hb
  map_zero' := delta_zero b hb
  map_add' := delta_map_add b hb

theorem torsion_has_dual_preimage (b u : ℚ) (hb : b ≠ 0)
    (hu : b = u ^ 2) (y : ℚ)
    (h : (curve b).toAffine.Nonsingular 0 y) :
    ∃ Q : (curve (-4 * b)).toAffine.Point,
      dualPointMap b hb Q = .some 0 y h := by
  have hu0 : u ≠ 0 := by
    intro h0
    exact hb (by simp [hu, h0])
  have h2u : 2 * u ≠ 0 := mul_ne_zero (by norm_num) hu0
  letI : (curve (-4 * b)).IsElliptic :=
    curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
  have hcurve : (0 : ℚ) ^ 2 = (2 * u) ^ 3 - 4 * b * (2 * u) := by
    rw [hu]
    ring
  let Q : (curve (-4 * b)).toAffine.Point :=
    .mk ((curve_equation_iff (-4 * b) (2 * u) 0).2 (by
      convert hcurve using 1 <;> ring))
  refine ⟨Q, ?_⟩
  have hX : dualX b (2 * u) = 0 := by
    unfold dualX
    field_simp
    rw [hu]
    ring
  have hY : dualY b (2 * u) 0 = 0 := by simp [dualY]
  have hy : y = 0 := x_zero_y_zero b y h
  subst y
  change (if hx : 2 * u = 0 then _ else _) = _
  simp only [dif_neg h2u, hX, hY, WeierstrassCurve.Affine.Point.mk]

theorem delta_eq_one_has_dual_preimage (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) (hP : delta b hb P = 1) :
    ∃ Q : (curve (-4 * b)).toAffine.Point, dualPointMap b hb Q = P := by
  cases P with
  | zero => exact ⟨.zero, rfl⟩
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hbclass : sqClass b hb = 1 := by simpa [delta] using hP
      obtain ⟨u, hu⟩ := (sqClass_eq_one_iff_square b hb).1 hbclass
      exact torsion_has_dual_preimage b u hb hu y h
    · have hxclass : sqClass x hx = 1 := by simpa [delta, hx] using hP
      obtain ⟨u, hu⟩ := (sqClass_eq_one_iff_square x hx).1 hxclass
      have hu0 : u ≠ 0 := by
        intro h0
        exact hx (by simp [hu, h0])
      have he : y ^ 2 = x ^ 3 + b * x :=
        (curve_equation_iff b x y).1 h.1
      obtain ⟨Q, hQ⟩ := square_x_has_dual_preimage b x y u hb hu0 hu he
      refine ⟨Q, ?_⟩
      convert hQ using 1

theorem dualX_zero_implies_b_square (b x : ℚ) (hx : x ≠ 0)
    (hX : dualX b x = 0) : b = (x / 2) ^ 2 := by
  unfold dualX at hX
  field_simp at hX
  field_simp
  nlinarith [hX]

theorem dual_preimage_delta_eq_one (b : ℚ) (hb : b ≠ 0)
    (Q : (curve (-4 * b)).toAffine.Point) :
    delta b hb (dualPointMap b hb Q) = 1 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · simp [dualPointMap, hx, delta]
    · letI : (curve (-4 * b)).IsElliptic :=
        curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
      have he : y ^ 2 = x ^ 3 - 4 * b * x := by
        convert (curve_equation_iff (-4 * b) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      simp only [dualPointMap, dif_neg hx]
      by_cases hX : dualX b x = 0
      · simp only [delta, WeierstrassCurve.Affine.Point.mk, dif_pos hX]
        exact (sqClass_eq_one_iff_square b hb).2
          ⟨x / 2, dualX_zero_implies_b_square b x hx hX⟩
      · simp only [delta, WeierstrassCurve.Affine.Point.mk, dif_neg hX]
        exact (sqClass_eq_one_iff_square _ hX).2
          ⟨y / (2 * x), dualX_is_square b x y hx he⟩

theorem delta_ker_iff_dual_image (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    P ∈ (deltaHom b hb).ker ↔
      ∃ Q : (curve (-4 * b)).toAffine.Point, dualPointMap b hb Q = P := by
  change delta b hb P = 1 ↔ _
  constructor
  · exact delta_eq_one_has_dual_preimage b hb P
  · rintro ⟨Q, rfl⟩
    exact dual_preimage_delta_eq_one b hb Q

theorem prime_val_other_zero (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) : padicValRat q (p : ℚ) = 0 := by
  rw [padicValRat.of_nat, Nat.cast_eq_zero]
  apply padicValNat.eq_zero_of_not_dvd
  exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)

theorem val_x_even_of_prime_other (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + (p : ℚ) * x) :
    Even (padicValRat q x) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hxpos := positive_x_of_positive_b (p : ℚ) x y hppos hx he
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    nlinarith [sq_nonneg x]
  have hxxp : x ^ 2 + (p : ℚ) ≠ 0 := by positivity
  have hp0 : (p : ℚ) ≠ 0 := ne_of_gt hppos
  have he' : y ^ 2 = x * (x ^ 2 + (p : ℚ)) := by nlinarith [he]
  have hval : 2 * padicValRat q y =
      padicValRat q x + padicValRat q (x ^ 2 + (p : ℚ)) := by
    calc
      _ = padicValRat q (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
      _ = padicValRat q (x * (x ^ 2 + (p : ℚ))) := by rw [he']
      _ = _ := padicValRat.mul hx hxxp
  have hpval := prime_val_other_zero p q hp hq hqp
  have hxval : padicValRat q (x ^ 2) = 2 * padicValRat q x := by
    rw [padicValRat.pow hx]
    norm_num
  by_cases hneg : padicValRat q x < 0
  · have hlt : padicValRat q (x ^ 2) < padicValRat q (p : ℚ) := by
      rw [hxval, hpval]
      omega
    have hsum := padicValRat.add_eq_of_lt hxxp (pow_ne_zero 2 hx) hp0 hlt
    rw [hsum, hxval] at hval
    refine ⟨padicValRat q y - padicValRat q x, ?_⟩
    omega
  · by_cases hzero : padicValRat q x = 0
    · rw [hzero]
      simp
    · have hpos : 0 < padicValRat q x := by omega
      have hlt : padicValRat q (p : ℚ) < padicValRat q (x ^ 2) := by
        rw [hxval, hpval]
        omega
      have hxp0 : (p : ℚ) + x ^ 2 ≠ 0 := by simpa [add_comm] using hxxp
      have hsum := padicValRat.add_eq_of_lt hxp0
        hp0 (pow_ne_zero 2 hx) hlt
      have hsum' : padicValRat q (x ^ 2 + (p : ℚ)) = 0 := by
        simpa [add_comm, hpval] using hsum
      rw [hsum'] at hval
      refine ⟨padicValRat q y, ?_⟩
      omega

theorem nat_square_of_even_padic (n : ℕ) (hn : n ≠ 0)
    (hev : ∀ q : ℕ, q.Prime → Even (padicValNat q n)) : IsSquare n := by
  let s := (Finset.range (n + 1)).filter Nat.Prime
  let r := ∏ q ∈ s, q ^ (padicValNat q n / 2)
  refine ⟨r, ?_⟩
  have hprod : ∏ q ∈ s, q ^ padicValNat q n = n := by
    simpa [s] using Nat.prod_pow_prime_padicValNat n hn (n + 1) (Nat.lt_succ_self n)
  symm
  calc
    r * r = r ^ 2 := by ring
    _ = ∏ q ∈ s, (q ^ (padicValNat q n / 2)) ^ 2 := by simp [r, Finset.prod_pow]
    _ = ∏ q ∈ s, q ^ padicValNat q n := by
      apply Finset.prod_congr rfl
      intro q hq
      have hprime : q.Prime := (Finset.mem_filter.mp hq).2
      obtain ⟨k, hk⟩ := hev q hprime
      rw [← pow_mul]
      congr 1
      omega
    _ = n := hprod

theorem even_padic_parts_of_coprime (q a d : ℕ) (hq : q.Prime)
    (had : a.Coprime d)
    (h : Even ((padicValNat q a : ℤ) - padicValNat q d)) :
    Even (padicValNat q a) ∧ Even (padicValNat q d) := by
  by_cases hqa : q ∣ a
  · have hqd : ¬q ∣ d := by
      intro hqd
      have hqg : q ∣ Nat.gcd a d := Nat.dvd_gcd hqa hqd
      rw [had.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.dvd_one.mp hqg)
    have hdval : padicValNat q d = 0 := padicValNat.eq_zero_of_not_dvd hqd
    refine ⟨?_, by simp [hdval]⟩
    apply (Int.even_coe_nat _).1
    simpa [hdval] using h
  · have hval : padicValNat q a = 0 := padicValNat.eq_zero_of_not_dvd hqa
    refine ⟨by simp [hval], ?_⟩
    apply (Int.even_coe_nat _).1
    simpa [hval] using (even_neg.mpr h)

theorem rat_square_of_positive_even_vals (x : ℚ) (hx : 0 < x)
    (hev : ∀ q : ℕ, q.Prime → Even (padicValRat q x)) :
    ∃ u : ℚ, x = u ^ 2 := by
  let a := x.num.natAbs
  let d := x.den
  have hnumpos : 0 < x.num := Rat.num_pos.mpr hx
  have ha0 : a ≠ 0 := by
    exact Int.natAbs_ne_zero.mpr (ne_of_gt hnumpos)
  have hd0 : d ≠ 0 := x.den_ne_zero
  have had : a.Coprime d := x.reduced
  have hnumint : (a : ℤ) = x.num := by
    simpa [a] using Int.natAbs_of_nonneg hnumpos.le
  have hnumcast : (a : ℚ) = (x.num : ℚ) := by
    exact_mod_cast hnumint
  have hxrepr : x = (a : ℚ) / d := by
    rw [hnumcast, Rat.num_div_den]
  have hparts (q : ℕ) (hq : q.Prime) :
      Even (padicValNat q a) ∧ Even (padicValNat q d) := by
    letI : Fact q.Prime := ⟨hq⟩
    have hv : padicValRat q x =
        (padicValNat q a : ℤ) - padicValNat q d := by
      rw [hxrepr, padicValRat.div]
      · simp only [padicValRat.of_nat]
      · exact_mod_cast ha0
      · exact_mod_cast hd0
    apply even_padic_parts_of_coprime q a d hq had
    rw [← hv]
    exact hev q hq
  have hasq : IsSquare a := nat_square_of_even_padic a ha0 (fun q hq => (hparts q hq).1)
  have hdsq : IsSquare d := nat_square_of_even_padic d hd0 (fun q hq => (hparts q hq).2)
  have hxsq : IsSquare x := (Rat.isSquare_iff).2 (by
    constructor
    · rw [← hnumint]
      exact Int.isSquare_natCast_iff.mpr hasq
    · exact hdsq)
  obtain ⟨u, hu⟩ := hxsq
  exact ⟨u, by simpa only [pow_two] using hu⟩

theorem prime_curve_squareclass (p : ℕ) (hp : p.Prime)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + (p : ℚ) * x) :
    sqClass x hx = 1 ∨ sqClass x hx = sqClass (p : ℚ) (by exact_mod_cast hp.ne_zero) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hxpos := positive_x_of_positive_b (p : ℚ) x y hppos hx he
  by_cases hpar : Even (padicValRat p x)
  · left
    apply (sqClass_eq_one_iff_square x hx).2
    apply rat_square_of_positive_even_vals x hxpos
    intro q hq
    by_cases hqp : q = p
    · simpa [hqp] using hpar
    · exact val_x_even_of_prime_other p q hp hq hqp x y hx he
  · right
    have hxp0 : x * (p : ℚ) ≠ 0 := mul_ne_zero hx hp0
    have hxppos : 0 < x * (p : ℚ) := mul_pos hxpos hppos
    obtain ⟨u, hu⟩ := rat_square_of_positive_even_vals (x * (p : ℚ)) hxppos (by
      intro q hq
      letI : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.mul hx hp0]
      by_cases hqp : q = p
      · subst q
        rw [padicValRat.self hp.one_lt]
        simpa only [Int.even_add_one, not_not] using hpar
      · rw [prime_val_other_zero p q hp hq hqp]
        simpa using val_x_even_of_prime_other p q hp hq hqp x y hx he)
    have hprod : sqClass (x * (p : ℚ)) hxp0 = 1 :=
      (sqClass_eq_one_iff_square _ hxp0).2 ⟨u, hu⟩
    rw [sqClass_mul x (p : ℚ) hx hp0] at hprod
    have hmul := congrArg (fun z : SqClass => z * sqClass (p : ℚ) hp0) hprod
    simpa [mul_assoc, sqClass_self_mul] using hmul

theorem prime_not_rational_square (p : ℕ) (hp : p.Prime) :
    ¬∃ u : ℚ, u ^ 2 = p := by
  rintro ⟨u, hu⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hu0 : u ≠ 0 := by
    intro hz
    simp [hz] at hu
    exact hp.ne_zero (Nat.cast_eq_zero.mp hu.symm)
  have hv := congrArg (padicValRat p) hu
  rw [padicValRat.pow hu0, padicValRat.self hp.one_lt] at hv
  omega

theorem val_x_even_of_unit_b (q : ℕ) (hq : q.Prime)
    (b x y : ℚ) (hb0 : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxxb : x ^ 2 + b ≠ 0) (hbval : padicValRat q b = 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    Even (padicValRat q x) := by
  letI : Fact q.Prime := ⟨hq⟩
  have he' : y ^ 2 = x * (x ^ 2 + b) := by nlinarith [he]
  have hval : 2 * padicValRat q y =
      padicValRat q x + padicValRat q (x ^ 2 + b) := by
    calc
      _ = padicValRat q (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
      _ = padicValRat q (x * (x ^ 2 + b)) := by rw [he']
      _ = _ := padicValRat.mul hx hxxb
  have hxval : padicValRat q (x ^ 2) = 2 * padicValRat q x := by
    rw [padicValRat.pow hx]
    norm_num
  by_cases hneg : padicValRat q x < 0
  · have hlt : padicValRat q (x ^ 2) < padicValRat q b := by
      rw [hxval, hbval]
      omega
    have hsum := padicValRat.add_eq_of_lt hxxb (pow_ne_zero 2 hx) hb0 hlt
    rw [hsum, hxval] at hval
    refine ⟨padicValRat q y - padicValRat q x, ?_⟩
    omega
  · by_cases hzero : padicValRat q x = 0
    · rw [hzero]
      simp
    · have hpos : 0 < padicValRat q x := by omega
      have hlt : padicValRat q b < padicValRat q (x ^ 2) := by
        rw [hxval, hbval]
        omega
      have hbx0 : b + x ^ 2 ≠ 0 := by simpa [add_comm] using hxxb
      have hsum := padicValRat.add_eq_of_lt hbx0 hb0 (pow_ne_zero 2 hx) hlt
      have hsum' : padicValRat q (x ^ 2 + b) = 0 := by
        simpa [add_comm, hbval] using hsum
      rw [hsum'] at hval
      refine ⟨padicValRat q y, ?_⟩
      omega

theorem dual_y_ne_zero (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : x ≠ 0) (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) : y ≠ 0 := by
  intro hy
  have hxsq : x ^ 2 = 4 * (p : ℚ) := by
    rw [hy] at he
    have h : x * (x ^ 2 - 4 * (p : ℚ)) = 0 := by nlinarith [he]
    rcases mul_eq_zero.mp h with h | h
    · exact (hx h).elim
    · linarith
  apply prime_not_rational_square p hp
  refine ⟨x / 2, ?_⟩
  nlinarith [hxsq]

theorem dual_b_unit_val (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) :
    padicValRat q (-(4 : ℚ) * p) = 0 := by
  letI : Fact q.Prime := ⟨hq⟩
  have h20 : (2 : ℚ) ≠ 0 := by norm_num
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h4 : padicValRat q (4 : ℚ) = 0 := by
    have h2 := prime_val_other_zero 2 q Nat.prime_two hq hq2
    have hh : (4 : ℚ) = (2 : ℚ)^2 := by norm_num
    rw [hh, padicValRat.pow h20]
    simpa using h2
  rw [padicValRat.mul (by norm_num : -(4 : ℚ) ≠ 0) hp0,
    padicValRat.neg, h4, prime_val_other_zero p q hp hq hqp]
  norm_num

theorem dual_val_x_even_other (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    Even (padicValRat q x) := by
  have hb0 : -(4 : ℚ) * p ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)
  have hxxb : x ^ 2 + (-(4 : ℚ) * p) ≠ 0 := by
    intro hz
    have : y = 0 := by
      have he' : y ^ 2 = x * (x ^ 2 + (-(4 : ℚ) * p)) := by
        nlinarith [he]
      rw [hz, mul_zero] at he'
      have hzero : y ^ 2 = 0 := he'
      nlinarith [hzero]
    exact dual_y_ne_zero p hp x y hx he this
  apply val_x_even_of_unit_b q hq (-(4 : ℚ) * p) x y hb0 hx
    (dual_y_ne_zero p hp x y hx he) hxxb
    (dual_b_unit_val p q hp hq hq2 hqp)
  convert he using 1 <;> ring

theorem val_abs (q : ℕ) (hq : q.Prime) (x : ℚ) (hx : x ≠ 0) :
    padicValRat q |x| = padicValRat q x := by
  letI : Fact q.Prime := ⟨hq⟩
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · rw [abs_of_neg hxneg, padicValRat.neg]
  · rw [abs_of_pos hxpos]

theorem make_val_even_by_prime (r q : ℕ) (hr : r.Prime) (hq : q.Prime)
    (z : ℚ) (hz : z ≠ 0) :
    let d : ℚ := if Even (padicValRat r z) then 1 else r
    Even (padicValRat q (z * d)) ↔ Even (padicValRat q z) ∨ q = r := by
  letI : Fact q.Prime := ⟨hq⟩
  dsimp
  by_cases he : Even (padicValRat r z)
  · simp only [if_pos he, mul_one]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · subst q
        exact he
  · simp only [if_neg he]
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    rw [padicValRat.mul hz hr0]
    by_cases hqr : q = r
    · subst q
      rw [padicValRat.self hr.one_lt]
      constructor
      · intro _; exact Or.inr rfl
      · intro _
        simpa only [Int.even_add_one, not_not] using he
    · rw [prime_val_other_zero r q hr hq hqr]
      simp [hqr]

theorem normalize_two_prime_vals (p : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : x ≠ 0)
    (hev : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → Even (padicValRat q x)) :
    ∃ d₂ dₚ : ℚ, (d₂ = 1 ∨ d₂ = 2) ∧ (dₚ = 1 ∨ dₚ = p) ∧
      ∃ u : ℚ, |x| * d₂ * dₚ = u ^ 2 := by
  let a := |x|
  have ha0 : a ≠ 0 := abs_ne_zero.mpr hx
  have ha : 0 < a := abs_pos.mpr hx
  let d₂ : ℚ := if Even (padicValRat 2 a) then 1 else 2
  have hd₂0 : d₂ ≠ 0 := by dsimp [d₂]; split_ifs <;> norm_num
  let z := a * d₂
  have hz0 : z ≠ 0 := mul_ne_zero ha0 hd₂0
  let dₚ : ℚ := if p = 2 then 1 else if Even (padicValRat p z) then 1 else p
  have hdₚpos : 0 < dₚ := by
    dsimp [dₚ]
    split_ifs <;> norm_num [hp.pos]
  have hdₚ0 : dₚ ≠ 0 := ne_of_gt hdₚpos
  refine ⟨d₂, dₚ, ?_, ?_, ?_⟩
  · dsimp [d₂]
    split_ifs <;> simp
  · dsimp [dₚ]
    split_ifs <;> simp
  · have hd₂pos : 0 < d₂ := by dsimp [d₂]; split_ifs <;> norm_num
    apply rat_square_of_positive_even_vals (z * dₚ) (mul_pos (mul_pos ha hd₂pos) hdₚpos)
    intro q hq
    by_cases hq2 : q = 2
    · subst q
      have hez : Even (padicValRat 2 z) := by
        have h := (make_val_even_by_prime 2 2 Nat.prime_two Nat.prime_two a ha0).2 (Or.inr rfl)
        exact h
      by_cases hp2 : p = 2
      · subst p
        simp [dₚ, hz0, z] at *
        exact hez
      · have hval : padicValRat 2 (z * dₚ) = padicValRat 2 z := by
          letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [padicValRat.mul hz0 hdₚ0]
          have hdp : padicValRat 2 dₚ = 0 := by
            dsimp [dₚ]
            simp only [if_neg hp2]
            split_ifs
            · simp
            · exact prime_val_other_zero p 2 hp Nat.prime_two (Ne.symm hp2)
          rw [hdp, add_zero]
        rw [hval]
        exact hez
    · by_cases hqp : q = p
      · subst q
        have hp2 : p ≠ 2 := hq2
        have h := (make_val_even_by_prime p p hp hp z hz0).2 (Or.inr rfl)
        simpa [dₚ, hp2] using h
      · have heq : Even (padicValRat q z) := by
          have h := (make_val_even_by_prime 2 q Nat.prime_two hq a ha0).2
            (Or.inl (by rw [val_abs q hq x hx]; exact hev q hq hq2 hqp))
          exact h
        by_cases hp2 : p = 2
        · simpa only [dₚ, hp2, ↓reduceIte, mul_one] using heq
        · have h := (make_val_even_by_prime p q hp hq z hz0).2 (Or.inl heq)
          simpa [dₚ, hp2] using h

theorem sqClass_eq_of_mul_square (x d : ℚ) (hx : x ≠ 0) (hd : d ≠ 0)
    (hsq : ∃ u : ℚ, x * d = u ^ 2) : sqClass x hx = sqClass d hd := by
  have hxd : x * d ≠ 0 := mul_ne_zero hx hd
  have hclass : sqClass (x * d) hxd = 1 :=
    (sqClass_eq_one_iff_square _ hxd).2 hsq
  rw [sqClass_mul x d hx hd] at hclass
  have hmul := congrArg (fun z : SqClass => z * sqClass d hd) hclass
  simpa [mul_assoc, sqClass_self_mul] using hmul

theorem squareclass_supported_two_primes (p : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : x ≠ 0)
    (hev : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → Even (padicValRat q x)) :
    ∃ s d₂ dₚ : ℚ,
      (s = 1 ∨ s = -1) ∧ (d₂ = 1 ∨ d₂ = 2) ∧ (dₚ = 1 ∨ dₚ = p) ∧
      ∃ hc : s * d₂ * dₚ ≠ 0, sqClass x hx = sqClass (s * d₂ * dₚ) hc := by
  obtain ⟨d₂, dₚ, hd₂, hdₚ, u, hu⟩ := normalize_two_prime_vals p hp x hx hev
  let s : ℚ := if x < 0 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split_ifs <;> simp
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hd₂0 : d₂ ≠ 0 := by rcases hd₂ with h | h <;> simp [h]
  have hdₚ0 : dₚ ≠ 0 := by
    rcases hdₚ with h | h
    · simp [h]
    · rw [h]
      exact_mod_cast hp.ne_zero
  have hsign : x * s = |x| := by
    by_cases hneg : x < 0
    · simp only [s, if_pos hneg, abs_of_neg hneg]
      ring
    · have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hx)
      simp only [s, if_neg hneg, abs_of_pos hpos]
      ring
  refine ⟨s, d₂, dₚ, hs, hd₂, hdₚ, ?_⟩
  have hc : s * d₂ * dₚ ≠ 0 := mul_ne_zero (mul_ne_zero hs0 hd₂0) hdₚ0
  refine ⟨hc, sqClass_eq_of_mul_square x (s * d₂ * dₚ) hx hc ?_⟩
  refine ⟨u, ?_⟩
  calc
    x * (s * d₂ * dₚ) = (x * s) * d₂ * dₚ := by ring
    _ = u ^ 2 := by rw [hsign]; exact hu

theorem dual_curve_squareclass (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : x ≠ 0) (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    ∃ s d₂ dₚ : ℚ,
      (s = 1 ∨ s = -1) ∧ (d₂ = 1 ∨ d₂ = 2) ∧ (dₚ = 1 ∨ dₚ = p) ∧
      ∃ hc : s * d₂ * dₚ ≠ 0, sqClass x hx = sqClass (s * d₂ * dₚ) hc := by
  apply squareclass_supported_two_primes p hp x hx
  intro q hq hq2 hqp
  exact dual_val_x_even_other p q hp hq hq2 hqp x y hx he

theorem dualX_xMap_eq_doubleX (b x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    dualX b (xMap b x) =
      (curve b).toAffine.addX x x ((curve b).toAffine.slope x x y y) := by
  have hX : xMap b x ≠ 0 := by
    rw [xMap_is_square b x y hx he]
    exact pow_ne_zero 2 (div_ne_zero hy hx)
  have hxb : x ^ 2 + b ≠ 0 := by
    intro hz
    have he' : y ^ 2 = x * (x ^ 2 + b) := by nlinarith [he]
    rw [hz, mul_zero] at he'
    exact hy (sq_eq_zero_iff.mp he')
  rw [tangent_point_x_square b x y hy he]
  unfold dualX xMap at *
  field_simp [hx, hxb, hy]
  nlinarith [he]

theorem dualY_yMap_eq_doubleY (b x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    dualY b (xMap b x) (yMap b x y) =
      (curve b).toAffine.addY x x y ((curve b).toAffine.slope x x y y) := by
  have hxb : x ^ 2 + b ≠ 0 := by
    intro hz
    have he' : y ^ 2 = x * (x ^ 2 + b) := by nlinarith [he]
    rw [hz, mul_zero] at he'
    exact hy (sq_eq_zero_iff.mp he')
  have hnot : y ≠ -y := by
    intro hh
    apply hy
    nlinarith
  have hslope : (curve b).toAffine.slope x x y y = (3 * x ^ 2 + b) / (2 * y) := by
    simp [curve, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, hnot]
    ring
  have haddY : (curve b).toAffine.addY x x y
      ((curve b).toAffine.slope x x y y) =
      -y + ((curve b).toAffine.slope x x y y) *
        (x - (curve b).toAffine.addX x x ((curve b).toAffine.slope x x y y)) := by
    simp [curve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
    ring
  rw [haddY, ← dualX_xMap_eq_doubleX b x y hx hy he, hslope]
  unfold dualY yMap dualX xMap
  field_simp [hx, hxb, hy]
  have hmul := congrArg (fun t : ℚ => t *
      ((x ^ 2 - b) * ((x ^ 2 + b) ^ 2 + 4 * b * x ^ 2) +
        8 * x ^ 2 * (x ^ 2 + b) ^ 2)) he
  linear_combination 8 * hmul

theorem dual_comp_pointMap_eq_double (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    dualPointMap b hb (pointMap b hb P) = P + P := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  letI : (curve (-4 * b)).IsElliptic :=
    curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
  cases P with
  | zero => rfl
  | some x y h =>
    have he : y ^ 2 = x ^ 3 + b * x :=
      (curve_equation_iff b x y).1
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := x_zero_y_zero b y h
      subst y
      have hneg : (0 : ℚ) = (curve b).toAffine.negY 0 0 := by
        simp [curve, WeierstrassCurve.Affine.negY]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg]
      simp [pointMap, dualPointMap]
      rfl
    · by_cases hy : y = 0
      · subst y
        have hX : xMap b x = 0 := by
          have he' : x ^ 2 + b = 0 := by
            have hmul : x * (x ^ 2 + b) = 0 := by nlinarith [he]
            exact (mul_eq_zero.mp hmul).resolve_left hx
          unfold xMap
          field_simp [hx]
          linear_combination he'
        have hneg : (0 : ℚ) = (curve b).toAffine.negY x 0 := by
          simp [curve, WeierstrassCurve.Affine.negY]
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg]
        simp only [pointMap, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
        change (if h : xMap b x = 0 then _ else _) = 0
        simp [hX]
        rfl
      · have hy : y ≠ 0 := hy
        have hX : xMap b x ≠ 0 := by
          rw [xMap_is_square b x y hx he]
          exact pow_ne_zero 2 (div_ne_zero hy hx)
        have hnot : y ≠ (curve b).toAffine.negY x y := by
          simp only [curve, WeierstrassCurve.Affine.negY]
          intro hh
          apply hy
          nlinarith
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnot]
        simp only [pointMap, dif_neg hx, dualPointMap, dif_neg hX,
          WeierstrassCurve.Affine.Point.mk]
        congr 1
        · exact dualX_xMap_eq_doubleX b x y hx hy he
        · exact dualY_yMap_eq_doubleY b x y hx hy he

theorem delta_prime_two_values (p : ℕ) (hp : p.Prime)
    (P : (curve p).toAffine.Point) :
    delta p (by exact_mod_cast hp.ne_zero) P = 1 ∨
      delta p (by exact_mod_cast hp.ne_zero) P =
        sqClass p (by exact_mod_cast hp.ne_zero) := by
  letI : (curve p).IsElliptic := curve_elliptic p (by exact_mod_cast hp.ne_zero)
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      exact Or.inr (by simp [delta])
    · have he : y ^ 2 = x ^ 3 + (p : ℚ) * x :=
        (curve_equation_iff p x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
      simpa [delta, hx] using prime_curve_squareclass p hp x y hx he

theorem sqClass_one : sqClass (1 : ℚ) (by norm_num) = 1 := by
  exact (sqClass_eq_one_iff_square 1 (by norm_num)).2 ⟨1, by norm_num⟩

theorem sqClass_dual_torsion (p : ℕ) (hp : p.Prime) :
    sqClass (-(4 : ℚ) * p) (by
      apply mul_ne_zero
      · norm_num
      · exact_mod_cast hp.ne_zero) =
    sqClass (-(1 : ℚ) * p) (by
      apply mul_ne_zero
      · norm_num
      · exact_mod_cast hp.ne_zero) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : -(4 : ℚ) * p = (-(1 : ℚ) * p) * (2 : ℚ) ^ 2 := by ring
  simpa only [← heq] using
    (sqClass_mul_square (-(1 : ℚ) * p) 2
      (mul_ne_zero (by norm_num) hp0) (by norm_num))

theorem delta_dual_eight_values (p : ℕ) (hp : p.Prime)
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    ∃ s d₂ dₚ : ℚ,
      (s = 1 ∨ s = -1) ∧ (d₂ = 1 ∨ d₂ = 2) ∧ (dₚ = 1 ∨ dₚ = p) ∧
      ∃ hc : s * d₂ * dₚ ≠ 0,
        delta (-(4 : ℚ) * p) (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P =
          sqClass (s * d₂ * dₚ) hc := by
  letI : (curve (-(4 : ℚ) * p)).IsElliptic :=
    curve_elliptic (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  cases P with
  | zero =>
    refine ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num, ?_⟩
    simpa [delta] using sqClass_one.symm
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      refine ⟨-1, 1, (p : ℚ), Or.inr rfl, Or.inl rfl, Or.inr rfl,
        mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
          (by exact_mod_cast hp.ne_zero), ?_⟩
      simpa [delta] using sqClass_dual_torsion p hp
    · have he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x := by
        convert (curve_equation_iff (-(4 : ℚ) * p) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      obtain ⟨s, d₂, dₚ, hs, hd₂, hdₚ, hc, hclass⟩ :=
        dual_curve_squareclass p hp x y hx he
      refine ⟨s, d₂, dₚ, hs, hd₂, hdₚ, hc, ?_⟩
      simpa [delta, hx] using hclass

noncomputable def candidateClass (p : ℕ) (hp : p.Prime)
    (t : Bool × Bool × Bool) : SqClass :=
  sqClass
    ((if t.1 then -(1 : ℚ) else 1) *
      (if t.2.1 then 2 else 1) *
      (if t.2.2 then (p : ℚ) else 1))
    (by
      rcases t with ⟨s, d₂, dₚ⟩
      cases s <;> cases d₂ <;> cases dₚ <;>
        simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero])

theorem delta_dual_in_candidate_image (p : ℕ) (hp : p.Prime)
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    ∃ t : Bool × Bool × Bool,
      delta (-(4 : ℚ) * p)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P =
        candidateClass p hp t := by
  obtain ⟨s, d₂, dₚ, hs, hd₂, hdₚ, hc, hclass⟩ :=
    delta_dual_eight_values p hp P
  let bs : Bool := decide (s = -1)
  let be : Bool := decide (d₂ = 2)
  let bf : Bool := decide (dₚ = p)
  have hbs : (if bs then -(1 : ℚ) else 1) = s := by
    rcases hs with h | h
    · have hneq : (1 : ℚ) ≠ -1 := by norm_num
      simp [bs, h, hneq]
    · simp [bs, h]
  have hbe : (if be then (2 : ℚ) else 1) = d₂ := by
    rcases hd₂ with h | h
    · simp [be, h]
    · simp [be, h]
  have hbf : (if bf then (p : ℚ) else 1) = dₚ := by
    rcases hdₚ with h | h
    · have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.ne_one
      have hneq : (1 : ℚ) ≠ p := Ne.symm hp1
      simp [bf, h, hneq]
    · simp [bf, h]
  refine ⟨(bs, be, bf), ?_⟩
  simpa only [candidateClass, hbs, hbe, hbf] using hclass

theorem delta_dual_range_finite (p : ℕ) (hp : p.Prime) :
    (Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)))).Finite := by
  have hsub : Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))) ⊆
      Set.range (candidateClass p hp) := by
    rintro z ⟨P, rfl⟩
    obtain ⟨t, ht⟩ := delta_dual_in_candidate_image p hp P
    exact ⟨t, ht.symm⟩
  exact (Set.finite_range _).subset hsub

theorem delta_dual_range_card_le_eight (p : ℕ) (hp : p.Prime) :
    (Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)))).ncard ≤ 8 := by
  have hsub : Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))) ⊆
      Set.range (candidateClass p hp) := by
    rintro z ⟨P, rfl⟩
    obtain ⟨t, ht⟩ := delta_dual_in_candidate_image p hp P
    exact ⟨t, ht.symm⟩
  calc
    _ ≤ (Set.range (candidateClass p hp)).ncard := Set.ncard_le_ncard hsub
    _ ≤ Nat.card (Bool × Bool × Bool) := by
      simpa only [← Set.image_univ, Set.ncard_univ] using
        (Set.ncard_image_le (f := candidateClass p hp) (s := Set.univ))
    _ = 8 := by simp [Nat.card_eq_fintype_card]

theorem delta_prime_range_card_le_two (p : ℕ) (hp : p.Prime) :
    (Set.range (delta p (by exact_mod_cast hp.ne_zero))).ncard ≤ 2 := by
  have hsub : Set.range (delta p (by exact_mod_cast hp.ne_zero)) ⊆
      ({1, sqClass p (by exact_mod_cast hp.ne_zero)} : Set SqClass) := by
    rintro z ⟨P, rfl⟩
    rcases delta_prime_two_values p hp P with h | h
    · simp [h]
    · simp [h]
  calc
    _ ≤ ({1, sqClass p (by exact_mod_cast hp.ne_zero)} : Set SqClass).ncard :=
      Set.ncard_le_ncard hsub
    _ ≤ 2 := by
      simpa using Set.ncard_insert_le (1 : SqClass)
        ({sqClass p (by exact_mod_cast hp.ne_zero)} : Set SqClass)

theorem mod16_odd_unit_obstruction (u v : ZMod 16)
    (hu : u.val % 2 = 1) : 2 * v ^ 2 ≠ u * (u ^ 2 - 7) := by
  have h : ∀ u v : ZMod 16,
      u.val % 2 = 1 → 2 * v ^ 2 ≠ u * (u ^ 2 - 7) := by decide
  exact h u v hu

theorem dual_two_val_even_or_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    Even (padicValRat 2 x) ∨ padicValRat 2 x = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb0 : -(4 : ℚ) * p ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hy : y ≠ 0 := dual_y_ne_zero p hp x y hx he
  have hxxb : x ^ 2 + (-(4 : ℚ) * p) ≠ 0 := by
    intro hz
    have he' : y ^ 2 = x * (x ^ 2 + (-(4 : ℚ) * p)) := by nlinarith [he]
    rw [hz, mul_zero] at he'
    exact hy (sq_eq_zero_iff.mp he')
  have hbval : padicValRat 2 (-(4 : ℚ) * p) = 2 := by
    rw [padicValRat.mul (by norm_num : -(4 : ℚ) ≠ 0) hp0,
      padicValRat.neg, prime_val_other_zero p 2 hp Nat.prime_two hp2.symm]
    have h4 : (4 : ℚ) = (2 : ℚ)^2 := by norm_num
    rw [h4, padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0)]
    have hself : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using (padicValRat.self Nat.prime_two.one_lt)
    simp [hself]
  have hxval : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow hx]
    norm_num
  have hval : 2 * padicValRat 2 y =
      padicValRat 2 x + padicValRat 2 (x ^ 2 + (-(4 : ℚ) * p)) := by
    calc
      _ = padicValRat 2 (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
      _ = padicValRat 2 (x * (x ^ 2 + (-(4 : ℚ) * p))) := by
        congr 1
        nlinarith [he]
      _ = _ := padicValRat.mul hx hxxb
  by_cases hvneg : padicValRat 2 x < 1
  · by_cases hvzero : padicValRat 2 x = 0
    · left
      simp [hvzero]
    · have hlt : padicValRat 2 (x ^ 2) < padicValRat 2 (-(4 : ℚ) * p) := by
        rw [hxval, hbval]
        omega
      have hsum := padicValRat.add_eq_of_lt hxxb (pow_ne_zero 2 hx) hb0 hlt
      rw [hsum, hxval] at hval
      left
      refine ⟨padicValRat 2 y - padicValRat 2 x, ?_⟩
      omega
  · by_cases hvone : padicValRat 2 x = 1
    · exact Or.inr hvone
    · have hvbig : 1 < padicValRat 2 x := by omega
      have hlt : padicValRat 2 (-(4 : ℚ) * p) < padicValRat 2 (x ^ 2) := by
        rw [hxval, hbval]
        omega
      have hbx0 : (-(4 : ℚ) * p) + x ^ 2 ≠ 0 := by simpa [add_comm] using hxxb
      have hsum := padicValRat.add_eq_of_lt hbx0 hb0 (pow_ne_zero 2 hx) hlt
      have hposval : padicValRat 2 ((4 : ℚ) * p) = 2 := by
        simpa only [neg_mul, padicValRat.neg] using hbval
      have hsum' : padicValRat 2 (x ^ 2 + (-(4 : ℚ) * p)) = 2 := by
        simpa [add_comm, hposval] using hsum
      rw [hsum'] at hval
      left
      refine ⟨padicValRat 2 y - 1, ?_⟩
      omega

theorem den_odd_of_nonnegative_two_val (r : ℚ) (hr : 0 ≤ padicValRat 2 r) :
    Odd r.den := by
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hdvd
  have hn : ¬(2 : ℕ) ∣ r.num.natAbs := by
    intro hn
    have hg : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hn hdvd
    rw [r.reduced.gcd_eq_one] at hg
    norm_num at hg
  have hnum : padicValInt 2 r.num = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    apply hn
    exact Int.natAbs_dvd_natAbs.mpr h
  have hden : 1 ≤ padicValNat 2 r.den :=
    one_le_padicValNat_of_dvd r.den_ne_zero hdvd
  rw [padicValRat_def, hnum] at hr
  omega

theorem dual_y_two_val_ge_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x)
    (hvx : padicValRat 2 x = 1) :
    2 ≤ padicValRat 2 y := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb0 : -(4 : ℚ) * p ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hy : y ≠ 0 := dual_y_ne_zero p hp x y hx he
  have hxxb : x ^ 2 + (-(4 : ℚ) * p) ≠ 0 := by
    intro hz
    have he' : y ^ 2 = x * (x ^ 2 + (-(4 : ℚ) * p)) := by nlinarith [he]
    rw [hz, mul_zero] at he'
    exact hy (sq_eq_zero_iff.mp he')
  have hbval : padicValRat 2 (-(4 : ℚ) * p) = 2 := by
    rw [padicValRat.mul (by norm_num : -(4 : ℚ) ≠ 0) hp0,
      padicValRat.neg, prime_val_other_zero p 2 hp Nat.prime_two hp2.symm]
    have h4 : (4 : ℚ) = (2 : ℚ)^2 := by norm_num
    rw [h4, padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0)]
    have hself : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using (padicValRat.self Nat.prime_two.one_lt)
    simp [hself]
  have hvx2 : padicValRat 2 (x ^ 2) = 2 := by
    rw [padicValRat.pow hx, hvx]
    norm_num
  have hvalxb : 2 ≤ padicValRat 2 (x ^ 2 + (-(4 : ℚ) * p)) := by
    have hh := padicValRat.min_le_padicValRat_add (p := 2) hxxb
    rw [hvx2, hbval] at hh
    simpa using hh
  have hval : 2 * padicValRat 2 y =
      padicValRat 2 x + padicValRat 2 (x ^ 2 + (-(4 : ℚ) * p)) := by
    calc
      _ = padicValRat 2 (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
      _ = padicValRat 2 (x * (x ^ 2 + (-(4 : ℚ) * p))) := by
        congr 1
        nlinarith [he]
      _ = _ := padicValRat.mul hx hxxb
  omega

theorem dual_local_rational_equation (p : ℕ) (x y : ℚ)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    2 * (y / 4) ^ 2 = (x / 2) * ((x / 2) ^ 2 - p) := by
  field_simp
  nlinarith [he]

theorem num_odd_of_zero_two_val (r : ℚ) (hr0 : r ≠ 0)
    (hr : padicValRat 2 r = 0) :
    Odd r.num := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdodd := den_odd_of_nonnegative_two_val r (by omega)
  have hdval : padicValNat 2 r.den = 0 :=
    padicValNat.eq_zero_of_not_dvd (by
      simpa [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hdodd))
  have hnval : padicValInt 2 r.num = 0 := by
    rw [padicValRat_def, hdval] at hr
    omega
  apply Int.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hdiv
  have hpos : 1 ≤ padicValInt 2 r.num := by
    have hnum0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
    have hv := one_le_padicValNat_of_dvd (p := 2) (Int.natAbs_ne_zero.mpr hnum0)
      (Int.natAbs_dvd_natAbs.mpr hdiv)
    simpa [padicValInt] using hv
  omega

theorem dual_local_integral_at_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x)
    (hvx : padicValRat 2 x = 1) :
    Odd (x / 2).num ∧ Odd (x / 2).den ∧ Odd (y / 4).den := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hy := dual_y_ne_zero p hp x y hx he
  have h2val : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using (padicValRat.self Nat.prime_two.one_lt)
  have h4val : padicValRat 2 (4 : ℚ) = 2 := by
    have h4 : (4 : ℚ) = (2 : ℚ)^2 := by norm_num
    rw [h4, padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0), h2val]
    norm_num
  have huval : padicValRat 2 (x / 2) = 0 := by
    rw [padicValRat.div hx (by norm_num), hvx, h2val]
    norm_num
  have hvval : 0 ≤ padicValRat 2 (y / 4) := by
    rw [padicValRat.div hy (by norm_num), h4val]
    exact sub_nonneg.mpr (dual_y_two_val_ge_two p hp hp2 x y hx he hvx)
  exact ⟨num_odd_of_zero_two_val _ (div_ne_zero hx (by norm_num)) huval,
    den_odd_of_nonnegative_two_val _ (by rw [huval]),
    den_odd_of_nonnegative_two_val _ hvval⟩

theorem clear_dual_local_denominators (p : ℕ) (u v : ℚ)
    (he : 2 * v ^ 2 = u * (u ^ 2 - p)) :
    2 * v.num ^ 2 * (u.den : ℤ) ^ 3 =
      u.num * (v.den : ℤ) ^ 2 * (u.num ^ 2 - (p : ℤ) * (u.den : ℤ) ^ 2) := by
  have heQ : (2 : ℚ) * ((v.num : ℚ) / v.den) ^ 2 =
      ((u.num : ℚ) / u.den) *
        (((u.num : ℚ) / u.den) ^ 2 - p) := by
    simpa only [Rat.num_div_den] using he
  have hud : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hvd : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  field_simp at heQ
  exact_mod_cast (show
    (2 : ℚ) * (v.num : ℚ) ^ 2 * (u.den : ℚ) ^ 3 =
      (u.num : ℚ) * (v.den : ℚ) ^ 2 *
        ((u.num : ℚ) ^ 2 - (p : ℚ) * (u.den : ℚ) ^ 2) by
    nlinarith [heQ])

theorem odd_int_cast_isUnit_zmod16 (z : ℤ) (hz : Odd z) :
    IsUnit (z : ZMod 16) := by
  have hh : ∀ u : ZMod 16,
      (ZMod.cast u : ZMod 2) = 1 → IsUnit u := by decide
  apply hh
  simpa only [ZMod.cast_intCast (by norm_num : 2 ∣ 16)] using
    (ZMod.intCast_eq_one_iff_odd.mpr hz)

theorem zmod16_unit_val_odd (u : ZMod 16) (hu : IsUnit u) :
    u.val % 2 = 1 := by
  have hu' : IsUnit ((u.val : ℕ) : ZMod 16) := by simpa using hu
  have hc : u.val.Coprime 16 := (ZMod.isUnit_iff_coprime u.val 16).mp hu'
  have hnot : ¬2 ∣ u.val := by
    intro hd
    have hg : 2 ∣ Nat.gcd u.val 16 := Nat.dvd_gcd hd (by norm_num)
    rw [hc.gcd_eq_one] at hg
    norm_num at hg
  omega

theorem mod16_cleared_obstruction (A D B E : ZMod 16)
    (hA : IsUnit A) (hD : IsUnit D) (hE : IsUnit E) :
    2 * B ^ 2 * D ^ 3 ≠ A * E ^ 2 * (A ^ 2 - 7 * D ^ 2) := by
  intro heq
  have hDi : D * D⁻¹ = 1 := ZMod.mul_inv_of_unit D hD
  have hEi : E * E⁻¹ = 1 := ZMod.mul_inv_of_unit E hE
  have hUi : IsUnit (A * D⁻¹) := by
    have hDinv : IsUnit D⁻¹ := by
      exact isUnit_iff_exists_inv.mpr ⟨D, ZMod.inv_mul_of_unit D hD⟩
    exact hA.mul hDinv
  have hodd : (A * D⁻¹).val % 2 = 1 := zmod16_unit_val_odd _ hUi
  have hbad := mod16_odd_unit_obstruction (A * D⁻¹) (B * E⁻¹) hodd
  apply hbad
  have heq' := congrArg
    (fun t : ZMod 16 => t * (D⁻¹)^3 * (E⁻¹)^2) heq
  calc
    2 * (B * E⁻¹) ^ 2 =
        (2 * B ^ 2 * D ^ 3) * (D⁻¹)^3 * (E⁻¹)^2 := by
      calc
        _ = 2 * B ^ 2 * (E⁻¹)^2 := by ring
        _ = 2 * B ^ 2 * (D * D⁻¹)^3 * (E⁻¹)^2 := by rw [hDi]; ring
        _ = _ := by ring
    _ = (A * E ^ 2 * (A ^ 2 - 7 * D ^ 2)) * (D⁻¹)^3 * (E⁻¹)^2 := heq'
    _ = (A * D⁻¹) * ((A * D⁻¹)^2 - 7) := by
      calc
        _ = (A * D⁻¹) * ((A * D⁻¹)^2 - 7 * (D * D⁻¹)^2) *
            (E * E⁻¹)^2 := by ring
        _ = _ := by simp [hDi, hEi]

theorem dual_no_odd_two_val_mod16 (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16]) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    padicValRat 2 x ≠ 1 := by
  intro hvx
  have hp2 : p ≠ 2 := by
    intro hh
    subst p
    norm_num [Nat.ModEq] at hp16
  let u := x / 2
  let v := y / 4
  obtain ⟨huodd, hdodd, hvdodd⟩ :=
    dual_local_integral_at_two p hp hp2 x y hx he hvx
  have hclear := clear_dual_local_denominators p u v
    (dual_local_rational_equation p x y he)
  have hpZ : ((p : ℤ) : ZMod 16) = 7 := by
    exact (ZMod.natCast_eq_natCast_iff p 7 16).mpr hp16
  have hA : IsUnit ((u.num : ℤ) : ZMod 16) :=
    odd_int_cast_isUnit_zmod16 u.num huodd
  have hD : IsUnit (((u.den : ℤ)) : ZMod 16) :=
    odd_int_cast_isUnit_zmod16 _ (by exact_mod_cast hdodd)
  have hE : IsUnit (((v.den : ℤ)) : ZMod 16) :=
    odd_int_cast_isUnit_zmod16 _ (by exact_mod_cast hvdodd)
  have hmod : (2 : ZMod 16) * (v.num : ZMod 16) ^ 2 * (u.den : ZMod 16) ^ 3 =
      (u.num : ZMod 16) * (v.den : ZMod 16) ^ 2 *
        ((u.num : ZMod 16) ^ 2 - 7 * (u.den : ZMod 16) ^ 2) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 16)) hclear
    push_cast at hh
    have hpZ' : ((p : ℕ) : ZMod 16) = 7 :=
      (ZMod.natCast_eq_natCast_iff p 7 16).mpr hp16
    simpa only [hpZ'] using hh
  exact (mod16_cleared_obstruction _ _ _ _ hA hD hE) hmod

theorem normalize_one_prime_vals (p : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : x ≠ 0)
    (hev : ∀ q : ℕ, q.Prime → q ≠ p → Even (padicValRat q x)) :
    ∃ d : ℚ, (d = 1 ∨ d = p) ∧ ∃ u : ℚ, |x| * d = u ^ 2 := by
  let a := |x|
  have ha0 : a ≠ 0 := abs_ne_zero.mpr hx
  have ha : 0 < a := abs_pos.mpr hx
  let d : ℚ := if Even (padicValRat p a) then 1 else p
  have hdpos : 0 < d := by dsimp [d]; split_ifs <;> norm_num [hp.pos]
  refine ⟨d, ?_, ?_⟩
  · dsimp [d]
    split_ifs <;> simp
  · apply rat_square_of_positive_even_vals (a * d) (mul_pos ha hdpos)
    intro q hq
    have h := (make_val_even_by_prime p q hp hq a ha0).2
    by_cases hqp : q = p
    · exact h (Or.inr hqp)
    · apply h (Or.inl ?_)
      rw [val_abs q hq x hx]
      exact hev q hq hqp

theorem dual_squareclass_four_values (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16]) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    ∃ s d : ℚ, (s = 1 ∨ s = -1) ∧ (d = 1 ∨ d = p) ∧
      ∃ hc : s * d ≠ 0, sqClass x hx = sqClass (s * d) hc := by
  have hp2 : p ≠ 2 := by
    intro hh
    subst p
    norm_num [Nat.ModEq] at hp16
  have hval2 : Even (padicValRat 2 x) := by
    rcases dual_two_val_even_or_one p hp hp2 x y hx he with h | h
    · exact h
    · exact (dual_no_odd_two_val_mod16 p hp hp16 x y hx he h).elim
  have hev (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) : Even (padicValRat q x) := by
    by_cases hq2 : q = 2
    · simpa [hq2] using hval2
    · exact dual_val_x_even_other p q hp hq hq2 hqp x y hx he
  obtain ⟨d, hd, u, hu⟩ := normalize_one_prime_vals p hp x hx hev
  let s : ℚ := if x < 0 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hd0 : d ≠ 0 := by
    rcases hd with h | h
    · simp [h]
    · rw [h]
      exact_mod_cast hp.ne_zero
  have hsign : x * s = |x| := by
    by_cases hneg : x < 0
    · simp only [s, if_pos hneg, abs_of_neg hneg]
      ring
    · have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hx)
      simp only [s, if_neg hneg, abs_of_pos hpos]
      ring
  refine ⟨s, d, hs, hd, mul_ne_zero hs0 hd0, ?_⟩
  apply sqClass_eq_of_mul_square
  refine ⟨u, ?_⟩
  calc
    x * (s * d) = (x * s) * d := by ring
    _ = u ^ 2 := by rw [hsign]; exact hu

theorem mod16_no_negative_square_class (A C Z : ZMod 16)
    (hcop : A.val % 2 = 1 ∨ C.val % 2 = 1) :
    Z ^ 2 ≠ 4 * 7 * C ^ 4 - A ^ 4 := by
  have h : ∀ A C Z : ZMod 16,
      (A.val % 2 = 1 ∨ C.val % 2 = 1) →
        Z ^ 2 ≠ 4 * 7 * C ^ 4 - A ^ 4 := by decide
  exact h A C Z hcop

theorem mod16_no_negative_square_class_three (A C Z : ZMod 16)
    (hcop : A.val % 2 = 1 ∨ C.val % 2 = 1) :
    Z ^ 2 ≠ 4 * 3 * C ^ 4 - A ^ 4 := by
  have h : ∀ A C Z : ZMod 16,
      (A.val % 2 = 1 ∨ C.val % 2 = 1) →
        Z ^ 2 ≠ 4 * 3 * C ^ 4 - A ^ 4 := by decide
  exact h A C Z hcop

theorem sqClass_eq_iff_mul_square (x d : ℚ) (hx : x ≠ 0) (hd : d ≠ 0) :
    sqClass x hx = sqClass d hd ↔ ∃ u : ℚ, x * d = u ^ 2 := by
  constructor
  · intro h
    have hmul := congrArg (fun z : SqClass => z * sqClass d hd) h
    have hxd : x * d ≠ 0 := mul_ne_zero hx hd
    have hclass : sqClass (x * d) hxd = 1 := by
      rw [sqClass_mul x d hx hd]
      simpa [sqClass_self_mul] using hmul
    exact (sqClass_eq_one_iff_square _ hxd).1 hclass
  · exact sqClass_eq_of_mul_square x d hx hd

theorem dual_negative_square_quartic (p : ℕ) (x y u : ℚ)
    (hu0 : u ≠ 0) (hx : x = -(u ^ 2))
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    ∃ Z : ℤ, Z ^ 2 = 4 * (p : ℤ) * (u.den : ℤ) ^ 4 - u.num ^ 4 := by
  have he' : (y / u) ^ 2 = 4 * (p : ℚ) - u ^ 4 := by
    subst x
    field_simp
    nlinarith [he]
  have hud : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hz : ((y / u) * (u.den : ℚ)^2)^2 =
      4 * (p : ℚ) * (u.den : ℚ)^4 - (u.num : ℚ)^4 := by
    have hrepr : u * (u.den : ℚ) = (u.num : ℚ) := by
      calc
        u * (u.den : ℚ) = ((u.num : ℚ) / u.den) * u.den := by
          rw [Rat.num_div_den]
        _ = (u.num : ℚ) := div_mul_cancel₀ _ hud
    calc
      _ = (y / u)^2 * (u.den : ℚ)^4 := by ring
      _ = (4 * (p : ℚ) - u ^ 4) * (u.den : ℚ)^4 := by rw [he']
      _ = 4 * (p : ℚ) * (u.den : ℚ)^4 - (u * u.den)^4 := by ring
      _ = _ := by rw [hrepr]
  have hs : IsSquare ((4 * (p : ℤ) * (u.den : ℤ)^4 - u.num^4 : ℤ) : ℚ) := by
    refine ⟨(y / u) * (u.den : ℚ)^2, ?_⟩
    change ((4 * (p : ℤ) * (u.den : ℤ)^4 - u.num^4 : ℤ) : ℚ) =
      ((y / u) * (u.den : ℚ)^2) * ((y / u) * (u.den : ℚ)^2)
    push_cast
    simpa only [pow_two] using hz.symm
  obtain ⟨Z, hZ⟩ := (Rat.isSquare_intCast_iff.mp hs)
  exact ⟨Z, by nlinarith [hZ]⟩

theorem reduced_num_or_den_odd (u : ℚ) : Odd u.num ∨ Odd u.den := by
  by_cases hn : Odd u.num
  · exact Or.inl hn
  right
  have heven : Even u.num := Int.not_odd_iff_even.mp hn
  by_contra hd
  have hdeven : Even u.den := Nat.not_odd_iff_even.mp hd
  have hnumdvd : 2 ∣ u.num.natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp heven)
  have hdendvd : 2 ∣ u.den := even_iff_two_dvd.mp hdeven
  have hg : 2 ∣ Nat.gcd u.num.natAbs u.den := Nat.dvd_gcd hnumdvd hdendvd
  rw [u.reduced.gcd_eq_one] at hg
  norm_num at hg

theorem zmod16_int_val_odd (z : ℤ) (hz : Odd z) :
    (z : ZMod 16).val % 2 = 1 := by
  have hval := ZMod.val_intCast (n := 16) z
  have ho : z % 2 = 1 := (Int.odd_iff).mp hz
  omega

theorem zmod16_nat_val_odd (n : ℕ) (hn : Odd n) :
    (n : ZMod 16).val % 2 = 1 := by
  rw [ZMod.val_natCast]
  have h : n % 2 = 1 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  omega

theorem dual_no_negative_square_class_mod16 (p : ℕ) (hp16 : p ≡ 7 [MOD 16])
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    sqClass x hx ≠ sqClass (-(1 : ℚ)) (by norm_num) := by
  intro hclass
  obtain ⟨u, hu⟩ :=
    (sqClass_eq_iff_mul_square x (-(1 : ℚ)) hx (by norm_num)).1 hclass
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    have hx0 : x = 0 := by nlinarith [hu]
    exact hx hx0
  have hxu : x = -(u ^ 2) := by nlinarith [hu]
  obtain ⟨Z, hZ⟩ := dual_negative_square_quartic p x y u hu0 hxu he
  have hcop : ((u.num : ℤ) : ZMod 16).val % 2 = 1 ∨
      ((u.den : ℕ) : ZMod 16).val % 2 = 1 := by
    rcases reduced_num_or_den_odd u with h | h
    · exact Or.inl (zmod16_int_val_odd _ h)
    · exact Or.inr (zmod16_nat_val_odd _ h)
  have hpZ : ((p : ℕ) : ZMod 16) = 7 :=
    (ZMod.natCast_eq_natCast_iff p 7 16).mpr hp16
  have hmod : (Z : ZMod 16) ^ 2 =
      4 * 7 * ((u.den : ℕ) : ZMod 16) ^ 4 -
        ((u.num : ℤ) : ZMod 16) ^ 4 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 16)) hZ
    push_cast at hh
    simpa only [hpZ] using hh
  exact (mod16_no_negative_square_class _ _ _ hcop) hmod

theorem sqClass_neg_one_ne_one :
    sqClass (-(1 : ℚ)) (by norm_num) ≠ 1 := by
  intro h
  obtain ⟨u, hu⟩ := (sqClass_eq_one_iff_square (-(1 : ℚ)) (by norm_num)).1 h
  nlinarith [sq_nonneg u]

theorem sqClass_prime_ne_one (p : ℕ) (hp : p.Prime) :
    sqClass (p : ℚ) (by exact_mod_cast hp.ne_zero) ≠ 1 := by
  intro h
  obtain ⟨u, hu⟩ :=
    (sqClass_eq_one_iff_square (p : ℚ) (by exact_mod_cast hp.ne_zero)).1 h
  exact prime_not_rational_square p hp ⟨u, hu.symm⟩

theorem sqClass_neg_prime_ne_neg_one (p : ℕ) (hp : p.Prime) :
    sqClass (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) ≠
    sqClass (-(1 : ℚ)) (by norm_num) := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h' := (sqClass_dual_torsion p hp).symm.trans h
  have hm := congrArg
    (fun z : SqClass => z * sqClass (-(1 : ℚ)) (by norm_num)) h'
  have hmul : sqClass (-(1 : ℚ) * p) (mul_ne_zero (by norm_num) hp0) =
      sqClass (-(1 : ℚ)) (by norm_num) * sqClass p hp0 :=
    sqClass_mul (-(1 : ℚ)) p (by norm_num) hp0
  rw [hmul] at hm
  have hpclass : sqClass p hp0 = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm, sqClass_self_mul] using hm
  exact sqClass_prime_ne_one p hp hpclass

theorem delta_dual_ne_neg_one_mod16 (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16])
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P ≠
        sqClass (-(1 : ℚ)) (by norm_num) := by
  letI : (curve (-(4 : ℚ) * p)).IsElliptic :=
    curve_elliptic (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  cases P with
  | zero => simpa [delta] using sqClass_neg_one_ne_one.symm
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      simpa [delta] using sqClass_neg_prime_ne_neg_one p hp
    · have he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x := by
        convert (curve_equation_iff (-(4 : ℚ) * p) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      simpa [delta, hx] using
        dual_no_negative_square_class_mod16 p hp16 x y hx he

theorem prime_times_dual_torsion_class (p : ℕ) (hp : p.Prime) :
    sqClass (p : ℚ) (by exact_mod_cast hp.ne_zero) *
      sqClass (-(4 : ℚ) * p)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) =
      sqClass (-(1 : ℚ)) (by norm_num) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sqClass_dual_torsion p hp,
    sqClass_mul (-(1 : ℚ)) p (by norm_num) hp0]
  calc
    sqClass p hp0 * (sqClass (-(1 : ℚ)) (by norm_num) * sqClass p hp0) =
        sqClass (-(1 : ℚ)) (by norm_num) * (sqClass p hp0 * sqClass p hp0) := by
          ac_rfl
    _ = _ := by rw [sqClass_self_mul, mul_one]

theorem delta_dual_ne_prime_mod16 (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16])
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P ≠
        sqClass (p : ℚ) (by exact_mod_cast hp.ne_zero) := by
  intro hP
  let b : ℚ := -(4 : ℚ) * p
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)
  letI : (curve b).IsElliptic := curve_elliptic b hb
  have hT : (curve b).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((curve_equation_iff b 0 0).2 (by ring))
  let T : (curve b).toAffine.Point := .some 0 0 hT
  have hTclass : delta b hb T = sqClass b hb := by
    exact delta_some_x_zero b hb 0 hT
  have hclass : delta b hb (P + T) = sqClass (-(1 : ℚ)) (by norm_num) := by
    calc
      _ = delta b hb P * delta b hb T := delta_map_add b hb P T
      _ = sqClass p (by exact_mod_cast hp.ne_zero) * sqClass b hb := by
        rw [hP, hTclass]
      _ = _ := prime_times_dual_torsion_class p hp
  exact delta_dual_ne_neg_one_mod16 p hp hp16 (P + T) hclass

theorem delta_dual_two_values_mod16 (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16])
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P = 1 ∨
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P =
      sqClass (-(4 : ℚ) * p)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) := by
  letI : (curve (-(4 : ℚ) * p)).IsElliptic :=
    curve_elliptic (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      exact Or.inr (by simp [delta])
    · have he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x := by
        convert (curve_equation_iff (-(4 : ℚ) * p) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      obtain ⟨s, d, hs, hd, hc, hclass⟩ :=
        dual_squareclass_four_values p hp hp16 x y hx he
      rcases hs with hs | hs <;> rcases hd with hd | hd
      · subst s; subst d
        left
        simpa [delta, hx, sqClass_one] using hclass
      · subst s; subst d
        have hprime : sqClass x hx = sqClass (p : ℚ)
            (by exact_mod_cast hp.ne_zero) := by
          simpa only [one_mul] using hclass
        have hcontra := delta_dual_ne_prime_mod16 p hp hp16 (.some x y h)
        exact (hcontra (by simpa [delta, hx] using hprime)).elim
      · subst s; subst d
        have hneg : sqClass x hx = sqClass (-(1 : ℚ)) (by norm_num) := by
          simpa only [mul_one] using hclass
        have hcontra := delta_dual_ne_neg_one_mod16 p hp hp16 (.some x y h)
        exact (hcontra (by simpa [delta, hx] using hneg)).elim
      · subst s; subst d
        right
        rw [delta_some_x_ne_zero _ _ x y h hx]
        exact hclass.trans (sqClass_dual_torsion p hp).symm

theorem delta_dual_range_card_le_two_mod16 (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16]) :
    (Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)))).ncard ≤ 2 := by
  have hsub : Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))) ⊆
      ({1, sqClass (-(4 : ℚ) * p)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))} : Set SqClass) := by
    rintro z ⟨P, rfl⟩
    rcases delta_dual_two_values_mod16 p hp hp16 P with h | h
    · simp [h]
    · simp [h]
  calc
    _ ≤ ({1, sqClass (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))} : Set SqClass).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ 2 := by
      simpa using Set.ncard_insert_le (1 : SqClass)
        ({sqClass (-(4 : ℚ) * p)
          (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))} : Set SqClass)

theorem dual_no_negative_square_class_mod16_three (p : ℕ)
    (hp16 : p ≡ 3 [MOD 16])
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x) :
    sqClass x hx ≠ sqClass (-(1 : ℚ)) (by norm_num) := by
  intro hclass
  obtain ⟨u, hu⟩ :=
    (sqClass_eq_iff_mul_square x (-(1 : ℚ)) hx (by norm_num)).1 hclass
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    have hx0 : x = 0 := by nlinarith [hu]
    exact hx hx0
  have hxu : x = -(u ^ 2) := by nlinarith [hu]
  obtain ⟨Z, hZ⟩ := dual_negative_square_quartic p x y u hu0 hxu he
  have hcop : ((u.num : ℤ) : ZMod 16).val % 2 = 1 ∨
      ((u.den : ℕ) : ZMod 16).val % 2 = 1 := by
    rcases reduced_num_or_den_odd u with h | h
    · exact Or.inl (zmod16_int_val_odd _ h)
    · exact Or.inr (zmod16_nat_val_odd _ h)
  have hpZ : ((p : ℕ) : ZMod 16) = 3 :=
    (ZMod.natCast_eq_natCast_iff p 3 16).mpr hp16
  have hmod : (Z : ZMod 16) ^ 2 =
      4 * 3 * ((u.den : ℕ) : ZMod 16) ^ 4 -
        ((u.num : ℤ) : ZMod 16) ^ 4 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 16)) hZ
    push_cast at hh
    simpa only [hpZ] using hh
  exact (mod16_no_negative_square_class_three _ _ _ hcop) hmod

theorem delta_dual_ne_neg_one_mod16_three (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 3 [MOD 16])
    (P : (curve (-(4 : ℚ) * p)).toAffine.Point) :
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) P ≠
        sqClass (-(1 : ℚ)) (by norm_num) := by
  letI : (curve (-(4 : ℚ) * p)).IsElliptic :=
    curve_elliptic (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  cases P with
  | zero => simpa [delta] using sqClass_neg_one_ne_one.symm
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      simpa [delta] using sqClass_neg_prime_ne_neg_one p hp
    · have he : y ^ 2 = x ^ 3 - 4 * (p : ℚ) * x := by
        convert (curve_equation_iff (-(4 : ℚ) * p) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      simpa [delta, hx] using
        dual_no_negative_square_class_mod16_three p hp16 x y hx he

theorem sqClass_exponent_two (z : SqClass) : z * z = 1 := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep z
  have hu : (u : ℚ) ≠ 0 := Units.ne_zero u
  have hrepr : sqClass (u : ℚ) hu = (u : SqClass) := by
    change (↑(Units.mk0 (u : ℚ) hu) : SqClass) = ↑u
    congr 1
    exact Units.ext rfl
  simpa only [hrepr] using sqClass_self_mul (u : ℚ) hu

theorem candidateClass_sign_flip (p : ℕ) (hp : p.Prime)
    (s e f : Bool) :
    candidateClass p hp (!s, e, f) =
      sqClass (-(1 : ℚ)) (by norm_num) * candidateClass p hp (s, e, f) := by
  have hnone : (-(1 : ℚ)) ≠ 0 := by norm_num
  have hfactor : (if e then (2 : ℚ) else 1) *
      (if f then (p : ℚ) else 1) ≠ 0 := by
    cases e <;> cases f <;> simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
  have hq : (if s then -(1 : ℚ) else 1) *
      ((if e then 2 else 1) * (if f then (p : ℚ) else 1)) ≠ 0 := by
    exact mul_ne_zero (by cases s <;> norm_num) hfactor
  change sqClass
      (((if !s then -(1 : ℚ) else 1) *
        (if e then 2 else 1)) * (if f then (p : ℚ) else 1)) _ =
    sqClass (-(1 : ℚ)) hnone *
      sqClass (((if s then -(1 : ℚ) else 1) *
        (if e then 2 else 1)) * (if f then (p : ℚ) else 1)) _
  rw [← sqClass_mul (-(1 : ℚ)) _ hnone (by
    cases s <;> cases e <;> cases f <;>
      simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero])]
  congr 1
  cases s <;> simp <;> ring

theorem delta_dual_range_card_le_four_mod16_three (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 3 [MOD 16]) :
    (Set.range (delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)))).ncard ≤ 4 := by
  let hb : -(4 : ℚ) * p ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)
  let S : Set SqClass := Set.range (delta (-(4 : ℚ) * p) hb)
  let n : SqClass := sqClass (-(1 : ℚ)) (by norm_num)
  let T : Set SqClass := (fun z : SqClass => n * z) '' S
  let C : Set SqClass := Set.range (candidateClass p hp)
  have hSfin : S.Finite := delta_dual_range_finite p hp
  have hTfin : T.Finite := hSfin.image _
  have hCfin : C.Finite := Set.finite_range _
  have hScard : S.ncard ≤ 8 := delta_dual_range_card_le_eight p hp
  have hTcard : T.ncard = S.ncard := by
    apply Set.InjOn.ncard_image
    intro a _ b _ hab
    have := congrArg (fun z : SqClass => n * z) hab
    simpa [n, mul_assoc, sqClass_exponent_two] using this
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    intro z hzS hzT
    obtain ⟨P, hP⟩ := hzS
    obtain ⟨w, ⟨Q, hQ⟩, hw⟩ := hzT
    subst z
    subst w
    have hbad : delta (-(4 : ℚ) * p) hb (P + Q) = n := by
      rw [delta_map_add, ← hw]
      simp [n, mul_assoc, sqClass_exponent_two]
    exact delta_dual_ne_neg_one_mod16_three p hp hp16 (P + Q) hbad
  have hSC : S ⊆ C := by
    rintro z ⟨P, rfl⟩
    obtain ⟨t, ht⟩ := delta_dual_in_candidate_image p hp P
    exact ⟨t, ht.symm⟩
  have hTC : T ⊆ C := by
    rintro z ⟨w, ⟨P, rfl⟩, rfl⟩
    obtain ⟨⟨s, e, f⟩, ht⟩ := delta_dual_in_candidate_image p hp P
    refine ⟨(!s, e, f), ?_⟩
    rw [candidateClass_sign_flip]
    exact congrArg (fun q : SqClass => n * q) ht.symm
  have hunion : S ∪ T ⊆ C := Set.union_subset hSC hTC
  have hCle : C.ncard ≤ 8 := by
    calc
      C.ncard ≤ Nat.card (Bool × Bool × Bool) := by
        simpa [C, ← Set.image_univ, Set.ncard_univ] using
          (Set.ncard_image_le (f := candidateClass p hp) (s := Set.univ))
      _ = 8 := by simp [Nat.card_eq_fintype_card]
  have hsum : S.ncard + S.ncard ≤ 8 := by
    calc
      S.ncard + S.ncard = S.ncard + T.ncard := by rw [hTcard]
      _ = (S ∪ T).ncard := (Set.ncard_union_eq hdis hSfin hTfin).symm
      _ ≤ C.ncard := Set.ncard_le_ncard hunion hCfin
      _ ≤ 8 := hCle
  dsimp [S] at hsum ⊢
  omega

theorem pointMap_delta_eq_one (p : ℕ) (hp : p.Prime)
    (P : (curve p).toAffine.Point) :
    delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
      (pointMap p (by exact_mod_cast hp.ne_zero) P) = 1 := by
  letI : (curve p).IsElliptic := curve_elliptic p (by exact_mod_cast hp.ne_zero)
  letI : (curve (-(4 : ℚ) * p)).IsElliptic :=
    curve_elliptic (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · simp [pointMap, hx, delta]
    · have he : y ^ 2 = x ^ 3 + (p : ℚ) * x :=
        (curve_equation_iff p x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
      have hx_pos : 0 < x := positive_x_of_positive_b p x y hp_pos hx he
      have hy : y ≠ 0 := by
        intro hy0
        rw [hy0] at he
        nlinarith [sq_nonneg x]
      have hX : xMap p x ≠ 0 := by
        rw [xMap_is_square p x y hx he]
        exact pow_ne_zero 2 (div_ne_zero hy hx)
      simp only [pointMap, dif_neg hx, delta, WeierstrassCurve.Affine.Point.mk,
        dif_neg hX]
      exact (sqClass_eq_one_iff_square _ hX).2
        ⟨y / x, xMap_is_square p x y hx he⟩

theorem dualPointMap_eq_zero_iff (b : ℚ) (hb : b ≠ 0)
    (Q : (curve (-4 * b)).toAffine.Point) :
    dualPointMap b hb Q = 0 ↔ Q = 0 ∨
      ∃ y h, Q = .some 0 y h := by
  cases Q with
  | zero =>
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      constructor
      · intro _
        exact Or.inr ⟨y, h, rfl⟩
      · intro _
        change (0 : (curve b).toAffine.Point) = 0
        rfl
    · simp [dualPointMap, hx, WeierstrassCurve.Affine.Point.mk]

theorem sqClass_negative_ne_one (x : ℚ) (hx : x < 0) :
    sqClass x (ne_of_lt hx) ≠ 1 := by
  intro h
  obtain ⟨u, hu⟩ := (sqClass_eq_one_iff_square x (ne_of_lt hx)).1 h
  nlinarith [sq_nonneg u]

theorem pointMap_dual_kernel_trivial (p : ℕ) (hp : p.Prime)
    (P : (curve p).toAffine.Point)
    (hzero : dualPointMap p (by exact_mod_cast hp.ne_zero)
      (pointMap p (by exact_mod_cast hp.ne_zero) P) = 0) :
    pointMap p (by exact_mod_cast hp.ne_zero) P = 0 := by
  let Q := pointMap p (by exact_mod_cast hp.ne_zero) P
  have hclass : delta (-(4 : ℚ) * p)
      (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) Q = 1 :=
    pointMap_delta_eq_one p hp P
  rcases (dualPointMap_eq_zero_iff p (by exact_mod_cast hp.ne_zero) Q).1 hzero with
    hQ | ⟨y, h, hQ⟩
  · exact hQ
  · have hneg : (-(4 : ℚ) * p) < 0 := by
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
      nlinarith
    have hbad : sqClass (-(4 : ℚ) * p)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)) = 1 := by
      simpa [Q, delta, hQ] using hclass
    exact (sqClass_negative_ne_one _ hneg hbad).elim

noncomputable def torsionPoint (b : ℚ) (hb : b ≠ 0) :
    (curve b).toAffine.Point := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  exact .mk ((curve_equation_iff b 0 0).2 (by norm_num))

theorem dualPointMap_eq_zero_iff_torsion (b : ℚ) (hb : b ≠ 0)
    (Q : (curve (-4 * b)).toAffine.Point) :
    dualPointMap b hb Q = 0 ↔
      Q = 0 ∨ Q = torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb) := by
  rw [dualPointMap_eq_zero_iff]
  constructor
  · rintro (h | ⟨y, h, hQ⟩)
    · exact Or.inl h
    · right
      have hy : y = 0 := x_zero_y_zero (-4 * b) y h
      subst Q
      subst y
      simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]
  · rintro (h | h)
    · exact Or.inl h
    · right
      refine ⟨0, ?_, ?_⟩
      · haveI : (curve (-4 * b)).IsElliptic :=
          curve_elliptic (-4 * b) (mul_ne_zero (by norm_num) hb)
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          ((curve_equation_iff (-4 * b) 0 0).2 (by norm_num))
      · simpa only [torsionPoint, WeierstrassCurve.Affine.Point.mk] using h

theorem dualPointMap_zero_fiber_card_two (b : ℚ) (hb : b ≠ 0) :
    Nat.card {Q : (curve (-4 * b)).toAffine.Point // dualPointMap b hb Q = 0} = 2 := by
  have hset : {Q : (curve (-4 * b)).toAffine.Point | dualPointMap b hb Q = 0} =
      {0, torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb)} := by
    ext Q
    simpa using dualPointMap_eq_zero_iff_torsion b hb Q
  have hne : (0 : (curve (-4 * b)).toAffine.Point) ≠
      torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb) := by
    simp [torsionPoint, WeierstrassCurve.Affine.Point.mk]
  change Nat.card (↥{Q : (curve (-4 * b)).toAffine.Point |
    dualPointMap b hb Q = 0}) = 2
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]


end NT0422Isogeny


namespace NT0422Descent

open NT0422Isogeny

theorem den_not_dvd_of_nonnegative_val (q : ℕ) (hq : q.Prime)
    (r : ℚ) (hr : 0 ≤ padicValRat q r) : ¬ q ∣ r.den := by
  letI : Fact q.Prime := ⟨hq⟩
  intro hdvd
  have hn : ¬ q ∣ r.num.natAbs := by
    intro hn
    have hg : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hn hdvd
    rw [r.reduced.gcd_eq_one] at hg
    exact hq.not_dvd_one hg
  have hnum : padicValInt q r.num = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    apply hn
    exact Int.natAbs_dvd_natAbs.mpr h
  have hden : 1 ≤ padicValNat q r.den :=
    one_le_padicValNat_of_dvd r.den_ne_zero hdvd
  rw [padicValRat_def, hnum] at hr
  omega

theorem num_not_dvd_of_zero_val (q : ℕ) (hq : q.Prime)
    (r : ℚ) (hr0 : r ≠ 0) (hr : padicValRat q r = 0) :
    ¬ (q : ℤ) ∣ r.num := by
  letI : Fact q.Prime := ⟨hq⟩
  have hd := den_not_dvd_of_nonnegative_val q hq r (by omega)
  have hden : padicValNat q r.den = 0 := padicValNat.eq_zero_of_not_dvd hd
  have hnum : padicValInt q r.num = 0 := by
    rw [padicValRat_def, hden] at hr
    omega
  intro hdiv
  have hpos : 1 ≤ padicValInt q r.num := by
    have hnum0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
    have hv := one_le_padicValNat_of_dvd (p := q)
      (Int.natAbs_ne_zero.mpr hnum0) (Int.natAbs_dvd_natAbs.mpr hdiv)
    simpa [padicValInt] using hv
  omega

theorem val_x_even_or_one_of_bval_two (q : ℕ) (hq : q.Prime)
    (b x y : ℚ) (hb0 : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxxb : x ^ 2 + b ≠ 0) (hbval : padicValRat q b = 2)
    (he : y ^ 2 = x ^ 3 + b * x) :
    Even (padicValRat q x) ∨ padicValRat q x = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hxval : padicValRat q (x ^ 2) = 2 * padicValRat q x := by
    rw [padicValRat.pow hx]
    norm_num
  have hval : 2 * padicValRat q y =
      padicValRat q x + padicValRat q (x ^ 2 + b) := by
    calc
      _ = padicValRat q (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
      _ = padicValRat q (x * (x ^ 2 + b)) := by
        congr 1
        nlinarith [he]
      _ = _ := padicValRat.mul hx hxxb
  by_cases hvneg : padicValRat q x < 1
  · by_cases hvzero : padicValRat q x = 0
    · left
      simp [hvzero]
    · have hlt : padicValRat q (x ^ 2) < padicValRat q b := by
        rw [hxval, hbval]
        omega
      have hsum := padicValRat.add_eq_of_lt hxxb (pow_ne_zero 2 hx) hb0 hlt
      rw [hsum, hxval] at hval
      left
      refine ⟨padicValRat q y - padicValRat q x, ?_⟩
      omega
  · by_cases hvone : padicValRat q x = 1
    · exact Or.inr hvone
    · have hvbig : 1 < padicValRat q x := by omega
      have hlt : padicValRat q b < padicValRat q (x ^ 2) := by
        rw [hxval, hbval]
        omega
      have hbx0 : b + x ^ 2 ≠ 0 := by simpa [add_comm] using hxxb
      have hsum := padicValRat.add_eq_of_lt hbx0 hb0 (pow_ne_zero 2 hx) hlt
      have hsum' : padicValRat q (x ^ 2 + b) = 2 := by
        simpa [add_comm, hbval] using hsum
      rw [hsum'] at hval
      left
      refine ⟨padicValRat q y - 1, ?_⟩
      omega

private theorem coeff_pos (p : ℕ) (hp : p.Prime) :
    0 < (4 : ℚ) * (p : ℚ) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  positivity

private theorem coeff_ne_zero (p : ℕ) (hp : p.Prime) :
    (4 : ℚ) * (p : ℚ) ^ 2 ≠ 0 := ne_of_gt (coeff_pos p hp)

private theorem coeff_val_two (p : ℕ) (hp : p.Prime)
    (q : ℕ) (hq : q.Prime) (hqcase : q = 2 ∨ q = p) (hp2 : p ≠ 2) :
    padicValRat q ((4 : ℚ) * (p : ℚ) ^ 2) = 2 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hp0),
    padicValRat.pow hp0]
  rcases hqcase with hq2 | hqp
  · subst q
    have hpval : padicValRat 2 (p : ℚ) = 0 :=
      NT0422Isogeny.prime_val_other_zero p 2 hp Nat.prime_two hp2.symm
    have h4 : padicValRat 2 (4 : ℚ) = 2 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num,
        padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0)]
      have hself : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using (padicValRat.self Nat.prime_two.one_lt)
      simp [hself]
    simp [h4, hpval]
  · subst q
    have h4 : padicValRat p (4 : ℚ) = 0 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num,
        padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0)]
      have htwo : padicValRat p (2 : ℚ) = 0 :=
        NT0422Isogeny.prime_val_other_zero 2 p Nat.prime_two hp hp2
      simp [htwo]
    have hself : padicValRat p (p : ℚ) = 1 := by
      simpa using (padicValRat.self hp.one_lt)
    simp [h4, hself]

private theorem positive_curve_y_nonzero (p : ℕ) (hp : p.Prime)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x) :
    y ≠ 0 ∧ x ^ 2 + 4 * (p : ℚ) ^ 2 ≠ 0 := by
  have hb : 0 < (4 : ℚ) * (p : ℚ) ^ 2 := coeff_pos p hp
  have hxx : 0 ≤ x ^ 2 := sq_nonneg x
  have hsum : 0 < x ^ 2 + 4 * (p : ℚ) ^ 2 := by linarith
  have hy : y ≠ 0 := by
    have hxpos := NT0422Isogeny.positive_x_of_positive_b
      ((4 : ℚ) * (p : ℚ) ^ 2) x y hb hx (by nlinarith [he])
    intro hy0
    rw [hy0] at he
    nlinarith [mul_pos hxpos hsum]
  exact ⟨hy, ne_of_gt hsum⟩

theorem negative_curve_val_even_other (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hqp : q ≠ p) (x y : ℚ) (hx : x ≠ 0)
    (hy : y ≠ 0) (he : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) :
    Even (padicValRat q x) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb0 : (-(p : ℚ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  have hxxb : x ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by
    intro hz
    have he' : y ^ 2 = x * (x ^ 2 - (p : ℚ) ^ 2) := by nlinarith [he]
    rw [hz, mul_zero] at he'
    exact hy (sq_eq_zero_iff.mp he')
  have hbval : padicValRat q (-(p : ℚ) ^ 2) = 0 := by
    letI : Fact q.Prime := ⟨hq⟩
    rw [padicValRat.neg, padicValRat.pow hp0]
    simp [prime_val_other_zero p q hp hq hqp]
  exact val_x_even_of_unit_b q hq (-(p : ℚ) ^ 2) x y hb0 hx hy
    (by simpa only [sub_eq_add_neg] using hxxb) hbval (by nlinarith [he])

theorem negative_curve_squareclass_four (p : ℕ) (hp : p.Prime)
    (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) :
    ∃ s d : ℚ, (s = 1 ∨ s = -1) ∧ (d = 1 ∨ d = p) ∧
      ∃ hc : s * d ≠ 0, sqClass x hx = sqClass (s * d) hc := by
  let a := |x|
  have ha : 0 < a := abs_pos.mpr hx
  have ha0 : a ≠ 0 := ne_of_gt ha
  let d : ℚ := if Even (padicValRat p a) then 1 else p
  have hd : d = 1 ∨ d = p := by dsimp [d]; split_ifs <;> simp
  have hdpos : 0 < d := by dsimp [d]; split_ifs <;> norm_num [hp.pos]
  have hd0 : d ≠ 0 := ne_of_gt hdpos
  have hsquare : ∃ u : ℚ, a * d = u ^ 2 := by
    apply rat_square_of_positive_even_vals (a * d) (mul_pos ha hdpos)
    intro q hq
    exact (make_val_even_by_prime p q hp hq a ha0).2 (by
      by_cases hqp : q = p
      · exact Or.inr hqp
      · left
        rw [val_abs q hq x hx]
        exact negative_curve_val_even_other p q hp hq hqp x y hx hy he)
  let s : ℚ := if x < 0 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hsign : x * s = a := by
    by_cases hneg : x < 0
    · simp only [s, if_pos hneg, a, abs_of_neg hneg]
      ring
    · have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hx)
      simp only [s, if_neg hneg, a, abs_of_pos hpos]
      ring
  refine ⟨s, d, hs, hd, ?_⟩
  have hc : s * d ≠ 0 := mul_ne_zero hs0 hd0
  refine ⟨hc, sqClass_eq_of_mul_square x (s * d) hx hc ?_⟩
  obtain ⟨u, hu⟩ := hsquare
  exact ⟨u, by calc
    x * (s * d) = (x * s) * d := by ring
    _ = u ^ 2 := by rw [hsign]; exact hu⟩

theorem positive_curve_val_even_other (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x) :
    Even (padicValRat q x) := by
  have ⟨hy, hxxb⟩ := positive_curve_y_nonzero p hp x y hx he
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbval : padicValRat q ((4 : ℚ) * (p : ℚ) ^ 2) = 0 := by
    letI : Fact q.Prime := ⟨hq⟩
    rw [padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hp0),
      padicValRat.pow hp0]
    have h2 : padicValRat q (2 : ℚ) = 0 :=
      prime_val_other_zero 2 q Nat.prime_two hq hq2
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num,
      padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0), h2,
      prime_val_other_zero p q hp hq hqp]
    norm_num
  exact val_x_even_of_unit_b q hq ((4 : ℚ) * (p : ℚ) ^ 2) x y
    (coeff_ne_zero p hp) hx hy hxxb hbval (by nlinarith [he])

private theorem no_square_neg_one_mod_prime (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) : ¬ IsSquare (-1 : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  have hmod : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff).mp h
  have : p % 8 = 3 := hp8
  omega

theorem no_prime_scaled_solution (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) (u v : ℚ)
    (hu : ¬ (p : ℤ) ∣ u.num) (hudiv : ¬ p ∣ u.den)
    (hvd : ¬ p ∣ v.den)
    (he : (p : ℚ) * v ^ 2 = u * (u ^ 2 + 4)) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  have hud : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hvd0 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hclear : (p : ℤ) * v.num ^ 2 * (u.den : ℤ) ^ 3 =
      u.num * (u.num ^ 2 + 4 * (u.den : ℤ) ^ 2) * (v.den : ℤ) ^ 2 := by
    have hu' : u = (u.num : ℚ) / u.den := (Rat.num_div_den u).symm
    have hv' : v = (v.num : ℚ) / v.den := (Rat.num_div_den v).symm
    rw [hu', hv'] at he
    have hh : (p : ℚ) * (v.num : ℚ) ^ 2 * (u.den : ℚ) ^ 3 =
        (u.num : ℚ) * ((u.num : ℚ) ^ 2 + 4 * (u.den : ℚ) ^ 2) *
          (v.den : ℚ) ^ 2 := by
      field_simp at he ⊢
      nlinarith [he]
    exact_mod_cast hh
  have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hclear
  have hpz : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hun : (u.num : ZMod p) ≠ 0 := by
    intro h
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u.num p).mp h)
  have hvdn : ((v.den : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact hvd ((ZMod.natCast_eq_zero_iff v.den p).mp h)
  have hz : (u.num : ZMod p) ^ 2 + 4 * ((u.den : ℕ) : ZMod p) ^ 2 = 0 := by
    push_cast at hmod
    rw [hpz, zero_mul, zero_mul] at hmod
    have hprod := (mul_eq_zero.mp hmod.symm).resolve_right (pow_ne_zero 2 hvdn)
    exact (mul_eq_zero.mp hprod).resolve_left hun
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num [Nat.ModEq] at hp8
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hudn : ((u.den : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact hudiv ((ZMod.natCast_eq_zero_iff u.den p).mp h)
  have hneg : IsSquare (-1 : ZMod p) := by
    refine ⟨(u.num : ZMod p) / (2 * u.den), ?_⟩
    field_simp [htwo, hudn]
    linear_combination -hz
  exact no_square_neg_one_mod_prime p hp hp8 hneg

theorem positive_curve_val_even_prime (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x) :
    Even (padicValRat p x) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ⟨hy, hxxb⟩ := positive_curve_y_nonzero p hp x y hx he
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num [Nat.ModEq] at hp8
  rcases val_x_even_or_one_of_bval_two p hp
      ((4 : ℚ) * (p : ℚ) ^ 2) x y (coeff_ne_zero p hp) hx hy hxxb
      (coeff_val_two p hp p hp (Or.inr rfl) hp2) (by nlinarith [he]) with h | h
  · exact h
  · have hsum : 2 ≤ padicValRat p (x ^ 2 + 4 * (p : ℚ) ^ 2) := by
      have hx2 : padicValRat p (x ^ 2) = 2 := by
        rw [padicValRat.pow hx, h]
        norm_num
      have hb : padicValRat p ((4 : ℚ) * (p : ℚ) ^ 2) = 2 :=
        coeff_val_two p hp p hp (Or.inr rfl) hp2
      have hm := padicValRat.min_le_padicValRat_add (p := p) hxxb
      rw [hx2, hb] at hm
      simpa using hm
    have hyval : 2 ≤ padicValRat p y := by
      have hmul : 2 * padicValRat p y =
          padicValRat p x + padicValRat p (x ^ 2 + 4 * (p : ℚ) ^ 2) := by
        calc
          _ = padicValRat p (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
          _ = padicValRat p (x * (x ^ 2 + 4 * (p : ℚ) ^ 2)) := by
            congr 1
            nlinarith [he]
          _ = _ := padicValRat.mul hx hxxb
      omega
    let u : ℚ := x / p
    let v : ℚ := y / (p : ℚ) ^ 2
    have hu0 : u ≠ 0 := div_ne_zero hx hp0
    have huval : padicValRat p u = 0 := by
      rw [padicValRat.div hx hp0, padicValRat.self hp.one_lt, h]
      norm_num
    have hvval : 0 ≤ padicValRat p v := by
      rw [padicValRat.div hy (pow_ne_zero 2 hp0), padicValRat.pow hp0,
        padicValRat.self hp.one_lt]
      omega
    have he' : (p : ℚ) * v ^ 2 = u * (u ^ 2 + 4) := by
      dsimp [u, v]
      field_simp
      nlinarith [he]
    exact (no_prime_scaled_solution p hp hp8 u v
      (num_not_dvd_of_zero_val p hp u hu0 huval)
      (den_not_dvd_of_nonnegative_val p hp u (by omega))
      (den_not_dvd_of_nonnegative_val p hp v hvval) he').elim

private theorem mod16_no_scaled_solution (a b c d : ZMod 16)
    (ha : a.val % 2 = 1) (hb : b.val % 2 = 1)
    (hd : d.val % 2 = 1)
    (he : 2 * c ^ 2 * b ^ 3 = a * (a ^ 2 + 9 * b ^ 2) * d ^ 2) : False := by
  have h : ∀ a b c d : ZMod 16,
      a.val % 2 = 1 → b.val % 2 = 1 → d.val % 2 = 1 →
      2 * c ^ 2 * b ^ 3 ≠ a * (a ^ 2 + 9 * b ^ 2) * d ^ 2 := by decide
  exact h a b c d ha hb hd he

theorem no_two_scaled_solution (p : ℕ) (hp8 : p ≡ 3 [MOD 8])
    (u v : ℚ) (hu : ¬ (2 : ℤ) ∣ u.num)
    (hudiv : ¬ 2 ∣ u.den) (hvd : ¬ 2 ∣ v.den)
    (he : 2 * v ^ 2 = u * (u ^ 2 + (p : ℚ) ^ 2)) : False := by
  have hud : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hvd0 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hclear : (2 : ℤ) * v.num ^ 2 * (u.den : ℤ) ^ 3 =
      u.num * (u.num ^ 2 + (p : ℤ) ^ 2 * (u.den : ℤ) ^ 2) *
        (v.den : ℤ) ^ 2 := by
    have hu' : u = (u.num : ℚ) / u.den := (Rat.num_div_den u).symm
    have hv' : v = (v.num : ℚ) / v.den := (Rat.num_div_den v).symm
    rw [hu', hv'] at he
    have hh : (2 : ℚ) * (v.num : ℚ) ^ 2 * (u.den : ℚ) ^ 3 =
        (u.num : ℚ) * ((u.num : ℚ) ^ 2 + (p : ℚ) ^ 2 * (u.den : ℚ) ^ 2) *
          (v.den : ℚ) ^ 2 := by
      field_simp at he ⊢
      nlinarith [he]
    exact_mod_cast hh
  have hp9 : ((p : ℕ) : ZMod 16) ^ 2 = 9 := by
    have hpmod : p % 8 = 3 := hp8
    have h16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
    rcases h16 with h | h
    · have hpz : ((p : ℕ) : ZMod 16) = 3 :=
        (ZMod.natCast_eq_natCast_iff p 3 16).mpr (by
          simpa [Nat.ModEq] using h)
      rw [hpz]
      norm_num
    · have hpz : ((p : ℕ) : ZMod 16) = 11 :=
        (ZMod.natCast_eq_natCast_iff p 11 16).mpr (by
          simpa [Nat.ModEq] using h)
      rw [hpz]
      decide
  have hmod : (2 : ZMod 16) * (v.num : ZMod 16) ^ 2 *
      ((u.den : ℕ) : ZMod 16) ^ 3 =
      (u.num : ZMod 16) *
        ((u.num : ZMod 16) ^ 2 + 9 * ((u.den : ℕ) : ZMod 16) ^ 2) *
        ((v.den : ℕ) : ZMod 16) ^ 2 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 16)) hclear
    push_cast at hh
    simpa only [hp9] using hh
  have hau : Odd u.num := by
    rw [Int.odd_iff]
    omega
  have hbu : Odd u.den := by
    rw [Nat.odd_iff]
    omega
  have hdv : Odd v.den := by
    rw [Nat.odd_iff]
    omega
  exact mod16_no_scaled_solution _ _ _ _
    (zmod16_int_val_odd u.num hau)
    (zmod16_nat_val_odd u.den hbu)
    (zmod16_nat_val_odd v.den hdv) hmod

theorem positive_curve_val_even_two (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x) :
    Even (padicValRat 2 x) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ⟨hy, hxxb⟩ := positive_curve_y_nonzero p hp x y hx he
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num [Nat.ModEq] at hp8
  rcases val_x_even_or_one_of_bval_two 2 Nat.prime_two
      ((4 : ℚ) * (p : ℚ) ^ 2) x y (coeff_ne_zero p hp) hx hy hxxb
      (coeff_val_two p hp 2 Nat.prime_two (Or.inl rfl) hp2)
      (by nlinarith [he]) with h | h
  · exact h
  · have hsum : 2 ≤ padicValRat 2 (x ^ 2 + 4 * (p : ℚ) ^ 2) := by
      have hx2 : padicValRat 2 (x ^ 2) = 2 := by
        rw [padicValRat.pow hx, h]
        norm_num
      have hb : padicValRat 2 ((4 : ℚ) * (p : ℚ) ^ 2) = 2 :=
        coeff_val_two p hp 2 Nat.prime_two (Or.inl rfl) hp2
      have hm := padicValRat.min_le_padicValRat_add (p := 2) hxxb
      rw [hx2, hb] at hm
      simpa using hm
    have hyval : 2 ≤ padicValRat 2 y := by
      have hmul : 2 * padicValRat 2 y =
          padicValRat 2 x + padicValRat 2 (x ^ 2 + 4 * (p : ℚ) ^ 2) := by
        calc
          _ = padicValRat 2 (y ^ 2) := by rw [padicValRat.pow hy]; norm_num
          _ = padicValRat 2 (x * (x ^ 2 + 4 * (p : ℚ) ^ 2)) := by
            congr 1
            nlinarith [he]
          _ = _ := padicValRat.mul hx hxxb
      omega
    let u : ℚ := x / 2
    let v : ℚ := y / 4
    have hu0 : u ≠ 0 := div_ne_zero hx (by norm_num)
    have hself : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using (padicValRat.self Nat.prime_two.one_lt)
    have huval : padicValRat 2 u = 0 := by
      rw [padicValRat.div hx (by norm_num : (2 : ℚ) ≠ 0),
        hself, h]
      norm_num
    have hvval : 0 ≤ padicValRat 2 v := by
      rw [padicValRat.div hy (by norm_num : (4 : ℚ) ≠ 0)]
      have h4 : padicValRat 2 (4 : ℚ) = 2 := by
        rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num,
          padicValRat.pow (by norm_num : (2 : ℚ) ≠ 0),
          hself]
        norm_num
      omega
    have he' : 2 * v ^ 2 = u * (u ^ 2 + (p : ℚ) ^ 2) := by
      dsimp [u, v]
      field_simp
      nlinarith [he]
    exact (no_two_scaled_solution p hp8 u v
      (num_not_dvd_of_zero_val 2 Nat.prime_two u hu0 huval)
      (den_not_dvd_of_nonnegative_val 2 Nat.prime_two u (by omega))
      (den_not_dvd_of_nonnegative_val 2 Nat.prime_two v hvval) he').elim

theorem positive_curve_x_square (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) (x y : ℚ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x) :
    ∃ u : ℚ, x = u ^ 2 := by
  have hxpos : 0 < x :=
    positive_x_of_positive_b ((4 : ℚ) * (p : ℚ) ^ 2) x y
      (coeff_pos p hp) hx (by nlinarith [he])
  apply rat_square_of_positive_even_vals x hxpos
  intro q hq
  by_cases hq2 : q = 2
  · subst q
    exact positive_curve_val_even_two p hp hp8 x y hx he
  · by_cases hqp : q = p
    · subst q
      exact positive_curve_val_even_prime p hp hp8 x y hx he
    · exact positive_curve_val_even_other p q hp hq hq2 hqp x y hx he

end NT0422Descent


namespace NT0422Descent

open NT0422Isogeny

theorem positive_delta_one (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8])
    (Q : (curve (-4 * (-(p : ℚ) ^ 2))).toAffine.Point) :
    delta (-4 * (-(p : ℚ) ^ 2))
      (by have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (pow_ne_zero 2 hp0))) Q = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : (-4 * (-(p : ℚ) ^ 2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (neg_ne_zero.mpr (pow_ne_zero 2 hp0))
  letI : (curve (-4 * (-(p : ℚ) ^ 2))).IsElliptic := curve_elliptic _ hb
  cases Q with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      rw [delta_some_x_zero]
      apply (sqClass_eq_one_iff_square _ hb).2
      refine ⟨2 * (p : ℚ), ?_⟩
      ring
    · have he : y ^ 2 = x ^ 3 + 4 * (p : ℚ) ^ 2 * x := by
        convert (curve_equation_iff (-4 * (-(p : ℚ) ^ 2)) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      obtain ⟨u, hu⟩ := positive_curve_x_square p hp hp8 x y hx he
      rw [delta_some_x_ne_zero _ _ x y h hx]
      exact (sqClass_eq_one_iff_square x hx).2 ⟨u, hu⟩

theorem negative_delta_four_values (p : ℕ) (hp : p.Prime)
    (P : (curve (-(p : ℚ) ^ 2)).toAffine.Point) :
    let b : ℚ := -(p : ℚ) ^ 2
    delta b (by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact neg_ne_zero.mpr (pow_ne_zero 2 hp0)) P = 1 ∨
    delta b (by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact neg_ne_zero.mpr (pow_ne_zero 2 hp0)) P =
      sqClass (-1 : ℚ) (by norm_num) ∨
    delta b (by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact neg_ne_zero.mpr (pow_ne_zero 2 hp0)) P =
      sqClass (p : ℚ) (by exact_mod_cast hp.ne_zero) ∨
    delta b (by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact neg_ne_zero.mpr (pow_ne_zero 2 hp0)) P =
      sqClass (-(p : ℚ)) (by
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact neg_ne_zero.mpr hp0) := by
  dsimp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : (-(p : ℚ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  letI : (curve (-(p : ℚ) ^ 2)).IsElliptic := curve_elliptic _ hb
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      right; left
      rw [delta_some_x_zero]
      apply (sqClass_eq_iff_mul_square _ _ hb (by norm_num)).2
      refine ⟨(p : ℚ), ?_⟩
      ring
    · have he : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x := by
        convert (curve_equation_iff (-(p : ℚ) ^ 2) x y).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h) using 1 <;> ring
      by_cases hy : y = 0
      · subst y
        have hsq : x ^ 2 = (p : ℚ) ^ 2 := by
          have hh : x * (x ^ 2 - (p : ℚ) ^ 2) = 0 := by nlinarith [he]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)
        rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with hxp | hxn
        · right; right; left
          subst x
          rw [delta_some_x_ne_zero]
        · right; right; right
          subst x
          rw [delta_some_x_ne_zero]
      · obtain ⟨s, d, hs, hd, hc, hclass⟩ :=
          negative_curve_squareclass_four p hp x y hx hy he
        rw [delta_some_x_ne_zero _ _ x y h hx]
        rcases hs with hs | hs <;> rcases hd with hd | hd
        · subst s; subst d
          left
          simpa [sqClass_one] using hclass
        · subst s; subst d
          right; right; left
          simpa using hclass
        · subst s; subst d
          right; left
          simpa using hclass
        · subst s; subst d
          right; right; right
          simpa using hclass

theorem negative_delta_range_card_le_four (p : ℕ) (hp : p.Prime) :
    (Set.range (delta (-(p : ℚ) ^ 2)
      (by
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact neg_ne_zero.mpr (pow_ne_zero 2 hp0)))).ncard ≤ 4 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsub : Set.range (delta (-(p : ℚ) ^ 2)
      (neg_ne_zero.mpr (pow_ne_zero 2 hp0))) ⊆
      ({1, sqClass (-1 : ℚ) (by norm_num), sqClass (p : ℚ) hp0,
        sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass) := by
    rintro z ⟨P, rfl⟩
    rcases negative_delta_four_values p hp P with h | h | h | h <;> simp [h]
  have h1 := Set.ncard_insert_le (1 : SqClass)
    ({sqClass (-1 : ℚ) (by norm_num), sqClass (p : ℚ) hp0,
      sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass)
  have h2 := Set.ncard_insert_le (sqClass (-1 : ℚ) (by norm_num))
    ({sqClass (p : ℚ) hp0, sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass)
  have h3 := Set.ncard_insert_le (sqClass (p : ℚ) hp0)
    ({sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass)
  have hsingle : ({sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass).ncard = 1 :=
    Set.ncard_singleton _
  have hbound :
      ({1, sqClass (-1 : ℚ) (by norm_num), sqClass (p : ℚ) hp0,
        sqClass (-(p : ℚ)) (neg_ne_zero.mpr hp0)} : Set SqClass).ncard ≤ 4 := by
    omega
  exact (Set.ncard_le_ncard hsub).trans hbound

end NT0422Descent



namespace NT0422MapSecant

def X (b x : ℚ) : ℚ := x + b / x
def Y (b x y : ℚ) : ℚ := y * (1 - b / x ^ 2)
def SX (x₁ x₂ y₁ y₂ : ℚ) : ℚ :=
  ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
def SY (x₁ x₂ y₁ y₂ : ℚ) : ℚ :=
  -y₁ + ((y₁ - y₂) / (x₁ - x₂)) * (x₁ - SX x₁ x₂ y₁ y₂)

theorem secant_symmetric_relations (b x₁ x₂ y₁ y₂ : ℚ)
    (hxx : x₁ ≠ x₂) (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    let s := (y₁ - y₂) / (x₁ - x₂)
    let c := y₁ - s * x₁
    let u := x₁ + x₂
    let t := x₁ * x₂
    let v := SX x₁ x₂ y₁ y₂
    u = s ^ 2 - v ∧ b = t + u * v + 2 * s * c ∧ c ^ 2 = t * v ∧
      x₁ ^ 2 - u * x₁ + t = 0 ∧ x₂ ^ 2 - u * x₂ + t = 0 := by
  dsimp
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxx
  constructor
  · simp only [SX]
    ring
  constructor
  · unfold SX
    field_simp [hd]
    linear_combination -(x₁ - x₂) * h₁ + (x₁ - x₂) * h₂
  constructor
  · unfold SX
    field_simp [hd]
    linear_combination (x₂ ^ 2 - x₁ * x₂) * h₁ +
      (x₁ ^ 2 - x₁ * x₂) * h₂
  constructor <;> ring

theorem mapped_secant_slope (b x₁ x₂ y₁ y₂ s c : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ b)
    (hy₁ : y₁ = s * x₁ + c) (hy₂ : y₂ = s * x₂ + c) :
    (Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂) =
      (s * (x₁ * x₂) * (x₁ * x₂ + b) + b * c * (x₁ + x₂)) /
        ((x₁ * x₂) * (x₁ * x₂ - b)) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxx
  have hsubprod : x₁ * x₂ - b ≠ 0 := sub_ne_zero.mpr hprod
  have hden : -(x₁ * b) - x₁ * x₂ ^ 2 + x₁ ^ 2 * x₂ + b * x₂ ≠ 0 := by
    rw [show -(x₁ * b) - x₁ * x₂ ^ 2 + x₁ ^ 2 * x₂ + b * x₂ =
      (x₁ - x₂) * (x₁ * x₂ - b) by ring]
    exact mul_ne_zero hsub hsubprod
  rw [hy₁, hy₂]
  unfold X Y
  have hXd : x₁ + b / x₁ - (x₂ + b / x₂) ≠ 0 := by
    rw [show x₁ + b / x₁ - (x₂ + b / x₂) =
      (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) by field_simp; ring]
    exact div_ne_zero (mul_ne_zero hsub hsubprod) (mul_ne_zero hx₁ hx₂)
  rw [div_eq_iff hXd]
  field_simp [hx₁, hx₂, hsubprod]
  ring

theorem symmetric_map_x (b s c u t v : ℚ)
    (hu : u = s ^ 2 - v)
    (hb : b = t + u * v + 2 * s * c)
    (hc : c ^ 2 = t * v)
    (ht : t ≠ 0) (htb : t ≠ b) (hv : v ≠ 0) :
    v + b / v =
      ((s * t * (t + b) + b * c * u) / (t * (t - b))) ^ 2 -
        u * (t + b) / t := by
  have htb' : t - b ≠ 0 := sub_ne_zero.mpr htb
  field_simp [ht, htb', hv]
  rw [hb, hu]
  ring_nf at hc ⊢
  linear_combination (4 * s ^ 2 * t ^ 3 + 3 * s ^ 4 * t ^ 2 * v - 2 * s ^ 2 * t ^ 2 * v ^ 2 + 8 * c * s ^ 3 * t ^ 2 - 2 * s ^ 6 * t * v ^ 2 + 6 * s ^ 4 * t * v ^ 3 - 6 * s ^ 2 * t * v ^ 4 - 4 * c * s ^ 5 * t * v + 8 * c * s ^ 3 * t * v ^ 2 - 1 * t ^ 2 * v ^ 3 + 2 * t * v ^ 5 - 4 * c * s * t * v ^ 3 - 1 * s ^ 8 * v ^ 3 + 4 * s ^ 6 * v ^ 4 - 6 * s ^ 4 * v ^ 5 - 4 * c * s ^ 7 * v ^ 2 + 12 * c * s ^ 5 * v ^ 3 + 4 * s ^ 2 * v ^ 6 - 12 * c * s ^ 3 * v ^ 4 - 1 * v ^ 7 + 4 * c * s * v ^ 5 - 4 * c ^ 2 * s ^ 6 * v + 8 * c ^ 2 * s ^ 4 * v ^ 2 - 4 * c ^ 2 * s ^ 2 * v ^ 3) * hc


theorem symmetric_map_y (b s c u t v x : ℚ)
    (hu : u = s ^ 2 - v)
    (hb : b = t + u * v + 2 * s * c)
    (hc : c ^ 2 = t * v)
    (hx : x ^ 2 - u * x + t = 0)
    (ht : t ≠ 0) (htb : t ≠ b) (hv : v ≠ 0) (hxn : x ≠ 0) :
    Y b v (-(s * v + c)) =
      -Y b x (s * x + c) +
        ((s * t * (t + b) + b * c * u) / (t * (t - b))) *
          (X b x - X b v) := by
  have htb' : t - b ≠ 0 := sub_ne_zero.mpr htb
  unfold X Y
  field_simp [ht, htb', hv, hxn]
  rw [hb, hu]
  rw [hu] at hx
  ring_nf at hc hx ⊢
  linear_combination (9 * c * s ^ 2 * t * v ^ 3 + 4 * c * s ^ 2 * t ^ 2 * v - 2 * c ^ 2 * s * t ^ 2 - 4 * c * s ^ 4 * t * v ^ 2 - 4 * c ^ 3 * s ^ 2 * t + 6 * s ^ 3 * t * v ^ 4 - 4 * s * t * v ^ 5 - 2 * s ^ 3 * t * v ^ 3 * x + 2 * s * t * v ^ 4 * x - 5 * c * s ^ 2 * t * v ^ 2 * x - 2 * s * t ^ 2 * v ^ 2 * x + 2 * s * t ^ 3 * v + 1 * c * t * v ^ 3 * x - 1 * c * s ^ 4 * v ^ 3 * x + 2 * c ^ 2 * s ^ 5 * v ^ 2 + 2 * c * s ^ 2 * v ^ 4 * x + 1 * c * s ^ 4 * v ^ 4 - 2 * c ^ 2 * s ^ 3 * v ^ 3 - 1 * c * v ^ 5 * x - 2 * c * s ^ 2 * v ^ 5 - 2 * c ^ 2 * s ^ 3 * v ^ 2 * x + 4 * c ^ 3 * s ^ 4 * v + 2 * c ^ 2 * s * v ^ 3 * x - 4 * c ^ 3 * s ^ 2 * v ^ 2 - 2 * s ^ 5 * t * v ^ 3 + 2 * s * t ^ 2 * v ^ 3 - 1 * c * t * v ^ 4 + 1 * c * v ^ 6) * hx +
    (-2 * s ^ 3 * t * v ^ 2 * x + 2 * s * t ^ 2 * v ^ 2 + 6 * s ^ 3 * t * v ^ 3 - 4 * s * t * v ^ 4 + 8 * c * s ^ 2 * t * v ^ 2 + 2 * s * t * v ^ 3 * x - 8 * s ^ 5 * v ^ 3 * x + 10 * s ^ 3 * v ^ 4 * x - 4 * s * v ^ 5 * x - 12 * c * s ^ 4 * v ^ 2 * x + 8 * c * s ^ 2 * v ^ 3 * x + 2 * s * t ^ 3 - 2 * s ^ 3 * t ^ 2 * x + 2 * s * t ^ 2 * v * x + 4 * c * s ^ 2 * t ^ 2 - 4 * c * s ^ 4 * t * x + 4 * c * s ^ 2 * t * v * x - 2 * s ^ 5 * t * v ^ 2 + 2 * s ^ 7 * v ^ 2 * x - 4 * c * s ^ 4 * t * v + 4 * c * s ^ 6 * v * x) * hc

theorem mapped_secant_x (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    X b (SX x₁ x₂ y₁ y₂) =
      ((Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂)) ^ 2 -
        X b x₁ - X b x₂ := by
  let s := (y₁ - y₂) / (x₁ - x₂)
  let c := y₁ - s * x₁
  let u := x₁ + x₂
  let t := x₁ * x₂
  let v := SX x₁ x₂ y₁ y₂
  have hr := secant_symmetric_relations b x₁ x₂ y₁ y₂ hxx h₁ h₂
  dsimp only at hr
  obtain ⟨hu, hb, hc, _, _⟩ := hr
  have hy₁ : y₁ = s * x₁ + c := by dsimp [c]; ring
  have hy₂ : y₂ = s * x₂ + c := by
    dsimp [c, s]
    field_simp [sub_ne_zero.mpr hxx]
    ring
  have hslope := mapped_secant_slope b x₁ x₂ y₁ y₂ s c
    hx₁ hx₂ hxx hprod hy₁ hy₂
  have hsum : X b x₁ + X b x₂ = u * (t + b) / t := by
    dsimp [X, u, t]
    field_simp [hx₁, hx₂]
    ring
  rw [hslope, show ∀ a : ℚ, a - X b x₁ - X b x₂ =
      a - (X b x₁ + X b x₂) by intro a; ring, hsum]
  exact symmetric_map_x b s c u t v hu hb hc
    (mul_ne_zero hx₁ hx₂) hprod hv

theorem mapped_secant_y (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    Y b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂) =
      -Y b x₁ y₁ +
        ((Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂)) *
          (X b x₁ - X b (SX x₁ x₂ y₁ y₂)) := by
  let s := (y₁ - y₂) / (x₁ - x₂)
  let c := y₁ - s * x₁
  let u := x₁ + x₂
  let t := x₁ * x₂
  let v := SX x₁ x₂ y₁ y₂
  have hr := secant_symmetric_relations b x₁ x₂ y₁ y₂ hxx h₁ h₂
  dsimp only at hr
  obtain ⟨hu, hb, hc, hx, _⟩ := hr
  have hy₁ : y₁ = s * x₁ + c := by dsimp [c]; ring
  have hy₂ : y₂ = s * x₂ + c := by
    dsimp [c, s]
    field_simp [sub_ne_zero.mpr hxx]
    ring
  have hsy : SY x₁ x₂ y₁ y₂ = -(s * v + c) := by
    dsimp [SY, v, s]
    rw [hy₁]
    ring
  have hslope := mapped_secant_slope b x₁ x₂ y₁ y₂ s c
    hx₁ hx₂ hxx hprod hy₁ hy₂
  rw [hslope, hsy]
  convert symmetric_map_y b s c u t v x₁ hu hb hc hx
    (mul_ne_zero hx₁ hx₂) hprod hv hx₁ using 1 <;>
      simp only [v, t, u, hy₁]

theorem mapped_x_eq_iff_product (b x₁ x₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂) :
    X b x₁ = X b x₂ ↔ x₁ * x₂ = b := by
  have hprod : x₁ * x₂ ≠ 0 := mul_ne_zero hx₁ hx₂
  unfold X
  constructor <;> intro h
  · have h' := congrArg (fun z : ℚ => z * (x₁ * x₂)) h
    field_simp [hx₁, hx₂] at h'
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxx
    have hfactor : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by nlinarith [h']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hsub)
  · rw [← h]
    field_simp [hx₁, hx₂]
    ring

theorem mapped_y_neg_of_product (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ = b)
    (hzero : SX x₁ x₂ y₁ y₂ = 0)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂) :
    Y b x₁ y₁ = -Y b x₂ y₂ := by
  have hclass := secant_symmetric_relations b x₁ x₂ y₁ y₂ hxx h₁ h₂
  dsimp only at hclass
  obtain ⟨_, hb, hc, _, _⟩ := hclass
  rw [hzero] at hc hb
  have hc0 : y₁ - ((y₁ - y₂) / (x₁ - x₂)) * x₁ = 0 := by nlinarith [hc]
  have hs : y₁ = ((y₁ - y₂) / (x₁ - x₂)) * x₁ := by linarith
  have hs₂ : y₂ = ((y₁ - y₂) / (x₁ - x₂)) * x₂ := by
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxx
    field_simp at hs ⊢
    nlinarith [hs]
  rw [hs, hs₂]
  unfold Y
  rw [← hprod]
  field_simp [hx₁, hx₂, sub_ne_zero.mpr hxx]
  field_simp [sub_ne_zero.mpr hxx] at hs₂
  nlinarith [hs₂]

end NT0422MapSecant



set_option maxHeartbeats 800000

namespace NT0422Isogeny

open WeierstrassCurve
open NT0422MapSecant

theorem source_slope_secant (b x₁ x₂ y₁ y₂ : ℚ) (hxx : x₁ ≠ x₂) :
    (curve b).toAffine.slope x₁ x₂ y₁ y₂ =
      (y₁ - y₂) / (x₁ - x₂) := by
  simp [WeierstrassCurve.Affine.slope, hxx]

theorem source_addX_secant (b x₁ x₂ y₁ y₂ : ℚ) (hxx : x₁ ≠ x₂) :
    (curve b).toAffine.addX x₁ x₂ ((curve b).toAffine.slope x₁ x₂ y₁ y₂) =
      SX x₁ x₂ y₁ y₂ := by
  rw [source_slope_secant b x₁ x₂ y₁ y₂ hxx]
  simp [WeierstrassCurve.Affine.addX, curve, SX]

theorem source_addY_secant (b x₁ x₂ y₁ y₂ : ℚ) (hxx : x₁ ≠ x₂) :
    (curve b).toAffine.addY x₁ x₂ y₁
        ((curve b).toAffine.slope x₁ x₂ y₁ y₂) =
      SY x₁ x₂ y₁ y₂ := by
  rw [source_slope_secant b x₁ x₂ y₁ y₂ hxx]
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, curve, SY, SX]
  ring

private theorem target_slope_secant (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : X b x₁ ≠ X b x₂) :
    (curve (-4 * b)).toAffine.slope (X b x₁) (X b x₂) (Y b x₁ y₁) (Y b x₂ y₂) =
      (Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂) := by
  simp [WeierstrassCurve.Affine.slope, hX]

private theorem target_addX_secant (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : X b x₁ ≠ X b x₂) :
    (curve (-4 * b)).toAffine.addX (X b x₁) (X b x₂)
        ((curve (-4 * b)).toAffine.slope (X b x₁) (X b x₂)
          (Y b x₁ y₁) (Y b x₂ y₂)) =
      ((Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂)) ^ 2 - X b x₁ - X b x₂ := by
  rw [target_slope_secant b x₁ x₂ y₁ y₂ hX]
  simp [WeierstrassCurve.Affine.addX, curve]

private theorem target_addY_secant (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : X b x₁ ≠ X b x₂) :
    (curve (-4 * b)).toAffine.addY (X b x₁) (X b x₂) (Y b x₁ y₁)
        ((curve (-4 * b)).toAffine.slope (X b x₁) (X b x₂)
          (Y b x₁ y₁) (Y b x₂ y₂)) =
      -Y b x₁ y₁ +
        ((Y b x₁ y₁ - Y b x₂ y₂) / (X b x₁ - X b x₂)) *
          (X b x₁ - (((Y b x₁ y₁ - Y b x₂ y₂) /
            (X b x₁ - X b x₂)) ^ 2 - X b x₁ - X b x₂)) := by
  rw [target_slope_secant b x₁ x₂ y₁ y₂ hX]
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, curve]
  ring

 theorem pointMap_add_secant (b : ℚ) (hb : b ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve b).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0) :
    pointMap b hb ((.some x₁ y₁ h₁) + (.some x₂ y₂ h₂)) =
      pointMap b hb (.some x₁ y₁ h₁) + pointMap b hb (.some x₂ y₂ h₂) := by
  have he₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁ :=
    by simpa [curve] using ((curve b).toAffine.equation_iff x₁ y₁).1 h₁.1
  have he₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂ :=
    by simpa [curve] using ((curve b).toAffine.equation_iff x₂ y₂).1 h₂.1
  have hX : X b x₁ ≠ X b x₂ := by
    intro heq
    exact hprod ((mapped_x_eq_iff_product b x₁ x₂ hx₁ hx₂ hxx).1 heq)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]
  simp only [pointMap, source_addX_secant b x₁ x₂ y₁ y₂ hxx,
    source_addY_secant b x₁ x₂ y₁ y₂ hxx, dif_neg hx₁, dif_neg hx₂,
    dif_neg hv, WeierstrassCurve.Affine.Point.mk]
  change WeierstrassCurve.Affine.Point.some
      (X b (SX x₁ x₂ y₁ y₂)) (Y b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂)) _ =
    WeierstrassCurve.Affine.Point.some (X b x₁) (Y b x₁ y₁) _ +
      WeierstrassCurve.Affine.Point.some (X b x₂) (Y b x₂ y₂) _
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX]
  have hx_eq := mapped_secant_x b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv he₁ he₂
  have hy_eq := mapped_secant_y b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv he₁ he₂
  have hx_add : X b (SX x₁ x₂ y₁ y₂) =
      (curve (-4 * b)).toAffine.addX (X b x₁) (X b x₂)
        ((curve (-4 * b)).toAffine.slope (X b x₁) (X b x₂)
          (Y b x₁ y₁) (Y b x₂ y₂)) := by
    rw [target_addX_secant b x₁ x₂ y₁ y₂ hX]
    exact hx_eq
  have hy_add : Y b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂) =
      (curve (-4 * b)).toAffine.addY (X b x₁) (X b x₂) (Y b x₁ y₁)
        ((curve (-4 * b)).toAffine.slope (X b x₁) (X b x₂)
          (Y b x₁ y₁) (Y b x₂ y₂)) := by
    rw [target_addY_secant b x₁ x₂ y₁ y₂ hX]
    rw [← hx_eq]
    exact hy_eq
  simp only [← hx_add, ← hy_add]

end NT0422Isogeny




set_option maxHeartbeats 800000

namespace NT0422Isogeny

open NT0422MapSecant

private theorem dualX_eq_scaled (b x : ℚ) : dualX b x = X (-4 * b) x / 4 := by
  simp only [dualX, X]
  ring

private theorem dualY_eq_scaled (b x y : ℚ) : dualY b x y = Y (-4 * b) x y / 8 := by
  simp only [dualY, Y]
  ring

private theorem scaled_secant_x (A B C D V : ℚ) (hAB : A ≠ B)
    (hV : V = ((C - D) / (A - B)) ^ 2 - A - B) :
    V / 4 = ((C / 8 - D / 8) / (A / 4 - B / 4)) ^ 2 - A / 4 - B / 4 := by
  rw [hV]
  have hd : A - B ≠ 0 := sub_ne_zero.mpr hAB
  have hd4 : A / 4 - B / 4 ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero hd (by norm_num)
  field_simp [hd, hd4]
  ring

private theorem scaled_secant_y (A B C D V W : ℚ) (hAB : A ≠ B)
    (hW : W = -C + ((C - D) / (A - B)) * (A - V)) :
    W / 8 = -(C / 8) + ((C / 8 - D / 8) / (A / 4 - B / 4)) *
      (A / 4 - V / 4) := by
  rw [hW]
  have hd : A - B ≠ 0 := sub_ne_zero.mpr hAB
  have hd4 : A / 4 - B / 4 ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero hd (by norm_num)
  field_simp [hd, hd4]

theorem dual_mapped_secant_x (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ -4 * b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - 4 * b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 - 4 * b * x₂) :
    dualX b (SX x₁ x₂ y₁ y₂) =
      ((dualY b x₁ y₁ - dualY b x₂ y₂) /
        (dualX b x₁ - dualX b x₂)) ^ 2 - dualX b x₁ - dualX b x₂ := by
  have hX : X (-4 * b) x₁ ≠ X (-4 * b) x₂ := by
    intro heq
    exact hprod ((mapped_x_eq_iff_product (-4 * b) x₁ x₂ hx₁ hx₂ hxx).1 heq)
  have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + (-4 * b) * x₁ := by nlinarith [h₁]
  have hcurve₂ : y₂ ^ 2 = x₂ ^ 3 + (-4 * b) * x₂ := by nlinarith [h₂]
  have hmap := mapped_secant_x (-4 * b) x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv hcurve₁ hcurve₂
  rw [dualX_eq_scaled, dualX_eq_scaled b x₁, dualX_eq_scaled b x₂,
    dualY_eq_scaled b x₁ y₁, dualY_eq_scaled b x₂ y₂]
  exact scaled_secant_x _ _ _ _ _ hX hmap

theorem dual_mapped_secant_y (b x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ -4 * b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - 4 * b * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 - 4 * b * x₂) :
    dualY b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂) =
      -dualY b x₁ y₁ +
        ((dualY b x₁ y₁ - dualY b x₂ y₂) /
          (dualX b x₁ - dualX b x₂)) *
          (dualX b x₁ - dualX b (SX x₁ x₂ y₁ y₂)) := by
  have hX : X (-4 * b) x₁ ≠ X (-4 * b) x₂ := by
    intro heq
    exact hprod ((mapped_x_eq_iff_product (-4 * b) x₁ x₂ hx₁ hx₂ hxx).1 heq)
  have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + (-4 * b) * x₁ := by nlinarith [h₁]
  have hcurve₂ : y₂ ^ 2 = x₂ ^ 3 + (-4 * b) * x₂ := by nlinarith [h₂]
  have hmapy := mapped_secant_y (-4 * b) x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv hcurve₁ hcurve₂
  rw [dualY_eq_scaled, dualY_eq_scaled b x₁ y₁, dualY_eq_scaled b x₂ y₂,
    dualX_eq_scaled b x₁, dualX_eq_scaled b x₂,
    dualX_eq_scaled b (SX x₁ x₂ y₁ y₂)]
  exact scaled_secant_y _ _ _ _ _ _ hX hmapy

private theorem dual_target_slope (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : dualX b x₁ ≠ dualX b x₂) :
    (curve b).toAffine.slope (dualX b x₁) (dualX b x₂)
        (dualY b x₁ y₁) (dualY b x₂ y₂) =
      (dualY b x₁ y₁ - dualY b x₂ y₂) /
        (dualX b x₁ - dualX b x₂) := by
  simp [WeierstrassCurve.Affine.slope, hX]

private theorem dual_target_addX (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : dualX b x₁ ≠ dualX b x₂) :
    (curve b).toAffine.addX (dualX b x₁) (dualX b x₂)
        ((curve b).toAffine.slope (dualX b x₁) (dualX b x₂)
          (dualY b x₁ y₁) (dualY b x₂ y₂)) =
      ((dualY b x₁ y₁ - dualY b x₂ y₂) /
        (dualX b x₁ - dualX b x₂)) ^ 2 -
          dualX b x₁ - dualX b x₂ := by
  rw [dual_target_slope b x₁ x₂ y₁ y₂ hX]
  simp [WeierstrassCurve.Affine.addX, curve]

private theorem dual_target_addY (b x₁ x₂ y₁ y₂ : ℚ)
    (hX : dualX b x₁ ≠ dualX b x₂) :
    (curve b).toAffine.addY (dualX b x₁) (dualX b x₂) (dualY b x₁ y₁)
        ((curve b).toAffine.slope (dualX b x₁) (dualX b x₂)
          (dualY b x₁ y₁) (dualY b x₂ y₂)) =
      -dualY b x₁ y₁ +
        ((dualY b x₁ y₁ - dualY b x₂ y₂) /
          (dualX b x₁ - dualX b x₂)) *
          (dualX b x₁ - (((dualY b x₁ y₁ - dualY b x₂ y₂) /
            (dualX b x₁ - dualX b x₂)) ^ 2 -
            dualX b x₁ - dualX b x₂)) := by
  rw [dual_target_slope b x₁ x₂ y₁ y₂ hX]
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, curve]
  ring

theorem dualPointMap_add_secant (b : ℚ) (hb : b ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ)
    (h₁ : (curve (-4 * b)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve (-4 * b)).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxx : x₁ ≠ x₂)
    (hprod : x₁ * x₂ ≠ -4 * b)
    (hv : SX x₁ x₂ y₁ y₂ ≠ 0) :
    dualPointMap b hb ((.some x₁ y₁ h₁) + (.some x₂ y₂ h₂)) =
      dualPointMap b hb (.some x₁ y₁ h₁) + dualPointMap b hb (.some x₂ y₂ h₂) := by
  have he₁ : y₁ ^ 2 = x₁ ^ 3 - 4 * b * x₁ :=
    by
      have h := ((curve (-4 * b)).toAffine.equation_iff x₁ y₁).1 h₁.1
      dsimp [curve] at h
      nlinarith [h]
  have he₂ : y₂ ^ 2 = x₂ ^ 3 - 4 * b * x₂ :=
    by
      have h := ((curve (-4 * b)).toAffine.equation_iff x₂ y₂).1 h₂.1
      dsimp [curve] at h
      nlinarith [h]
  have hX : dualX b x₁ ≠ dualX b x₂ := by
    intro heq
    rw [dualX_eq_scaled, dualX_eq_scaled b x₂] at heq
    have hEq : X (-4 * b) x₁ = X (-4 * b) x₂ := by linarith
    exact hprod ((mapped_x_eq_iff_product (-4 * b) x₁ x₂ hx₁ hx₂ hxx).1 hEq)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]
  simp only [dualPointMap, source_addX_secant (-4 * b) x₁ x₂ y₁ y₂ hxx,
    source_addY_secant (-4 * b) x₁ x₂ y₁ y₂ hxx,
    dif_neg hx₁, dif_neg hx₂, dif_neg hv, WeierstrassCurve.Affine.Point.mk]
  change WeierstrassCurve.Affine.Point.some
      (dualX b (SX x₁ x₂ y₁ y₂)) (dualY b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂)) _ =
    WeierstrassCurve.Affine.Point.some (dualX b x₁) (dualY b x₁ y₁) _ +
      WeierstrassCurve.Affine.Point.some (dualX b x₂) (dualY b x₂ y₂) _
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX]
  have hx_eq := dual_mapped_secant_x b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv he₁ he₂
  have hy_eq := dual_mapped_secant_y b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx hprod hv he₁ he₂
  have hx_add : dualX b (SX x₁ x₂ y₁ y₂) =
      (curve b).toAffine.addX (dualX b x₁) (dualX b x₂)
        ((curve b).toAffine.slope (dualX b x₁) (dualX b x₂)
          (dualY b x₁ y₁) (dualY b x₂ y₂)) := by
    rw [dual_target_addX b x₁ x₂ y₁ y₂ hX]
    exact hx_eq
  have hy_add : dualY b (SX x₁ x₂ y₁ y₂) (SY x₁ x₂ y₁ y₂) =
      (curve b).toAffine.addY (dualX b x₁) (dualX b x₂) (dualY b x₁ y₁)
        ((curve b).toAffine.slope (dualX b x₁) (dualX b x₂)
          (dualY b x₁ y₁) (dualY b x₂ y₂)) := by
    rw [dual_target_addY b x₁ x₂ y₁ y₂ hX]
    rw [← hx_eq]
    exact hy_eq
  simp only [← hx_add, ← hy_add]

end NT0422Isogeny




namespace NT0422MapSecant

def TX (b x y : ℚ) : ℚ := ((3 * x ^ 2 + b) / (2 * y)) ^ 2 - 2 * x
def TY (b x y : ℚ) : ℚ :=
  -y + ((3 * x ^ 2 + b) / (2 * y)) * (x - TX b x y)

theorem tangent_x_square (b x y : ℚ) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    TX b x y = ((x ^ 2 - b) / (2 * y)) ^ 2 := by
  unfold TX
  field_simp [hy]
  linear_combination -8 * x * he

theorem tangent_x_ne_zero (b x y : ℚ) (hy : y ≠ 0)
    (hxb : x ^ 2 ≠ b) (he : y ^ 2 = x ^ 3 + b * x) :
    TX b x y ≠ 0 := by
  rw [tangent_x_square b x y hy he]
  exact pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hxb) (mul_ne_zero (by norm_num) hy))

theorem tangent_x_zero (b x y : ℚ) (hy : y ≠ 0)
    (hxb : x ^ 2 = b) (he : y ^ 2 = x ^ 3 + b * x) :
    TX b x y = 0 := by
  rw [tangent_x_square b x y hy he, hxb, sub_self, zero_div, zero_pow (by norm_num)]

theorem mapped_y_zero (b x y : ℚ) (hx : x ≠ 0)
    (hxb : x ^ 2 = b) : Y b x y = 0 := by
  unfold Y
  rw [← hxb]
  field_simp [hx]
  ring

theorem mapped_tangent_slope (b x y : ℚ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxb : x ^ 2 ≠ b)
    (he : y ^ 2 = x ^ 3 + b * x) :
    (3 * X b x ^ 2 - 4 * b) / (2 * Y b x y) =
      (3 * x ^ 4 + 2 * b * x ^ 2 + 3 * b ^ 2) /
        (2 * y * (x ^ 2 - b)) := by
  unfold X Y
  field_simp [hx, hy, hxb]
  ring

theorem mapped_tangent_x (b x y : ℚ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxb : x ^ 2 ≠ b)
    (hv : TX b x y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    X b (TX b x y) =
      ((3 * X b x ^ 2 - 4 * b) / (2 * Y b x y)) ^ 2 - 2 * X b x := by
  have htx : TX b x y = ((x ^ 2 - b) / (2 * y)) ^ 2 := by
    unfold TX
    field_simp [hy]
    linear_combination -8 * x * he
  rw [htx] at hv ⊢
  rw [mapped_tangent_slope b x y hx hy hxb he]
  unfold X
  have hzb : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
  field_simp [hx, hy, hzb]
  have he4 : y ^ 4 = (x ^ 3 + b * x) ^ 2 := by nlinarith [he]
  rw [he4, he]
  ring

theorem mapped_tangent_y (b x y : ℚ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxb : x ^ 2 ≠ b)
    (hv : TX b x y ≠ 0)
    (he : y ^ 2 = x ^ 3 + b * x) :
    Y b (TX b x y) (TY b x y) =
      -Y b x y +
        ((3 * X b x ^ 2 - 4 * b) / (2 * Y b x y)) *
          (X b x - X b (TX b x y)) := by
  have htx : TX b x y = ((x ^ 2 - b) / (2 * y)) ^ 2 := by
    unfold TX
    field_simp [hy]
    linear_combination -8 * x * he
  rw [mapped_tangent_slope b x y hx hy hxb he]
  unfold TY
  rw [htx] at hv ⊢
  unfold X Y
  have hzb : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
  field_simp [hx, hy, hzb]
  have he4 : y ^ 4 = (x ^ 3 + b * x) ^ 2 := by nlinarith [he]
  rw [he4, he]
  ring

end NT0422MapSecant



set_option maxHeartbeats 800000

namespace NT0422Isogeny

open NT0422MapSecant

private theorem source_tangent_x (b x y : ℚ) (hy : y ≠ 0) :
    (curve b).toAffine.addX x x ((curve b).toAffine.slope x x y y) =
      TX b x y := by
  have hnot : y ≠ (curve b).toAffine.negY x y := by
    simp only [curve, WeierstrassCurve.Affine.negY]
    intro hh
    apply hy
    nlinarith
  have hnot' : y ≠ -y := by simpa [curve, WeierstrassCurve.Affine.negY] using hnot
  simp [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.addX,
    curve, hnot', TX]
  ring

private theorem source_tangent_y (b x y : ℚ) (hy : y ≠ 0) :
    (curve b).toAffine.addY x x y ((curve b).toAffine.slope x x y y) =
      TY b x y := by
  have hnot : y ≠ (curve b).toAffine.negY x y := by
    simp only [curve, WeierstrassCurve.Affine.negY]
    intro hh
    apply hy
    nlinarith
  have hnot' : y ≠ -y := by simpa [curve, WeierstrassCurve.Affine.negY] using hnot
  simp [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, curve, hnot', TY, TX]
  ring

theorem pointMap_add_self (b : ℚ) (hb : b ≠ 0)
    (x y : ℚ) (h : (curve b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pointMap b hb ((.some x y h) + (.some x y h)) =
      pointMap b hb (.some x y h) + pointMap b hb (.some x y h) := by
  have he : y ^ 2 = x ^ 3 + b * x := by
    simpa [curve] using ((curve b).toAffine.equation_iff x y).1 h.1
  have hnot : y ≠ (curve b).toAffine.negY x y := by
    simp only [curve, WeierstrassCurve.Affine.negY]
    intro hh
    apply hy
    nlinarith
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnot]
  simp only [pointMap, source_tangent_x b x y hy,
    source_tangent_y b x y hy, dif_neg hx,
    WeierstrassCurve.Affine.Point.mk]
  by_cases hxb : x ^ 2 = b
  · have htx : TX b x y = 0 := tangent_x_zero b x y hy hxb he
    have hY : Y b x y = 0 := mapped_y_zero b x y hx hxb
    have hneg : Y b x y = (curve (-4 * b)).toAffine.negY (X b x) (Y b x y) := by
      simp [curve, WeierstrassCurve.Affine.negY, hY]
    simp only [pointMap, htx, dif_pos rfl, dif_neg hx,
      WeierstrassCurve.Affine.Point.mk]
    exact (WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg).symm
  · have htx : TX b x y ≠ 0 := tangent_x_ne_zero b x y hy hxb he
    have hY : Y b x y ≠ 0 := by
      intro hz
      have hfactor : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
      unfold Y at hz
      field_simp [hx] at hz
      exact (mul_ne_zero hy hfactor) (by simpa using hz)
    have hnotY : Y b x y ≠
        (curve (-4 * b)).toAffine.negY (X b x) (Y b x y) := by
      simp only [curve, WeierstrassCurve.Affine.negY]
      intro hh
      apply hY
      nlinarith
    simp only [pointMap, dif_neg htx, dif_neg hx,
      WeierstrassCurve.Affine.Point.mk]
    change WeierstrassCurve.Affine.Point.some
        (X b (TX b x y)) (Y b (TX b x y) (TY b x y)) _ =
      WeierstrassCurve.Affine.Point.some (X b x) (Y b x y) _ +
        WeierstrassCurve.Affine.Point.some (X b x) (Y b x y) _
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnotY]
    congr 1
    · have hslope : (curve (-4 * b)).toAffine.slope
          (X b x) (X b x) (Y b x y) (Y b x y) =
          (3 * X b x ^ 2 - 4 * b) / (2 * Y b x y) := by
        have hneq : Y b x y ≠ -Y b x y := by
          simpa [curve, WeierstrassCurve.Affine.negY] using hnotY
        simp [WeierstrassCurve.Affine.slope, curve, hneq]
        ring
      rw [hslope]
      simp only [WeierstrassCurve.Affine.addX, curve]
      convert mapped_tangent_x b x y hx hy hxb htx he using 1 <;> ring
    · have hslope : (curve (-4 * b)).toAffine.slope
          (X b x) (X b x) (Y b x y) (Y b x y) =
          (3 * X b x ^ 2 - 4 * b) / (2 * Y b x y) := by
        have hneq : Y b x y ≠ -Y b x y := by
          simpa [curve, WeierstrassCurve.Affine.negY] using hnotY
        simp [WeierstrassCurve.Affine.slope, curve, hneq]
        ring
      rw [hslope]
      simp [WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, curve]
      have hx_eq := mapped_tangent_x b x y hx hy hxb htx he
      have hy_eq := mapped_tangent_y b x y hx hy hxb htx he
      rw [hx_eq] at hy_eq
      convert hy_eq using 1 <;> ring

end NT0422Isogeny




set_option maxHeartbeats 800000

namespace NT0422Isogeny

theorem pointMap_neg (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    pointMap b hb (-P) = -pointMap b hb P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp [pointMap, curve, WeierstrassCurve.Affine.negY]
      rfl
    · have hY : yMap b x (-y) = -yMap b x y := by
        simp [yMap]
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [pointMap, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [curve, WeierstrassCurve.Affine.negY]
      congr 1
      simpa using hY

theorem pointMap_add_vertical (b : ℚ) (hb : b ≠ 0)
    (x y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x y₁)
    (h₂ : (curve b).toAffine.Nonsingular x y₂)
    (hy : y₁ = (curve b).toAffine.negY x y₂) :
    pointMap b hb ((.some x y₁ h₁) + (.some x y₂ h₂)) =
      pointMap b hb (.some x y₁ h₁) + pointMap b hb (.some x y₂ h₂) := by
  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
  have hneg : (.some x y₁ h₁ : (curve b).toAffine.Point) =
      -(.some x y₂ h₂) := by
    simp [WeierstrassCurve.Affine.Point.neg_some, hy]
  rw [hneg, pointMap_neg]
  simp [pointMap]
  rfl

theorem pointMap_add_same_x (b : ℚ) (hb : b ≠ 0)
    (x y₁ y₂ : ℚ)
    (h₁ : (curve b).toAffine.Nonsingular x y₁)
    (h₂ : (curve b).toAffine.Nonsingular x y₂) (hx : x ≠ 0)
    (hy : y₂ ≠ 0) :
    pointMap b hb ((.some x y₁ h₁) + (.some x y₂ h₂)) =
      pointMap b hb (.some x y₁ h₁) + pointMap b hb (.some x y₂ h₂) := by
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | hneg
  · subst y₁
    exact pointMap_add_self b hb x y₂ h₂ hx hy
  · exact pointMap_add_vertical b hb x y₁ y₂ h₁ h₂ hneg

end NT0422Isogeny




set_option maxHeartbeats 800000

namespace NT0422Isogeny

theorem pointMap_add_torsion (b : ℚ) (hb : b ≠ 0)
    (x y : ℚ) (h : (curve b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    pointMap b hb ((.some x y h) + torsionPoint b hb) =
      pointMap b hb (.some x y h) := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  have he : y ^ 2 = x ^ 3 + b * x := by
    simpa [curve] using ((curve b).toAffine.equation_iff x y).1 h.1
  have ht : (curve b).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (by simp [curve])
  have hslope : (curve b).toAffine.slope x 0 y 0 = y / x := by
    simp [WeierstrassCurve.Affine.slope, hx]
  have hax : (curve b).toAffine.addX x 0 ((curve b).toAffine.slope x 0 y 0) =
      b / x := by
    rw [hslope]
    simp [WeierstrassCurve.Affine.addX, curve]
    exact translate_two_torsion_x b x y hx he
  have hay : (curve b).toAffine.addY x 0 y ((curve b).toAffine.slope x 0 y 0) =
      -(b * y / x ^ 2) := by
    rw [hslope]
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, curve, hax]
    field_simp [hx]
    nlinarith [congrArg (fun t : ℚ => t * y) he]
  have hbx : b / x ≠ 0 := div_ne_zero hb hx
  have hX : xMap b (b / x) = xMap b x := by
    unfold xMap
    field_simp [hx, hb]
    ring
  have hY : yMap b (b / x) (-(b * y / x ^ 2)) = yMap b x y := by
    unfold yMap
    field_simp [hx, hb]
    ring
  rw [show torsionPoint b hb = .some 0 0 ht by
    simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [pointMap, hax, hay, dif_neg hbx, dif_neg hx,
    WeierstrassCurve.Affine.Point.mk]
  simp [hX, hY]

theorem pointMap_add_torsion_all (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    pointMap b hb (P + torsionPoint b hb) = pointMap b hb P := by
  cases P with
  | zero =>
    change pointMap b hb (torsionPoint b hb) = 0
    unfold torsionPoint
    simp only [WeierstrassCurve.Affine.Point.mk]
    rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := x_zero_y_zero b y h
      subst y
      have hPt : (.some 0 0 h : (curve b).toAffine.Point) = torsionPoint b hb := by
        simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]
      rw [hPt]
      have hY : (0 : ℚ) = (curve b).toAffine.negY 0 0 := by
        simp [curve, WeierstrassCurve.Affine.negY]
      rw [show torsionPoint b hb + torsionPoint b hb = 0 by
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq hY]
      rfl
    · exact pointMap_add_torsion b hb x y h hx

theorem pointMap_add_self_all (b : ℚ) (hb : b ≠ 0)
    (P : (curve b).toAffine.Point) :
    pointMap b hb (P + P) = pointMap b hb P + pointMap b hb P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := x_zero_y_zero b y h
      subst y
      have hY : (0 : ℚ) = (curve b).toAffine.negY 0 0 := by
        simp [curve, WeierstrassCurve.Affine.negY]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hY]
      simp [pointMap]
      rfl
    · have he : y ^ 2 = x ^ 3 + b * x := by
        simpa [curve] using ((curve b).toAffine.equation_iff x y).1 h.1
      by_cases hy : y = 0
      · subst y
        have hx2 : x ^ 2 = -b := by
          have hprod : x * (x ^ 2 + b) = 0 := by nlinarith [he]
          exact (add_eq_zero_iff_eq_neg).mp
            ((mul_eq_zero.mp hprod).resolve_left hx)
        have hnegY : (0 : ℚ) = (curve b).toAffine.negY x 0 := by
          simp [curve, WeierstrassCurve.Affine.negY]
        have hdouble : (.some x 0 h : (curve b).toAffine.Point) + .some x 0 h = 0 :=
          WeierstrassCurve.Affine.Point.add_self_of_Y_eq hnegY
        have hXm : xMap b x = 0 := by
          unfold xMap
          field_simp [hx]
          nlinarith [hx2]
        have hYm : yMap b x 0 = 0 := by simp [yMap]
        have htarget : pointMap b hb (.some x 0 h) =
            torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb) := by
          simp [pointMap, hx, WeierstrassCurve.Affine.Point.mk,
            torsionPoint, hXm, hYm]
        rw [hdouble, htarget]
        have hY : (0 : ℚ) =
            (curve (-4 * b)).toAffine.negY 0 0 := by
          simp [curve, WeierstrassCurve.Affine.negY]
        rw [show torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb) +
            torsionPoint (-4 * b) (mul_ne_zero (by norm_num) hb) = 0 by
          apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq hY]
        rfl
      · exact pointMap_add_self b hb x y h hx hy

end NT0422Isogeny




set_option maxHeartbeats 800000

namespace NT0422Isogeny

private theorem add_torsion_coordinates (b x y : ℚ) (hb : b ≠ 0)
    (h : (curve b).toAffine.Nonsingular x y) (hx : x ≠ 0)
    (h' : (curve b).toAffine.Nonsingular (b / x) (-(b * y / x ^ 2))) :
    (.some x y h : (curve b).toAffine.Point) + torsionPoint b hb =
      .some (b / x) (-(b * y / x ^ 2)) h' := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  have ht : (curve b).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (((curve b).toAffine.equation_iff 0 0).2 (by simp [curve]))
  rw [show torsionPoint b hb = .some 0 0 ht by
    simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have he : y ^ 2 = x ^ 3 + b * x :=
    by simpa [curve] using ((curve b).toAffine.equation_iff x y).1 h.1
  have hslope : (curve b).toAffine.slope x 0 y 0 = y / x := by
    simp [WeierstrassCurve.Affine.slope, hx]
  have hax : (curve b).toAffine.addX x 0 ((curve b).toAffine.slope x 0 y 0) =
      b / x := by
    rw [hslope]
    simp [WeierstrassCurve.Affine.addX, curve]
    exact translate_two_torsion_x b x y hx he
  have hay : (curve b).toAffine.addY x 0 y ((curve b).toAffine.slope x 0 y 0) =
      -(b * y / x ^ 2) := by
    rw [hslope]
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, curve, hax]
    field_simp [hx]
    nlinarith [congrArg (fun t : ℚ => t * y) he]
  simp only [hax, hay, WeierstrassCurve.Affine.Point.mk]

open NT0422MapSecant

theorem pointMap_add (b : ℚ) (hb : b ≠ 0)
    (P Q : (curve b).toAffine.Point) :
    pointMap b hb (P + Q) = pointMap b hb P + pointMap b hb Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change pointMap b hb (.some x₁ y₁ h₁) =
        pointMap b hb (.some x₁ y₁ h₁) + pointMap b hb 0
      change pointMap b hb (.some x₁ y₁ h₁) =
        pointMap b hb (.some x₁ y₁ h₁) + 0
      simp
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : x₁ = 0
      · subst x₁
        have hy₁ : y₁ = 0 := x_zero_y_zero b y₁ h₁
        subst y₁
        have hPt : (.some 0 0 h₁ : (curve b).toAffine.Point) = torsionPoint b hb := by
          simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]
        rw [hPt, add_comm]
        simp only [pointMap_add_torsion_all]
        rfl
      · by_cases hx₂ : x₂ = 0
        · subst x₂
          have hy₂ : y₂ = 0 := x_zero_y_zero b y₂ h₂
          subst y₂
          have hQt : (.some 0 0 h₂ : (curve b).toAffine.Point) = torsionPoint b hb := by
            simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]
          rw [hQt, pointMap_add_torsion_all]
          change pointMap b hb (.some x₁ y₁ h₁) =
            pointMap b hb (.some x₁ y₁ h₁) + 0
          simp
        · by_cases hxx : x₁ = x₂
          · subst x₂
            have he₂ : y₂ ^ 2 = x₁ ^ 3 + b * x₁ := by
              simpa [curve] using ((curve b).toAffine.equation_iff x₁ y₂).1 h₂.1
            by_cases hy₂ : y₂ = 0
            · subst y₂
              have hneg : y₁ = (curve b).toAffine.negY x₁ 0 := by
                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | heq
                · subst y₁
                  simp [curve, WeierstrassCurve.Affine.negY]
                · exact heq
              exact pointMap_add_vertical b hb x₁ y₁ 0 h₁ h₂ hneg
            · exact pointMap_add_same_x b hb x₁ y₁ y₂ h₁ h₂ hx₁ hy₂
          · have he₁ : y₁ ^ 2 = x₁ ^ 3 + b * x₁ := by
              simpa [curve] using ((curve b).toAffine.equation_iff x₁ y₁).1 h₁.1
            have he₂ : y₂ ^ 2 = x₂ ^ 3 + b * x₂ := by
              simpa [curve] using ((curve b).toAffine.equation_iff x₂ y₂).1 h₂.1
            by_cases hprod : x₁ * x₂ = b
            · have hX : X b x₁ = X b x₂ :=
                (mapped_x_eq_iff_product b x₁ x₂ hx₁ hx₂ hxx).2 hprod
              have ht₁ : (curve (-4*b)).toAffine.Equation (X b x₁) (Y b x₁ y₁) := by
                apply ((curve (-4*b)).toAffine.equation_iff _ _).2
                have hm := map_equation b x₁ y₁ hx₁ he₁
                dsimp [curve, X, Y, xMap, yMap]
                dsimp [xMap, yMap] at hm
                linarith
              have ht₂ : (curve (-4*b)).toAffine.Equation (X b x₂) (Y b x₂ y₂) := by
                apply ((curve (-4*b)).toAffine.equation_iff _ _).2
                have hm := map_equation b x₂ y₂ hx₂ he₂
                dsimp [curve, X, Y, xMap, yMap]
                dsimp [xMap, yMap] at hm
                linarith
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq ht₁ ht₂ hX with hY | hY
              · have hx2 : x₂ = b / x₁ := by
                  apply (mul_left_cancel₀ hx₁)
                  field_simp [hx₁]
                  simpa [mul_comm] using hprod
                have hfac : x₁ ^ 2 - b ≠ 0 := by
                  intro hz
                  apply hxx
                  rw [hx2]
                  field_simp [hx₁]
                  nlinarith
                have hzero : (x₁ ^ 2 - b) * (b * y₁ + x₁ ^ 2 * y₂) = 0 := by
                  dsimp [X, Y, xMap, yMap] at hY
                  rw [hx2] at hY
                  field_simp [hx₁, hb] at hY
                  linear_combination hY
                have hlin : b * y₁ + x₁ ^ 2 * y₂ = 0 :=
                  (mul_eq_zero.mp hzero).resolve_left hfac
                have hy2 : y₂ = -(b * y₁ / x₁ ^ 2) := by
                  dsimp [X, Y, xMap, yMap] at hY
                  field_simp [hx₁]
                  linarith
                have hQ : (.some x₂ y₂ h₂ : (curve b).toAffine.Point) =
                    .some x₁ y₁ h₁ + torsionPoint b hb := by
                  subst x₂
                  subst y₂
                  rw [add_torsion_coordinates b x₁ y₁ hb h₁ hx₁ h₂]
                rw [hQ, ← add_assoc, pointMap_add_torsion_all,
                  pointMap_add_self_all, pointMap_add_torsion_all]
              · have hx2 : x₂ = b / x₁ := by
                  apply (mul_left_cancel₀ hx₁)
                  field_simp [hx₁]
                  simpa [mul_comm] using hprod
                have hfac : x₁ ^ 2 - b ≠ 0 := by
                  intro hz
                  apply hxx
                  rw [hx2]
                  field_simp [hx₁]
                  nlinarith
                have hzero : (x₁ ^ 2 - b) * (x₁ ^ 2 * y₂ - b * y₁) = 0 := by
                  dsimp [curve, WeierstrassCurve.Affine.negY, X, Y, xMap, yMap] at hY
                  rw [hx2] at hY
                  field_simp [hx₁, hb] at hY
                  ring_nf at hY ⊢
                  linarith
                have hlin : x₁ ^ 2 * y₂ - b * y₁ = 0 :=
                  (mul_eq_zero.mp hzero).resolve_left hfac
                have hy2 : y₂ = b * y₁ / x₁ ^ 2 := by
                  dsimp [curve, WeierstrassCurve.Affine.negY, X, Y, xMap, yMap] at hY
                  field_simp [hx₁]
                  linarith
                have hQneg : -(.some x₂ y₂ h₂ : (curve b).toAffine.Point) =
                    .some x₁ y₁ h₁ + torsionPoint b hb := by
                  have hcoord : (curve b).toAffine.Nonsingular
                      (b / x₁) (-(b * y₁ / x₁ ^ 2)) := by
                    letI : (curve b).IsElliptic := curve_elliptic b hb
                    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                    apply ((curve b).toAffine.equation_iff _ _).2
                    simp only [curve, zero_mul, zero_add]
                    field_simp [hx₁]
                    nlinarith [he₁]
                  rw [add_torsion_coordinates b x₁ y₁ hb h₁ hx₁ hcoord]
                  rw [WeierstrassCurve.Affine.Point.neg_some]
                  simp only [curve, WeierstrassCurve.Affine.negY]
                  subst x₂
                  subst y₂
                  congr
                  simp [curve]
                have hQ : (.some x₂ y₂ h₂ : (curve b).toAffine.Point) =
                    -(.some x₁ y₁ h₁ + torsionPoint b hb) := by
                  rw [← hQneg]
                  exact (neg_neg _).symm
                rw [hQ]
                have hinput : (.some x₁ y₁ h₁ : (curve b).toAffine.Point) +
                    -(.some x₁ y₁ h₁ + torsionPoint b hb) =
                    -(torsionPoint b hb) := by abel
                rw [hinput]
                change pointMap b hb (-(torsionPoint b hb)) =
                  pointMap b hb (.some x₁ y₁ h₁) +
                    pointMap b hb (-(.some x₁ y₁ h₁ + torsionPoint b hb))
                rw [pointMap_neg, pointMap_neg, pointMap_add_torsion_all]
                change -(0 : (curve (-4*b)).toAffine.Point) = _
                simp
            · by_cases hv : SX x₁ x₂ y₁ y₂ = 0
              · have hp := secant_zero_product b x₁ x₂ y₁ y₂ hx₁ hx₂ hxx he₁ he₂ hv
                exact (hprod hp).elim
              · exact pointMap_add_secant b hb x₁ x₂ y₁ y₂ h₁ h₂
                  hx₁ hx₂ hxx hprod hv

end NT0422Isogeny


set_option maxHeartbeats 800000
namespace NT0422Isogeny

noncomputable def scaleDown (b : ℚ) (hb : b ≠ 0) :
    (curve (-4 * (-4*b))).toAffine.Point → (curve b).toAffine.Point
  | .zero => .zero
  | .some x y h => by
      letI : (curve (-4 * (-4*b))).IsElliptic :=
        curve_elliptic _ (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
      letI : (curve b).IsElliptic := curve_elliptic b hb
      apply WeierstrassCurve.Affine.Point.mk
      apply ((curve b).toAffine.equation_iff (x/4) (y/8)).2
      have he : y^2 = x^3 + (-4*(-4*b))*x := by
        simpa [curve] using ((curve (-4*(-4*b))).toAffine.equation_iff x y).1 h.1
      simp only [curve, zero_mul, zero_add]
      norm_num [div_pow]
      nlinarith

private theorem scale_slope (b x₁ x₂ y₁ y₂ : ℚ) :
    (curve b).toAffine.slope (x₁/4) (x₂/4) (y₁/8) (y₂/8) =
      (curve (-4*(-4*b))).toAffine.slope x₁ x₂ y₁ y₂ / 2 := by
  by_cases hx : x₁=x₂
  · subst x₂
    by_cases hy : y₁ = -y₂
    · have hy' : y₁/8 = -(y₂/8) := by linarith
      have hy'' : y₁/8 = (curve b).toAffine.negY (x₁/4) (y₂/8) := by
        simpa [curve, WeierstrassCurve.Affine.negY] using hy'
      have hy''' : y₁ = (curve (-4*(-4*b))).toAffine.negY x₁ y₂ := by
        simpa [curve, WeierstrassCurve.Affine.negY] using hy
      simp [curve, WeierstrassCurve.Affine.slope, hy]
      intro hbad
      have : (-y₂ : ℚ) / 8 = -(y₂ / 8) := by ring
      exact (hbad this).elim
    · have hy' : y₁/8 ≠ -(y₂/8) := by intro h; apply hy; linarith
      simp [curve, WeierstrassCurve.Affine.slope, hy, hy']
      field_simp
      ring
  · have hx' : x₁/4 ≠ x₂/4 := by intro h; apply hx; linarith
    simp [curve, WeierstrassCurve.Affine.slope, hx, hx']
    field_simp
    ring

private theorem scale_addX (b x₁ x₂ y₁ y₂ : ℚ) :
    (curve b).toAffine.addX (x₁/4) (x₂/4)
        ((curve b).toAffine.slope (x₁/4) (x₂/4) (y₁/8) (y₂/8)) =
      (curve (-4*(-4*b))).toAffine.addX x₁ x₂
        ((curve (-4*(-4*b))).toAffine.slope x₁ x₂ y₁ y₂) / 4 := by
  rw [scale_slope]
  simp [curve, WeierstrassCurve.Affine.addX]
  ring

private theorem scale_addY (b x₁ x₂ y₁ y₂ : ℚ) :
    (curve b).toAffine.addY (x₁/4) (x₂/4) (y₁/8)
        ((curve b).toAffine.slope (x₁/4) (x₂/4) (y₁/8) (y₂/8)) =
      (curve (-4*(-4*b))).toAffine.addY x₁ x₂ y₁
        ((curve (-4*(-4*b))).toAffine.slope x₁ x₂ y₁ y₂) / 8 := by
  rw [scale_slope]
  simp [curve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
  ring

theorem scaleDown_add (b : ℚ) (hb : b ≠ 0)
    (P Q : (curve (-4*(-4*b))).toAffine.Point) :
    scaleDown b hb (P+Q) = scaleDown b hb P + scaleDown b hb Q := by
  letI : (curve (-4*(-4*b))).IsElliptic :=
    curve_elliptic _ (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
  letI : (curve b).IsElliptic := curve_elliptic b hb
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => change scaleDown b hb (.some x₁ y₁ h₁) = scaleDown b hb (.some x₁ y₁ h₁)+0; simp
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁=x₂
      · rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
        · subst x₂; subst y₂
          by_cases hv : y₁ = (curve (-4*(-4*b))).toAffine.negY x₁ y₁
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hv]
            simp only [scaleDown, WeierstrassCurve.Affine.Point.mk]
            have hv' : y₁/8 = (curve b).toAffine.negY (x₁/4) (y₁/8) := by
              dsimp [curve, WeierstrassCurve.Affine.negY] at hv ⊢; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hv']
            rfl
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hv]
            simp only [scaleDown, WeierstrassCurve.Affine.Point.mk]
            have hv' : y₁/8 ≠ (curve b).toAffine.negY (x₁/4) (y₁/8) := by
              dsimp [curve, WeierstrassCurve.Affine.negY] at hv ⊢
              intro h; apply hv; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hv']
            congr 1
            · exact (scale_addX b x₁ x₁ y₁ y₁).symm
            · exact (scale_addY b x₁ x₁ y₁ y₁).symm
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
          simp only [scaleDown, WeierstrassCurve.Affine.Point.mk]
          have hx' : x₁/4=x₂/4 := by rw [hx]
          have hy' : y₁/8 = (curve b).toAffine.negY (x₂/4) (y₂/8) := by
            dsimp [curve, WeierstrassCurve.Affine.negY] at hy ⊢; linarith
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy']
          rfl
      · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        simp only [scaleDown, WeierstrassCurve.Affine.Point.mk]
        have hx' : x₁/4 ≠ x₂/4 := by intro h; apply hx; linarith
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx']
        congr 1
        · exact (scale_addX b x₁ x₂ y₁ y₂).symm
        · exact (scale_addY b x₁ x₂ y₁ y₂).symm

theorem scaleDown_surjective (b : ℚ) (hb : b ≠ 0) :
    Function.Surjective (scaleDown b hb) := by
  intro P
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    letI : (curve b).IsElliptic := curve_elliptic b hb
    letI : (curve (-4*(-4*b))).IsElliptic :=
      curve_elliptic _ (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
    have he : y^2 = x^3 + b*x := by
      simpa [curve] using ((curve b).toAffine.equation_iff x y).1 h.1
    have hsource : (curve (-4*(-4*b))).toAffine.Nonsingular (4*x) (8*y) := by
      apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      apply ((curve (-4*(-4*b))).toAffine.equation_iff _ _).2
      simp only [curve, zero_mul, zero_add]
      nlinarith [he]
    refine ⟨.some (4*x) (8*y) hsource, ?_⟩
    simp only [scaleDown, WeierstrassCurve.Affine.Point.mk]
    congr 1 <;> ring

noncomputable def scaleDownHom (b : ℚ) (hb : b ≠ 0) :
    (curve (-4*(-4*b))).toAffine.Point →+ (curve b).toAffine.Point where
  toFun := scaleDown b hb
  map_zero' := rfl
  map_add' := scaleDown_add b hb

theorem dualPointMap_eq_scale_pointMap (b : ℚ) (hb : b ≠ 0)
    (P : (curve (-4*b)).toAffine.Point) :
    dualPointMap b hb P = scaleDown b hb (pointMap (-4*b) (mul_ne_zero (by norm_num) hb) P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x=0
    · simp [dualPointMap, pointMap, hx, scaleDown]
    · simp only [dualPointMap, pointMap, hx, dif_neg, scaleDown,
        WeierstrassCurve.Affine.Point.mk]
      congr 1 <;> simp [dualX, dualY, xMap, yMap] <;> ring
      exact ⟨trivial, Or.inl trivial⟩

theorem dualPointMap_add (b : ℚ) (hb : b ≠ 0)
    (P Q : (curve (-4*b)).toAffine.Point) :
    dualPointMap b hb (P+Q) = dualPointMap b hb P + dualPointMap b hb Q := by
  rw [dualPointMap_eq_scale_pointMap, pointMap_add, scaleDown_add,
    ← dualPointMap_eq_scale_pointMap, ← dualPointMap_eq_scale_pointMap]

end NT0422Isogeny

namespace NT0422Isogeny

theorem pointMap_scaleDown (b : ℚ) (hb : b ≠ 0)
    (P : (curve (-4*(-4*b))).toAffine.Point) :
    pointMap b hb (scaleDown b hb P) =
      dualPointMap (-4*b) (mul_ne_zero (by norm_num) hb) P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x=0
    · subst x
      change pointMap b hb (.some (0/4) (y/8) _) = dualPointMap (-4*b) _ (.some 0 y h)
      simp [pointMap, dualPointMap]
    · have hx4 : x/4 ≠ 0 := div_ne_zero hx (by norm_num)
      simp only [scaleDown, pointMap, dualPointMap, hx, hx4, dif_neg,
        WeierstrassCurve.Affine.Point.mk]
      congr 1 <;> simp [xMap, yMap, dualX, dualY] <;> field_simp [hx] <;> ring

end NT0422Isogeny


namespace NT0422Descent

open NT0422Isogeny

theorem negative_pointMap_surjective (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8]) :
    Function.Surjective
      (pointMap (-(p : ℚ) ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)))) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let b : ℚ := -(p : ℚ) ^ 2
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  intro Q
  have hδ : delta (-4 * b) (mul_ne_zero (by norm_num) hb) Q = 1 :=
    positive_delta_one p hp hp8 Q
  obtain ⟨R, hR⟩ :=
    (delta_ker_iff_dual_image (-4 * b) (mul_ne_zero (by norm_num) hb) Q).1 hδ
  refine ⟨scaleDown b hb R, ?_⟩
  simpa [b] using (pointMap_scaleDown b hb R).trans hR

end NT0422Descent



namespace NT0422Index

theorem index_double_mul_two_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A)
    (hcomp : ∀ a : A, ψ (φ a) = (2 : ℕ) • a)
    (hdis : φ.range ⊓ ψ.ker = ⊥)
    (hker : Nat.card ψ.ker = 2) :
    (nsmulAddMonoidHom (α := A) 2).range.index * 2 =
      φ.range.index * ψ.range.index := by
  have hmap : φ.range.map ψ = (nsmulAddMonoidHom (α := A) 2).range := by
    ext a
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hcomp x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨φ x, ⟨x, rfl⟩, hcomp x⟩
  have hrel : φ.range.relIndex (φ.range ⊔ ψ.ker) = 2 := by
    rw [sup_comm, AddSubgroup.relIndex_sup_right,
      ← AddSubgroup.inf_relIndex_right, hdis,
      AddSubgroup.relIndex_bot_left, hker]
  have hindex : 2 * (φ.range ⊔ ψ.ker).index = φ.range.index := by
    simpa [hrel] using AddSubgroup.relIndex_mul_index
      (show φ.range ≤ φ.range ⊔ ψ.ker from le_sup_left)
  rw [← hmap, AddSubgroup.index_map, ← hindex]
  ring

end NT0422Index


/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/


/-!
# The index of multiplication on a finitely generated abelian group

This file is a narrow port of the finitely-generated-abelian-group part of
Michael Stoll's `EllipticCurves/Mathlib/SelmerGroup.lean`, commit
`3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f`.

It extends `AddSubgroup.index_range_nsmul`, which treats a finite free
`ℤ`-module, to a finitely generated commutative group with torsion.  The
result will let a curve-specific two-descent turn a bound on
`E(ℚ) / 2 E(ℚ)` into a bound on the Mordell--Weil rank.
-/

/-- First-isomorphism counting: the cardinality of an additive group is the
cardinality of the kernel times the cardinality of the range of a homomorphism. -/
theorem AddMonoidHom.card_ker_mul_card_range {G H : Type*}
    [AddGroup G] [AddGroup H] (φ : G →+ H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange φ).toEquiv.symm,
    mul_comm]
  exact
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

/-- On a finite additive group, the index of the range of an endomorphism
equals the cardinality of its kernel. -/
theorem AddMonoidHom.index_range_eq_card_ker {G : Type*}
    [AddGroup G] [Finite G] (φ : G →+ G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G :=
    φ.range.index_mul_card
  exact
    Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (h1.trans φ.card_ker_mul_card_range.symm)

/-- An additive equivalence maps the kernel of multiplication by `n` onto
the corresponding kernel. -/
lemma AddEquiv.map_ker_nsmulAddMonoidHom {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (n : ℕ) :
    ((nsmulAddMonoidHom (α := M) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := N) n).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]

/-- Multiplication by `n` on a product has the product of the two ranges as
its range. -/
lemma nsmulAddMonoidHom_range_prod (A B : Type*)
    [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod
        (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
    AddSubgroup.mem_prod]
  exact
    ⟨fun ⟨y, hy⟩ ↦
        ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

/-- Multiplication by `n` on a product has the product of the two kernels as
its kernel. -/
lemma nsmulAddMonoidHom_ker_prod (A B : Type*)
    [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod
        (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

/-- A finite module over a characteristic-zero ring has rank zero. -/
lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R]
    [AddCommGroup M] [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦
    ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
      by
        rw [Nat.cast_smul_eq_nsmul]
        exact addOrderOf_nsmul_eq_zero x⟩

open scoped DirectSum in
open Module in
/-- The index of `nG` in a finitely generated commutative group `G` is
`n ^ rank(G)` times the cardinality of its `n`-torsion subgroup. -/
theorem AddSubgroup.index_range_nsmul_of_fg
    (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G *
        Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) :=
    ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx :
      (nsmulAddMonoidHom (α := G) n).range.index =
        (nsmulAddMonoidHom
          (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom]
      using
        (AddSubgroup.index_map_equiv
          (nsmulAddMonoidHom (α := G) n).range eqv).symm
  have hker :
      Nat.card (nsmulAddMonoidHom (α := G) n).ker =
        Nat.card
          (nsmulAddMonoidHom
            (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker := by
    rw [← eqv.map_ker_nsmulAddMonoidHom n]
    exact
      Nat.card_congr
        (AddSubgroup.equivMapOfInjective _
          eqv.toAddMonoidHom eqv.injective).toEquiv
  have hrk : finrank ℤ G = r := by
    have h1 :
        Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π :=
        LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i))
        with hπ
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        have e2 :
            LinearMap.ker π ≃ₗ[ℤ] ⨁ i, ZMod (p i ^ e i) :=
          { toFun := fun x ↦ x.1.2
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun t ↦ ⟨(0, t), rfl⟩
            left_inv := fun x ↦
              Subtype.ext (Prod.ext (x.2 : x.1.1 = 0).symm rfl)
            right_inv := fun _ ↦ rfl }
        rw [e2.rank_eq]
        exact Module.rank_eq_zero_of_finite ℤ _
      rw [← π.rank_range_add_rank_ker,
        LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    have h2 :
        finrank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      simp [Module.finrank, h1]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    convert h2 using 2
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (nsmul_right_injective hn)
  have hfree : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).range.index = n ^ r := by
    change Nat.card (ModN (Fin r →₀ ℤ) n) = _
    haveI : NeZero n := ⟨hn⟩
    simpa using ModN.natCard_eq (Fin r →₀ ℤ) n
  rw [hidx, hker, hrk, nsmulAddMonoidHom_range_prod,
    AddSubgroup.index_prod, hfree,
    AddMonoidHom.index_range_eq_card_ker,
    nsmulAddMonoidHom_ker_prod,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp



namespace NT0422Isogeny

noncomputable def pointMapHom (b : ℚ) (hb : b ≠ 0) :
    (curve b).toAffine.Point →+ (curve (-4*b)).toAffine.Point where
  toFun := pointMap b hb
  map_zero' := rfl
  map_add' := pointMap_add b hb

noncomputable def dualPointMapHom (b : ℚ) (hb : b ≠ 0) :
    (curve (-4*b)).toAffine.Point →+ (curve b).toAffine.Point where
  toFun := dualPointMap b hb
  map_zero' := rfl
  map_add' := dualPointMap_add b hb

private theorem card_range_delta_eq_ncard {b : ℚ} (hb : b ≠ 0) :
    Nat.card (deltaHom b hb).range = (Set.range (delta b hb)).ncard := by
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact Equiv.ofBijective
    (fun z : (deltaHom b hb).range => (⟨z.1, by
      rcases z.2 with ⟨P, hP⟩
      exact ⟨P, hP⟩⟩ : Set.range (delta b hb)))
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun z => by
      rcases z with ⟨z, P, hP⟩
      exact ⟨⟨z, ⟨P, hP⟩⟩, rfl⟩⟩

private theorem ker_index_eq_card_range {b : ℚ} (hb : b ≠ 0) :
    (deltaHom b hb).ker.index = Nat.card (deltaHom b hb).range :=
  AddSubgroup.index_ker (deltaHom b hb)

theorem dualPointMap_range_index (p : ℕ) (hp : p.Prime) :
    (dualPointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤ 2 := by
  have hk : (deltaHom p (by exact_mod_cast hp.ne_zero)).ker =
      (dualPointMapHom p (by exact_mod_cast hp.ne_zero)).range := by
    ext P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    simpa [dualPointMapHom] using
      (delta_ker_iff_dual_image p (by exact_mod_cast hp.ne_zero) P)
  rw [← hk, ker_index_eq_card_range, card_range_delta_eq_ncard]
  exact delta_prime_range_card_le_two p hp

theorem negative_dualPointMap_range_index (p : ℕ) (hp : p.Prime) :
    (dualPointMapHom (-(p : ℚ) ^ 2)
      (by
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact neg_ne_zero.mpr (pow_ne_zero 2 hp0))).range.index ≤ 4 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let b : ℚ := -(p : ℚ) ^ 2
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  have hk : (deltaHom b hb).ker = (dualPointMapHom b hb).range := by
    ext P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    simpa [dualPointMapHom] using (delta_ker_iff_dual_image b hb P)
  rw [← hk, ker_index_eq_card_range, card_range_delta_eq_ncard]
  exact NT0422Descent.negative_delta_range_card_le_four p hp

end NT0422Isogeny

namespace NT0422Isogeny

theorem pointMap_range_index (p : ℕ) (hp : p.Prime) :
    (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤ 8 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : (-(4:ℚ)*p) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hk : (deltaHom (-(4:ℚ)*p) hb).ker =
      (pointMapHom p hp0).range := by
    ext Q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := (delta_ker_iff_dual_image (-(4:ℚ)*p) hb Q).1 h
      refine ⟨scaleDown p hp0 R, ?_⟩
      simpa [pointMapHom] using (pointMap_scaleDown p hp0 R).trans hR
    · rintro ⟨P, rfl⟩
      apply (delta_ker_iff_dual_image (-(4:ℚ)*p) hb _).2
      obtain ⟨R, hR⟩ := scaleDown_surjective p hp0 P
      refine ⟨R, ?_⟩
      simpa [pointMapHom, ← hR] using (pointMap_scaleDown p hp0 R).symm
  rw [← hk, ker_index_eq_card_range, card_range_delta_eq_ncard]
  exact delta_dual_range_card_le_eight p hp

theorem pointMap_range_index_mod16_seven (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 7 [MOD 16]) :
    (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤ 2 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : (-(4:ℚ)*p) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hk : (deltaHom (-(4:ℚ)*p) hb).ker = (pointMapHom p hp0).range := by
    ext Q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := (delta_ker_iff_dual_image (-(4:ℚ)*p) hb Q).1 h
      refine ⟨scaleDown p hp0 R, ?_⟩
      simpa [pointMapHom] using (pointMap_scaleDown p hp0 R).trans hR
    · rintro ⟨P, rfl⟩
      apply (delta_ker_iff_dual_image (-(4:ℚ)*p) hb _).2
      obtain ⟨R, hR⟩ := scaleDown_surjective p hp0 P
      refine ⟨R, ?_⟩
      simpa [pointMapHom, ← hR] using (pointMap_scaleDown p hp0 R).symm
  rw [← hk, ker_index_eq_card_range, card_range_delta_eq_ncard]
  exact delta_dual_range_card_le_two_mod16 p hp hp16

theorem pointMap_range_index_mod16_three (p : ℕ) (hp : p.Prime)
    (hp16 : p ≡ 3 [MOD 16]) :
    (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤ 4 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : (-(4:ℚ)*p) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hk : (deltaHom (-(4:ℚ)*p) hb).ker = (pointMapHom p hp0).range := by
    ext Q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := (delta_ker_iff_dual_image (-(4:ℚ)*p) hb Q).1 h
      refine ⟨scaleDown p hp0 R, ?_⟩
      simpa [pointMapHom] using (pointMap_scaleDown p hp0 R).trans hR
    · rintro ⟨P, rfl⟩
      apply (delta_ker_iff_dual_image (-(4:ℚ)*p) hb _).2
      obtain ⟨R, hR⟩ := scaleDown_surjective p hp0 P
      refine ⟨R, ?_⟩
      simpa [pointMapHom, ← hR] using (pointMap_scaleDown p hp0 R).symm
  rw [← hk, ker_index_eq_card_range, card_range_delta_eq_ncard]
  exact delta_dual_range_card_le_four_mod16_three p hp hp16

theorem double_index_formula (p : ℕ) (hp : p.Prime) :
    (nsmulAddMonoidHom (α := (curve p).toAffine.Point) 2).range.index * 2 =
      (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index *
        (dualPointMapHom p (by exact_mod_cast hp.ne_zero)).range.index := by
  letI : (curve p).IsElliptic := curve_elliptic p (by exact_mod_cast hp.ne_zero)
  letI : (curve (-4*p)).IsElliptic := curve_elliptic (-4*p)
    (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
  let φ := pointMapHom p (by exact_mod_cast hp.ne_zero)
  let ψ := dualPointMapHom p (by exact_mod_cast hp.ne_zero)
  apply NT0422Index.index_double_mul_two_eq φ ψ
  · intro P
    simpa [φ, ψ, pointMapHom, dualPointMapHom, two_nsmul]
      using dual_comp_pointMap_eq_double p (by exact_mod_cast hp.ne_zero) P
  · ext Q
    constructor
    · intro h
      rcases AddSubgroup.mem_inf.mp h with ⟨⟨P, rfl⟩, hker⟩
      have hzero : dualPointMap p (by exact_mod_cast hp.ne_zero)
          (pointMap p (by exact_mod_cast hp.ne_zero) P) = 0 := by
        simpa [ψ, φ, pointMapHom, dualPointMapHom] using hker
      exact pointMap_dual_kernel_trivial p hp P hzero
    · intro hQ
      subst Q
      exact ⟨⟨0, map_zero φ⟩, (map_zero ψ)⟩
  · change Nat.card {Q : (curve (-4*p)).toAffine.Point //
        dualPointMap p (by exact_mod_cast hp.ne_zero) Q = 0} = 2
    exact dualPointMap_zero_fiber_card_two p (by exact_mod_cast hp.ne_zero)

theorem pointMap_zero_fiber_card_two (p : ℕ) (hp : p.Prime) :
    Nat.card (pointMapHom p (by exact_mod_cast hp.ne_zero)).ker = 2 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hset : {P : (curve p).toAffine.Point | pointMap p hp0 P = 0} =
      {0, torsionPoint p hp0} := by
    ext P
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases P with
    | zero =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; rfl
    | some x y h =>
      by_cases hx : x=0
      · subst x
        have hy : y=0 := x_zero_y_zero p y h
        subst y
        change (0 : (curve (-4*(p:ℚ))).toAffine.Point) = 0 ↔ _
        simp [torsionPoint, WeierstrassCurve.Affine.Point.mk]
      · simp only [pointMap, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
        simp only [torsionPoint, WeierstrassCurve.Affine.Point.mk]
        constructor
        · intro hbad; cases hbad
        · rintro (hbad | hbad)
          · cases hbad
          · have : x = 0 := (WeierstrassCurve.Affine.Point.some.inj hbad).1
            exact (hx this).elim
  change Nat.card (↥{P : (curve p).toAffine.Point | pointMap p hp0 P = 0}) = 2
  rw [Nat.card_coe_set_eq, hset]
  have hne : (0 : (curve p).toAffine.Point) ≠ torsionPoint p hp0 := by
    intro hbad
    cases hbad
  exact Set.ncard_pair hne

theorem double_kernel_card_two (p : ℕ) (hp : p.Prime) :
    Nat.card (nsmulAddMonoidHom (α := (curve p).toAffine.Point) 2).ker = 2 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hk : (nsmulAddMonoidHom (α := (curve p).toAffine.Point) 2).ker =
      (pointMapHom p hp0).ker := by
    ext P
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    constructor
    · intro h
      have hcomp := dual_comp_pointMap_eq_double p (by exact_mod_cast hp.ne_zero) P
      have hz : dualPointMap p hp0 (pointMap p hp0 P) = 0 := by
        rw [hcomp]
        simpa [two_nsmul] using h
      exact pointMap_dual_kernel_trivial p hp P hz
    · intro h
      have hcomp := dual_comp_pointMap_eq_double p (by exact_mod_cast hp.ne_zero) P
      have hz : dualPointMap p hp0 (pointMap p hp0 P) = 0 := by
        rw [show pointMap p hp0 P = 0 from h]
        rfl
      rw [hcomp] at hz
      simpa [two_nsmul] using hz
  rw [hk]
  exact pointMap_zero_fiber_card_two p hp

theorem rank_bound_of_pointMap_index (p : ℕ) (hp : p.Prime)
    (hfg : AddGroup.FG (curve p).toAffine.Point)
    (k : ℕ)
    (hφ : (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤ 2 ^ (k+1)) :
    Module.finrank ℤ (curve p).toAffine.Point ≤ k := by
  letI : AddGroup.FG (curve p).toAffine.Point := hfg
  letI : (curve p).IsElliptic := curve_elliptic p (by exact_mod_cast hp.ne_zero)
  have hidx := AddSubgroup.index_range_nsmul_of_fg
    (curve p).toAffine.Point (show (2:ℕ) ≠ 0 by norm_num)
  rw [double_kernel_card_two p hp] at hidx
  have hform := double_index_formula p hp
  have hψ := dualPointMap_range_index p hp
  have hupper :
      (pointMapHom p (by exact_mod_cast hp.ne_zero)).range.index *
      (dualPointMapHom p (by exact_mod_cast hp.ne_zero)).range.index ≤
      2 ^ (k+1) * 2 := Nat.mul_le_mul hφ hψ
  have hpow : 2 ^ Module.finrank ℤ (curve p).toAffine.Point ≤ 2 ^ k := by
    rw [hidx] at hform
    have : 2 ^ Module.finrank ℤ (curve p).toAffine.Point * 4 ≤
        2 ^ (k+1) * 2 := by
      nlinarith [hform, hupper]
    rw [pow_succ] at this
    nlinarith
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow

theorem negative_double_kernel_card_four_le (p : ℕ) (hp : p.Prime) :
    4 ≤ Nat.card (nsmulAddMonoidHom
      (α := (curve (-(p : ℚ) ^ 2)).toAffine.Point) 2).ker := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let b : ℚ := -(p : ℚ) ^ 2
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  letI : (curve b).IsElliptic := curve_elliptic b hb
  let T₀ : (curve b).toAffine.Point :=
    .some 0 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((curve_equation_iff b 0 0).2 (by ring)))
  let Tpos : (curve b).toAffine.Point :=
    .some p 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((curve_equation_iff b p 0).2 (by dsimp [b]; ring)))
  let Tneg : (curve b).toAffine.Point :=
    .some (-p) 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((curve_equation_iff b (-p) 0).2 (by dsimp [b]; ring)))
  have hker (T : (curve b).toAffine.Point) (x : ℚ)
      (hT : ∃ h, T = .some x 0 h) :
      T ∈ (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker := by
    rcases hT with ⟨h, rfl⟩
    have hneg : (0 : ℚ) = (curve b).toAffine.negY x 0 := by
      simp [curve, WeierstrassCurve.Affine.negY]
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg
  have h0 : (0 : (curve b).toAffine.Point) ∈
      (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker := by simp
  have hT₀ : T₀ ∈ (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker :=
    hker T₀ 0 ⟨_, rfl⟩
  have hTpos : Tpos ∈ (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker :=
    hker Tpos p ⟨_, rfl⟩
  have hTneg : Tneg ∈ (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker :=
    hker Tneg (-p) ⟨_, rfl⟩
  have hdistinct : (0 : (curve b).toAffine.Point) ≠ T₀ ∧
      (0 : (curve b).toAffine.Point) ≠ Tpos ∧
      (0 : (curve b).toAffine.Point) ≠ Tneg ∧
      T₀ ≠ Tpos ∧ T₀ ≠ Tneg ∧ Tpos ≠ Tneg := by
    dsimp [T₀, Tpos, Tneg]
    constructor
    · intro h; cases h
    constructor
    · intro h; cases h
    constructor
    · intro h; cases h
    constructor
    · intro h
      have hh := (WeierstrassCurve.Affine.Point.some.inj h).1
      exact hp0 hh.symm
    constructor
    · intro h
      have hh := (WeierstrassCurve.Affine.Point.some.inj h).1
      exact hp0 (neg_eq_zero.mp hh.symm)
    · intro h
      have hh := (WeierstrassCurve.Affine.Point.some.inj h).1
      have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
      linarith
  have hsub : ({0, T₀, Tpos, Tneg} : Set (curve b).toAffine.Point) ⊆
      (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).ker := by
    intro T h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h <;> subst T <;> assumption
  have hc : ({0, T₀, Tpos, Tneg} : Set (curve b).toAffine.Point).ncard = 4 := by
    rcases hdistinct with ⟨h01, h02, h03, h12, h13, h23⟩
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_singleton]
    all_goals simp [*]
  have hkerSub : (nsmulAddMonoidHom
      (α := (curve b).toAffine.Point) 2).ker.carrier ⊆
      ({0, T₀, Tpos, Tneg} : Set (curve b).toAffine.Point) := by
    intro P hP
    cases P with
    | zero => exact Set.mem_insert (0 : (curve b).toAffine.Point) _
    | some x y h =>
      have hdouble : (.some x y h : (curve b).toAffine.Point) + .some x y h = 0 := by
        simpa only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
          using hP
      have hneg : (.some x y h : (curve b).toAffine.Point) =
          -(.some x y h : (curve b).toAffine.Point) := by
        calc
          _ = (.some x y h : (curve b).toAffine.Point) + .some x y h - .some x y h := by abel
          _ = -(.some x y h : (curve b).toAffine.Point) := by rw [hdouble]; simp
      rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
      have hy : y = 0 := by
        have hh := (WeierstrassCurve.Affine.Point.some.inj hneg).2
        simp [curve, WeierstrassCurve.Affine.negY] at hh
        linarith
      subst y
      have he : (0 : ℚ) ^ 2 = x ^ 3 + b * x :=
        (curve_equation_iff b x 0).1
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h)
      have hxcase : x = 0 ∨ x = p ∨ x = -(p : ℚ) := by
        have hh : x * (x ^ 2 - (p : ℚ) ^ 2) = 0 := by
          dsimp [b] at he
          nlinarith [he]
        rcases mul_eq_zero.mp hh with hx0 | hx2
        · exact Or.inl hx0
        · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (sub_eq_zero.mp hx2) with hxp | hxn
          · exact Or.inr (Or.inl hxp)
          · exact Or.inr (Or.inr hxn)
      rcases hxcase with hx0 | hxp | hxn
      · subst x; simp [T₀, WeierstrassCurve.Affine.Point.mk]
      · subst x; simp [Tpos, WeierstrassCurve.Affine.Point.mk]
      · subst x; simp [Tneg, WeierstrassCurve.Affine.Point.mk]
  have hfinite : (nsmulAddMonoidHom
      (α := (curve b).toAffine.Point) 2).ker.carrier.Finite := by
    exact (by simp : ({0, T₀, Tpos, Tneg} : Set (curve b).toAffine.Point).Finite).subset hkerSub
  have hnat : 4 ≤ ((nsmulAddMonoidHom
      (α := (curve b).toAffine.Point) 2).ker.carrier).ncard := by
    letI : Finite ↥(nsmulAddMonoidHom
      (α := (curve b).toAffine.Point) 2).ker.carrier := hfinite.to_subtype
    rw [← hc]
    exact Set.ncard_le_ncard hsub
  simpa [Nat.card_coe_set_eq] using hnat

theorem negative_curve_rank_zero (p : ℕ) (hp : p.Prime)
    (hp8 : p ≡ 3 [MOD 8])
    (hfg : AddGroup.FG (curve (-(p : ℚ) ^ 2)).toAffine.Point) :
    Module.finrank ℤ (curve (-(p : ℚ) ^ 2)).toAffine.Point = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let b : ℚ := -(p : ℚ) ^ 2
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp0)
  letI : AddGroup.FG (curve b).toAffine.Point := hfg
  letI : (curve b).IsElliptic := curve_elliptic b hb
  letI : (curve (-4*b)).IsElliptic :=
    curve_elliptic (-4*b) (mul_ne_zero (by norm_num) hb)
  let φ := pointMapHom b hb
  let ψ := dualPointMapHom b hb
  have hsurj : Function.Surjective φ := by
    simpa [φ, pointMapHom, b] using NT0422Descent.negative_pointMap_surjective p hp hp8
  have hcomp (P : (curve b).toAffine.Point) : ψ (φ P) = 2 • P := by
    simpa [φ, ψ, pointMapHom, dualPointMapHom] using
      dual_comp_pointMap_eq_double b hb P
  have hrange : (nsmulAddMonoidHom (α := (curve b).toAffine.Point) 2).range =
      ψ.range := by
    ext P
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨R, rfl⟩
      exact ⟨φ R, hcomp R⟩
    · rintro ⟨Q, rfl⟩
      obtain ⟨R, rfl⟩ := hsurj Q
      exact ⟨R, (hcomp R).symm⟩
  have hidx := AddSubgroup.index_range_nsmul_of_fg
    (curve b).toAffine.Point (show (2 : ℕ) ≠ 0 by norm_num)
  rw [hrange] at hidx
  have hψ : ψ.range.index ≤ 4 := by
    simpa [ψ, b] using negative_dualPointMap_range_index p hp
  have hk : 4 ≤ Nat.card (nsmulAddMonoidHom
      (α := (curve b).toAffine.Point) 2).ker := by
    simpa [b] using negative_double_kernel_card_four_le p hp
  have hpow : 2 ^ Module.finrank ℤ (curve b).toAffine.Point ≤ 2 ^ 0 := by
    norm_num
    nlinarith [hidx, hψ, hk]
  exact Nat.le_zero.mp
    ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow)

end NT0422Isogeny

namespace SilvermanTate_Extra1

noncomputable def grpRank (G : Type*) [AddCommGroup G] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ G)

def W (p : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩

private theorem rank_eq (G : Type*) [AddCommGroup G] :
    Module.finrank ℚ (TensorProduct ℤ ℚ G) = Module.finrank ℤ G := by
  letI : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  have hinst : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    inferInstance
  calc
    Module.finrank ℚ (TensorProduct ℤ ℚ G) =
        (Module.rank ℚ (TensorProduct ℤ ℚ G)).toNat := rfl
    _ = (Module.rank ℤ (TensorProduct ℤ ℚ G)).toNat := by
      congr 1
      exact IsLocalization.rank_eq ℚ (nonZeroDivisors ℤ) le_rfl
    _ = Module.finrank ℤ (TensorProduct ℤ ℚ G) := rfl
    _ = Module.finrank ℤ G := by
      exact @IsLocalizedModule.finrank_eq ℤ G (TensorProduct ℤ ℚ G) _ _ _ _ _
        (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) hinst le_rfl

theorem statement (p : ℕ) (hp : p.Prime) (hp8 : p ≡ 3 [MOD 8])
    (hFG : AddGroup.FG (W p).toAffine.Point) :
    grpRank (W p).toAffine.Point = 0 := by
  have hW : W p = NT0422Isogeny.curve (-(p : ℚ) ^ 2) := by
    ext <;> simp [W, NT0422Isogeny.curve]
  unfold grpRank
  rw [rank_eq]
  rw [hW] at hFG ⊢
  exact NT0422Isogeny.negative_curve_rank_zero p hp hp8 hFG

end SilvermanTate_Extra1
