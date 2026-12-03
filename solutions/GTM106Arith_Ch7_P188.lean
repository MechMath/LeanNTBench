/- @problem
id:          NT-0183
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P188
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P188.lean
status:      in-review
targets:     prop_2_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/193
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.CompleteDiscrete
import Common.EllipticCurve.PointReduction

namespace GTM106Arith_Ch7_P188

open ValuativeRel
open LeanNTBench.EllipticCurve
open scoped WeierstrassCurve.Projective
open scoped WithZero NNReal

namespace GTM106.NumberTheoryBenchmark.Ch7

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
  [IsUniformAddGroup K]

private noncomputable def weierstrassEmbedding (W : WeierstrassCurve K) :
    W.toAffine.Point → Projectivization K (Fin 3 → K)
  | .zero => Projectivization.mk K ![0, 1, 0] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 1) h
      simp at this)
  | .some x y _ => Projectivization.mk K ![x, y, 1] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 2) h
      simp at this)

/- Adapted from NT-0174 solution GTM106Arith_Ch7_P203.lean. -/
private theorem smooth_reduction_neg
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted arithmetic lemmas from NT-0174 solution. -/
private theorem integral_secant_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]] [DecidableEq K]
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


/- Adapted arithmetic lemmas from NT-0174 solution. -/
private theorem residue_negY
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]] [DecidableEq K]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]] [DecidableEq K]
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


/- Adapted arithmetic lemmas from NT-0174 solution. -/
private theorem add_coordinates_integral_of_slope_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted distinct-residue addition case from NT-0174. -/
private theorem residue_slope_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted distinct-residue addition case from NT-0174. -/
private theorem smooth_add_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted nonintegral slope lemmas from NT-0174. -/
private theorem slope_integral_of_addX_integral
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted equal-residue-x argument from NT-0174. -/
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


/- Adapted self-inverse residue argument from NT-0174. -/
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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



private theorem slope_nonintegral_of_smooth_self_inverse_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted chord identity from NT-0174. -/
/- Adapted equal-residue-point addition cases from NT-0174. -/
private theorem residue_slope_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted projective group-law algebra from NT-0174. -/
private noncomputable def infinityAdditionVector
    (W : WeierstrassCurve K) (x₂ y₂ u v : K) : Fin 3 → K :=
  W.toProjective.addXYZ ![u, 1, v] ![x₂, y₂, 1]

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


/- Adapted infinity-plus-affine reduction from NT-0174. -/
private theorem infinityAdditionVector_integral_reduction
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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


/- Adapted smooth reduction subgroup closure from NT-0174. -/
private theorem smooth_reduction_add
    (W : WeierstrassCurve K) [W.IsElliptic] [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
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

private def smoothReductionSubgroup
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] : AddSubgroup W.toAffine.Point where
  carrier := {P | IsNonsingularReduced K W (pointReduction K W P)}
  zero_mem' := by simp [pointReduction, IsNonsingularReduced]
  add_mem' := by
    intro P Q hP hQ
    exact smooth_reduction_add K W P Q hP hQ
  neg_mem' := by
    intro P hP
    exact smooth_reduction_neg K W P hP

private theorem kernel_subset_smooth
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] (P : W.toAffine.Point)
    (hP : InReductionKernel K W P) :
    P ∈ smoothReductionSubgroup K W := by
  change IsNonsingularReduced K W (pointReduction K W P)
  rw [show pointReduction K W P = 0 from hP]
  trivial

private theorem valuationRing_complete
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] :
    CompleteSpace 𝒪[K] := by
  have hclosed : IsClosed (𝒪[K] : Set K) :=
    (valuation K).isClosed_integer
  exact hclosed.completeSpace_coe

private theorem reduction_kernel_some_iff
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    InReductionKernel K W (.some x y h) ↔ x ∉ 𝒪[K] := by
  classical
  unfold InReductionKernel pointReduction
  by_cases hx : x ∈ 𝒪[K]
  · simp [hx]
  · simp [hx]

private theorem reduction_kernel_neg
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point) (hP : InReductionKernel K W P) :
    InReductionKernel K W (-P) := by
  cases P with
  | zero => simpa [InReductionKernel, pointReduction]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact (reduction_kernel_some_iff K W _).2
      ((reduction_kernel_some_iff K W h).1 hP)

private theorem reduction_kernel_add
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (P Q : W.toAffine.Point)
    (hP : InReductionKernel K W P)
    (hQ : InReductionKernel K W Q) :
    InReductionKernel K W (P + Q) := by
  cases P with
  | zero => simpa using hQ
  | some x y hx =>
    cases Q with
    | zero => simpa using hP
    | some x' y' hy =>
      have hxi : x ∉ 𝒪[K] := (reduction_kernel_some_iff K W hx).1 hP
      have hxj : x' ∉ 𝒪[K] := (reduction_kernel_some_iff K W hy).1 hQ
      let yn := W.toAffine.negY x y
      have hn : W.toAffine.Nonsingular x yn :=
        (W.toAffine.nonsingular_neg x y).mpr hx
      let R : W.toAffine.Point :=
        (.some x y hx : W.toAffine.Point) + .some x' y' hy
      have hneg : -(.some x y hx : W.toAffine.Point) = .some x yn hn := by
        simp [yn, WeierstrassCurve.Affine.Point.neg_some]
      have hrecover : (.some x yn hn : W.toAffine.Point) + R =
          .some x' y' hy := by
        have h : -(.some x y hx : W.toAffine.Point) +
            ((.some x y hx : W.toAffine.Point) + .some x' y' hy) =
              .some x' y' hy := by abel
        simpa only [hneg, R] using h
      cases hR : R with
      | zero =>
        have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy = 0 := by
          simpa [R] using hR
        rw [hsum]
        rfl
      | some xr yr hr =>
        have hxr : xr ∉ 𝒪[K] := by
          intro hxri
          have hyri : yr ∈ 𝒪[K] :=
            y_mem_integer_of_x_mem_integer K W hr.1 hxri
          obtain ⟨xs, ys, hs, heq, hxs, _, _, _⟩ :=
            add_nonintegral_left_integral_right_coordinates K W
              hn hr hxi hxri hyri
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
          exact hxj (hxx ▸ hxs)
        have hsum : (.some x y hx : W.toAffine.Point) + .some x' y' hy =
            .some xr yr hr := by
          simpa [R] using hR
        rw [hsum]
        exact (reduction_kernel_some_iff K W hr).2 hxr

private def reductionKernelSubgroup
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] : AddSubgroup W.toAffine.Point where
  carrier := {P | InReductionKernel K W P}
  zero_mem' := by rfl
  add_mem' := by
    intro P Q hP hQ
    exact reduction_kernel_add K W P Q hP hQ
  neg_mem' := by
    intro P hP
    exact reduction_kernel_neg K W P hP

private noncomputable def smoothPointOfReduced
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (q : ReducedPoints K W)
    (hq : IsNonsingularReduced K W q) :
    (W.reduction 𝒪[K]).toAffine.Point := by
  cases q with
  | none => exact 0
  | some xy =>
      exact .some xy.1.1 xy.1.2 ⟨xy.2, by
        change (W.reduction 𝒪[K]).toAffine.Nonsingular xy.1.1 xy.1.2 at hq
        exact hq.2⟩

private theorem smoothPointOfReduced_spec
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (q : ReducedPoints K W)
    (hq : IsNonsingularReduced K W q) :
    nonsingularPointToReduced K W (smoothPointOfReduced K W q hq) = q := by
  cases q with
  | none => rfl
  | some xy => rfl

private noncomputable def reducedSmoothPoint
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P)) :
    (W.reduction 𝒪[K]).toAffine.Point :=
  smoothPointOfReduced K W (pointReduction K W P) hP

private theorem reducedSmoothPoint_spec
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P)) :
    nonsingularPointToReduced K W (reducedSmoothPoint K W P hP) =
      pointReduction K W P := by
  exact smoothPointOfReduced_spec K W (pointReduction K W P) hP

private theorem reducedSmoothPoint_eq_zero_iff
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    (P : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P)) :
    reducedSmoothPoint K W P hP = 0 ↔ InReductionKernel K W P := by
  constructor
  · intro hz
    have hs := reducedSmoothPoint_spec K W P hP
    rw [hz] at hs
    exact hs.symm
  · intro hk
    apply nonsingularPointToReduced_injective K W
    rw [reducedSmoothPoint_spec K W P hP]
    exact hk

private theorem reductionKernelSubgroup_le_smoothReductionSubgroup
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] :
    reductionKernelSubgroup K W ≤ smoothReductionSubgroup K W := by
  intro P hP
  exact kernel_subset_smooth K W P hP

private theorem pointReduction_add_kernel_left
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    (P Q : W.toAffine.Point)
    (hP : InReductionKernel K W P) :
    pointReduction K W (P + Q) = pointReduction K W Q := by
  cases P with
  | zero => exact zero_add Q ▸ rfl
  | some x y hx =>
    have hxi : x ∉ 𝒪[K] := (reduction_kernel_some_iff K W hx).1 hP
    cases Q with
    | zero =>
        simpa only [add_zero] using
          (show pointReduction K W (.some x y hx) = 0 from hP)
    | some x' y' hy =>
      by_cases hxj : x' ∈ 𝒪[K]
      · have hyj : y' ∈ 𝒪[K] :=
          y_mem_integer_of_x_mem_integer K W hy.1 hxj
        obtain ⟨xs, ys, hs, heq, hxs, hys, hrx, hry⟩ :=
          add_nonintegral_left_integral_right_coordinates K W
            hx hy hxi hxj hyj
        rw [heq]
        simp [pointReduction, hxs, hxj, hrx, hry]
      · have hQ : InReductionKernel K W (.some x' y' hy) :=
          (reduction_kernel_some_iff K W hy).2 hxj
        have hsum := reduction_kernel_add K W
          (.some x y hx) (.some x' y' hy) hP hQ
        exact hsum.trans hQ.symm

private theorem reducedSmoothPoint_add_of_distinct_reduced_x
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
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
    (hs : IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) :
    reducedSmoothPoint K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hs =
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        hs₁ +
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
        hs₂ := by
  classical
  have hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
    intro h
    exact hxr (by simpa [h.1])
  have hnotopp : ¬
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :=
    fun h => hxr h.1
  let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have hℓ : ℓ ∈ 𝒪[K] :=
    integral_secant_slope_of_distinct_reduced_x K W hx₁ hy₁ hx₂ hy₂ hxr
  obtain ⟨hsx, hsy⟩ := add_coordinates_integral_of_slope_integral K W
    hx₁ hx₂ hy₁ hℓ
  have hresℓ := residue_slope_of_distinct_reduced_x K W
    hx₁ hy₁ hx₂ hy₂ hxr hℓ
  have hresx := residue_addX_of_integral_slope K W hx₁ hx₂ hℓ hsx
  have hresy := residue_addY_of_integral_slope K W hx₁ hx₂ hy₁ hℓ hsy
  apply nonsingularPointToReduced_injective K W
  rw [reducedSmoothPoint_spec K W _ hs]
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv,
    WeierstrassCurve.Affine.Point.add_some hnotopp]
  simp only [pointReduction, nonsingularPointToReduced]
  split_ifs with h
  · apply congrArg Option.some
    apply Subtype.ext
    apply Prod.ext
    · simpa [ℓ, hresℓ] using hresx
    · simpa [ℓ, hresℓ] using hresy
  · exact (h hsx).elim

private theorem reducedSmoothPoint_add_of_equal_reduced_point_nonselfinverse
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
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
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hs : IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) :
    reducedSmoothPoint K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hs =
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        hs₁ +
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
        hs₂ := by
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
  have hnotopp' : ¬
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]) ∧
        IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
          (W.reduction 𝒪[K]).toAffine.negY
            (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
            (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :=
    fun h => hnotopp h.2
  apply nonsingularPointToReduced_injective K W
  rw [reducedSmoothPoint_spec K W _ hs]
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv,
    WeierstrassCurve.Affine.Point.add_some hnotopp']
  simp only [pointReduction, nonsingularPointToReduced]
  split_ifs with h
  · apply congrArg Option.some
    apply Subtype.ext
    apply Prod.ext
    · simpa [ℓ, hresℓ] using hresx
    · simpa [ℓ, hresℓ] using hresy
  · exact (h hsx).elim

private theorem pointReduction_add_eq_zero_of_nonintegral_slope
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hx₂ : x₂ ∈ 𝒪[K])
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂))
    (hℓ : W.toAffine.slope x₁ x₂ y₁ y₂ ∉ 𝒪[K]) :
    pointReduction K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = 0 := by
  have hxsum : W.toAffine.addX x₁ x₂
      (W.toAffine.slope x₁ x₂ y₁ y₂) ∉ 𝒪[K] := by
    intro hsum
    exact hℓ (slope_integral_of_addX_integral K W hx₁ hx₂ hsum)
  rw [WeierstrassCurve.Affine.Point.add_some hnotinv]
  simpa only [pointReduction, dif_neg hxsum]

private theorem pointReduction_add_eq_zero_of_reduced_opposites
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])))
    (hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))) :
    pointReduction K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = 0 := by
  classical
  by_cases hInv : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hInv.1 hInv.2]
    rfl
  · by_cases hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])
    · apply pointReduction_add_eq_zero_of_nonintegral_slope K W
        h₁ h₂ hx₁ hx₂ hInv
      exact slope_nonintegral_of_smooth_self_inverse_reduction K W
        h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hs₁ hxr hyr hopp hInv
    · apply pointReduction_add_eq_zero_of_nonintegral_slope K W
        h₁ h₂ hx₁ hx₂ hInv
      exact slope_nonintegral_of_equal_reduced_x_distinct_y K W
        h₁.1 h₂.1 hx₁ hy₁ hx₂ hy₂ hxr hyr hInv

private theorem reducedSmoothPoint_add_of_reduced_opposites
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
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
    (hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
      (W.reduction 𝒪[K]).toAffine.negY
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])))
    (hs : IsNonsingularReduced K W
      (pointReduction K W
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) :
    reducedSmoothPoint K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hs =
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]))
        hs₁ +
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
        hs₂ := by
  apply nonsingularPointToReduced_injective K W
  rw [reducedSmoothPoint_spec K W _ hs]
  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxr hopp]
  exact pointReduction_add_eq_zero_of_reduced_opposites K W
    h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hxr hopp

private theorem reducedSmoothPoint_add_of_integral_inputs
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ∈ 𝒪[K]) (hy₁ : y₁ ∈ 𝒪[K])
    (hx₂ : x₂ ∈ 𝒪[K]) (hy₂ : y₂ ∈ 𝒪[K])
    (hP : IsNonsingularReduced K W
      (pointReduction K W (.some x₁ y₁ h₁)))
    (hQ : IsNonsingularReduced K W
      (pointReduction K W (.some x₂ y₂ h₂)))
    (hnotinv : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    reducedSmoothPoint K W
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      (smooth_reduction_add K W _ _ hP hQ) =
      reducedSmoothPoint K W (.some x₁ y₁ h₁) hP +
        reducedSmoothPoint K W (.some x₂ y₂ h₂) hQ := by
  classical
  have hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])) := by
    simpa [pointReduction, hx₁, IsNonsingularReduced] using hP
  have hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
      (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
      (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) := by
    simpa [pointReduction, hx₂, IsNonsingularReduced] using hQ
  have hrP : reducedSmoothPoint K W (.some x₁ y₁ h₁) hP =
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K])) hs₁ := by
    apply nonsingularPointToReduced_injective K W
    rw [reducedSmoothPoint_spec K W _ hP]
    simp [pointReduction, hx₁, nonsingularPointToReduced]
  have hrQ : reducedSmoothPoint K W (.some x₂ y₂ h₂) hQ =
      WeierstrassCurve.Affine.Point.some
        (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
        (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K])) hs₂ := by
    apply nonsingularPointToReduced_injective K W
    rw [reducedSmoothPoint_spec K W _ hQ]
    simp [pointReduction, hx₂, nonsingularPointToReduced]
  rw [hrP, hrQ]
  by_cases hxr : IsLocalRing.residue 𝒪[K] (⟨x₁, hx₁⟩ : 𝒪[K]) =
      IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K])
  · by_cases hopp : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
        (W.reduction 𝒪[K]).toAffine.negY
          (IsLocalRing.residue 𝒪[K] (⟨x₂, hx₂⟩ : 𝒪[K]))
          (IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]))
    · exact reducedSmoothPoint_add_of_reduced_opposites K W
        h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hopp _
    · have hyr : IsLocalRing.residue 𝒪[K] (⟨y₁, hy₁⟩ : 𝒪[K]) =
          IsLocalRing.residue 𝒪[K] (⟨y₂, hy₂⟩ : 𝒪[K]) := by
        rcases (W.reduction 𝒪[K]).toAffine.Y_eq_of_X_eq hs₁.1 hs₂.1 hxr with h | h
        · exact h
        · exact (hopp h).elim
      exact reducedSmoothPoint_add_of_equal_reduced_point_nonselfinverse K W
        h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr hyr hopp hnotinv _
  · exact reducedSmoothPoint_add_of_distinct_reduced_x K W
      h₁ h₂ hx₁ hy₁ hx₂ hy₂ hs₁ hs₂ hxr _

private theorem reducedSmoothPoint_add_kernel_left
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (P Q : W.toAffine.Point)
    (hP : InReductionKernel K W P)
    (hQ : IsNonsingularReduced K W (pointReduction K W Q)) :
    reducedSmoothPoint K W (P + Q)
        (smooth_reduction_add K W P Q
          (kernel_subset_smooth K W P hP) hQ) =
      reducedSmoothPoint K W P (kernel_subset_smooth K W P hP) +
        reducedSmoothPoint K W Q hQ := by
  have hz : reducedSmoothPoint K W P (kernel_subset_smooth K W P hP) = 0 :=
    (reducedSmoothPoint_eq_zero_iff K W P _).2 hP
  rw [hz, zero_add]
  apply nonsingularPointToReduced_injective K W
  rw [reducedSmoothPoint_spec, reducedSmoothPoint_spec]
  exact pointReduction_add_kernel_left K W P Q hP

private theorem reducedSmoothPoint_add
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (P Q : W.toAffine.Point)
    (hP : IsNonsingularReduced K W (pointReduction K W P))
    (hQ : IsNonsingularReduced K W (pointReduction K W Q)) :
    reducedSmoothPoint K W (P + Q)
        (smooth_reduction_add K W P Q hP hQ) =
      reducedSmoothPoint K W P hP + reducedSmoothPoint K W Q hQ := by
  cases P with
  | zero =>
    have hz : reducedSmoothPoint K W 0 hP = 0 :=
      (reducedSmoothPoint_eq_zero_iff K W 0 hP).2 rfl
    change reducedSmoothPoint K W
      (WeierstrassCurve.Affine.Point.zero : W.toAffine.Point) hP = 0 at hz
    rw [hz, zero_add]
    apply nonsingularPointToReduced_injective K W
    rw [reducedSmoothPoint_spec, reducedSmoothPoint_spec]
    exact congrArg (pointReduction K W) (zero_add Q)
  | some x y hx =>
    cases Q with
    | zero =>
      have hz : reducedSmoothPoint K W 0 hQ = 0 :=
        (reducedSmoothPoint_eq_zero_iff K W 0 hQ).2 rfl
      change reducedSmoothPoint K W
        (WeierstrassCurve.Affine.Point.zero : W.toAffine.Point) hQ = 0 at hz
      rw [hz, add_zero]
      apply nonsingularPointToReduced_injective K W
      rw [reducedSmoothPoint_spec, reducedSmoothPoint_spec]
      exact congrArg (pointReduction K W)
        (add_zero (WeierstrassCurve.Affine.Point.some x y hx))
    | some x' y' hy =>
      by_cases hxi : x ∈ 𝒪[K]
      · by_cases hxj : x' ∈ 𝒪[K]
        · have hyi : y ∈ 𝒪[K] :=
            y_mem_integer_of_x_mem_integer K W hx.1 hxi
          have hyj : y' ∈ 𝒪[K] :=
            y_mem_integer_of_x_mem_integer K W hy.1 hxj
          by_cases hInv : x = x' ∧ y = W.toAffine.negY x' y'
          · have hxr : IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]) =
                IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]) := by
              simpa [hInv.1]
            have hny : W.toAffine.negY x' y' ∈ 𝒪[K] :=
              y_mem_integer_of_x_mem_integer K W
                ((W.toAffine.equation_neg x' y').mpr hy.1) hxj
            have hopp : IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K]) =
                (W.reduction 𝒪[K]).toAffine.negY
                  (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                  (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              have heq : (⟨y, hyi⟩ : 𝒪[K]) =
                  ⟨W.toAffine.negY x' y', hny⟩ := Subtype.ext hInv.2
              rw [heq]
              exact residue_negY K W hxj hyj hny
            have hs₁ : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxi, IsNonsingularReduced] using hP
            have hs₂ : (W.reduction 𝒪[K]).toAffine.Nonsingular
                (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) := by
              simpa [pointReduction, hxj, IsNonsingularReduced] using hQ
            have hrP : reducedSmoothPoint K W (.some x y hx) hP =
                .some (IsLocalRing.residue 𝒪[K] (⟨x, hxi⟩ : 𝒪[K]))
                  (IsLocalRing.residue 𝒪[K] (⟨y, hyi⟩ : 𝒪[K])) hs₁ := by
              apply nonsingularPointToReduced_injective K W
              rw [reducedSmoothPoint_spec K W _ hP]
              simp [pointReduction, hxi, nonsingularPointToReduced]
            have hrQ : reducedSmoothPoint K W (.some x' y' hy) hQ =
                .some (IsLocalRing.residue 𝒪[K] (⟨x', hxj⟩ : 𝒪[K]))
                  (IsLocalRing.residue 𝒪[K] (⟨y', hyj⟩ : 𝒪[K])) hs₂ := by
              apply nonsingularPointToReduced_injective K W
              rw [reducedSmoothPoint_spec K W _ hQ]
              simp [pointReduction, hxj, nonsingularPointToReduced]
            rw [hrP, hrQ]
            exact reducedSmoothPoint_add_of_reduced_opposites K W
              hx hy hxi hyi hxj hyj hs₁ hs₂ hxr hopp _
          · exact reducedSmoothPoint_add_of_integral_inputs K W
              hx hy hxi hyi hxj hyj hP hQ hInv
        · have hKQ : InReductionKernel K W (.some x' y' hy) :=
            (reduction_kernel_some_iff K W hy).2 hxj
          simpa only [add_comm] using
            (reducedSmoothPoint_add_kernel_left K W
              (.some x' y' hy) (.some x y hx) hKQ hP)
      · have hKP : InReductionKernel K W (.some x y hx) :=
          (reduction_kernel_some_iff K W hx).2 hxi
        exact reducedSmoothPoint_add_kernel_left K W
          (.some x y hx) (.some x' y' hy) hKP hQ

private noncomputable def smoothReductionHom
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]] :
    smoothReductionSubgroup K W →+
      (W.reduction 𝒪[K]).toAffine.Point where
  toFun P := reducedSmoothPoint K W P.1 P.2
  map_zero' := by
    apply nonsingularPointToReduced_injective K W
    rw [reducedSmoothPoint_spec]
    rfl
  map_add' P Q := by
    exact reducedSmoothPoint_add K W P.1 Q.1 P.2 Q.2

private theorem smoothReductionHom_spec
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (P : smoothReductionSubgroup K W) :
    nonsingularPointToReduced K W (smoothReductionHom K W P) =
      pointReduction K W P.1 :=
  reducedSmoothPoint_spec K W P.1 P.2

private theorem smoothReductionHom_ker
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsDiscreteValuationRing 𝒪[K]] [W.IsMinimal 𝒪[K]]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (P : smoothReductionSubgroup K W) :
    smoothReductionHom K W P = 0 ↔
      (P : W.toAffine.Point) ∈ reductionKernelSubgroup K W :=
  reducedSmoothPoint_eq_zero_iff K W P.1 P.2

/- The adic-completeness argument follows the rank-one valuation-ring proof in
   NT-0340 (Neukirch_ANT_II_5_2.lean), adapted to the canonical valuative relation. -/
private noncomputable def dvrValuation
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] : Valuation K ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal 𝒪[K]).valuation K

private theorem dvrValuation_equiv
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] :
    (dvrValuation K).IsEquiv (valuation K) := by
  rw [Valuation.isEquiv_iff_valuationSubring]
  letI : IsFractionRing 𝒪[K] K := inferInstance
  apply ValuationSubring.toSubring_injective
  dsimp [dvrValuation]
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩

private noncomputable def canonicalRankOne
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] :
    (valuation K).RankOne := by
  letI : IsFractionRing 𝒪[K] K := inferInstance
  letI : (dvrValuation K).IsRankOneDiscrete :=
    IsDiscreteValuationRing.isRankOneDiscrete 𝒪[K] K
  letI : (dvrValuation K).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne (dvrValuation K)
      (show (1 : ℝ≥0) < 2 by norm_num)
  let e := (dvrValuation_equiv K).orderMonoidIso
  exact {
    hom' := (Valuation.RankOne.hom (dvrValuation K)).comp e.symm.toMonoidWithZeroHom
    strictMono' := (Valuation.RankOne.strictMono (dvrValuation K)).comp e.symm.strictMono
    exists_val_nontrivial :=
      (((dvrValuation_equiv K).isNontrivial_iff).mp inferInstance).exists_val_nontrivial
  }

private noncomputable def canonicalValued
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] :
    Valued K (ValueGroupWithZero K) where
  toUniformSpace := inferInstance
  toIsUniformAddGroup := inferInstance
  v := valuation K
  is_topological_valuation := (valuation K).is_topological_valuation

private theorem mem_principal_pow_iff
    (a x : 𝒪[K]) (n : ℕ) :
    x ∈ (Ideal.span {a}) ^ n ↔
      valuation K (x : K) ≤ valuation K (a : K) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hv : Valuation.Integers (valuation K) 𝒪[K] := Valuation.integer.integers _
  simpa only [map_pow] using (hv.dvd_iff_le (x := a ^ n) (y := x))

private theorem cofinal_of_rankOne
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    (a : 𝒪[K]) (ha : valuation K (a : K) < 1) :
    ∀ γ : MonoidWithZeroHom.ValueGroup₀ (valuation K),
      γ ≠ 0 → ∃ n : ℕ, valuation K (a : K) ^ n <
        MonoidWithZeroHom.ValueGroup₀.embedding γ := by
  letI : (valuation K).RankOne := canonicalRankOne K
  intro γ hγ
  let v := valuation K
  let f := Valuation.RankOne.hom v
  have hγpos : 0 < f γ := by
    rw [← map_zero f]
    apply Valuation.RankOne.strictMono v
    exact lt_of_le_of_ne (zero_le' (a := γ)) hγ.symm
  have ha1 : f (v.restrict (a : K)) < 1 := by
    rw [← map_one f]
    apply (Valuation.RankOne.strictMono v)
    rw [← map_one v] at ha
    simpa only [map_one] using (Valuation.restrict_lt_iff (v := v)).mpr ha
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγpos ha1
  refine ⟨n, ?_⟩
  have h := (Valuation.RankOne.strictMono v).lt_iff_lt.mp
    (show f (v.restrict ((a : K) ^ n)) < f γ by
      rw [Valuation.map_pow]
      exact (map_pow f (v.restrict (a : K)) n).symm ▸ hn)
  simpa only [map_pow] using (Valuation.restrict_lt_iff_lt_embedding (v := v)).mp h

private theorem principal_isAdic
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    (a : 𝒪[K]) (ha0 : valuation K (a : K) ≠ 0)
    (hcofinal : ∀ γ : MonoidWithZeroHom.ValueGroup₀ (valuation K),
      γ ≠ 0 → ∃ n : ℕ, valuation K (a : K) ^ n <
        MonoidWithZeroHom.ValueGroup₀.embedding γ) :
    IsAdic (Ideal.span {a}) := by
  let val := valuation K
  letI : IsTopologicalRing 𝒪[K] :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rw [isAdic_iff]
  constructor
  · intro n
    have hn : val.restrict ((a : K) ^ n) ≠ 0 := by
      have h : val ((a : K) ^ n) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero n ha0
      exact fun hz => h ((Valuation.restrict_eq_zero_iff val).mp hz)
    have hopen := val.isOpen_closedBall hn
    have hpre := hopen.preimage
      (continuous_subtype_val : Continuous (fun x : 𝒪[K] => (x : K)))
    convert hpre using 1
    ext x
    change x ∈ Ideal.span {a} ^ n ↔ val.restrict (x : K) ≤ val.restrict ((a : K) ^ n)
    rw [Valuation.restrict_le_iff, map_pow]
    exact mem_principal_pow_iff K a x n
  · intro s hs
    obtain ⟨t, ht, hts⟩ :=
      (mem_nhds_subtype (val.valuationSubring : Set K) (0 : 𝒪[K]) s).mp hs
    letI : Valued K (ValueGroupWithZero K) := canonicalValued K
    obtain ⟨γ, _, hγ⟩ :=
      (Valued.hasBasis_nhds_zero K (ValueGroupWithZero K)).mem_iff.mp ht
    obtain ⟨n, hn⟩ := hcofinal γ.1 γ.ne_zero
    refine ⟨n, fun x hx => hts (hγ ?_)⟩
    change val.restrict (x : K) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((mem_principal_pow_iff K a x n).mp hx) hn

private theorem valuationRing_adicComplete
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K] :
    IsAdicComplete (IsLocalRing.maximalIdeal 𝒪[K]) 𝒪[K] := by
  letI : Valued K (ValueGroupWithZero K) := canonicalValued K
  letI : T0Space K := ValuedRing.separated
  letI : T2Space K := inferInstance
  letI : (Valued.v : Valuation K (ValueGroupWithZero K)).RankOne := canonicalRankOne K
  letI : IsUniformAddGroup 𝒪[K] :=
    ((valuation K).valuationSubring.toAddSubgroup).isUniformAddGroup
  letI : CompleteSpace 𝒪[K] := (valuation K).isClosed_integer.completeSpace_coe
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπne : (π : K) ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    exact Subtype.ext hz
  have hπ0 : valuation K (π : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hπne
  have hπ1 : valuation K (π : K) < 1 := by
    have hm : π ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
      exact Ideal.mem_span_singleton_self π
    exact (Valuation.mem_maximalIdeal_iff (v := valuation K)).mp hm
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact (principal_isAdic K π hπ0 (cofinal_of_rankOne K π hπ1)).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

open Polynomial IsLocalRing

private theorem lift_smooth_weierstrass
    {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]
    (U : WeierstrassCurve R) (x y : ResidueField R)
    (h : (U.map (residue R)).toAffine.Nonsingular x y) :
    ∃ a b : R, residue R a = x ∧ residue R b = y ∧
      U.toAffine.Equation a b := by
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
  rcases h.2 with hx | hy
  · let f : R[X] := X ^ 3 +
        (C U.a₂ * X ^ 2 + C (U.a₄ - U.a₁ * y₀) * X +
          C (U.a₆ - y₀ ^ 2 - U.a₃ * y₀))
    have hf : f.Monic := by
      dsimp [f]
      apply monic_X_pow_add
      compute_degree <;> norm_num
    have hroot : f.eval x₀ ∈ maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff'] at heq
      simp only [f, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
        map_add, map_sub, map_mul, map_pow] at ⊢
      change (residue R y₀) ^ 2 + residue R U.a₁ * residue R x₀ * residue R y₀ +
        residue R U.a₃ * residue R y₀ -
          ((residue R x₀) ^ 3 + residue R U.a₂ * (residue R x₀) ^ 2 +
            residue R U.a₄ * residue R x₀ + residue R U.a₆) = 0 at heq
      linear_combination -heq
    have hunit : IsUnit (residue R (f.derivative.eval x₀)) := by
      have hderiv : residue R (f.derivative.eval x₀) =
          3 * (residue R x₀) ^ 2 + 2 * residue R U.a₂ * residue R x₀ +
            residue R U.a₄ - residue R U.a₁ * residue R y₀ := by
        simp [f, derivative_add, derivative_mul, derivative_pow, map_ofNat]
        ring
      rw [hderiv]
      change residue R U.a₁ * residue R y₀ -
        (3 * (residue R x₀) ^ 2 + 2 * residue R U.a₂ * residue R x₀ +
          residue R U.a₄) ≠ 0 at hx
      apply isUnit_iff_ne_zero.mpr
      intro hz
      apply hx
      linear_combination -hz
    obtain ⟨a, ha, hcong⟩ := HenselianRing.is_henselian f hf x₀ hroot hunit
    refine ⟨a, y₀, ?_, rfl, ?_⟩
    · have hz := (IsLocalRing.residue_eq_zero_iff (a - x₀)).mpr hcong
      simpa [map_sub, sub_eq_zero] using hz
    · rw [WeierstrassCurve.Affine.equation_iff']
      have heval : f.eval a = 0 := ha
      simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C] at heval
      linear_combination -heval
  · let f : R[X] := X ^ 2 + C (U.a₁ * x₀ + U.a₃) * X +
        C (-(x₀ ^ 3 + U.a₂ * x₀ ^ 2 + U.a₄ * x₀ + U.a₆))
    have hf : f.Monic := by
      exact (Polynomial.isMonicOfDegree_add_add_two
        (U.a₁ * x₀ + U.a₃)
        (-(x₀ ^ 3 + U.a₂ * x₀ ^ 2 + U.a₄ * x₀ + U.a₆))).monic
    have hroot : f.eval y₀ ∈ maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff'] at heq
      simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C,
        eval_neg, map_add, map_mul, map_pow, map_neg] at heq ⊢
      change (residue R y₀) ^ 2 + residue R U.a₁ * residue R x₀ * residue R y₀ +
        residue R U.a₃ * residue R y₀ -
          ((residue R x₀) ^ 3 + residue R U.a₂ * (residue R x₀) ^ 2 +
            residue R U.a₄ * residue R x₀ + residue R U.a₆) = 0 at heq
      linear_combination heq
    have hunit : IsUnit (residue R (f.derivative.eval y₀)) := by
      have hderiv : residue R (f.derivative.eval y₀) =
          2 * residue R y₀ + residue R U.a₁ * residue R x₀ + residue R U.a₃ := by
        simp [f, derivative_add, derivative_mul, derivative_pow, map_ofNat]
        ring
      rw [hderiv]
      change 2 * residue R y₀ + residue R U.a₁ * residue R x₀ + residue R U.a₃ ≠ 0 at hy
      exact isUnit_iff_ne_zero.mpr hy
    obtain ⟨b, hb, hcong⟩ := HenselianRing.is_henselian f hf y₀ hroot hunit
    refine ⟨x₀, b, rfl, ?_, ?_⟩
    · have hz := (IsLocalRing.residue_eq_zero_iff (b - y₀)).mpr hcong
      simpa [map_sub, sub_eq_zero] using hz
    · rw [WeierstrassCurve.Affine.equation_iff']
      have heval : f.eval b = 0 := hb
      simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C] at heval
      linear_combination heval

private theorem smoothReductionHom_surjective
    (W : WeierstrassCurve K) [W.IsElliptic]
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] [DecidableEq 𝓀[K]] :
    Function.Surjective (smoothReductionHom K W) := by
  intro Q
  cases Q with
  | zero =>
      exact ⟨0, map_zero (smoothReductionHom K W)⟩
  | some x y h =>
      letI : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪[K]) 𝒪[K] :=
        valuationRing_adicComplete K
      letI : HenselianRing 𝒪[K] (IsLocalRing.maximalIdeal 𝒪[K]) :=
        IsAdicComplete.henselianRing _ _
      let U := W.integralModel 𝒪[K]
      have hred : (U.map (IsLocalRing.residue 𝒪[K])).toAffine.Nonsingular x y := by
        simpa [U, WeierstrassCurve.reduction] using h
      obtain ⟨a, b, ha, hb, he⟩ := lift_smooth_weierstrass U x y hred
      have hW : W.toAffine.Equation (a : K) (b : K) := by
        have hh := he.map (algebraMap 𝒪[K] K)
        change (U.baseChange K).toAffine.Equation (a : K) (b : K) at hh
        rwa [W.baseChange_integralModel_eq 𝒪[K]] at hh
      let P : W.toAffine.Point :=
        .some (a : K) (b : K) ((W.toAffine.equation_iff_nonsingular).mp hW)
      have hr : pointReduction K W P =
          nonsingularPointToReduced K W (.some x y h) := by
        simp [P, pointReduction, nonsingularPointToReduced, ha, hb]
      have hP : IsNonsingularReduced K W (pointReduction K W P) := by
        rw [hr]
        simpa [IsNonsingularReduced, nonsingularPointToReduced] using h
      refine ⟨⟨P, hP⟩, ?_⟩
      apply nonsingularPointToReduced_injective K W
      rw [smoothReductionHom_spec K W, hr]


/-- Silverman VII.2.1. For a minimal equation of an elliptic curve, reduction
induces the exact sequence `0 → E₁(K) → E₀(K) → Ẽ_ns(k) → 0`.
Here both subgroups are determined by the actual coordinate reduction map,
and the homomorphism is required to agree with that map on every point. -/
theorem prop_2_1 (W : WeierstrassCurve K) [W.IsElliptic]
    [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    [W.IsMinimal 𝒪[K]] [DecidableEq K] [DecidableEq 𝓀[K]] :
    ∃ E₀ E₁ : AddSubgroup W.toAffine.Point,
      (∀ P : W.toAffine.Point,
        P ∈ E₀ ↔ IsNonsingularReduced K W (pointReduction K W P)) ∧
      (∀ P : W.toAffine.Point,
        P ∈ E₁ ↔ InReductionKernel K W P) ∧
      E₁ ≤ E₀ ∧
      ∃ r : E₀ →+ (W.reduction 𝒪[K]).toAffine.Point,
        (∀ P : E₀,
          nonsingularPointToReduced K W (r P) = pointReduction K W P.1) ∧
        Function.Surjective r ∧
        (∀ P : E₀, r P = 0 ↔ (P : W.toAffine.Point) ∈ E₁) := by
  refine ⟨smoothReductionSubgroup K W, reductionKernelSubgroup K W, ?_, ?_, ?_,
    smoothReductionHom K W, ?_, ?_, ?_⟩
  · intro P
    rfl
  · intro P
    rfl
  · exact reductionKernelSubgroup_le_smoothReductionSubgroup K W
  · exact smoothReductionHom_spec K W
  · exact smoothReductionHom_surjective K W
  · exact smoothReductionHom_ker K W

end GTM106.NumberTheoryBenchmark.Ch7
end GTM106Arith_Ch7_P188
