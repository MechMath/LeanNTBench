import Mathlib

/-! Coordinate reduction for points on a minimal Weierstrass equation. -/

namespace LeanNTBench.EllipticCurve

open ValuativeRel
open WeierstrassCurve
open WeierstrassCurve.Affine

variable (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal 𝒪[K]]

/-- Points of the reduced cubic, including singular affine points. Mathlib's
`Affine.Point` retains only the nonsingular locus, so it cannot be the target
of reduction before good reduction is known. -/
abbrev ReducedPoints :=
  WithZero {xy : 𝓀[K] × 𝓀[K] // (W.reduction 𝒪[K]).toAffine.Equation xy.1 xy.2}

/-- The smooth locus of the reduced cubic, viewed inside all reduced points. -/
def IsNonsingularReduced : ReducedPoints K W → Prop
  | 0 => True
  | .some xy => (W.reduction 𝒪[K]).toAffine.Nonsingular xy.1.1 xy.1.2

/-- The natural inclusion of the smooth reduced-point group into all points
of the reduced cubic. -/
def nonsingularPointToReduced :
    (W.reduction 𝒪[K]).toAffine.Point → ReducedPoints K W
  | .zero => 0
  | .some x y h => .some ⟨(x, y), h.1⟩

omit [W.IsElliptic] in
theorem nonsingularPointToReduced_injective :
    Function.Injective (nonsingularPointToReduced K W) := by
  intro P Q h
  cases P <;> cases Q <;> simp [nonsingularPointToReduced] at h ⊢
  · rcases h with ⟨rfl, rfl⟩
    simp

omit [W.IsElliptic] in
/-- On an integral Weierstrass model, an affine point with integral
`x`-coordinate also has integral `y`-coordinate. -/
theorem y_mem_integer_of_x_mem_integer {x y : K}
    (hxy : W.toAffine.Equation x y) (hx : x ∈ 𝒪[K]) : y ∈ 𝒪[K] := by
  let xi : 𝒪[K] := ⟨x, hx⟩
  let U := W.integralModel 𝒪[K]
  let a : 𝒪[K] := U.a₁ * xi + U.a₃
  let c : 𝒪[K] := -(xi ^ 3 + U.a₂ * xi ^ 2 + U.a₄ * xi + U.a₆)
  let p : Polynomial (𝒪[K]) :=
    Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c
  have hp : p.Monic := (Polynomial.isMonicOfDegree_add_add_two a c).monic
  have hxi : algebraMap 𝒪[K] K xi = x := rfl
  have ha₁ : algebraMap 𝒪[K] K U.a₁ = W.a₁ := W.integralModel_a₁_eq 𝒪[K]
  have ha₂ : algebraMap 𝒪[K] K U.a₂ = W.a₂ := W.integralModel_a₂_eq 𝒪[K]
  have ha₃ : algebraMap 𝒪[K] K U.a₃ = W.a₃ := W.integralModel_a₃_eq 𝒪[K]
  have ha₄ : algebraMap 𝒪[K] K U.a₄ = W.a₄ := W.integralModel_a₄_eq 𝒪[K]
  have ha₆ : algebraMap 𝒪[K] K U.a₆ = W.a₆ := W.integralModel_a₆_eq 𝒪[K]
  have heval : Polynomial.aeval y p = 0 := by
    have heq := (W.toAffine.equation_iff x y).mp hxy
    simp [p, a, c, hxi, ha₁, ha₂, ha₃, ha₄, ha₆]
    linear_combination heq
  have hyint : IsIntegral (𝒪[K]) y := ⟨p, hp, heval⟩
  exact (Valuation.integer.integers (valuation K)).mem_of_integral hyint

omit [W.IsElliptic] in
/-- For a nonintegral affine `x`-coordinate, `y` has strictly larger
valuation (in multiplicative valuation order), so `y` normalizes the
projective point to the point at infinity. -/
theorem valuation_x_lt_valuation_y_of_nonintegral_x {x y : K}
    (hxy : W.toAffine.Equation x y) (hx : x ∉ 𝒪[K]) :
    valuation K x < valuation K y := by
  let v := valuation K
  have hxgt : 1 < v x := lt_of_not_ge hx
  by_contra hnot
  have hyx : v y ≤ v x := le_of_not_gt hnot
  have h1 : v W.a₁ ≤ 1 := by
    rw [← W.integralModel_a₁_eq 𝒪[K]]
    exact (Valuation.integer.integers v).map_le_one _
  have h2 : v W.a₂ ≤ 1 := by
    rw [← W.integralModel_a₂_eq 𝒪[K]]
    exact (Valuation.integer.integers v).map_le_one _
  have h3 : v W.a₃ ≤ 1 := by
    rw [← W.integralModel_a₃_eq 𝒪[K]]
    exact (Valuation.integer.integers v).map_le_one _
  have h4 : v W.a₄ ≤ 1 := by
    rw [← W.integralModel_a₄_eq 𝒪[K]]
    exact (Valuation.integer.integers v).map_le_one _
  have h6 : v W.a₆ ≤ 1 := by
    rw [← W.integralModel_a₆_eq 𝒪[K]]
    exact (Valuation.integer.integers v).map_le_one _
  have ht2 : v x ≤ (v x) ^ 2 := le_self_pow₀ hxgt.le (by decide)
  have ht3 : (v x) ^ 2 < (v x) ^ 3 := pow_lt_pow_right₀ hxgt (by decide)
  have hy2 : v (y ^ 2) ≤ (v x) ^ 2 := by
    simp only [map_pow]
    gcongr
    exact bot_le
  have haxy : v (W.a₁ * x * y) ≤ (v x) ^ 2 := by
    simp only [map_mul]
    calc
      v W.a₁ * v x * v y ≤ 1 * v x * v x := by gcongr
      _ = (v x) ^ 2 := by simp [pow_two]
  have hay : v (W.a₃ * y) ≤ (v x) ^ 2 := by
    simp only [map_mul]
    calc
      v W.a₃ * v y ≤ 1 * v x := by gcongr
      _ = v x := by simp
      _ ≤ (v x) ^ 2 := ht2
  have hax2 : v (W.a₂ * x ^ 2) ≤ (v x) ^ 2 := by
    simp only [map_mul, map_pow]
    calc
      v W.a₂ * (v x) ^ 2 ≤ 1 * (v x) ^ 2 := by gcongr
      _ = (v x) ^ 2 := by simp
  have hax : v (W.a₄ * x) ≤ (v x) ^ 2 := by
    simp only [map_mul]
    calc
      v W.a₄ * v x ≤ 1 * v x := by gcongr
      _ = v x := by simp
      _ ≤ (v x) ^ 2 := ht2
  have ha6 : v W.a₆ ≤ (v x) ^ 2 := h6.trans (by simpa using (one_le_pow₀ hxgt.le))
  have heq : x ^ 3 = y ^ 2 + W.a₁ * x * y + W.a₃ * y - W.a₂ * x ^ 2 -
      W.a₄ * x - W.a₆ := by
    have h := (W.toAffine.equation_iff x y).mp hxy
    linear_combination -h
  have hbound : v (x ^ 3) ≤ (v x) ^ 2 := by
    rw [heq]
    apply v.map_sub_le
    · apply v.map_sub_le
      · apply v.map_sub_le
        · apply v.map_add_le
          · exact v.map_add_le hy2 haxy
          · exact hay
        · exact hax2
      · exact hax
    · exact ha6
  exact (ht3.not_ge (by simpa only [map_pow] using hbound)).elim

omit [W.IsElliptic] in
/-- Nonintegral `x` has homogeneous normalization `[x/y:1:1/y]` whose
outer coordinates vanish after residue reduction. -/
theorem nonintegral_x_normalized_coordinates {x y : K}
    (hxy : W.toAffine.Equation x y) (hx : x ∉ 𝒪[K]) :
    ∃ (_hy : y ≠ 0) (hxyi : x / y ∈ 𝒪[K]) (hyi : 1 / y ∈ 𝒪[K]),
      IsLocalRing.residue 𝒪[K] (⟨x / y, hxyi⟩ : 𝒪[K]) = 0 ∧
      IsLocalRing.residue 𝒪[K] (⟨1 / y, hyi⟩ : 𝒪[K]) = 0 := by
  let v := valuation K
  have hval := valuation_x_lt_valuation_y_of_nonintegral_x K W hxy hx
  have hxgt : 1 < v x := lt_of_not_ge hx
  have hygt : 1 < v y := hxgt.trans hval
  have hy : y ≠ 0 := by
    intro h
    simp [h, v] at hygt
  have hquot : v (x / y) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_one.trans hygt)).mpr hval
  have hinv : v (1 / y) < 1 := by
    simpa [one_div, v] using inv_lt_one_of_one_lt₀ hygt
  have hxyi : x / y ∈ 𝒪[K] := hquot.le
  have hyi : 1 / y ∈ 𝒪[K] := hinv.le
  refine ⟨hy, hxyi, hyi, ?_, ?_⟩
  · rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hquot
  · rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hinv

omit [ValuativeRel K] [IsDiscreteValuationRing 𝒪[K]] in
/-- Scaling by `y` identifies the usual affine and integral normalized
homogeneous coordinates. -/
theorem affine_projective_normalization (x y : K) (hy : y ≠ 0) :
    Projectivization.mk K ![x, y, 1] (by
      intro h
      have hz := congrArg (fun v : Fin 3 → K => v 2) h
      simp at hz) =
    Projectivization.mk K ![x / y, 1, 1 / y] (by
      intro h
      have hz := congrArg (fun v : Fin 3 → K => v 1) h
      simp at hz) := by
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨y, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply, hy]
  calc
    y * (x / y) = x / y * y := mul_comm _ _
    _ = x := div_mul_cancel₀ _ hy

omit [W.IsElliptic] in
/-- The nonintegral affine branch has the same homogeneous reduction as
the point at infinity. -/
theorem nonintegral_x_projective_reduction {x y : K}
    (hxy : W.toAffine.Equation x y) (hx : x ∉ 𝒪[K]) :
    ∃ (hxi : x / y ∈ 𝒪[K]) (hzi : 1 / y ∈ 𝒪[K]),
      Projectivization.mk K ![x, y, 1] (by
        intro h
        have hz := congrArg (fun v : Fin 3 → K => v 2) h
        simp at hz) =
        Projectivization.mk K ![x / y, 1, 1 / y] (by
          intro h
          have hz := congrArg (fun v : Fin 3 → K => v 1) h
          simp at hz) ∧
      Projectivization.mk 𝓀[K]
          ![IsLocalRing.residue 𝒪[K] (⟨x / y, hxi⟩ : 𝒪[K]), 1,
            IsLocalRing.residue 𝒪[K] (⟨1 / y, hzi⟩ : 𝒪[K])] (by
          intro h
          have hz := congrArg (fun v : Fin 3 → 𝓀[K] => v 1) h
          simp at hz) =
        Projectivization.mk 𝓀[K] ![0, 1, 0] (by
          intro h
          have hz := congrArg (fun v : Fin 3 → 𝓀[K] => v 1) h
          simp at hz) := by
  obtain ⟨hy, hxi, hzi, hx0, hz0⟩ :=
    nonintegral_x_normalized_coordinates K W hxy hx
  refine ⟨hxi, hzi, affine_projective_normalization K x y hy, ?_⟩
  simp only [hx0, hz0]

/-- Reduce integral affine coordinates modulo the maximal ideal; points with
nonintegral affine coordinates reduce to the point at infinity. -/
noncomputable def pointReduction (P : W.toAffine.Point) : ReducedPoints K W := by
  classical
  exact
  match P with
  | .zero => 0
  | .some x y h =>
      if hx : x ∈ 𝒪[K] then
        let xi : 𝒪[K] := ⟨x, hx⟩
        let yi : 𝒪[K] := ⟨y, y_mem_integer_of_x_mem_integer K W h.1 hx⟩
        .some ⟨(IsLocalRing.residue 𝒪[K] xi, IsLocalRing.residue 𝒪[K] yi), by
          have hxy : (W.integralModel 𝒪[K]).toAffine.Equation xi yi := by
            apply (((W.integralModel 𝒪[K]).toAffine.map_equation xi yi
              (f := algebraMap 𝒪[K] K) (FaithfulSMul.algebraMap_injective _ _)).mp)
            simpa [W.baseChange_integralModel_eq 𝒪[K]] using h.1
          exact hxy.map (IsLocalRing.residue 𝒪[K])⟩
      else 0

/-- The formal-group kernel `E₁(K)` is the fiber of the point at infinity under
the genuine coordinate reduction map. -/
def InReductionKernel (P : W.toAffine.Point) : Prop := pointReduction K W P = 0

end LeanNTBench.EllipticCurve
