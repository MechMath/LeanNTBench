import Mathlib
import Common.LocalField.CompleteDiscrete


/- Exact integrated dependency: CanonicalCusp.lean; SHA256 5b9fb461e4f11062412c20065978a11cc9ba033434284b11f9d50e737a65be52; source .workspace/remaining-20261027/scratch/f-generator/NT0186/. -/
section

set_option maxRecDepth 8192

namespace GTM106Arith_Ch7_P196.GTM106.NumberTheoryBenchmark.Ch7

/-- The actual cuspidal Weierstrass equation y²=x³. -/
def cuspCurve (F : Type*) [Field F] : WeierstrassCurve F :=
  ⟨0, 0, 0, 0, 0⟩

/-- The canonical additive equivalence of the actual nonsingular point
group of y²=x³ with F. Its source map is infinity↦0, affine (x,y)↦x/y.
The construction and its laws remain proof obligations in this scaffold;
this is neither an axiom nor a choice of an unproved existential. -/
noncomputable def cuspAddEquiv
    (F : Type*) [Field F] [DecidableEq F] :
    (cuspCurve F).toAffine.Point ≃+ F := by
  let W : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, 0⟩
  let f : W.Point → F := fun P => match P with
    | .zero => 0
    | .some x y _ => x / y
  have hparam (x y : F) (h : W.Nonsingular x y) :
      y ≠ 0 ∧ x / y ≠ 0 ∧ x = (x / y)⁻¹ ^ 2 ∧ y = (x / y)⁻¹ ^ 3 := by
    have hy0 : y ≠ 0 := by
      intro hy
      subst y
      have heq := (WeierstrassCurve.Affine.equation_iff x 0).mp h.1
      have hx3 : x ^ 3 = 0 := by simpa [W] using heq.symm
      have hx : x = 0 := eq_zero_of_pow_eq_zero hx3
      subst x
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
      simp [W, WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.polynomialY] at h
    have hx0 : x ≠ 0 := by
      intro hx
      subst x
      have heq := (WeierstrassCurve.Affine.equation_iff 0 y).mp h.1
      have hy2 : y ^ 2 = 0 := by simpa [W] using heq
      have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
      subst y
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
      simp [W, WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.polynomialY] at h
    have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    have hxy : y ^ 2 = x ^ 3 := by simpa [W] using heq
    have ht0 : x / y ≠ 0 := div_ne_zero hx0 hy0
    refine ⟨hy0, ht0, ?_, ?_⟩
    · calc x = x ^ 3 / x ^ 2 := by field_simp
           _ = y ^ 2 / x ^ 2 := by rw [hxy]
           _ = (x / y)⁻¹ ^ 2 := by field_simp
    · calc y = y ^ 3 / y ^ 2 := by field_simp
           _ = y ^ 3 / x ^ 3 := by rw [hxy]
           _ = (x / y)⁻¹ ^ 3 := by field_simp
  have hHom : ∀ P Q : W.Point, f (P + Q) = f P + f Q := by
    intro P Q
    cases P with
    | zero =>
      cases Q with
      | zero =>
        change f (WeierstrassCurve.Affine.Point.add (W := W) .zero .zero) = _
        simp [f, WeierstrassCurve.Affine.Point.add]
      | some x y h =>
        change f ((0 : W.Point) + .some x y h) = f 0 + f (.some x y h)
        rw [zero_add]
        simp [f]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change f (.some x₁ y₁ h₁ + (0 : W.Point)) = f (.some x₁ y₁ h₁) + f 0
        rw [add_zero]
        simp [f]
      | some x₂ y₂ h₂ =>
        by_cases hxx : x₁ = x₂
        · subst x₂
          by_cases hneg : y₁ = W.negY x₁ y₂
          · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg]
            have p1 := hparam x₁ y₁ h₁
            have p2 := hparam x₁ y₂ h₂
            change 0 = x₁ / y₁ + x₁ / y₂
            have hneg' : y₁ = -y₂ := by
              simpa [WeierstrassCurve.Affine.negY, W] using hneg
            rw [hneg']
            field_simp [p1.1, p2.1]
            ring_nf
          · have e1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
            have e2 := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
            have e1' : y₁ ^ 2 = x₁ ^ 3 := by simpa [W] using e1
            have e2' : y₂ ^ 2 = x₁ ^ 3 := by simpa [W] using e2
            rcases eq_or_eq_neg_of_sq_eq_sq y₁ y₂ (e1'.trans e2'.symm) with heq | heq
            · subst y₂
              have p := hparam x₁ y₁ h₁
              have htan : y₁ ≠ W.negY x₁ y₁ := by
                simpa [W, WeierstrassCurve.Affine.negY] using hneg
              rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne htan]
              change W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) /
                W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁) = x₁ / y₁ + x₁ / y₁
              have hslope := WeierstrassCurve.Affine.slope_of_Y_ne rfl htan
              let t := x₁ / y₁
              have ht : t ≠ 0 := p.2.1
              have hx : x₁ = t⁻¹ ^ 2 := by simpa [t] using p.2.2.1
              have hy : y₁ = t⁻¹ ^ 3 := by simpa [t] using p.2.2.2
              have h2 : (2 : F) ≠ 0 := by
                intro hz
                apply htan
                simp [W, WeierstrassCurve.Affine.negY]
                linear_combination y₁ * hz
              have hslopeVal : W.slope x₁ x₁ y₁ y₁ = 3 / (2 * t) := by
                rw [hslope]
                simp only [W, zero_mul, zero_add, sub_zero]
                rw [hx, hy]
                simp only [WeierstrassCurve.Affine.negY, W, zero_mul,
                  zero_sub, sub_zero, neg_neg]
                field_simp [ht, h2]
                have hconst : (2 : F)⁻¹ * 6 = 3 := by
                  field_simp [h2]
                  <;> ring
                linear_combination hconst
              rw [hslopeVal]
              simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
                WeierstrassCurve.Affine.negY, W, zero_mul, zero_add, sub_zero]
              simp only [WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, W, zero_mul, zero_add, sub_zero]
              rw [hx, hy]
              field_simp [ht, h2]
              <;> ring
            · exfalso
              apply hneg
              simpa [W, WeierstrassCurve.Affine.negY] using heq
        · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]
          have p1 := hparam x₁ y₁ h₁
          have p2 := hparam x₂ y₂ h₂
          have hslope := WeierstrassCurve.Affine.slope_of_X_ne
            (W := W) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) hxx
          change W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) /
            W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = x₁ / y₁ + x₂ / y₂
          rw [hslope]
          let u := x₁ / y₁
          let v := x₂ / y₂
          have hu : u ≠ 0 := p1.2.1
          have hv : v ≠ 0 := p2.2.1
          have hx1 : x₁ = u⁻¹ ^ 2 := by simpa [u] using p1.2.2.1
          have hy1 : y₁ = u⁻¹ ^ 3 := by simpa [u] using p1.2.2.2
          have hx2 : x₂ = v⁻¹ ^ 2 := by simpa [v] using p2.2.2.1
          have hy2 : y₂ = v⁻¹ ^ 3 := by simpa [v] using p2.2.2.2
          rw [hx1, hy1, hx2, hy2]
          have huv : u ≠ v := by
            intro huv
            apply hxx
            rw [hx1, hx2, huv]
          have huv2 : u ^ 2 ≠ v ^ 2 := by
            intro h
            apply hxx
            rw [hx1, hx2]
            simpa [inv_pow] using congrArg (fun z : F => z⁻¹) h
          have husum : u + v ≠ 0 := by
            intro h
            apply huv2
            have hu' : u = -v := (eq_neg_iff_add_eq_zero).2 h
            rw [hu']
            ring
          have hdiff : v ^ 2 - u ^ 2 ≠ 0 := by
            intro h
            apply huv2
            exact sub_eq_zero.mp h |>.symm
          have hslopeUV : (u⁻¹ ^ 3 - v⁻¹ ^ 3) / (u⁻¹ ^ 2 - v⁻¹ ^ 2) =
              (u ^ 2 + u * v + v ^ 2) / (u * v * (u + v)) := by
            field_simp [hu, hv, huv2, husum, hdiff]
            <;> ring
          have hX : W.addX (u⁻¹ ^ 2) (v⁻¹ ^ 2)
              ((u ^ 2 + u * v + v ^ 2) / (u * v * (u + v))) = (u + v)⁻¹ ^ 2 := by
            simp only [WeierstrassCurve.Affine.addX, W, zero_mul,
              zero_add, sub_zero]
            field_simp [hu, hv, husum, huv2]
            <;> ring
          have hNegY : W.negAddY (u⁻¹ ^ 2) (v⁻¹ ^ 2) (u⁻¹ ^ 3)
              ((u ^ 2 + u * v + v ^ 2) / (u * v * (u + v))) =
                -(u + v)⁻¹ ^ 3 := by
            simp only [WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, W, zero_mul, zero_add, sub_zero]
            field_simp [hu, hv, husum, huv2]
            <;> ring
          rw [hslopeUV, hX]
          simp only [WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negY, W, zero_mul, zero_sub,
            sub_zero]
          rw [hNegY]
          simp only [neg_neg]
          field_simp [hu, hv, husum]
          <;> ring
  let φ : W.Point →+ F := { toFun := f, map_zero' := rfl, map_add' := hHom }
  have hinj : Function.Injective φ := by
    intro P Q hpq
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
        have p := hparam x y h
        have hh : x / y = 0 := by simpa [φ, f] using hpq.symm
        have hx : x = 0 := (div_eq_zero_iff).mp hh |>.resolve_right p.1
        exact False.elim (p.2.1 (by simpa [hx]))
    | some x y h =>
      cases Q with
      | zero =>
        have p := hparam x y h
        have hh : x / y = 0 := by simpa [φ, f] using hpq
        have hx : x = 0 := (div_eq_zero_iff).mp hh |>.resolve_right p.1
        exact False.elim (p.2.1 (by simpa [hx]))
      | some a b hb =>
        have p1 := hparam x y h
        have p2 := hparam a b hb
        have ht : x / y = a / b := by simpa [φ, f] using hpq
        have hx : x = a := by rw [p1.2.2.1, p2.2.2.1, ht]
        have hy : y = b := by rw [p1.2.2.2, p2.2.2.2, ht]
        subst a
        subst b
        rfl
  have hsurj : Function.Surjective φ := by
    intro t
    by_cases ht : t = 0
    · subst t
      exact ⟨0, rfl⟩
    · refine ⟨.some (t⁻¹ ^ 2) (t⁻¹ ^ 3) ?_, ?_⟩
      · rw [WeierstrassCurve.Affine.nonsingular_iff']
        constructor
        · rw [WeierstrassCurve.Affine.equation_iff]
          simp only [W, zero_mul, zero_add]
          ring
        · by_cases h2 : (2 : F) = 0
          · left
            have h3 : (3 : F) = 1 := by linear_combination h2
            rw [h3]
            simp [W, h3]
            exact ht
          · right
            simpa [W] using mul_ne_zero h2 (pow_ne_zero 3 (inv_ne_zero ht))
      · simp only [φ, f]
        change (t⁻¹ ^ 2) / (t⁻¹ ^ 3) = t
        field_simp [ht]
        <;> ring
  have hpoint : W.Point = (cuspCurve F).toAffine.Point := rfl
  exact AddEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- The constructed canonical equivalence has Silverman III.2.5(b)'s
specific affine formula. Its infinity value is already forced to0 by
AddEquiv.map_zero. -/
theorem cuspAddEquiv_apply_some
    (F : Type*) [Field F] [DecidableEq F]
    (x y : F) (h : (cuspCurve F).toAffine.Nonsingular x y) :
    cuspAddEquiv F (WeierstrassCurve.Affine.Point.some x y h) = x / y := by
  rfl

end GTM106Arith_Ch7_P196.GTM106.NumberTheoryBenchmark.Ch7
end

/- Exact integrated dependency: NodalAddEquiv.lean; SHA256 46a197c31b3b872eb8c85ad6a0d9e7681e04c06db1ffd8e112b6a0a485caf579; source .workspace/remaining-20261027/scratch/f-generator/NT0186/. -/
section

set_option maxRecDepth 8192

namespace GTM106Arith_Ch7_P196.GTM106.NumberTheoryBenchmark.Ch7

/-- The nonsingular point group of the split nodal cubic `y² + xy = x³`
is the multiplicative group of the field, written additively. -/
noncomputable def nodalAddEquiv (F : Type*) [Field F] [DecidableEq F] :
    (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve F).toAffine.Point ≃+ Additive Fˣ := by
  let W : WeierstrassCurve.Affine F := ⟨1, 0, 0, 0, 0⟩
  let f : W.Point → F := fun P => match P with
    | .zero => 1
    | .some x y _ => y / (x + y)
  have horigin : ¬ W.Nonsingular 0 0 := by
    intro h
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    rcases h.2 with h | h <;> simp [W] at h
  have hparam : ∀ x y, W.Nonsingular x y → x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0 := by
    intro x y h
    have heq := (W.equation_iff x y).mp h.1
    have hx : x ≠ 0 := by
      intro hx
      subst x
      have hy2 : y ^ 2 = 0 := by simpa [W] using heq
      have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
      subst y
      exact horigin h
    have hy : y ≠ 0 := by
      intro hy
      subst y
      have hx3 : x ^ 3 = 0 := by simpa [W] using heq.symm
      have hx' : x = 0 := eq_zero_of_pow_eq_zero hx3
      exact hx hx'
    have hsum : x + y ≠ 0 := by
      intro hsum
      have hy' : y = -x := eq_neg_of_add_eq_zero_right hsum
      subst y
      have hx3 : x ^ 3 = 0 := by
        dsimp [W] at heq
        ring_nf at heq
        exact heq.symm
      have hx' : x = 0 := eq_zero_of_pow_eq_zero hx3
      subst x
      exact horigin (by simpa using h)
    exact ⟨hx, hy, hsum⟩
  have hmap_add : ∀ P Q : W.Point, f (P + Q) = f P * f Q := by
    intro P Q
    cases P with
    | zero =>
      cases Q with
      | zero => change f (WeierstrassCurve.Affine.Point.add .zero .zero) = _; simp [WeierstrassCurve.Affine.Point.add, f]
      | some x y h =>
        change f (WeierstrassCurve.Affine.Point.add .zero (.some x y h)) = _
        simp [WeierstrassCurve.Affine.Point.add, f]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => change f (WeierstrassCurve.Affine.Point.add (.some x₁ y₁ h₁) .zero) = _; simp [WeierstrassCurve.Affine.Point.add, f]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
        · rcases hxy with ⟨rfl, hneg⟩
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg]
          change 1 = (y₁ / (x₁ + y₁)) * (y₂ / (x₁ + y₂))
          have p := hparam x₁ y₂ h₂
          have hneg' : y₁ = -y₂ - x₁ := by simpa [W] using hneg
          rw [hneg']
          field_simp [p.2.1, p.2.2]
          <;> ring
        · by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
            have hy' := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
            subst x₂
            subst y₂
            have htan : y₁ ≠ W.negY x₁ y₁ := by
              intro h
              apply hxy
              exact ⟨rfl, h⟩
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne htan]
            change W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁) /
              (W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) +
                W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁)) =
              (y₁ / (x₁ + y₁)) * (y₁ / (x₁ + y₁))
            have hp := hparam x₁ y₁ h₁
            have hden : 2 * y₁ + x₁ ≠ 0 := by
              intro h
              apply htan
              simp [W, WeierstrassCurve.Affine.negY]
              linear_combination h
            let t := y₁ / x₁
            have ht0 : t ≠ 0 := div_ne_zero hp.2.1 hp.1
            have hyval : y₁ = t * x₁ := by
              dsimp [t]
              field_simp [hp.1]
            have hxt : x₁ = t ^ 2 + t := by
              have heq := (W.equation_iff x₁ y₁).mp h₁.1
              rw [hyval] at heq
              have hfact : x₁ ^ 2 * (t ^ 2 + t) = x₁ ^ 3 := by
                calc
                  x₁ ^ 2 * (t ^ 2 + t) = (t * x₁) ^ 2 + x₁ * (t * x₁) := by ring
                  _ = x₁ ^ 3 := by simpa [W] using heq
              apply mul_left_cancel₀ (pow_ne_zero 2 hp.1)
              calc
                x₁ ^ 2 * x₁ = x₁ ^ 3 := by ring
                _ = x₁ ^ 2 * (t ^ 2 + t) := hfact.symm
            have hyt : y₁ = t ^ 2 * (t + 1) := by
              rw [hyval, hxt]
              ring
            have hsumt : x₁ + y₁ = t * (t + 1) ^ 2 := by
              rw [hxt, hyt]
              ring
            have htplus : t + 1 ≠ 0 := by
              intro h
              apply hp.2.2
              rw [hsumt, h]
              ring
            have hdenT : 2 * y₁ + x₁ = t * (t + 1) * (2 * t + 1) := by
              rw [hxt, hyt]
              ring
            have htden : 2 * t + 1 ≠ 0 := by
              intro h
              apply hden
              rw [hdenT, h]
              ring
            have htden' : t * 2 + 1 ≠ 0 := by
              have heq : t * 2 + 1 = 2 * t + 1 := by ring
              simpa [heq] using htden
            have hxplusy : t ^ 2 * (1 + 2 * t + t ^ 2) =
                t ^ 2 * (t + 1) ^ 2 := by ring
            have hslopeT : W.slope x₁ x₁ y₁ y₁ = t * (3 * t + 2) / (2 * t + 1) := by
              rw [W.slope_of_Y_ne rfl htan]
              simp only [W, WeierstrassCurve.Affine.negY]
              rw [hxt, hyt]
              have hnum : 3 * (t ^ 2 + t) ^ 2 - t ^ 2 * (t + 1) =
                  t ^ 2 * (t + 1) * (3 * t + 2) := by ring
              have hdenom : t ^ 2 * (t + 1) - (-(t ^ 2 * (t + 1)) - (t ^ 2 + t) - 0) =
                  t * (t + 1) * (2 * t + 1) := by ring
              simp only [mul_zero, zero_mul, add_zero, one_mul]
              rw [hnum, hdenom]
              field_simp [htplus, ht0, htden]
              <;> ring
            have hx3 : W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) =
                t ^ 2 * (t + 1) ^ 2 / (2 * t + 1) ^ 2 := by
              simp only [WeierstrassCurve.Affine.addX, W]
              rw [hslopeT, hxt]
              simp only [one_mul, sub_zero]
              field_simp [htden']
              <;> ring
            have hy3 : W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁) =
                t ^ 4 * (t + 1) ^ 2 / (2 * t + 1) ^ 3 := by
              simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, W,
                WeierstrassCurve.Affine.negY]
              rw [hslopeT, hxt, hyt]
              field_simp [htden']
              <;> ring
            rw [hx3, hy3]
            have hsum3 : t ^ 2 * (t + 1) ^ 2 / (2 * t + 1) ^ 2 +
                t ^ 4 * (t + 1) ^ 2 / (2 * t + 1) ^ 3 =
                t ^ 2 * (t + 1) ^ 4 / (2 * t + 1) ^ 3 := by
              field_simp [htden]
              <;> ring
            rw [hsum3, hyt, hxt]
            rw [show t ^ 2 + t + t ^ 2 * (t + 1) = t * (t + 1) ^ 2 by ring]
            field_simp [ht0, htplus, htden]
            <;> ring
          · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
            change W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) /
              (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
                W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) =
              (y₁ / (x₁ + y₁)) * (y₂ / (x₂ + y₂))
            have p₁ := hparam x₁ y₁ h₁
            have p₂ := hparam x₂ y₂ h₂
            let t₁ := y₁ / x₁
            let t₂ := y₂ / x₂
            have ht₁ : t₁ ≠ 0 := div_ne_zero p₁.2.1 p₁.1
            have ht₂ : t₂ ≠ 0 := div_ne_zero p₂.2.1 p₂.1
            have hy₁ : y₁ = t₁ * x₁ := by dsimp [t₁]; field_simp [p₁.1]
            have hy₂ : y₂ = t₂ * x₂ := by dsimp [t₂]; field_simp [p₂.1]
            have hx₁ : x₁ = t₁ ^ 2 + t₁ := by
              have heq := (W.equation_iff x₁ y₁).mp h₁.1
              rw [hy₁] at heq
              have hf : x₁ ^ 2 * (t₁ ^ 2 + t₁) = x₁ ^ 3 := by
                calc
                  x₁ ^ 2 * (t₁ ^ 2 + t₁) = (t₁ * x₁) ^ 2 + x₁ * (t₁ * x₁) := by ring
                  _ = x₁ ^ 3 := by simpa [W] using heq
              apply mul_left_cancel₀ (pow_ne_zero 2 p₁.1)
              calc
                x₁ ^ 2 * x₁ = x₁ ^ 3 := by ring
                _ = x₁ ^ 2 * (t₁ ^ 2 + t₁) := hf.symm
            have hx₂ : x₂ = t₂ ^ 2 + t₂ := by
              have heq := (W.equation_iff x₂ y₂).mp h₂.1
              rw [hy₂] at heq
              have hf : x₂ ^ 2 * (t₂ ^ 2 + t₂) = x₂ ^ 3 := by
                calc
                  x₂ ^ 2 * (t₂ ^ 2 + t₂) = (t₂ * x₂) ^ 2 + x₂ * (t₂ * x₂) := by ring
                  _ = x₂ ^ 3 := by simpa [W] using heq
              apply mul_left_cancel₀ (pow_ne_zero 2 p₂.1)
              calc
                x₂ ^ 2 * x₂ = x₂ ^ 3 := by ring
                _ = x₂ ^ 2 * (t₂ ^ 2 + t₂) := hf.symm
            have hyv₁ : y₁ = t₁ ^ 2 * (t₁ + 1) := by rw [hy₁, hx₁]; ring
            have hyv₂ : y₂ = t₂ ^ 2 * (t₂ + 1) := by rw [hy₂, hx₂]; ring
            let s := t₁ + t₂ + 1
            have hxdiff : x₁ - x₂ = (t₁ - t₂) * s := by rw [hx₁, hx₂]; dsimp [s]; ring
            have hdiff : t₁ - t₂ ≠ 0 := by
              intro heq
              apply hx
              rw [hx₁, hx₂, sub_eq_zero.mp heq]
            have hs : s ≠ 0 := by
              have hdiffx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              rw [hxdiff] at hdiffx
              exact (mul_ne_zero_iff.mp hdiffx).2
            have hnum : y₁ - y₂ = (t₁ - t₂) *
                (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + t₁ + t₂) := by
              rw [hyv₁, hyv₂]
              ring
            have hsl : W.slope x₁ x₂ y₁ y₂ =
                (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + t₁ + t₂) / s := by
              rw [W.slope_of_X_ne hx, hnum, hxdiff]
              field_simp [hdiff, hs]
            have hsum₁ : x₁ + y₁ = t₁ * (t₁ + 1) ^ 2 := by rw [hx₁, hyv₁]; ring
            have hsum₂ : x₂ + y₂ = t₂ * (t₂ + 1) ^ 2 := by rw [hx₂, hyv₂]; ring
            have ht₁p : t₁ + 1 ≠ 0 := by
              intro h
              apply p₁.2.2
              rw [hsum₁, h]
              ring
            have ht₂p : t₂ + 1 ≠ 0 := by
              intro h
              apply p₂.2.2
              rw [hsum₂, h]
              ring
            let T := t₁ * t₂ / s
            have hX3 : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = T ^ 2 + T := by
              simp only [WeierstrassCurve.Affine.addX, W]
              rw [hsl, hx₁, hx₂]
              dsimp [T]
              field_simp [hs]
              <;> ring
            have hY3 : W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = T ^ 2 * (T + 1) := by
              simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, W, WeierstrassCurve.Affine.negY]
              rw [hsl, hx₁, hx₂, hyv₁]
              dsimp [T]
              field_simp [hs]
              <;> ring
            rw [hX3, hY3]
            have hTplus : T + 1 = (t₁ + 1) * (t₂ + 1) / s := by
              dsimp [T]
              calc
                t₁ * t₂ / s + 1 = (s + t₁ * t₂) / s := by field_simp [hs]; ring
                _ = (t₁ + 1) * (t₂ + 1) / s := by congr 1; dsimp [s]; ring
            have hTp : T + 1 ≠ 0 := by
              rw [hTplus]
              exact div_ne_zero (mul_ne_zero ht₁p ht₂p) hs
            have hresult : T / (T + 1) =
                (t₁ / (t₁ + 1)) * (t₂ / (t₂ + 1)) := by
              rw [hTplus]
              dsimp [T]
              field_simp [hs, ht₁p, ht₂p]
              <;> ring
            have hquot : T ^ 2 * (T + 1) / (T ^ 2 + T + T ^ 2 * (T + 1)) =
                T / (T + 1) := by
              have hTp' : 1 + T ≠ 0 := by simpa [add_comm] using hTp
              field_simp [hTp, hTp']
              <;> ring
            rw [hquot, hresult, hyv₁, hyv₂, hx₁, hx₂]
            rw [show t₁ ^ 2 + t₁ + t₁ ^ 2 * (t₁ + 1) = t₁ * (t₁ + 1) ^ 2 by ring]
            rw [show t₂ ^ 2 + t₂ + t₂ ^ 2 * (t₂ + 1) = t₂ * (t₂ + 1) ^ 2 by ring]
            field_simp [ht₁p, ht₂p, ht₁, ht₂]
            <;> ring
  have hf_ne : ∀ P : W.Point, f P ≠ 0 := by
    intro P
    cases P with
    | zero => simp [f]
    | some x y h =>
      have p := hparam x y h
      simp only [f]
      exact div_ne_zero p.2.1 p.2.2
  let fu : W.Point → Fˣ := fun P => Units.mk0 (f P) (hf_ne P)
  have hmap_add_units : ∀ P Q : W.Point, fu (P + Q) = fu P * fu Q := by
    intro P Q
    apply Units.ext
    exact hmap_add P Q
  have hsurj : Function.Surjective fu := by
    intro q
    by_cases hq : (q : F) = 1
    · refine ⟨.zero, ?_⟩
      apply Units.ext
      simp [fu, f, hq]
    · let t : F := (q : F) / (1 - (q : F))
      have hq0 : (q : F) ≠ 0 := q.ne_zero
      have ht0 : t ≠ 0 := div_ne_zero hq0 (sub_ne_zero.mpr (Ne.symm hq))
      have ht1 : t + 1 ≠ 0 := by
        dsimp [t]
        have hden : 1 - (q : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
        have heq : (q : F) / (1 - (q : F)) + 1 = (1 - (q : F))⁻¹ := by
          field_simp [hden]
          ring
        rw [heq]
        exact inv_ne_zero hden
      have hns : W.Nonsingular (t ^ 2 + t) (t ^ 2 * (t + 1)) := by
        rw [W.nonsingular_iff']
        constructor
        · rw [W.equation_iff]
          simp only [W]
          ring
        · have hderx : (t ^ 2 * (t + 1)) - 3 * (t ^ 2 + t) ^ 2 =
              -(t ^ 2 * (t + 1) * (3 * t + 2)) := by ring
          have hdery : 2 * (t ^ 2 * (t + 1)) + (t ^ 2 + t) =
              t * (t + 1) * (2 * t + 1) := by ring
          have hnonzero : t ^ 2 * (t + 1) * (3 * t + 2) ≠ 0 ∨
              t * (t + 1) * (2 * t + 1) ≠ 0 := by
            by_cases h3 : 3 * t + 2 = 0
            · right
              apply mul_ne_zero (mul_ne_zero ht0 ht1)
              intro h2
              have hfalse : (1 : F) = 0 := by linear_combination 2 * h3 - 3 * h2
              exact one_ne_zero hfalse
            · left
              exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) ht1) h3
          simp only [W, one_mul, zero_mul, mul_zero, add_zero]
          change (t ^ 2 * (t + 1) - 3 * (t ^ 2 + t) ^ 2 ≠ 0) ∨
            (2 * (t ^ 2 * (t + 1)) + (t ^ 2 + t) ≠ 0)
          rw [hderx, hdery]
          rcases hnonzero with h | h
          · exact Or.inl (neg_ne_zero.mpr h)
          · exact Or.inr h
      refine ⟨.some _ _ hns, ?_⟩
      apply Units.ext
      dsimp [fu, f, t]
      have hden : 1 - (q : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      field_simp [ht0, ht1, hq0, hden]
      <;> ring
  have hcoords : ∀ x y, W.Nonsingular x y →
      let t := y / x
      x = t ^ 2 + t ∧ y = t ^ 2 * (t + 1) ∧ t + 1 ≠ 0 := by
    intro x y h
    have p := hparam x y h
    let t : F := y / x
    have hy : y = t * x := by dsimp [t]; field_simp [p.1]
    have heq := (W.equation_iff x y).mp h.1
    rw [hy] at heq
    have hf : x ^ 2 * (t ^ 2 + t) = x ^ 3 := by
      calc
        x ^ 2 * (t ^ 2 + t) = (t * x) ^ 2 + x * (t * x) := by ring
        _ = x ^ 3 := by simpa [W] using heq
    have hx : x = t ^ 2 + t := by
      apply mul_left_cancel₀ (pow_ne_zero 2 p.1)
      calc
        x ^ 2 * x = x ^ 3 := by ring
        _ = x ^ 2 * (t ^ 2 + t) := hf.symm
    have hy' : y = t ^ 2 * (t + 1) := by rw [hy, hx]; ring
    have hplus : t + 1 ≠ 0 := by
      intro hplus
      apply p.2.2
      rw [hx, hy', hplus]
      have ht : t = -1 := by
        rw [add_comm] at hplus
        exact eq_neg_of_add_eq_zero_right hplus
      rw [ht]
      ring
    exact ⟨hx, hy', hplus⟩
  have hinj : Function.Injective f := by
    intro P Q heq
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
        have p := hparam x y h
        have hval : y / (x + y) = 1 := by simpa [f] using heq.symm
        have hcancel : y = x + y := (div_eq_one_iff_eq p.2.2).mp hval
        have hx : x = 0 := by
          have hh : y + 0 = y + x := by
            calc
              y + 0 = y := add_zero _
              _ = x + y := hcancel
              _ = y + x := add_comm _ _
          have hh' := add_left_cancel hh
          exact hh'.symm
        exact (p.1 hx).elim
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        have p := hparam x₁ y₁ h₁
        have hval : y₁ / (x₁ + y₁) = 1 := by simpa [f] using heq
        have hcancel : y₁ = x₁ + y₁ := (div_eq_one_iff_eq p.2.2).mp hval
        have hx : x₁ = 0 := by
          have hh : y₁ + 0 = y₁ + x₁ := by
            calc
              y₁ + 0 = y₁ := add_zero _
              _ = x₁ + y₁ := hcancel
              _ = y₁ + x₁ := add_comm _ _
          have hh' := add_left_cancel hh
          exact hh'.symm
        exact (p.1 hx).elim
      | some x₂ y₂ h₂ =>
        have p₁ := hparam x₁ y₁ h₁
        have p₂ := hparam x₂ y₂ h₂
        have hratio : y₁ / (x₁ + y₁) = y₂ / (x₂ + y₂) := by simpa [f] using heq
        let t₁ : F := y₁ / x₁
        let t₂ : F := y₂ / x₂
        have c₁ := hcoords x₁ y₁ h₁
        have c₂ := hcoords x₂ y₂ h₂
        change x₁ = t₁ ^ 2 + t₁ ∧ y₁ = t₁ ^ 2 * (t₁ + 1) ∧ t₁ + 1 ≠ 0 at c₁
        change x₂ = t₂ ^ 2 + t₂ ∧ y₂ = t₂ ^ 2 * (t₂ + 1) ∧ t₂ + 1 ≠ 0 at c₂
        have hval₁ : y₁ / (x₁ + y₁) = t₁ / (t₁ + 1) := by
          have ht₁ : t₁ ≠ 0 := by
            dsimp [t₁]
            exact div_ne_zero p₁.2.1 p₁.1
          have hsum : x₁ + y₁ = t₁ * (t₁ + 1) ^ 2 := by
            rw [c₁.1, c₁.2.1]
            ring
          rw [hsum, c₁.2.1]
          have ht₁' : 1 + t₁ ≠ 0 := by simpa [add_comm] using c₁.2.2
          field_simp [ht₁, ht₁', c₁.2.2]
          <;> ring
        have hval₂ : y₂ / (x₂ + y₂) = t₂ / (t₂ + 1) := by
          have ht₂ : t₂ ≠ 0 := by
            dsimp [t₂]
            exact div_ne_zero p₂.2.1 p₂.1
          have hsum : x₂ + y₂ = t₂ * (t₂ + 1) ^ 2 := by
            rw [c₂.1, c₂.2.1]
            ring
          rw [hsum, c₂.2.1]
          have ht₂' : 1 + t₂ ≠ 0 := by simpa [add_comm] using c₂.2.2
          field_simp [ht₂, ht₂', c₂.2.2]
          <;> ring
        have ht : t₁ = t₂ := by
          have hcross := (div_eq_div_iff c₁.2.2 c₂.2.2).mp (hval₁.symm.trans (hratio.trans hval₂))
          linear_combination hcross
        have hx : x₁ = x₂ := by
          calc
            x₁ = t₁ ^ 2 + t₁ := c₁.1
            _ = t₂ ^ 2 + t₂ := by rw [ht]
            _ = x₂ := c₂.1.symm
        have hy : y₁ = y₂ := by
          calc
            y₁ = t₁ ^ 2 * (t₁ + 1) := c₁.2.1
            _ = t₂ ^ 2 * (t₂ + 1) := by rw [ht]
            _ = y₂ := c₂.2.1.symm
        subst x₂
        subst y₂
        congr 1
  have hinju : Function.Injective fu := by
    intro P Q h
    apply hinj
    exact Units.ext_iff.mp h
  let phi : W.Point →+ Additive Fˣ := {
    toFun := fun P => Additive.ofMul (fu P)
    map_zero' := by
      change fu 0 = 1
      apply Units.ext
      rfl
    map_add' := by
      intro P Q
      exact hmap_add_units P Q
  }
  have hbij : Function.Bijective phi := by
    constructor
    · intro P Q h
      exact hinju h
    · intro q
      rcases hsurj (Additive.toMul q) with ⟨P, hP⟩
      exact ⟨P, hP⟩
  let e : W.Point ≃+ Additive Fˣ := AddEquiv.ofBijective phi hbij
  exact e

#check @nodalAddEquiv
#check WeierstrassCurve.mk
#check WeierstrassCurve.toAffine

end GTM106Arith_Ch7_P196.GTM106.NumberTheoryBenchmark.Ch7
end

/- Exact integrated dependency: CandidateComplete.lean; SHA256 1b6ab3252c621951f08fc7d43740d82ca44ca6765c61121e138a31058accec21; source .workspace/remaining-20261027/scratch/f-generator/NT0186/. -/
section
/- @problem
id:          NT-0186
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P196
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P196.lean
status:      in-review
targets:     prop_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/196
upstream:
reviewed_by:
defects:
-/

namespace GTM106Arith_Ch7_P196


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch7

open scoped Classical
open ValuativeRel

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [uK : UniformSpace K]
  [uaddK : IsUniformAddGroup K] [cdK : LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [pfK : PerfectField K] [pfk : PerfectField 𝓀[K]]

/-- A Weierstrass equation over `K` has **integral coefficients** if all `aᵢ ∈ 𝒪[K]`,
i.e. `v aᵢ ≤ 1` for the genuine `v`-adic valuation `v = ValuativeRel.valuation K`. -/
def IsIntegral (W : WeierstrassCurve K) : Prop :=
  valuation K W.a₁ ≤ 1 ∧ valuation K W.a₂ ≤ 1 ∧ valuation K W.a₃ ≤ 1 ∧
    valuation K W.a₄ ≤ 1 ∧ valuation K W.a₆ ≤ 1

/-- (VII.1) Definition.  `W` is a **minimal Weierstrass equation** at `v` if it is integral and
no integral model isomorphic to `W` over `K` has strictly smaller `v Δ`.  Because Mathlib's
`v = ValuativeRel.valuation K` is *multiplicative* (`v x = q^{-(ord x)}`), "minimizing the
additive order of `Δ`" becomes "maximizing the multiplicative `v Δ`", i.e. every integral model
`C • W` has `v (C • W).Δ ≤ v W.Δ`. -/
def IsMinimal (W : WeierstrassCurve K) : Prop :=
  IsIntegral K W ∧
    ∀ C : WeierstrassCurve.VariableChange K,
      IsIntegral K (C • W) → valuation K (C • W).Δ ≤ valuation K W.Δ

/-- The integral Weierstrass model `W` viewed as a genuine curve over the ring of integers
`𝒪[K]`, when its coefficients are integral: each coefficient is the element of `𝒪[K]` witnessed
by the integrality hypothesis (`v aᵢ ≤ 1 ↔ aᵢ ∈ 𝒪[K]` via `Valuation.mem_integer_iff`). -/
def integralModel (W : WeierstrassCurve K) (hW : IsIntegral K W) :
    WeierstrassCurve ↥𝒪[K] where
  a₁ := ⟨W.a₁, (Valuation.mem_integer_iff _ _).mpr hW.1⟩
  a₂ := ⟨W.a₂, (Valuation.mem_integer_iff _ _).mpr hW.2.1⟩
  a₃ := ⟨W.a₃, (Valuation.mem_integer_iff _ _).mpr hW.2.2.1⟩
  a₄ := ⟨W.a₄, (Valuation.mem_integer_iff _ _).mpr hW.2.2.2.1⟩
  a₆ := ⟨W.a₆, (Valuation.mem_integer_iff _ _).mpr hW.2.2.2.2⟩

/-- (VII.2) Definition.  `Ẽ/k`, the **reduction of `E` modulo `π`**: the genuine integral model
over `𝒪[K]` pushed through the genuine residue map `IsLocalRing.residue 𝒪[K] : 𝒪[K] → 𝓀[K]`.
This is `WeierstrassCurve.map` applied to the residue ring homomorphism — no shell. -/
noncomputable def reduce (W : WeierstrassCurve K) (hW : IsIntegral K W) :
    WeierstrassCurve 𝓀[K] :=
  (integralModel K W hW).map (IsLocalRing.residue ↥𝒪[K])

/-! ## Geometric singularities of the actual reduced cubic
For a Weierstrass cubic the point at infinity is smooth. At a singular
affine point (x,y), translation to that point gives tangent cone
Y² + a₁XY - (3x+a₂)X². It is nodal when this cone has two distinct
linear factors over the algebraic closure and cuspidal when it is the
square of one line. Its coefficient of Y² is one, so every tangent is
of the form Y = tX; no vertical tangent is lost by the slope encoding. -/

/-- An actual singular point, including its equation and both derivatives. -/
def IsSingularPoint {κ : Type u} [Field κ] (E : WeierstrassCurve κ)
    (x y : κ) : Prop :=
  E.toAffine.Equation x y ∧
    E.a₁ * y - (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄) = 0 ∧
    2 * y + E.a₁ * x + E.a₃ = 0

/-- The tangent cone at a singular affine point has two distinct lines.
The two equations assert its factorization as (Y-t₁X)(Y-t₂X). -/
def HasNode {κ : Type u} [Field κ] (E : WeierstrassCurve κ) : Prop :=
  ∃ x y : κ, IsSingularPoint E x y ∧
    ∃ t₁ t₂ : κ, t₁ ≠ t₂ ∧
      -(t₁ + t₂) = E.a₁ ∧ t₁ * t₂ = -(3 * x + E.a₂)

/-- The tangent cone at a singular affine point is a double line.
For an irreducible Weierstrass cubic this is precisely a cusp. -/
def HasCusp {κ : Type u} [Field κ] (E : WeierstrassCurve κ) : Prop :=
  ∃ x y : κ, IsSingularPoint E x y ∧
    ∃ t : κ, -(2 * t) = E.a₁ ∧ t ^ 2 = -(3 * x + E.a₂)

/-- Geometric smoothness, testing all affine points over the closure.
The unique point at infinity of a Weierstrass equation is always smooth. -/
def IsGeometricallySmooth {κ : Type u} [Field κ]
    (E : WeierstrassCurve κ) : Prop :=
  ∀ x y : κ, E.toAffine.Equation x y → E.toAffine.Nonsingular x y

/-- Silverman III.1.4(a)(i), printed p45: over an algebraically closed
field a Weierstrass cubic is nonsingular iff its discriminant is nonzero.
The unique point at infinity is always nonsingular, so the actual affine
equation/nonsingularity test covers all possible singular points. -/
theorem smooth_iff_discriminant_ne_zero
    {F : Type*} [Field F] [IsAlgClosed F] (E : WeierstrassCurve F) :
    IsGeometricallySmooth E ↔ E.Δ ≠ 0 := by
  classical
  constructor
  · intro hs hΔ
    have hsing : ∃ x y : F, E.toAffine.Equation x y ∧
        E.a₁ * y - (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄) = 0 ∧
        2 * y + E.a₁ * x + E.a₃ = 0 := by
      by_cases h2 : (2 : F) = 0
      · letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr h2
        have h3c : (3 : F) = 1 := by linear_combination h2
        have h4c : (4 : F) = 0 := by linear_combination 2 * h2
        have h8c : (8 : F) = 0 := by linear_combination 4 * h2
        have h9c : (9 : F) = 1 := by linear_combination 4 * h2
        have h27c : (27 : F) = 1 := by linear_combination 13 * h2
        by_cases h1 : E.a₁ = 0
        · have h3 : E.a₃ = 0 := by
            have hd := hΔ
            simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
              WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h4c, h8c, h9c, h27c] at hd
            exact hd
          obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq E.a₄ (by decide : 0 < 2)
          obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
            (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) (by decide : 0 < 2)
          refine ⟨x, y, ?_, ?_, ?_⟩
          · rw [WeierstrassCurve.Affine.equation_iff]
            simpa [h1, h3] using hy
          · simp [h1, h2, h3c, hx]
            linear_combination -h2 * E.a₄
          · simp [h1, h2, h3]
        · refine ⟨E.a₃ / E.a₁,
            ((E.a₃ / E.a₁) ^ 2 + E.a₄) / E.a₁, ?_, ?_, ?_⟩
          · rw [WeierstrassCurve.Affine.equation_iff]
            have hd := hΔ
            simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
              WeierstrassCurve.b₆, WeierstrassCurve.b₈,
              h2, h4c, h8c, h9c, h27c, zero_mul, mul_zero, add_zero, zero_add, one_mul] at hd
            field_simp
            linear_combination (norm := ring_nf) -hd
            simp only [h2, mul_zero, sub_zero, zero_add, add_zero]

          · simp only [h2, h3c, zero_mul, add_zero]
            field_simp
            ring
          · simp only [h2, zero_mul, zero_add]
            field_simp
            linear_combination h2 * E.a₃
      · have h4 : (4 : F) ≠ 0 := by
          have heq : (4 : F) = 2 * 2 := by ring
          rw [heq]
          exact mul_ne_zero h2 h2
        let C : Cubic F := ⟨4, E.b₂, 2 * E.b₄, E.b₆⟩
        have hc4 : C.a ≠ 0 := h4
        have hsplit : (C.toPoly.map (RingHom.id F)).Splits := IsAlgClosed.splits _
        obtain ⟨r, s, t, hroots⟩ := (Cubic.splits_iff_roots_eq_three hc4).mp hsplit
        have hb := Cubic.b_eq_three_roots hc4 hroots
        have hc := Cubic.c_eq_three_roots hc4 hroots
        have hd := Cubic.d_eq_three_roots hc4 hroots
        simp only [RingHom.id_apply] at hb hc hd
        change E.b₂ = 4 * -(r + s + t) at hb
        change 2 * E.b₄ = 4 * (r * s + r * t + s * t) at hc
        change E.b₆ = 4 * -(r * s * t) at hd
        have hdisc : C.discr = 0 := by
          dsimp only [C, Cubic.discr]
          dsimp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hΔ ⊢
          linear_combination 16 * hΔ
        have heq : r = s ∨ r = t ∨ s = t := by
          by_contra hne
          push Not at hne
          exact ((Cubic.discr_ne_zero_iff_roots_ne hc4 hroots).mpr hne) hdisc
        have hdouble : ∃ x z : F,
            E.b₂ = -4 * (2 * x + z) ∧
            2 * E.b₄ = 4 * (x ^ 2 + 2 * x * z) ∧
            E.b₆ = -4 * x ^ 2 * z := by
          rcases heq with hrs | hrt | hst
          · subst s
            refine ⟨r, t, ?_, ?_, ?_⟩
            · linear_combination hb
            · linear_combination hc
            · linear_combination hd
          · subst t
            refine ⟨r, s, ?_, ?_, ?_⟩
            · linear_combination hb
            · linear_combination hc
            · linear_combination hd
          · subst t
            refine ⟨s, r, ?_, ?_, ?_⟩
            · linear_combination hb
            · linear_combination hc
            · linear_combination hd
        obtain ⟨x, z, hb, hc, hd⟩ := hdouble
        have hroot : 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 := by
          linear_combination x ^ 2 * hb + x * hc + hd
        have hderiv : 12 * x ^ 2 + 2 * E.b₂ * x + 2 * E.b₄ = 0 := by
          linear_combination 2 * x * hb + hc
        refine ⟨x, -(E.a₁ * x + E.a₃) / 2, ?_, ?_, ?_⟩
        · rw [WeierstrassCurve.Affine.equation_iff]
          field_simp
          dsimp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hroot
          linear_combination -hroot
        · field_simp
          dsimp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hderiv
          apply (mul_left_cancel₀ h2)
          linear_combination -hderiv
        · field_simp
          ring
    obtain ⟨x, y, hxy, hx, hy⟩ := hsing
    have hn := (WeierstrassCurve.Affine.nonsingular_iff' x y).mp (hs x y hxy)
    exact hn.2.elim (fun h => h hx) (fun h => h hy)
  · intro hΔ x y hxy
    exact (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hxy


/-- At a genuine singular point, c4 is the square of the discriminant
of its tangent cone Y²+a₁XY-(3x+a₂)X². Auxiliary algebraic identity
for the node/cusp criteria of Silverman III.1.4 and VII.5.1.
No restriction on residue/field characteristic is imposed. -/
theorem c4_eq_tangent_discriminant_sq
    {F : Type*} [Field F] (E : WeierstrassCurve F)
    (x y : F) (hxy : IsSingularPoint E x y) :
    E.c₄ = (E.a₁ ^ 2 + 4 * (3 * x + E.a₂)) ^ 2 := by
  rcases hxy with ⟨heq, hx, hy⟩
  dsimp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  linear_combination 48 * hx - 24 * E.a₁ * hy


include uK uaddK cdK pfK pfk

/-- (VII.5.1) All three valuation classifications and both actual
nonsingular-point group isomorphisms. Good/node/cusp are geometric
properties of the residue cubic, never supplied classification axioms.
The point group is Mathlib's actual chord–tangent group, which is defined
for singular as well as smooth Weierstrass equations. -/
theorem prop_5_1 (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : IsIntegral K W) (hmin : IsMinimal K W)
    (kbar : Type u) [Field kbar] [Algebra 𝓀[K] kbar] [IsAlgClosed kbar]
    [Algebra.IsAlgebraic 𝓀[K] kbar] [DecidableEq kbar] :
    let Ebar := (reduce K W hW).map (algebraMap 𝓀[K] kbar)
    ((IsGeometricallySmooth Ebar ↔ valuation K W.Δ = 1) ∧
      (valuation K W.Δ = 1 → (reduce K W hW).IsElliptic)) ∧
    ((HasNode Ebar ↔ valuation K W.Δ < 1 ∧ valuation K W.c₄ = 1) ∧
      (HasNode Ebar → Nonempty (Ebar.toAffine.Point ≃+ Additive kbarˣ))) ∧
    ((HasCusp Ebar ↔ valuation K W.Δ < 1 ∧ valuation K W.c₄ < 1) ∧
      (HasCusp Ebar → Nonempty (Ebar.toAffine.Point ≃+ kbar))) := by
  have hchange : ∀ (E : WeierstrassCurve kbar) (D : WeierstrassCurve.VariableChange kbar),
      (D • E).toAffine.Point ≃+ E.toAffine.Point := by
    intro E D
    classical
    let u : kbar := D.u
    have hu : u ≠ 0 := D.u.ne_zero
    have hequation : ∀ x y : kbar,
        (D • E).toAffine.Equation x y ↔
        E.toAffine.Equation (u ^ 2 * x + D.r)
          (u ^ 3 * y + u ^ 2 * D.s * x + D.t) := by
      intro x y
      simp only [WeierstrassCurve.Affine.equation_iff,
        WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆]
      have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
      rw [hi]
      constructor
      · intro h
        field_simp [hu] at h
        linear_combination h
      · intro h
        field_simp [hu]
        linear_combination h
    have hns : ∀ x y : kbar,
        (D • E).toAffine.Nonsingular x y ↔
        E.toAffine.Nonsingular (u ^ 2 * x + D.r)
          (u ^ 3 * y + u ^ 2 * D.s * x + D.t) := by
      intro x y
      rw [WeierstrassCurve.Affine.nonsingular_iff',
        WeierstrassCurve.Affine.nonsingular_iff', hequation]
      apply and_congr_right
      intro heq
      let dx := (D • E).a₁ * y - (3 * x ^ 2 + 2 * (D • E).a₂ * x + (D • E).a₄)
      let dy := 2 * y + (D • E).a₁ * x + (D • E).a₃
      have hdx : E.a₁ * (u ^ 3 * y + u ^ 2 * D.s * x + D.t) -
          (3 * (u ^ 2 * x + D.r) ^ 2 + 2 * E.a₂ * (u ^ 2 * x + D.r) + E.a₄) =
          u ^ 4 * dx - D.s * u ^ 3 * dy := by
        dsimp [dx, dy]
        simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄]
        have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
        rw [hi]
        field_simp [hu]
        ring
      have hdy : 2 * (u ^ 3 * y + u ^ 2 * D.s * x + D.t) +
          E.a₁ * (u ^ 2 * x + D.r) + E.a₃ = u ^ 3 * dy := by
        dsimp [dy]
        simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃]
        have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
        rw [hi]
        field_simp [hu]
        ring
      rw [hdx, hdy]
      change (dx ≠ 0 ∨ dy ≠ 0) ↔ (u ^ 4 * dx - D.s * u ^ 3 * dy ≠ 0 ∨ u ^ 3 * dy ≠ 0)
      constructor
      · intro h
        by_cases hy : dy = 0
        · left
          rw [hy]
          simpa using mul_ne_zero (pow_ne_zero 4 hu) (h.resolve_right (not_not.mpr hy))
        · right
          exact mul_ne_zero (pow_ne_zero 3 hu) hy
      · intro h
        by_cases hy : dy = 0
        · left
          intro hx
          rcases h with h | h <;> simp [hx, hy] at h
        · exact Or.inr hy
    have hxy : ∀ x y : kbar,
        u ^ 2 * ((x - D.r) / u ^ 2) + D.r = x ∧
        u ^ 3 * ((y - D.t - D.s * (x - D.r)) / u ^ 3) +
          u ^ 2 * D.s * ((x - D.r) / u ^ 2) + D.t = y := by
      intro x y
      constructor <;> field_simp [hu] <;> ring
    let forward : (D • E).toAffine.Point → E.toAffine.Point := fun P => match P with
      | .zero => .zero
      | .some x y h => .some _ _ ((hns x y).mp h)
    let backward : E.toAffine.Point → (D • E).toAffine.Point := fun P => match P with
      | .zero => .zero
      | .some x y h => .some ((x - D.r) / u ^ 2)
          ((y - D.t - D.s * (x - D.r)) / u ^ 3) (by
            apply (hns _ _).mpr
            rw [(hxy x y).1, (hxy x y).2]
            exact h)
    have hright : Function.RightInverse backward forward := by
      intro P
      cases P with
      | zero => rfl
      | some x y h =>
        dsimp [forward, backward]
        simp only [(hxy x y).1, (hxy x y).2]
    have hleft : Function.LeftInverse backward forward := by
      intro P
      cases P with
      | zero => rfl
      | some x y h =>
        have hx : (u ^ 2 * x + D.r - D.r) / u ^ 2 = x := by field_simp [hu]; ring
        have hy : (u ^ 3 * y + u ^ 2 * D.s * x + D.t - D.t -
            D.s * (u ^ 2 * x + D.r - D.r)) / u ^ 3 = y := by
          field_simp [hu]
          ring
        dsimp [forward, backward]
        simp only [hx, hy]
    let e : (D • E).toAffine.Point ≃ E.toAffine.Point :=
      ⟨forward, backward, hleft, hright⟩
    have haddX : ∀ x₁ x₂ l : kbar,
        E.toAffine.addX (u ^ 2 * x₁ + D.r) (u ^ 2 * x₂ + D.r) (u * l + D.s) =
          u ^ 2 * (D • E).toAffine.addX x₁ x₂ l + D.r := by
      intro x₁ x₂ l
      simp only [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂]
      have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
      rw [hi]
      field_simp [hu]
      ring
    have haddY : ∀ x₁ x₂ y₁ l : kbar,
        E.toAffine.addY (u ^ 2 * x₁ + D.r) (u ^ 2 * x₂ + D.r)
          (u ^ 3 * y₁ + u ^ 2 * D.s * x₁ + D.t) (u * l + D.s) =
          u ^ 3 * (D • E).toAffine.addY x₁ x₂ y₁ l +
            u ^ 2 * D.s * (D • E).toAffine.addX x₁ x₂ l + D.t := by
      intro x₁ x₂ y₁ l
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃]
      have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
      rw [hi]
      field_simp [hu]
      ring
    let X : kbar → kbar := fun x => u ^ 2 * x + D.r
    let Y : kbar → kbar → kbar := fun x y => u ^ 3 * y + u ^ 2 * D.s * x + D.t
    have hXinj : Function.Injective X := by
      intro x₁ x₂ h
      apply mul_left_cancel₀ (pow_ne_zero 2 hu)
      exact add_right_cancel h
    have hneg : ∀ x y : kbar,
        E.toAffine.negY (X x) (Y x y) = Y x ((D • E).toAffine.negY x y) := by
      intro x y
      dsimp [X, Y, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃]
      have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
      rw [hi]
      field_simp [hu]
      ring
    have hslsec : ∀ x₁ x₂ y₁ y₂ : kbar, x₁ ≠ x₂ →
        E.toAffine.slope (X x₁) (X x₂) (Y x₁ y₁) (Y x₂ y₂) =
          u * (D • E).toAffine.slope x₁ x₂ y₁ y₂ + D.s := by
      intro x₁ x₂ y₁ y₂ hx
      rw [WeierstrassCurve.Affine.slope_of_X_ne (fun h => hx (hXinj h)),
        WeierstrassCurve.Affine.slope_of_X_ne hx]
      dsimp [X, Y]
      have hd : u ^ 2 * x₁ + D.r - (u ^ 2 * x₂ + D.r) = u ^ 2 * (x₁ - x₂) := by ring
      rw [hd]
      field_simp [hu, sub_ne_zero.mpr hx]
      ring
    have hsltan : ∀ x y : kbar, y ≠ (D • E).toAffine.negY x y →
        E.toAffine.slope (X x) (X x) (Y x y) (Y x y) =
          u * (D • E).toAffine.slope x x y y + D.s := by
      intro x y hy
      have hYinj : Function.Injective (Y x) := by
        intro y₁ y₂ h
        apply mul_left_cancel₀ (pow_ne_zero 3 hu)
        exact add_right_cancel (add_right_cancel h)
      have hy' : Y x y ≠ E.toAffine.negY (X x) (Y x y) := by
        rw [hneg]
        exact fun h => hy (hYinj h)
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
      have hden : Y x y - E.toAffine.negY (X x) (Y x y) =
          u ^ 3 * (y - (D • E).toAffine.negY x y) := by
        rw [hneg]
        dsimp [Y]
        ring
      rw [hden]
      have hn : 3 * (X x) ^ 2 + 2 * E.a₂ * X x + E.a₄ - E.a₁ * Y x y =
          u ^ 4 * (3 * x ^ 2 + 2 * (D • E).a₂ * x + (D • E).a₄ - (D • E).a₁ * y) +
            D.s * u ^ 3 * (y - (D • E).toAffine.negY x y) := by
        dsimp [X, Y, WeierstrassCurve.Affine.negY]
        simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄]
        have hi : (↑(D.u⁻¹) : kbar) = u⁻¹ := by simp [u]
        rw [hi]
        field_simp [hu]
        ring
      rw [hn]
      have hD : y - (D • E).toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
      generalize hd : y - (D • E).toAffine.negY x y = D at *
      field_simp [hu, hD]
    have hYinj : ∀ x : kbar, Function.Injective (Y x) := by
      intro x y₁ y₂ h
      apply mul_left_cancel₀ (pow_ne_zero 3 hu)
      exact add_right_cancel (add_right_cancel h)
    have hmap : ∀ P Q : (D • E).toAffine.Point,
        forward (P + Q) = forward P + forward Q := by
      intro P Q
      cases P with
      | zero => cases Q <;> rfl
      | some x₁ y₁ hp =>
        cases Q with
        | zero => rfl
        | some x₂ y₂ hq =>
          by_cases hpair : x₁ = x₂ ∧ y₁ = (D • E).toAffine.negY x₂ y₂
          · rcases hpair with ⟨rfl, hy⟩
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
            dsimp [forward]
            apply Eq.symm
            apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
            change Y x₁ y₁ = E.toAffine.negY (X x₁) (Y x₁ y₂)
            rw [hneg, hy]
          · have hpair' : ¬ (X x₁ = X x₂ ∧ Y x₁ y₁ = E.toAffine.negY (X x₂) (Y x₂ y₂)) := by
              intro h
              have hx := hXinj h.1
              apply hpair
              refine ⟨hx, ?_⟩
              subst x₂
              rw [hneg] at h
              exact hYinj x₁ h.2
            have hslope : E.toAffine.slope (X x₁) (X x₂) (Y x₁ y₁) (Y x₂ y₂) =
                u * (D • E).toAffine.slope x₁ x₂ y₁ y₂ + D.s := by
              by_cases hx : x₁ = x₂
              · subst x₂
                have hy : y₁ ≠ (D • E).toAffine.negY x₁ y₂ := fun h => hpair ⟨rfl, h⟩
                have hyeq := WeierstrassCurve.Affine.Y_eq_of_Y_ne hp.1 hq.1 rfl hy
                subst y₂
                exact hsltan x₁ y₁ hy
              · exact hslsec x₁ x₂ y₁ y₂ hx
            rw [WeierstrassCurve.Affine.Point.add_some hpair]
            dsimp only [forward]
            rw [WeierstrassCurve.Affine.Point.add_some hpair']
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            have hx := haddX x₁ x₂ ((D • E).toAffine.slope x₁ x₂ y₁ y₂)
            have hy := haddY x₁ x₂ y₁ ((D • E).toAffine.slope x₁ x₂ y₁ y₂)
            simp only [X, Y] at hslope
            rw [hslope]
            exact ⟨hx.symm, hy.symm⟩
    let ae : (D • E).toAffine.Point ≃+ E.toAffine.Point := {
      toEquiv := e
      map_add' := hmap
    }
    exact ae
  have hgood : valuation K W.Δ = 1 → (reduce K W hW).IsElliptic := by
    intro hΔ
    have hmap : (integralModel K W hW).map (algebraMap ↥𝒪[K] K) = W := by
      ext <;> rfl
    have hΔmodel : algebraMap ↥𝒪[K] K (integralModel K W hW).Δ = W.Δ := by
      rw [← WeierstrassCurve.map_Δ, hmap]
    have hu : IsUnit (integralModel K W hW).Δ :=
      (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr (by
        rw [hΔmodel]
        exact hΔ)
    apply (reduce K W hW).isElliptic_iff.mpr
    dsimp only [reduce]
    rw [WeierstrassCurve.map_Δ]
    exact hu.map (IsLocalRing.residue ↥𝒪[K])
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, hgood⟩, ?_⟩
  · intro hsmooth
    have hbar : ((reduce K W hW).map (algebraMap 𝓀[K] kbar)).Δ ≠ 0 :=
      (smooth_iff_discriminant_ne_zero _).mp hsmooth
    have hu : IsUnit (integralModel K W hW).Δ := by
      by_contra hnu
      apply hbar
      have hm : (integralModel K W hW).Δ ∈ IsLocalRing.maximalIdeal ↥𝒪[K] :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hz := (IsLocalRing.residue_eq_zero_iff (integralModel K W hW).Δ).mpr hm
      simp only [reduce, WeierstrassCurve.map_Δ, hz, map_zero]
    have hmap : (integralModel K W hW).map (algebraMap ↥𝒪[K] K) = W := by
      ext <;> rfl
    have hΔmodel : algebraMap ↥𝒪[K] K (integralModel K W hW).Δ = W.Δ := by
      rw [← WeierstrassCurve.map_Δ, hmap]
    have hv := (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp hu
    rwa [hΔmodel] at hv
  · intro hΔ
    letI := hgood hΔ
    letI : ((reduce K W hW).map (algebraMap 𝓀[K] kbar)).IsElliptic :=
      inferInstance
    intro x y hxy
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy
  · have hsing (E : WeierstrassCurve kbar) : E.Δ = 0 ↔ ∃ x y, IsSingularPoint E x y := by
      constructor
      · intro hd
        by_contra hnone
        have hs : IsGeometricallySmooth E := by
          intro x y hxy
          rw [WeierstrassCurve.Affine.nonsingular_iff']
          refine ⟨hxy, ?_⟩
          by_contra hn
          push Not at hn
          exact hnone ⟨x, y, hxy, hn.1, hn.2⟩
        exact ((smooth_iff_discriminant_ne_zero E).mp hs) hd
      · rintro ⟨x, y, hxy, hx, hy⟩
        by_contra hΔ
        have hs := (smooth_iff_discriminant_ne_zero E).mpr hΔ x y hxy
        have hn := (WeierstrassCurve.Affine.nonsingular_iff' x y).mp hs
        exact hn.2.elim (fun h => h hx) (fun h => h hy)
    have hquad (a d : kbar) : ∃ t : kbar, t ^ 2 + a * t - d = 0 := by
      let p : Polynomial kbar := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X - Polynomial.C d
      have hd : p.degree ≠ 0 := by
        intro hd
        have hcoeff : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; norm_num)
        simp [p] at hcoeff
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hd
      exact ⟨t, by simpa [p, Polynomial.IsRoot] using ht⟩
    have hnclass (E : WeierstrassCurve kbar) : HasNode E ↔ E.Δ = 0 ∧ E.c₄ ≠ 0 := by
      constructor
      · rintro ⟨x, y, hs, t₁, t₂, hne, ha, hd⟩
        refine ⟨(hsing E).mpr ⟨x, y, hs⟩, ?_⟩
        rw [c4_eq_tangent_discriminant_sq E x y hs]
        have hid : E.a₁ ^ 2 + 4 * (3 * x + E.a₂) = (t₁ - t₂) ^ 2 := by
          linear_combination -(E.a₁ - (t₁ + t₂)) * ha + 4 * hd
        rw [hid]
        exact pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hne))
      · rintro ⟨hΔ, hc⟩
        obtain ⟨x, y, hs⟩ := (hsing E).mp hΔ
        obtain ⟨t, ht⟩ := hquad E.a₁ (3 * x + E.a₂)
        refine ⟨x, y, hs, t, -E.a₁ - t, ?_, ?_, ?_⟩
        · intro heq
          have hz : 2 * t + E.a₁ = 0 := by linear_combination heq
          have hdisc : E.a₁ ^ 2 + 4 * (3 * x + E.a₂) = 0 := by
            linear_combination -4 * ht + (2 * t + E.a₁) * hz
          apply hc
          rw [c4_eq_tangent_discriminant_sq E x y hs, hdisc, zero_pow (by decide)]
        · ring
        · linear_combination -ht
    have hcclass (E : WeierstrassCurve kbar) : HasCusp E ↔ E.Δ = 0 ∧ E.c₄ = 0 := by
      constructor
      · rintro ⟨x, y, hs, t, ha, hd⟩
        refine ⟨(hsing E).mpr ⟨x, y, hs⟩, ?_⟩
        have hz : E.a₁ ^ 2 + 4 * (3 * x + E.a₂) = 0 := by
          linear_combination -(E.a₁ - 2 * t) * ha + 4 * hd
        rw [c4_eq_tangent_discriminant_sq E x y hs, hz, zero_pow (by decide)]
      · rintro ⟨hΔ, hc⟩
        obtain ⟨x, y, hs⟩ := (hsing E).mp hΔ
        obtain ⟨t, ht⟩ := hquad E.a₁ (3 * x + E.a₂)
        have hz : E.a₁ ^ 2 + 4 * (3 * x + E.a₂) = 0 := by
          rw [c4_eq_tangent_discriminant_sq E x y hs] at hc
          exact (pow_eq_zero_iff (by decide)).mp hc
        have htzero : 2 * t + E.a₁ = 0 := by
          apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
          linear_combination 4 * ht + hz
        refine ⟨x, y, hs, t, ?_, ?_⟩
        · linear_combination -htzero
        · linear_combination -ht + t * htzero
    have hmap : (integralModel K W hW).map (algebraMap ↥𝒪[K] K) = W := by
      ext <;> rfl
    have hΔmodel : algebraMap ↥𝒪[K] K (integralModel K W hW).Δ = W.Δ := by
      rw [← WeierstrassCurve.map_Δ, hmap]
    have hcmodel : algebraMap ↥𝒪[K] K (integralModel K W hW).c₄ = W.c₄ := by
      rw [← WeierstrassCurve.map_c₄, hmap]
    have hzero (z : ↥𝒪[K]) :
        algebraMap 𝓀[K] kbar (IsLocalRing.residue ↥𝒪[K] z) = 0 ↔ valuation K (z : K) < 1 := by
      rw [map_eq_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
    have hnonzero (z : ↥𝒪[K]) :
        algebraMap 𝓀[K] kbar (IsLocalRing.residue ↥𝒪[K] z) ≠ 0 ↔ valuation K (z : K) = 1 := by
      rw [ne_eq, map_eq_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
      change (¬¬IsUnit z) ↔ _
      rw [not_not]
      exact (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one
    let EB := (reduce K W hW).map (algebraMap 𝓀[K] kbar)
    have hΔval : EB.Δ = 0 ↔ valuation K W.Δ < 1 := by
      dsimp only [EB, reduce]
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
      simpa only [← hΔmodel] using hzero (integralModel K W hW).Δ
    have hczero : EB.c₄ = 0 ↔ valuation K W.c₄ < 1 := by
      dsimp only [EB, reduce]
      rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄]
      simpa only [← hcmodel] using hzero (integralModel K W hW).c₄
    have hcunit : EB.c₄ ≠ 0 ↔ valuation K W.c₄ = 1 := by
      dsimp only [EB, reduce]
      rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄]
      simpa only [← hcmodel] using hnonzero (integralModel K W hW).c₄
    refine ⟨⟨(hnclass EB).trans (and_congr hΔval hcunit), ?_⟩,
      ⟨(hcclass EB).trans (and_congr hΔval hczero), ?_⟩⟩
    · intro hnode
      rcases hnode with ⟨x0, y0, hsing, t1, t2, htne, htsum, htprod⟩
      let Ebar : WeierstrassCurve kbar :=
        (reduce K W hW).map (algebraMap 𝓀[K] kbar)
      let d : kbar := t1 - t2
      have hd : d ≠ 0 := sub_ne_zero.mpr htne
      let C : WeierstrassCurve.VariableChange kbar := ⟨Units.mk0 d hd, x0, t1, y0⟩
      have hsing_eq : Ebar.toAffine.Equation x0 y0 := by simpa [Ebar] using hsing.1
      have hsing_dx : Ebar.a₁ * y0 - (3 * x0 ^ 2 + 2 * Ebar.a₂ * x0 + Ebar.a₄) = 0 := by
        simpa [Ebar] using hsing.2.1
      have hsing_dy : 2 * y0 + Ebar.a₁ * x0 + Ebar.a₃ = 0 := by
        simpa [Ebar] using hsing.2.2
      have ha1 : Ebar.a₁ = -(t1 + t2) := by simpa [Ebar] using htsum.symm
      have ha2 : Ebar.a₂ = -3 * x0 - t1 * t2 := by
        linear_combination htprod
      have ha3 : Ebar.a₃ = -2 * y0 - Ebar.a₁ * x0 := by
        linear_combination hsing_dy
      have ha4 : Ebar.a₄ = Ebar.a₁ * y0 - 3 * x0 ^ 2 - 2 * Ebar.a₂ * x0 := by
        linear_combination -hsing_dx
      have ha6 : Ebar.a₆ = y0 ^ 2 + Ebar.a₁ * x0 * y0 - Ebar.a₂ * x0 ^ 2 +
          Ebar.a₃ * y0 - x0 ^ 3 - Ebar.a₄ * x0 := by
        rw [WeierstrassCurve.Affine.equation_iff] at hsing_eq
        linear_combination -hsing_eq
      have hCnode : C • Ebar = (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve kbar) := by
        ext
        · rw [WeierstrassCurve.variableChange_a₁]
          simp [C, d, ha1]
          have hnum : -t2 + -t1 + 2 * t1 = t1 - t2 := by ring
          rw [hnum]
          exact inv_mul_cancel₀ hd
        · rw [WeierstrassCurve.variableChange_a₂]
          simp [C, d, ha1, ha2]
          ring
          simp
        · rw [WeierstrassCurve.variableChange_a₃]
          simp [C, ha3]
          ring
          simp
        · rw [WeierstrassCurve.variableChange_a₄]
          simp [C, d, ha1, ha2, ha3, ha4]
          ring
          simp
        · rw [WeierstrassCurve.variableChange_a₆]
          simp [C, d, ha1, ha2, ha3, ha4, ha6]
          ring
          simp
      have en : (C • Ebar).toAffine.Point ≃+ Additive kbarˣ := by
        rw [hCnode]
        exact nodalAddEquiv kbar
      exact ⟨(hchange Ebar C).symm.trans en⟩
    · intro hcusp
      rcases hcusp with ⟨x0, y0, hsing, t, ht1, ht2⟩
      let Ebar : WeierstrassCurve kbar :=
        (reduce K W hW).map (algebraMap 𝓀[K] kbar)
      let C : WeierstrassCurve.VariableChange kbar := ⟨1, x0, t, y0⟩
      have hC : C • Ebar = (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve kbar) := by
        have heq : Ebar.toAffine.Equation x0 y0 := by simpa [Ebar] using hsing.1
        have hdx : Ebar.a₁ * y0 - (3 * x0 ^ 2 + 2 * Ebar.a₂ * x0 + Ebar.a₄) = 0 := by
          simpa [Ebar] using hsing.2.1
        have hdy : 2 * y0 + Ebar.a₁ * x0 + Ebar.a₃ = 0 := by
          simpa [Ebar] using hsing.2.2
        have ht1' : -(2 * t) = Ebar.a₁ := by simpa [Ebar] using ht1
        have ht2' : t ^ 2 = -(3 * x0 + Ebar.a₂) := by simpa [Ebar] using ht2
        have ha1 : Ebar.a₁ = -2 * t := by simpa using ht1'.symm
        have ha2 : Ebar.a₂ = -3 * x0 - t ^ 2 := by
          linear_combination ht2'
        have ha3 : Ebar.a₃ = -2 * y0 - Ebar.a₁ * x0 := by
          linear_combination hdy
        have ha4 : Ebar.a₄ = Ebar.a₁ * y0 - 3 * x0 ^ 2 - 2 * Ebar.a₂ * x0 := by
          linear_combination -hdx
        have ha6 : Ebar.a₆ = y0 ^ 2 + Ebar.a₁ * x0 * y0 - Ebar.a₂ * x0 ^ 2 +
            Ebar.a₃ * y0 - x0 ^ 3 - Ebar.a₄ * x0 := by
          rw [WeierstrassCurve.Affine.equation_iff] at heq
          linear_combination -heq
        ext
        · rw [WeierstrassCurve.variableChange_a₁]
          simp [C, ha1]
        · rw [WeierstrassCurve.variableChange_a₂]
          simp [C, ha1, ha2]
          ring
        · rw [WeierstrassCurve.variableChange_a₃]
          simp [C, ha3]
          ring
        · rw [WeierstrassCurve.variableChange_a₄]
          simp [C, ha1, ha2, ha3, ha4]
          ring
        · rw [WeierstrassCurve.variableChange_a₆]
          simp [C, ha1, ha2, ha3, ha4, ha6]
          ring
      have hcuspIso : Nonempty (Ebar.toAffine.Point ≃+ kbar) := by
        have ec : (C • Ebar).toAffine.Point ≃+ kbar := by
          rw [hC]
          exact cuspAddEquiv kbar
        exact ⟨(hchange Ebar C).symm.trans ec⟩
      simpa [Ebar] using hcuspIso

end GTM106.NumberTheoryBenchmark.Ch7

end GTM106Arith_Ch7_P196
end
