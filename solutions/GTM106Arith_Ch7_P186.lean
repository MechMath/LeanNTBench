/- @problem
id:          NT-0182
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P186
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P186.lean
status:      in-review
targets:     prop_1_3, prop_1_3_c, prop_1_3_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/192
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.CompleteDiscrete

namespace GTM106Arith_Ch7_P186


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch7

open scoped Classical
open ValuativeRel

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [uK : UniformSpace K]
  [uaddK : IsUniformAddGroup K] [cdK : LeanNTBench.LocalField.CompleteDiscreteValuedField K]
  [pfK : PerfectField K] [pfk : PerfectField 𝓀[K]]

/-! ## VII.1  Minimal Weierstrass Equations -/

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

/-! We express part (c) in the common coordinates of the original model W.
For a coordinate change C, the differential of C • W, pulled back to W,
has coefficient C.u relative to dx/(2*y+a₁*x+a₃). This is the explicit
formula ω′ = u ω on printed p.187. Thus equality of these coefficients
is exactly equality of the transported invariant differentials. In
particular a model automorphism may act nontrivially on this line: no
single-valued global differential assignment is postulated. -/

include uK uaddK cdK pfK pfk

omit uK uaddK cdK pfK pfk in
/-- The integral-coordinate transformation step in VII.1.3, printed p187.
No minimality or discriminant bound is assumed; the scaling bound is
supplied explicitly, leaving all three translation bounds as conclusions. -/
theorem integral_variableChange_parameters
    (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [LeanNTBench.LocalField.CompleteDiscreteValuedField K]
    [PerfectField K] [PerfectField 𝓀[K]]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
    (hW : IsIntegral K W) (hCW : IsIntegral K (C • W))
    (hu : valuation K (C.u : K) ≤ 1) :
    valuation K C.r ≤ 1 ∧ valuation K C.s ≤ 1 ∧ valuation K C.t ≤ 1 := by
  classical
  have hI : ∀ V : WeierstrassCurve K,
      IsIntegral K V → WeierstrassCurve.IsIntegral 𝒪[K] V := by
    intro V hV
    rcases hV with ⟨h1,h2,h3,h4,h6⟩
    apply WeierstrassCurve.isIntegral_of_exists_lift
    · exact ⟨⟨V.a₁,h1⟩,rfl⟩
    · exact ⟨⟨V.a₂,h2⟩,rfl⟩
    · exact ⟨⟨V.a₃,h3⟩,rfl⟩
    · exact ⟨⟨V.a₄,h4⟩,rfl⟩
    · exact ⟨⟨V.a₆,h6⟩,rfl⟩
  letI := hI W hW
  letI := hI (C • W) hCW
  let A := W.integralModel 𝒪[K]
  let B := (C • W).integralModel 𝒪[K]
  let u : 𝒪[K] := ⟨(C.u : K),hu⟩
  have hA : A.baseChange K = W := W.baseChange_integralModel_eq 𝒪[K]
  have hB : B.baseChange K = C • W := (C • W).baseChange_integralModel_eq 𝒪[K]
  have h6 : (C.u : K)^6 * (C • W).b₆ =
      W.b₆ + 2*C.r*W.b₄+C.r^2*W.b₂+4*C.r^3 := by
    rw [WeierstrassCurve.variableChange_b₆]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  have h8 : (C.u : K)^8 * (C • W).b₈ =
      W.b₈+3*C.r*W.b₆+3*C.r^2*W.b₄+C.r^3*W.b₂+3*C.r^4 := by
    rw [WeierstrassCurve.variableChange_b₈]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  let p : Polynomial 𝒪[K] := Polynomial.X^4 - Polynomial.C A.b₄ * Polynomial.X^2
    - Polynomial.C (2*A.b₆+u^6*B.b₆)*Polynomial.X
    + Polynomial.C (u^8*B.b₈-A.b₈)
  have hp : p.Monic := by dsimp [p]; monicity!
  have he : Polynomial.aeval C.r p = 0 := by
    have ha4 : (A.b₄ : K) = W.b₄ := by
      simpa only [WeierstrassCurve.map_b₄] using congrArg WeierstrassCurve.b₄ hA
    have ha6 : (A.b₆ : K) = W.b₆ := by
      simpa only [WeierstrassCurve.map_b₆] using congrArg WeierstrassCurve.b₆ hA
    have ha8 : (A.b₈ : K) = W.b₈ := by
      simpa only [WeierstrassCurve.map_b₈] using congrArg WeierstrassCurve.b₈ hA
    have hb6 : (B.b₆ : K) = (C • W).b₆ := by
      simpa only [WeierstrassCurve.map_b₆] using congrArg WeierstrassCurve.b₆ hB
    have hb8 : (B.b₈ : K) = (C • W).b₈ := by
      simpa only [WeierstrassCurve.map_b₈] using congrArg WeierstrassCurve.b₈ hB
    simp only [p, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_ofNat]
    change C.r^4 - (A.b₄:K)*C.r^2 - (2*(A.b₆:K)+(u:K)^6*(B.b₆:K))*C.r +
      ((u:K)^8*(B.b₈:K)-(A.b₈:K)) = 0
    rw [ha4,ha6,ha8,hb6,hb8]
    change C.r^4-W.b₄*C.r^2-(2*W.b₆+(C.u:K)^6*(C • W).b₆)*C.r+
      ((C.u:K)^8*(C • W).b₈-W.b₈)=0
    linear_combination -C.r*h6+h8
  have hr : valuation K C.r ≤ 1 :=
    (Valuation.integer.integers (valuation K)).mem_of_integral ⟨p,hp,he⟩
  let r : 𝒪[K] := ⟨C.r,hr⟩
  have ha1 : (A.a₁ : K) = W.a₁ := by
    simpa only [WeierstrassCurve.map_a₁] using congrArg WeierstrassCurve.a₁ hA
  have ha2 : (A.a₂ : K) = W.a₂ := by
    simpa only [WeierstrassCurve.map_a₂] using congrArg WeierstrassCurve.a₂ hA
  have ha3 : (A.a₃ : K) = W.a₃ := by
    simpa only [WeierstrassCurve.map_a₃] using congrArg WeierstrassCurve.a₃ hA
  have ha4 : (A.a₄ : K) = W.a₄ := by
    simpa only [WeierstrassCurve.map_a₄] using congrArg WeierstrassCurve.a₄ hA
  have ha6 : (A.a₆ : K) = W.a₆ := by
    simpa only [WeierstrassCurve.map_a₆] using congrArg WeierstrassCurve.a₆ hA
  have hb2 : (B.a₂ : K) = (C • W).a₂ := by
    simpa only [WeierstrassCurve.map_a₂] using congrArg WeierstrassCurve.a₂ hB
  have hb6 : (B.a₆ : K) = (C • W).a₆ := by
    simpa only [WeierstrassCurve.map_a₆] using congrArg WeierstrassCurve.a₆ hB
  have hsEq : (C.u : K)^2*(C • W).a₂ = W.a₂-C.s*W.a₁+3*C.r-C.s^2 := by
    rw [WeierstrassCurve.variableChange_a₂]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  let q : Polynomial 𝒪[K] := Polynomial.X^2+Polynomial.C A.a₁*Polynomial.X+
    Polynomial.C (u^2*B.a₂-A.a₂-3*r)
  have hq : q.Monic := by dsimp [q]; monicity!
  have hqe : Polynomial.aeval C.s q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_ofNat]
    change C.s^2+(A.a₁:K)*C.s+((u:K)^2*(B.a₂:K)-(A.a₂:K)-3*(r:K))=0
    rw [ha1,ha2,hb2]
    change C.s^2+W.a₁*C.s+((C.u:K)^2*(C • W).a₂-W.a₂-3*C.r)=0
    linear_combination hsEq
  have hs : valuation K C.s ≤ 1 :=
    (Valuation.integer.integers (valuation K)).mem_of_integral ⟨q,hq,hqe⟩
  have htEq : (C.u:K)^6*(C • W).a₆ =
      W.a₆+C.r*W.a₄+C.r^2*W.a₂+C.r^3-C.t*W.a₃-C.t^2-C.r*C.t*W.a₁ := by
    rw [WeierstrassCurve.variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  let z : Polynomial 𝒪[K] := Polynomial.X^2+Polynomial.C (A.a₃+r*A.a₁)*Polynomial.X+
    Polynomial.C (u^6*B.a₆-A.a₆-r*A.a₄-r^2*A.a₂-r^3)
  have hz : z.Monic := by dsimp [z]; monicity!
  have hze : Polynomial.aeval C.t z = 0 := by
    simp only [z, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_ofNat]
    change C.t^2+((A.a₃:K)+(r:K)*(A.a₁:K))*C.t+
      ((u:K)^6*(B.a₆:K)-(A.a₆:K)-(r:K)*(A.a₄:K)-(r:K)^2*(A.a₂:K)-(r:K)^3)=0
    rw [ha1,ha2,ha3,ha4,ha6,hb6]
    change C.t^2+(W.a₃+C.r*W.a₁)*C.t+
      ((C.u:K)^6*(C • W).a₆-W.a₆-C.r*W.a₄-C.r^2*W.a₂-C.r^3)=0
    linear_combination htEq
  exact ⟨hr,hs,(Valuation.integer.integers (valuation K)).mem_of_integral ⟨z,hz,hze⟩⟩


/-- (VII.1.3c), in original-model differential coordinates.
The pulled-back canonical differentials of two minimal models differ
by a valuation-one unit. The coefficients C₁.u and C₂.u are given by
ω′ = u ω, not assumed as an extra hypothesis. -/
theorem prop_1_3_c (W : WeierstrassCurve K) [W.IsElliptic]
    (C₁ C₂ : WeierstrassCurve.VariableChange K)
    (h₁ : IsMinimal K (C₁ • W)) (h₂ : IsMinimal K (C₂ • W)) :
    ∃ u : Kˣ, valuation K (u : K) = 1 ∧
      (C₂.u : K) = (u : K) * (C₁.u : K) := by
  let D : WeierstrassCurve.VariableChange K := C₂ * C₁⁻¹
  have hD : D • (C₁ • W) = C₂ • W := by
    simp [D, smul_smul]
  have hE : valuation K (C₂ • W).Δ = valuation K (C₁ • W).Δ := by
    apply le_antisymm
    · simpa only [hD] using h₁.2 D (hD.symm ▸ h₂.1)
    · let E : WeierstrassCurve.VariableChange K := C₁ * C₂⁻¹
      have hE : E • (C₂ • W) = C₁ • W := by simp [E, smul_smul]
      simpa only [hE] using h₂.2 E (hE.symm ▸ h₁.1)
  have hz : valuation K (C₁ • W).Δ ≠ 0 :=
    (valuation K).ne_zero_iff.mpr (C₁ • W).isUnit_Δ.ne_zero
  have hp : (valuation K ((D.u⁻¹ : Kˣ) : K)) ^ 12 = 1 := by
    apply mul_right_cancel₀ hz
    calc
      _ = valuation K (D • (C₁ • W)).Δ := by
        conv_rhs => rw [WeierstrassCurve.variableChange_Δ]
        simp only [map_mul, map_pow]
      _ = _ := by rw [hD, hE, one_mul]
  have huinv : valuation K ((D.u⁻¹ : Kˣ) : K) = 1 :=
    (pow_eq_one_iff_of_nonneg (zero_le') (by decide : 12 ≠ 0)).mp hp
  have hu : valuation K (D.u : K) = 1 := by
    simpa only [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] using huinv
  refine ⟨D.u, hu, ?_⟩
  simp [D, WeierstrassCurve.VariableChange.mul_def,
    WeierstrassCurve.VariableChange.inv_def]

/-- (VII.1.3) Proposition, parts (a),(b).
(a) Every elliptic curve `E/K` has a minimal Weierstrass equation.
(b) A minimal Weierstrass equation is unique up to a change of coordinates
`x = u²x' + r`, `y = u³y' + u²s x' + t` with `u ∈ R*` (`v u = 1`) and `r, s, t ∈ R`
(`v r, v s, v t ≤ 1`). -/
theorem prop_1_3 (W : WeierstrassCurve K) [W.IsElliptic] :
    -- (a) existence
    (∃ C : WeierstrassCurve.VariableChange K, IsMinimal K (C • W)) ∧
    -- (b) uniqueness up to a change of variables with `u ∈ R*`, `r,s,t ∈ R`
    (∀ C₁ C₂ : WeierstrassCurve.VariableChange K,
      IsMinimal K (C₁ • W) → IsMinimal K (C₂ • W) →
        ∃ D : WeierstrassCurve.VariableChange K,
          (C₂ • W) = D • (C₁ • W) ∧
          valuation K (D.u : K) = 1 ∧
          valuation K D.r ≤ 1 ∧ valuation K D.s ≤ 1 ∧ valuation K D.t ≤ 1) := by
  have hI : ∀ V : WeierstrassCurve K,
      IsIntegral K V ↔ WeierstrassCurve.IsIntegral 𝒪[K] V := by
    intro V
    constructor
    · rintro ⟨h1, h2, h3, h4, h6⟩
      apply WeierstrassCurve.isIntegral_of_exists_lift
      · exact ⟨⟨V.a₁, h1⟩, rfl⟩
      · exact ⟨⟨V.a₂, h2⟩, rfl⟩
      · exact ⟨⟨V.a₃, h3⟩, rfl⟩
      · exact ⟨⟨V.a₄, h4⟩, rfl⟩
      · exact ⟨⟨V.a₆, h6⟩, rfl⟩
    · intro hV
      letI := hV
      rw [IsIntegral, ← V.integralModel_a₁_eq 𝒪[K],
        ← V.integralModel_a₂_eq 𝒪[K], ← V.integralModel_a₃_eq 𝒪[K],
        ← V.integralModel_a₄_eq 𝒪[K], ← V.integralModel_a₆_eq 𝒪[K]]
      exact ⟨(V.integralModel 𝒪[K]).a₁.property,
        (V.integralModel 𝒪[K]).a₂.property,
        (V.integralModel 𝒪[K]).a₃.property,
        (V.integralModel 𝒪[K]).a₄.property,
        (V.integralModel 𝒪[K]).a₆.property⟩
  have hv : ((IsDiscreteValuationRing.maximalIdeal 𝒪[K]).valuation K).IsEquiv
      (valuation K) := by
    rw [Valuation.isEquiv_iff_valuationSubring]
    apply ValuationSubring.toSubring_injective
    rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  constructor
  · obtain ⟨C, hC⟩ := W.exists_isMinimal 𝒪[K]
    letI := hC
    refine ⟨C, (hI _).mpr inferInstance, ?_⟩
    intro D hD
    letI := (hI _).mp hD
    apply (hv _ _).mp
    have hm := (WeierstrassCurve.IsMinimal.val_Δ_maximal (R := 𝒪[K])
      (W := C • W)).le (j := D) inferInstance
    simpa only [one_smul, ← WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      using hm
  · intro C₁ C₂ h₁ h₂
    let D : WeierstrassCurve.VariableChange K := C₂ * C₁⁻¹
    have hD : D • (C₁ • W) = C₂ • W := by simp [D, smul_smul]
    obtain ⟨u,hu,he⟩ := prop_1_3_c K W C₁ C₂ h₁ h₂
    have hquot : (C₂.u:K)/(C₁.u:K) = (u:K) :=
      (div_eq_iff C₁.u.ne_zero).mpr he
    have hDu : valuation K (D.u:K) = 1 := by
      have heq := (congrArg (valuation K) hquot).trans hu
      simpa only [D, WeierstrassCurve.VariableChange.mul_def,
        WeierstrassCurve.VariableChange.inv_def, Units.val_mul,
        Units.val_inv_eq_inv_val, div_eq_mul_inv] using heq
    refine ⟨D,hD.symm,hDu,?_⟩
    exact integral_variableChange_parameters K (C₁ • W) D h₁.1 (hD.symm ▸ h₂.1) hDu.le

/-- (VII.1.3d) Proposition, part (d).  If `W` is an integral Weierstrass equation and `C` is a
change of variables producing a minimal equation `C • W`, then `C` has `u, r, s, t ∈ R`. -/
theorem prop_1_3_d (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : IsIntegral K W) (C : WeierstrassCurve.VariableChange K)
    (hmin : IsMinimal K (C • W)) :
    valuation K (C.u : K) ≤ 1 ∧ valuation K C.r ≤ 1 ∧
    valuation K C.s ≤ 1 ∧ valuation K C.t ≤ 1 := by
  have hback : C⁻¹ • (C • W) = W := by simp [smul_smul]
  have hDelta : valuation K W.Δ ≤ valuation K (C • W).Δ := by
    simpa only [hback] using hmin.2 C⁻¹ (hback.symm ▸ hW)
  have hz : 0 < valuation K W.Δ := (valuation K).pos_iff.mpr W.isUnit_Δ.ne_zero
  have hp : 1 ≤ (valuation K ((C.u⁻¹ : Kˣ) : K)) ^ 12 := by
    apply (mul_le_mul_iff_left₀ hz).mp
    simpa only [one_mul, WeierstrassCurve.variableChange_Δ, map_mul, map_pow]
      using hDelta
  have hi : 1 ≤ valuation K ((C.u⁻¹ : Kˣ) : K) :=
    (one_le_pow_iff_of_nonneg zero_le' (by decide : 12 ≠ 0)).mp hp
  have hu : valuation K (C.u : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hi
    exact (one_le_inv₀ ((valuation K).pos_iff.mpr C.u.ne_zero)).mp hi
  exact ⟨hu, integral_variableChange_parameters K W C hW hmin.1 hu⟩

end GTM106.NumberTheoryBenchmark.Ch7

end GTM106Arith_Ch7_P186
