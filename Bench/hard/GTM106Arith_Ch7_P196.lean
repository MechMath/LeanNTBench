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
import Mathlib
import Common.LocalField.CompleteDiscrete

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
  sorry

end GTM106.NumberTheoryBenchmark.Ch7

end GTM106Arith_Ch7_P196
