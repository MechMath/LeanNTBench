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
  sorry

/-- (VII.1.3c), in original-model differential coordinates.
The pulled-back canonical differentials of two minimal models differ
by a valuation-one unit. The coefficients C₁.u and C₂.u are given by
ω′ = u ω, not assumed as an extra hypothesis. -/
theorem prop_1_3_c (W : WeierstrassCurve K) [W.IsElliptic]
    (C₁ C₂ : WeierstrassCurve.VariableChange K)
    (h₁ : IsMinimal K (C₁ • W)) (h₂ : IsMinimal K (C₂ • W)) :
    ∃ u : Kˣ, valuation K (u : K) = 1 ∧
      (C₂.u : K) = (u : K) * (C₁.u : K) := by
  sorry

/-- (VII.1.3d) Proposition, part (d).  If `W` is an integral Weierstrass equation and `C` is a
change of variables producing a minimal equation `C • W`, then `C` has `u, r, s, t ∈ R`. -/
theorem prop_1_3_d (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : IsIntegral K W) (C : WeierstrassCurve.VariableChange K)
    (hmin : IsMinimal K (C • W)) :
    valuation K (C.u : K) ≤ 1 ∧ valuation K C.r ≤ 1 ∧
    valuation K C.s ≤ 1 ∧ valuation K C.t ≤ 1 := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7

end GTM106Arith_Ch7_P186
