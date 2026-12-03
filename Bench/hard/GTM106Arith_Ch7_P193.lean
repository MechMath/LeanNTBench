/- @problem
id:          NT-0185
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P193
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch7_P193.lean
status:      in-review
targets:     thm_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/195
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.CompleteDiscrete

namespace GTM106Arith_Ch7_P193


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

include uK uaddK cdK pfK pfk

/-- (VII.3.4) Theorem (Cassels).  Assume `char K = 0` and `p = char k > 0`.  Let `E/K` be given
by an *integral* (not necessarily minimal) Weierstrass equation and let `P ∈ E(K)` have exact
order `m ≥ 2`.  Let `π` be a uniformizer.
(a) If `m` is not a power of `p`, then `x(P), y(P) ∈ R`.
(b) If `m = pⁿ`, then `π^{2r} x(P), π^{3r} y(P) ∈ R` with `r = ⌊v(p)/(pⁿ − pⁿ⁻¹)⌋`.

FIDELITY: coordinates `x(P), y(P)` of an affine point are exposed through
`WeierstrassCurve.Affine.Point.some`; "exact order `m`" is `addOrderOf P = m`.  The uniformizer
`π` is carried as a genuine uniformizer: `valuation K π < 1` and `π` has the *largest* valuation
strictly below `1` (`∀ x, valuation K x < 1 → valuation K x ≤ valuation K π`), the defining
property of a uniformizer in the discrete valuation ring `𝒪[K]`.  Integrality `x ∈ R` is
`valuation K x ≤ 1`.  The integer exponent `⌊v(p)/(pⁿ − pⁿ⁻¹)⌋` is captured via an additive
order `vp : ℕ` of `p` (`valuation K (π^vp) = valuation K p`, i.e. `v p = (v π)^vp`), with
`r = vp / (pⁿ − pⁿ⁻¹)` integer division. -/
theorem thm_3_4 (W : WeierstrassCurve K) [DecidableEq K]
    [W.IsElliptic] (hW : IsIntegral K W)
    (hcharK : ringChar K = 0) (p : ℕ) [Fact p.Prime] (hchark : ringChar 𝓀[K] = p)
    (π : K) (hπ : valuation K π < 1)
    (hπmax : ∀ x : K, valuation K x < 1 → valuation K x ≤ valuation K π)
    (P : W.toAffine.Point) (x y : K)
    (hcoord : ∃ h : W.toAffine.Nonsingular x y, P = WeierstrassCurve.Affine.Point.some x y h)
    (m : ℕ) (hm : 2 ≤ m) (horder : addOrderOf P = m) :
    -- (a) `m` not a power of `p` ⟹ integral coordinates
    ((¬ ∃ n : ℕ, m = p ^ n) → valuation K x ≤ 1 ∧ valuation K y ≤ 1) ∧
    -- (b) `m = pⁿ` ⟹ bounded denominators, `r = ⌊ v(p) / (pⁿ − pⁿ⁻¹) ⌋`
    (∀ n : ℕ, m = p ^ n →
      ∀ vp : ℕ, valuation K (π ^ vp) = valuation K (p : K) →
        let r : ℕ := vp / ((p ^ n) - (p ^ (n - 1)));
        valuation K (π ^ (2 * r) * x) ≤ 1 ∧
        valuation K (π ^ (3 * r) * y) ≤ 1) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch7

end GTM106Arith_Ch7_P193
