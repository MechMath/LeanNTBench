/- @problem
id:          NT-0396
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Lemma.3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Lemma_3_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/396
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Lemma_3_2


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Lemma 3.2.
Shared "height shell" (outer namespace setup) is carried verbatim as a dependency.
-/

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

/-- The cubic curve `C : y² = x³ + a x² + b x + c` with integer coefficients
`a, b, c`, as a Weierstrass curve over `ℚ` (`a₁ = a₃ = 0`, `a₂ = a`, `a₄ = b`,
`a₆ = c`). -/
def cubic (a b c : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (a : ℚ)
  a₃ := 0
  a₄ := (b : ℚ)
  a₆ := (c : ℚ)

/-- `C(ℚ)`: the group of rational points of `C` (nonsingular affine points and
the point at infinity `O = 0`). -/
abbrev Point (a b c : ℤ) : Type := (cubic a b c).toAffine.Point

/-- The naive height of a rational number: `H(p/q) = max(|p|, |q|)` for `p/q`
in lowest terms (`Rat.num`, `Rat.den` are reduced with `den > 0`). -/
def H (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The `x`-coordinate of a rational point, with the junk convention
`xCoord O = 0` (so that `H (xCoord O) = 1` and `smallh O = 0`, matching the
book's convention `h(O) = 0`). -/
def xCoord {a b c : ℤ} : Point a b c → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- The "small h" height `h(P) = log H(x(P))` of a rational point, with
`h(O) = 0` (automatic: `xCoord O = 0`, `H 0 = 1`, `log 1 = 0`). -/
noncomputable def smallh {a b c : ℤ} (P : Point a b c) : ℝ :=
  Real.log (H (xCoord P))

namespace Lemma_3_2
/-- (P67, Lemma 3.2).  *Let `C` be a non-singular cubic curve with integer
coefficients `a, b, c`, and let `P₀` be a fixed rational point of `C`.  There is
a constant `κ₀`, depending on `P₀` and on `a, b, c`, so that
`h(P + P₀) ≤ 2 h(P) + κ₀` for all `P ∈ C(ℚ)`.*

FIDELITY: the dependence of `κ₀` on `P₀, a, b, c` only is encoded by the
quantifier order `∀ P₀, ∃ κ₀, ∀ P`. -/
theorem statement (a b c : ℤ) [(cubic a b c).IsElliptic] (P₀ : Point a b c) :
    ∃ κ₀ : ℝ, ∀ P : Point a b c, smallh (P + P₀) ≤ 2 * smallh P + κ₀ := by
  sorry

end Lemma_3_2

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Lemma_3_2
