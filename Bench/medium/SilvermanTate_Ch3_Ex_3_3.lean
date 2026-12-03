/- @problem
id:          NT-0391
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/391
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_3


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.3.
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

/-- The canonical (Néron–Tate) height `ĥ(P) = lim_{n→∞} 4⁻ⁿ h(2ⁿ P)`, realized
as `Filter.limUnder` of the defining sequence.  By `Ex_3_3.statement_a` the
sequence converges, so (in the Hausdorff space `ℝ`) `limUnder` is the genuine
limit; for a hypothetical non-convergent sequence it would return a junk value. -/
noncomputable def canonicalHeight {a b c : ℤ} (P : Point a b c) : ℝ :=
  limUnder atTop fun n : ℕ => smallh ((2 ^ n : ℤ) • P) / 4 ^ n

namespace Ex_3_3
/-- (P111, Exercise 3.3(a)).  *For any rational point `P ∈ C(ℚ)` the limit
`ĥ(P) = lim_{n→∞} 4⁻ⁿ h(2ⁿ P)` exists* (the canonical height of `P`).

FIDELITY: existence of the limit is `∃ L, Tendsto … (𝓝 L)`.  The shared
definition `canonicalHeight` (used in parts (b)–(d)) is `Filter.limUnder` of the
same sequence, which — once this part is known — is that very limit. -/
theorem statement_a (a b c : ℤ) [(cubic a b c).IsElliptic] (P : Point a b c) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => smallh ((2 ^ n : ℤ) • P) / 4 ^ n)
      atTop (𝓝 L) := by
  sorry

/-- (P111, Exercise 3.3(b)).  *There is a constant `κ`, depending only on
`a, b, c`, so that for all rational points `P`: `−κ ≤ ĥ(P) − h(P) ≤ κ`*
(stated with `|·|`). -/
theorem statement_b (a b c : ℤ) [(cubic a b c).IsElliptic] :
    ∃ κ : ℝ, ∀ P : Point a b c, |canonicalHeight P - smallh P| ≤ κ := by
  sorry

/-- (P111, Exercise 3.3(c)).  *For every integer `m` and every rational point
`P`: `ĥ(mP) = m² ĥ(P)`.* -/
theorem statement_c (a b c : ℤ) [(cubic a b c).IsElliptic]
    (m : ℤ) (P : Point a b c) :
    canonicalHeight (m • P) = (m : ℝ) ^ 2 * canonicalHeight P := by
  sorry

/-- (P111, Exercise 3.3(d)).  *`ĥ(P) = 0` if and only if `P` is a point of
finite order.* -/
theorem statement_d (a b c : ℤ) [(cubic a b c).IsElliptic] (P : Point a b c) :
    canonicalHeight P = 0 ↔ IsOfFinAddOrder P := by
  sorry

end Ex_3_3

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_3
