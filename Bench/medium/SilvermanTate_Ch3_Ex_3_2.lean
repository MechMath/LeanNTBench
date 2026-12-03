/- @problem
id:          NT-0390
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Exercise 3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Ex_3_2.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/390
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_Ch3_Ex_3_2


/-!
Silverman & Tate, *Rational Points on Elliptic Curves* — Chapter 3, Exercise 3.2.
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

namespace Ex_3_2
/-- (P111, Exercise 3.2(a)).  *Let `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` be points
on the non-singular cubic `y² = x³ + ax² + bx + c` (`a, b, c ∈ ℤ`), and let
`P₃ = (x₃, y₃) = P₁ + P₂` and `P₄ = (x₄, y₄) = P₁ − P₂.`  Then `x₃ + x₄` and
`x₃ x₄` are given by formulas in `x₁, x₂` only (with `y₁, y₂` eliminated):*

`x₃ + x₄ = (2(x₁+x₂)(x₁x₂+b) + 4a·x₁x₂ + 4c) / (x₁−x₂)²`,
`x₃ x₄  = ((x₁x₂ − b)² − 4c(x₁+x₂+a)) / (x₁−x₂)²`.

FIDELITY (formula encoding): the exercise says "derive formulas"; we encode the
*derived* formulas as identities.  These are the standard symmetric formulas for
the full curve `y² = x³ + ax² + bx + c`; for `a = 0` they reduce to the commonly
quoted `(2(x₁+x₂)(x₁x₂+b)+4c)/(x₁−x₂)²` and `((x₁x₂−b)²−4c(x₁+x₂))/(x₁−x₂)²`.
We require `x₁ ≠ x₂` (so `P₂ ≠ ±P₁`, all four points are affine and the
denominators are nonzero); the conclusion also records `P₁ ± P₂ ≠ O`, so that
the `x`-coordinates extracted by `xCoord` are the genuine ones. -/
theorem statement_a (a b c : ℤ) [(cubic a b c).IsElliptic]
    (x₁ y₁ x₂ y₂ : ℚ)
    (h₁ : (cubic a b c).toAffine.Nonsingular x₁ y₁)
    (h₂ : (cubic a b c).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ ≠ 0 ∧
    Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ ≠ 0 ∧
    xCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) +
        xCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) =
      (2 * (x₁ + x₂) * (x₁ * x₂ + (b : ℚ)) + 4 * (a : ℚ) * (x₁ * x₂) + 4 * (c : ℚ)) /
        (x₁ - x₂) ^ 2 ∧
    xCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) *
        xCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) =
      ((x₁ * x₂ - (b : ℚ)) ^ 2 - 4 * (c : ℚ) * (x₁ + x₂ + (a : ℚ))) /
        (x₁ - x₂) ^ 2 := by
  sorry

/-- (P111, Exercise 3.2(b)).  *There is a constant `κ`, depending only on
`a, b, c`, so that for all rational points `P₁`, `P₂`:
`h(P₁ + P₂) + h(P₁ − P₂) ≤ 2 h(P₁) + 2 h(P₂) + κ`.* -/
theorem statement_b (a b c : ℤ) [(cubic a b c).IsElliptic] :
    ∃ κ : ℝ, ∀ P₁ P₂ : Point a b c,
      smallh (P₁ + P₂) + smallh (P₁ - P₂) ≤ 2 * smallh P₁ + 2 * smallh P₂ + κ := by
  sorry

/-- (P111, Exercise 3.2(c)).  *There is a constant `κ`, depending only on
`a, b, c`, so that for all rational points `P₁`, `P₂`:
`−κ ≤ h(P₁ + P₂) + h(P₁ − P₂) − 2 h(P₁) − 2 h(P₂) ≤ κ`*
(the quasi-parallelogram law for the naive height; stated with `|·|`, which is
exactly the two-sided inequality of the book). -/
theorem statement_c (a b c : ℤ) [(cubic a b c).IsElliptic] :
    ∃ κ : ℝ, ∀ P₁ P₂ : Point a b c,
      |smallh (P₁ + P₂) + smallh (P₁ - P₂) - 2 * smallh P₁ - 2 * smallh P₂| ≤ κ := by
  sorry

/-- (P111, Exercise 3.2(d)).  *For any integer `m` there is a constant `κₘ`,
depending on `a, b, c, m`, so that for all rational points `P`:
`−κₘ ≤ h(mP) − m² h(P) ≤ κₘ`* (stated with `|·|`). -/
theorem statement_d (a b c : ℤ) [(cubic a b c).IsElliptic] (m : ℤ) :
    ∃ κₘ : ℝ, ∀ P : Point a b c,
      |smallh (m • P) - (m : ℝ) ^ 2 * smallh P| ≤ κₘ := by
  sorry

end Ex_3_2

end SilvermanTate.RationalPoints.Ch3

end SilvermanTate_Ch3_Ex_3_2
