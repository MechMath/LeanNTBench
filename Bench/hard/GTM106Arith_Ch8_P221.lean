/- @problem
id:          NT-0188
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P221
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch8_P221.lean
status:      in-review
targets:     lem_4_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/198
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch8_P221


set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## Notation and basic objects

`K` is a field (a number field where the book requires one) and `E = W` an
elliptic curve `W : WeierstrassCurve K` with `[W.IsElliptic]`.  We record the
group of `K`-rational points, the multiplication-by-`m` image `mE(K)`, and the
quotient `E(K)/mE(K)`. -/

section Setup

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- `E(K)`: the group of `K`-rational points of `E = W` (the nonsingular affine
points together with the point at infinity `O = 0`), an `AddCommGroup`. -/
abbrev PointK : Type _ := W.toAffine.Point

end Setup
/-- The genuine `x`-coordinate `x(P)` of a point `P ∈ E(ℚ)` relative to the given
Weierstrass equation: `x(O) = 0` (convention) and `x(some x y h) = x`.  This is
the real `x`-coordinate extracted by pattern-matching on `W.toAffine.Point`, not a
free function. -/
def xCoordOf (W : WeierstrassCurve ℚ) : PointK W → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- (P221, logarithmic height on `E(ℚ)`).  Relative to a chosen Weierstrass
equation, `h_x : E(ℚ) → ℝ` is the **logarithmic Weil height** `Height.logHeight₁`
of the `x`-coordinate `x(P) ∈ ℚ` (with the convention `x(O) = 0`, giving the
junk value `Height.logHeight₁ 0 = 0`, matching the book's `h_x(O) = 0`).  This is
Mathlib's genuine absolute logarithmic height of a field element, not an ad-hoc
function.

FIDELITY: `Height.logHeight₁ (t : ℚ) = log (Height.mulHeight₁ t)`, and on `ℚ`
(a `NumberField`, via `NumberField.instAdmissibleAbsValues`) the multiplicative
Weil height `Height.mulHeight₁ t` equals exactly the book's naive height
`H(t) = max{|p|, |q|}` for `t = p/q` in lowest terms — by the product formula on
`ℚ`, the single archimedean place contributes `max |t| 1` and the finite places
contribute `(t.den : ℝ)`, whose product is `max |t.num| t.den`.  So this is the
*same* height as the book's `max(|num|, den)`, now supplied as the genuine
Mathlib Weil height `Height.logHeight₁` rather than a hand-rolled `max`. -/
noncomputable def logHeight (W : WeierstrassCurve ℚ) (P : PointK W) : ℝ :=
  Height.logHeight₁ (xCoordOf W P)

/-- (P221, Lemma 4.1) **Height inequalities on `E(ℚ)`.**  Let `E/ℚ` be an elliptic
curve given by a Weierstrass equation `E : y² = x³ + Ax + B` with `A, B ∈ ℤ`, and
let `h_x` be the (logarithmic) height function on `E(ℚ)`.

(a) For every `P₀ ∈ E(ℚ)` there is a constant `C₁` (depending on `P₀, A, B`) with
    `h_x(P + P₀) ≤ 2 h_x(P) + C₁` for all `P ∈ E(ℚ)`.
(b) There is a constant `C₂` (depending on `A, B`) with
    `h_x([2]P) ≥ 4 h_x(P) − C₂` for all `P ∈ E(ℚ)`.
(c) For every constant `C₃` the set `{P ∈ E(ℚ) : h_x(P) ≤ C₃}` is finite.

(These are exactly hypotheses (i),(ii),(iii) of the Descent Theorem with `m = 2`.)

FIDELITY (audit / correction): the book's Lemma 4.1 fixes `E/ℚ` *given by a
Weierstrass equation* `y² = x³ + Ax + B` with `A, B ∈ ℤ`, i.e. a **short**
Weierstrass form (`a₁ = a₂ = a₃ = 0`) with **integral** coefficients
(`a₄ = A`, `a₆ = B`, `A, B ∈ ℤ`).  The earlier statement used a generic
`W : WeierstrassCurve ℚ` with none of these.  We now carry `A B : ℤ` with the
hypotheses `ha₁ : W.a₁ = 0`, `ha₂ : W.a₂ = 0`, `ha₃ : W.a₃ = 0` (short form) and
`hA : W.a₄ = (A : ℚ)`, `hB : W.a₆ = (B : ℚ)` (integrality), matching the book. -/
theorem lem_4_1 (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A B : ℤ) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hA : W.a₄ = (A : ℚ)) (hB : W.a₆ = (B : ℚ)) :
    (∀ P₀ : PointK W, ∃ C₁ : ℝ,
        ∀ P : PointK W, logHeight W (P + P₀) ≤ 2 * logHeight W P + C₁) ∧
    (∃ C₂ : ℝ, ∀ P : PointK W,
        logHeight W ((2 : ℤ) • P) ≥ 4 * logHeight W P - C₂) ∧
    (∀ C₃ : ℝ, {P : PointK W | logHeight W P ≤ C₃}.Finite) := by
  sorry

end GTM106.NumberTheoryBenchmark.Ch8

end GTM106Arith_Ch8_P221
